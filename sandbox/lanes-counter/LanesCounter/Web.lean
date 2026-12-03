import Lanes
import LanesCounter.Counter

/-!
The edge of the application: HTTP in, HTML out, and the store `main` chose. Everything here is
an action or a view; the logic it calls is in `LanesCounter.Counter`.
-/

namespace LanesCounter.Web

open Lanes Std.Async
open scoped Lanes.Html

namespace Routes

def home : Http.Route Unit := .get .root
def count : Http.Route Unit := .get (.seg "count")
def increment : Http.Route Unit := .post (.seg "increment")

end Routes

def CounterView (response : Response) : Html :=
  <div id="counter">
    <p>{s!"Count: {response.value}"}</p>
    {if response.applied then Html.empty else <p class="error">"The counter is at its limit."</p>}
    <button {Hx.request Routes.increment ()} {Hx.target "#counter"} {Hx.swap .outerHTML}>
      "Add one"
    </button>
  </div>

/-- htmx 2 swaps no 4xx or 5xx response unless told to; 503 and 504 carry the notice. -/
def htmxConfig : String :=
  "{\"responseHandling\":[{\"code\":\"204\",\"swap\":false},{\"code\":\"[23]..\",\"swap\":true}," ++
  "{\"code\":\"50[34]\",\"swap\":true,\"error\":false},{\"code\":\"...\",\"swap\":false,\"error\":true}]}"

/-- Replaces the counter after a failed or unknown increment. It only reads: sending the increment
again is the visitor's choice. -/
def Notice (message : String) : Html :=
  <div id="counter">
    <p class="error">{message}</p>
    <button {Hx.request Routes.count ()} {Hx.target "#counter"} {Hx.swap .outerHTML}>
      "Read the count"
    </button>
  </div>

def Page : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"lanes-counter"</title>
      <meta name="htmx-config" content={htmxConfig}/>
      <script src="https://unpkg.com/htmx.org@2.0.4/dist/htmx.min.js"
        integrity="sha384-HGfztofotfshcF7+8n44JQL2oJmowVChPTg48S+jvZoztPfvwD79OC/LTtG6dMp+"
        crossorigin="anonymous"></script>
    </head>
    <body>
      <h1>"lanes-counter"</h1>
      <div id="counter" {Hx.request Routes.count ()} {Hx.trigger [.load]} {Hx.swap .outerHTML}>
      </div>
    </body>
  </html>

/-- A call that failed did nothing. One whose result is unknown may have committed, and an
increment sent again would then count twice. -/
def bridge : Http.Bridge (Db.Relay.sig Request Response) where
  decode id request :=
    (Http.dispatch [
      Routes.home.handle fun () _ => .error (.html Page.document),
      Routes.count.handle fun () _ => .ok (.request id .read),
      Routes.increment.handle fun () _ => .ok (.request id .increment)
    ] request).getD (.error (.text "not found\n" 404))
  encode
    | .answered id r => some (id, .html (CounterView r).render)
    | .failed id => some (id, .html (Notice "Nothing was changed.").render 503)
    | .unknown id =>
      some (id, .html (Notice "The count may or may not have changed. Read it before adding again.").render 504)
    | .call _ => none

/-- Serve on `store`, or the problems that stop it: tables other than the ones `schema` declares,
or what else the store gives. -/
def start {S : Type} [Http.WebStore S] (store : S) (server : Http.ServerConfig)
    (config : Config := {}) : Async (Except (List String) Http.Running) := do
  match ← Http.start store (program config) with
  | .error problems => return .error problems
  | .ok started => return .ok (← Http.serve (.store started bridge) server)

end LanesCounter.Web
