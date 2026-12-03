---
date: 2026-12-03
repository: Slvr-one/labyrinth
git_commit: 433215970755fc469cfdcc1cb2204ed46cd0d44e
topic: lean-tui, Anneal and Lanes next to the Labyrinth Lean proofs
status: installed and tried on this Mac (Apple silicon, macOS)
tags: [lean, tooling, lean-tui, anneal, lanes, just]
---

# Lean tooling: lean-tui, Anneal and Lanes

Three Lean 4 projects, tried against the Labyrinth proofs in [`lean/`](../lean). From the repository
root, type `just` to list the recipes and `just doctor` to see what is installed. The recipes live
in the root [`justfile`](../justfile).

| Tool | What it is | Does it work on Labyrinth today? |
| --- | --- | --- |
| **lean-tui** (with Lean-Prism) | A terminal window that draws the Lean proof under your editor cursor as a graph: each tactic is a box with its hypotheses and goal. | **Yes.** `just tui` shows `set_parent_spec` step by step. |
| **Anneal** (Google) | An experimental verifier for Rust: it captures the compiler's MIR and checks a Lean 4 proof that the Rust code has no undefined behaviour and meets a stated specification. | **No.** Verifying needs x86-64 Linux, and its stable profile accepts only scalar code (no slices, structs or `Vec`). Only the CLI's offline commands run here. |
| **Lanes** (Tacit Research) | A framework for writing web applications in Lean 4 (tables, transactions, HTML, routes) whose invariants are model-checked and proved. | **Unrelated to Labyrinth.** It runs on its own in [`sandbox/lanes-counter`](../sandbox/lanes-counter). |

## Try it

Everything below was run on this Mac on 2026-12-03; "Observed" is what came back.

| Type | What you see | Observed |
| --- | --- | --- |
| `just` | The recipe list, grouped setup / labyrinth / lean-tui / anneal / lanes. | as described |
| `just doctor` | One line per tool with its version or `missing`. | elan 4.5.0, Lean 4.35.0 and Lake 5.0.0 in `lean/`, toolchains v4.35.0 and v4.37.0-rc1, LabyrinthCore built, lean-prism `a2f6e0dd2ab3` with plugin, lean-tui 1.2.0, cargo-anneal 0.2.0-alpha.15, lanes v0.0.3 with CLI, sandbox built |
| `just lean-build` | `lake build` in `lean/`. | `Build completed successfully (2008 jobs)` (the first build took 18.5 minutes) |
| `just lean-check` | The repository's own gate (`tools/check`) for the steps that need no Charon/Aeneas. | `PASS` for repo-externals, kernel-check, build, audit (`932 roots audited`, only `propext`, `Classical.choice`, `Quot.sound`) and axiom-guard |
| `just graph` | The Lean-Prism graph of `set_parent_spec` in `LabyrinthCore/Spec.lean` at 17:3, one line per tactic node. Another proof: `just graph LabyrinthCore/ConstructorCSR.lean 79:3`. | `theorem set_parent_spec, shown as proof, 36 nodes`, then `#0 tactic line 17: unfold tree.set_parent at h -> [1]` … `#35 tactic line 32: simp_all -> []`; the second gives `theorem constructor_csr_offsets_spec, shown as proof, 50 nodes` |
| `just tui` | tmux opens with Helix on `LabyrinthCore/Spec.lean` (left) and lean-tui (right). Put the cursor on a tactic line, press `space` then `k`. Another file: `just tui LabyrinthCore/ConstructorCSR.lean`. If you are already inside tmux it switches to the new session. | lean-tui showed "Semantic tableau" of `theorem set_parent_spec`: boxes for `unfold tree.set_parent at h`, `dsimp only at h`, `split at h`, … each with `parents`, `child`, `new_parent`, `r`, `parents'`, `h` and the goal `⊢ (r = core.result.Result.Ok () → …`; the same for `constructor_csr_offsets_spec`. Lean checks the file first, so the graph appears after a few seconds; before that lean-tui says what it is waiting for. |
| `q` in lean-tui, `:q` in Helix, or `just tui-stop` | The session closes, with its language servers. | session and processes gone |
| `just anneal-skill` | Anneal's bundled usage guide (Markdown). | printed |
| `just anneal-try` | Anneal's starter (`pub fn zero() -> u64 { 0 }` with `Spec.lean`/`Proof.lean`) in a temp directory, then `setup` and `verify`. | Scaffold printed; `setup`: `error: the downloadable alpha toolchain requires x86-64 Linux with glibc`; `verify`: `[FAIL] … No usable anneal-rustc-capture binary or installed Anneal toolchain bundle was found` |
| `just lanes-test` | The sandbox app's model check, counterexample search, proofs and in-memory tests. | `PASS (complete): every reachable state explored`, `states: 18124`, `8 passed, 0 bounded, 1 skipped, 0 failed` (the skipped one needs PostgreSQL) |
| `just lanes-break` | A temp copy with `<` turned into `≤` in the counter's limit check; the search finds the bug. | `broken: every count is within the limit`, a trace from `value: 2` to `value: 3`, `FAIL (check) every transaction keeps every count within the limit` |
| `just lanes-serve` | The sandbox app at <http://127.0.0.1:8787> (Ctrl+C stops it). Port 8080 is already used on this Mac by `llama-server`; pass another with `just lanes-serve 9000`. | `lanes-counter listening on http://127.0.0.1:8787`; `/healthz` answered `ok` |
| `just install`, `just uninstall`, `just clean-lean` | Install all, remove all (asks first), remove `lean/.lake` (asks first). | `just install` into an empty scratch directory (`LABYRINTH_LEAN_TOOLS=/tmp/…`) finished in 3 minutes with `lean/.lake` already built, and `just --yes uninstall` removed it; see [Installed](#installed-where-and-how-to-remove-it) |

## How they fit

```text
 rust/ (labyrinth-core)
   │  Charon + Aeneas (tools/check; not installed here)
   ▼
 lean/LabyrinthCore ── Lean 4.35.0 + Aeneas 87cfe2f + Mathlib 56a0058
   │                    195 files, ~68,600 lines (19,300 generated), 932 audited theorems
   │
   ├── Lean-Prism (plugin in the Lean server) ──TCP──▶ lean-tui      look at the proofs   ✔ now
   │
   └── Anneal (cargo anneal verify)                  Rust MIR → Lean 4.35.0 proof           ✘ Mac, ✘ scalar-only
        planned: an "Aeneas bridge" that proves Aeneas's hand-written externals against MIR

 Lanes ── Lean 4.37.0-rc1, no Mathlib ── its own web apps (sandbox/lanes-counter)          separate
```

- **lean-tui and Lean-Prism are one tool in two parts.** Lean-Prism is a Lean library loaded into
  the Lean language server; it computes the graph under the cursor and sends it over TCP
  (ports 9742–9842). lean-tui only draws it. Each Lean-Prism branch works with exactly one Lean
  version; `main` targets `leanprover/lean4:v4.35.0`, the version Labyrinth pins, so Labyrinth
  needs no change. It reads any Labyrinth proof, including the generated `Funs.lean`.
- **Anneal overlaps with Aeneas,** which Labyrinth already uses: both turn Rust into Lean
  obligations. Aeneas translates safe Rust into pure Lean functions; Anneal checks proofs against
  the compiler's MIR and targets `unsafe` code and undefined behaviour. Anneal uses Lean v4.35.0
  too. Its design notes describe an opt-in bridge that would prove an Aeneas `FunsExternal.lean`
  definition against the real Rust function, which is exactly Labyrinth's trusted
  `FunsExternal.lean` (eight hand-written externals). That bridge is marked "Planned", not shipped
  ([docs/extending/aeneas-interop-bridge.md](https://github.com/google/anneal/blob/73de4b1f89799fd4c6666948485c6cdbbb5d1a5c/docs/extending/aeneas-interop-bridge.md)).
- **Lanes is unrelated to both** except that it is Lean. It is for server applications, uses a
  newer Lean (4.37.0-rc1) and cannot share Labyrinth's build. lean-tui could show Lanes proofs
  only after Lean-Prism gets a 4.37 branch (it has none today).

### What each could do for Labyrinth

| Tool | Today | Later | Does not fit |
| --- | --- | --- | --- |
| lean-tui | Step through any Labyrinth proof as a tree of goals; `just graph` gives the same graph as text. | Use it while writing the solver/metric proofs listed as later phases in [properties.md](properties.md). | It is a viewer: it proves and checks nothing. |
| Anneal | Nothing on this Mac. | On x86-64 Linux, small leaf functions might be checked. `tree::set_parent` takes `&mut [usize]`, which the stable Profile v1 refuses; the experimental Profile v2 adds borrowed slices, `Vec` handles and simple structs (unverified for Labyrinth). The planned Aeneas bridge could remove `FunsExternal.lean` from the trusted base. | The crate has no `unsafe` (0 matches in `rust/src`), so Anneal's main purpose does not apply; Aeneas already covers the safe code. |
| Lanes | Nothing. | A server for the website or the game (records, shared runs) with proved invariants. | Labyrinth is a library with no server, database or HTTP. |

**For the game** (`infinite-void`, Rust/Wasm with Trunk, no Lean, no server): none fits today. Anneal's
stable profile refuses structs, references and floats, which its code is made of, and verifying
needs Linux; Lanes would only matter if the game gained a server, since run history and bests are
stored locally.

## What each tool is

### lean-tui and Lean-Prism

From [terminaltrove.com/lean-tui](https://terminaltrove.com/lean-tui/), source
[codeberg.org/wvhulle/lean-tui](https://codeberg.org/wvhulle/lean-tui): "a terminal viewer for
exploring Lean 4 proofs and programs as interactive graphs", next to Helix, Neovim, Emacs, Zed or
VS Code. Views: hypotheses and goals before and after each tactic, the proof tree, data flow of
term-style code, effect flow of monadic code. The graphs come from
[Lean-Prism](https://codeberg.org/wvhulle/lean-prism), whose command `lean-prism serve` replaces
`lake serve` and loads Lean-Prism as a plugin built for the project's Lean version
([setup.md](https://codeberg.org/wvhulle/lean-tui/src/commit/889a923e1adc3d5dbeffd24854d66ff384d52f61/docs/setup.md)).

- Maturity: lean-tui 1.2.0 (crates.io, 2026-10-30); Lean-Prism says "experimental and will have
  rough edges".
- Licence: lean-tui's crate metadata says MIT, its repository `LICENSE` file is Apache-2.0;
  Lean-Prism is Apache-2.0.
- Requirements: a Lean project on a supported version (4.35.0, 4.33.0, 4.31.0), Rust to build
  lean-tui (release binaries are Linux-only), an editor that can run `lean-prism serve`. No
  account, key or service. Lean-Prism's Nix flake builds for `x86_64-linux` only, so it was built
  from source here.

### Anneal

[github.com/google/anneal](https://github.com/google/anneal), created 2026-11-24: "an experimental
formal verifier for Rust … Anneal aims to let you prove that `unsafe` Rust is free of undefined
behavior and obeys explicit contracts." `cargo anneal verify` compiles the crate with a pinned
compiler, captures its MIR and checks a Lean 4 proof of the stated specification; the result is a
JSON receipt. Its README says most of Anneal is generated by AI agents and explains the
small trusted base it relies on instead.

- Maturity: alpha, `cargo-anneal` 0.2.0-alpha.15 (crates.io, 2026-12-01; tag
  `anneal-v0.2.0-alpha.15` = `73de4b1f8979…`). "Do not rely on alpha runs as a production soundness
  guarantee, and expect breaking changes."
- Licence: BSD-2-Clause OR Apache-2.0 OR MIT.
- Requirements for verifying: x86-64 Linux with glibc (for example Ubuntu 24.04), its downloaded
  toolchain archive or a Nix build, Lean v4.35.0 (bundled), crates with no dependencies, Profile v1
  scalar code ([alpha guide](https://github.com/google/anneal/blob/73de4b1f89799fd4c6666948485c6cdbbb5d1a5c/docs/alpha.md)).
  The macOS build of the CLI refuses `setup` in code (`setup.rs`: "requires x86-64 Linux with
  glibc"). No account or key.

### Lanes

[github.com/tacitresearch/lanes](https://github.com/tacitresearch/lanes): "Full-stack, formally
verified web applications in Lean 4." An app's tables, `SERIALIZABLE` transactions, typed HTML and
routes are pure Lean; the same code is searched for counterexamples (`FindDb`), model-checked
(`Check.Search`) and proved (`txn_wp`), then served by a native event-loop server on PostgreSQL,
SQLite or memory.

- Maturity: "early preview (`0.0.3`, actively reshaping toward `0.1`)", tag `v0.0.3`
  (2026-12-02, commit `9152c294a82b…`).
- Licence: Apache-2.0.
- Requirements: elan, Lean `v4.37.0-rc1`, a C compiler (Xcode command-line tools). No Mathlib.
  PostgreSQL optional. No account or key.

## Installed, where, and how to remove it

Everything except the two build folders inside this repository lives in
`~/.local/share/labyrinth-lean-tools` (8 GB; set `LABYRINTH_LEAN_TOOLS` to use another place). The
`justfile` sets `ELAN_HOME`, `MATHLIB_CACHE_DIR`, `LEAN_PRISM_CACHE_DIR` and puts its `bin`
directories first on `PATH` for its own recipes only. No shell profile, `~/.elan`,
`~/.config/helix` or default compiler was changed, and nothing was run with `sudo`. The install
recipes keep Cargo's downloads in the tools directory; only `just lean-check` uses your normal
`~/.cargo` and Rust stable, to build `tools/check` exactly as the README's command does (its
output goes to the ignored `tools/check/target`).

| What | Version / pin | Where | How |
| --- | --- | --- | --- |
| elan | v4.5.0, archive SHA-256 `168e74a3…61acf6` (recorded on first download; GitHub publishes no checksum) | `…/elan` | release archive, `elan-init -y --no-modify-path --default-toolchain none` (the upstream `elan-init.sh` was read, not run: it always fetches the latest release) |
| Lean toolchains | `leanprover/lean4:v4.35.0` (from `lean/lean-toolchain`), `v4.37.0-rc1` (Lanes) | `…/elan/toolchains` | `elan toolchain install`; the second was installed by elan when Lake first ran in the sandbox |
| Mathlib build cache | for Mathlib `56a0058` | `…/cache/mathlib` (downloaded archives); unpacked into `lean/.lake` | `lake exe cache get` in `lean/` |
| Labyrinth's dependencies and build | `lean/lake-manifest.json` unchanged | `lean/.lake` (8 GB, already in `.gitignore`) | `lake build` |
| Lean-Prism | `a2f6e0dd2ab3…` (branch `main`, the commit lean-tui's `flake.lock` pins; branch `lean/v4.35.0` is at `2d3e2c6e…`) | `…/cache/lean-prism/4.35.0`; links `…/bin/lean-prism`, `…/bin/print-proof-graph-json` | `lake build lean-prism lean-server-plugin print-proof-graph-json` |
| lean-tui | 1.2.0 at commit `889a923e1adc…` (Codeberg `main`) | `…/bin/lean-tui`; Cargo downloads in `…/cargo` | `cargo install --locked --git … --rev …`, Rust stable 1.100.0 |
| Helix settings for lean-prism | — | `…/xdg/helix` (used only by `just tui` through `XDG_CONFIG_HOME`) | written by `install-lean-tui` |
| cargo-anneal | 0.2.0-alpha.15 | `…/bin/cargo-anneal` | `cargo install --locked cargo-anneal@0.2.0-alpha.15` |
| Lanes and its CLI | v0.0.3, `9152c294a82b…` | `…/src/lanes` | `git clone --branch v0.0.3`, `lake build lanes` |
| Lanes sandbox app | requires `lanes` at tag `v0.0.3` | `sandbox/lanes-counter` (new files, made by `lanes new`); build in its `.lake` (500 MB, ignored by its own `.gitignore`) | `lake test` |

Downloads came from GitHub, releases.lean-lang.org, the Mathlib cache, Codeberg and crates.io.
Nothing from this repository was sent anywhere. The Lanes sandbox page loads htmx from
`unpkg.com` in the browser; that comes from the Lanes template, not from these recipes.

To remove it all: `just uninstall` (asks first; deletes the tools directory and
`sandbox/lanes-counter/.lake`), `just clean-lean` (asks; deletes `lean/.lake`), then delete
`justfile`, this document and `sandbox/` if you do not keep them. Helix writes its own log to
`~/.cache/helix/helix.log`.

## What did not work or was skipped

- **Anneal verification.** `cargo anneal setup` refuses on macOS and `verify` stops at the missing
  capture tool (see `just anneal-try`). Not tried: building the toolchain with Nix on this Mac (its
  `flake.nix` lists `aarch64-darwin`, but the docs only claim x86-64 Linux) or in a Linux VM
  (`colima` and `lima` are installed).
- **The full Labyrinth gate.** `pins`, `extraction` and `mutation` need Charon and Aeneas, which
  were not installed; `just lean-check` runs the other five steps.
- **lean-tui release binary.** Linux-only, so built from source.
- **Lean-Prism's plugin lookup** looks for a `.so` file next to `lean-prism`; on macOS the plugin is
  a `.dylib`, so it falls back to its cache folder. The install recipe puts the pinned checkout
  there, so no branch is fetched at run time. If that folder is deleted, `lean-prism serve` clones
  branch `lean/v4.35.0` at whatever commit it has then.
- **Helix starts the language server at the git root** unless told the Lake project's root files;
  the generated `languages.toml` sets `roots` so the server starts in `lean/`.
- **Lanes on PostgreSQL**: skipped by its own test (no PostgreSQL here).
- **Not run to the end**: `just clean-lean` (only its prompt, answered "no", to keep the 18-minute
  rebuild away) and `just tui` from inside an existing tmux session (the switch-client branch).
- **Exa**, the usual web-lookup tool, was not available; facts come from the cloned repositories,
  crates.io and the pages linked above.

## Open questions

1. Anneal: should it get a Linux VM (colima or lima) so `cargo anneal verify` can actually run, or
   wait until the Aeneas bridge ships?
2. `sandbox/lanes-counter` has nothing to do with Labyrinth. Keep it here, move it next to a project
   that has a server, or delete it?
3. Should [README.md](../README.md) link this document? It was left unchanged.
4. The gate's `LABYRINTH_TOOLCHAINS` layout (`elan/`, `bin/`, `cargo/`) matches the tools
   directory, which is why `just lean-check` can use it. Install Charon and Aeneas there too, for the
   whole gate?
5. Helix is used because it is installed and Lean-Prism's author uses it. Do you want a Neovim or
   VS Code setup instead?
