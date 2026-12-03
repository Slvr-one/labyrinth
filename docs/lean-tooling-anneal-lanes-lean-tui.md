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
| **Anneal** (Google) | An experimental verifier for Rust: it captures the compiler's MIR and checks a Lean 4 proof that the Rust code has no undefined behaviour and meets a stated specification. | **Only in a Linux container, and not on Labyrinth's code yet.** `just anneal-verify` verifies Anneal's starter proof and a small example in [`sandbox/anneal-clamp-nonzero`](../sandbox/anneal-clamp-nonzero); of five Labyrinth functions tried, four are refused and one is accepted but has no proof. See [Anneal in a container](#anneal-in-a-linux-container). |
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
| `q` in lean-tui or `:q` in Helix | Closes only that pane's program; the other keeps running. Quit both, or use `just tui-stop`. | the other pane stays open |
| `just tui-stop` | Closes the whole session, with its editor and language servers. | session and processes gone |
| `just anneal-skill` | Anneal's bundled usage guide (Markdown). | printed |
| `just anneal-try` | Anneal's starter (`pub fn zero() -> u64 { 0 }` with `Spec.lean`/`Proof.lean`) in a temp directory, then `setup` and `verify`. | Scaffold printed; `setup`: `error: the downloadable alpha toolchain requires x86-64 Linux with glibc`; `verify`: `[FAIL] … No usable anneal-rustc-capture binary or installed Anneal toolchain bundle was found` |
| `just anneal-image` | Builds the Linux image `labyrinth-anneal:0.2.0-alpha.15` (see [Anneal in a container](#anneal-in-a-linux-container)). | finished in 4 min 36 s from an empty build cache; 1.12 GB compressed, 4.9 GB on disk |
| `just anneal-verify` | In the container, offline: Anneal's starter proof, five Labyrinth probes, then the sandbox example. | `[TAINTED] VERIFIED WITH TAINT` for `zero` and for `clamp_nonzero`, the five probes `[FAIL]` as listed in [What Anneal says about Labyrinth](#what-anneal-says-about-labyrinth); about 6½ minutes |
| `just anneal-shell` | A bash prompt in the container with this checkout read-only at `/work`; `cargo-anneal anneal --help` to start, `exit` to leave. | prompt as `anneal` (uid 1001); from this `/tmp` worktree `/work` was empty, as colima only shares the home folder |
| `just anneal-clean` | Removes the image, its volume and its Docker build cache (asks first). | freed 6.4 GB of build cache plus the image |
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
   └── Anneal (cargo anneal verify)                  Rust MIR → Lean 4.35.0 proof           ✔ container, ✘ Labyrinth code yet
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
| Anneal | In the container: nothing proved about Labyrinth. `tree::reaches` is the one function its capture accepts (Profile v2, slices); the others stop at calls into `core` (`rem_euclid`, `i64::from`) or at `Result`. | A written proof for `tree::reaches` (a loop over a slice, so a loop invariant in Anneal's Lean libraries). On x86-64 Linux, small leaf functions without calls might be checked. The planned Aeneas bridge could remove `FunsExternal.lean` from the trusted base. | The crate has no `unsafe` (0 matches in `rust/src`), so Anneal's main purpose does not apply; Aeneas already covers the safe code. |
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

### Anneal in a Linux container

Anneal's verifier only runs on x86-64 Linux, so the recipes run it inside a small Linux machine
that Docker (through colima, already running on this Mac) starts and throws away after each run.
The machine's recipe is [`tools/anneal/Dockerfile`](../tools/anneal/Dockerfile): Ubuntu 24.04,
`cargo-anneal` 0.2.0-alpha.15 and Anneal's own pinned toolchain (its Rust capture driver and
sysroot, Lean v4.35.0), downloaded once while the image is built. The Mac has an Apple chip, so
Docker imitates an Intel processor in software; that is why each proof takes minutes, not seconds.
`just anneal-verify` sends a copy of `rust/src`, `tools/anneal` and `sandbox/anneal-*` into the
machine with networking switched off, so nothing in the checkout can change and nothing leaves
the Mac.

Type `just anneal-image` once (4½ minutes, 864 MB download, 4.9 GB on disk), then
`just anneal-verify` (about 6½ minutes). The starter proof should end like this:

```text
[TAINTED] VERIFIED WITH TAINT -- DO NOT TRUST FOR ASSURANCE (tainted_selected_unit_verified)
  ! TAINT    : unsandboxed_elaboration (--allow-unsandboxed-elaboration) -- active sandbox `none`
  ! CAVEAT   : experimental pointer-free MIR semantics
  Subject    : crate `scalar` (edition 2024, target x86_64-unknown-linux-gnu)
  Selected   : 1 callable body verified (0 required bodies + 0 required owners unverified):
               - zero
  Theorem    : Proof.verify : Expected.claim (Trusted.MirSemantics.UnitTheorem)
  Containment: NONE (UNSANDBOXED -- hostile Lean elaborator effects uncontained)
  Axioms     : [propext] (1768 replayed kernel declarations, 0 sorry)
(exit 0 after 146 s)
```

and the recipe's last line is `anneal-verify: the starter proof (and any sandbox example) verified`.

- **Why "TAINTED".** Anneal runs Lean inside its own sandbox, bubblewrap or Landlock. Under the
  Intel imitation neither starts (`bwrap: Creating new namespace failed`; `kernel Landlock ABI -1`),
  because the imitation does not pass those kernel features through. The recipe therefore adds
  `--allow-unsandboxed-elaboration` when the Mac is not x86-64, and Anneal labels the result
  tainted. The proof is still checked; what is missing is Anneal's own fence around Lean, and the
  throw-away container stands in for it. On an x86-64 Linux machine the flag is not added.
- **Timings here** (three runs): starter proof 144–150 s, `clamp_nonzero` 145–167 s, each refused
  probe 6–10 s, `tree::reaches` 37–41 s; the whole recipe 6 min 10 s to 6 min 23 s. The image
  build spent 113 s in `cargo anneal setup` and 105 s writing the image. A second run is not
  faster: Anneal skips its proof cache in unsandboxed runs, so the cache volume
  `labyrinth-anneal-olean` stays empty on this Mac and only helps on x86-64 Linux.
- **Pins:** the Rust builder image and Ubuntu by digest, bubblewrap `0.9.0-1ubuntu0.3`, and the
  toolchain archive by the URL and SHA-256 compiled into `cargo-anneal` (its `Cargo.toml`
  `[package.metadata.exocrate]`). `cargo-anneal` is compiled for x86-64 on the Mac's own processor
  (38 s instead of many minutes under imitation). Setup puts the toolchain in
  `/opt/anneal/cache`; `setup` and `verify` must share that `XDG_CACHE_HOME` and user
  ([cargo-anneal skill](https://github.com/google/anneal/blob/73de4b1f89799fd4c6666948485c6cdbbb5d1a5c/trusted/cargo-anneal/skills/cargo-anneal/SKILL.md)).
- **Remove it:** `just anneal-clean` (asks first) deletes the image, the volume and only this
  image's Docker build cache; `just uninstall` does the same as part of removing everything.
- **`just anneal-shell`** mounts the checkout read-only at `/work`. colima shares only your home
  folder with its Linux machine, so this works from the main checkout under `~/Workspace` but shows
  an empty `/work` from a checkout under `/tmp`; `anneal-verify` copies files in and works from
  anywhere.

#### What Anneal says about Labyrinth

Each probe compiles all of `rust/src` unchanged and selects one function, with Anneal's crate
template as the proof (specification `True`, proof left open), so the run shows how far Anneal gets.

| Function | Result | Why |
| --- | --- | --- |
| `polar::normalize` | refused at capture | `unsupported core call core::num::<impl i32>::rem_euclid` |
| `polar::angle_delta` | refused at capture | it calls `normalize` (same reason) |
| `walker::interpolate` | refused at capture | `unsupported core/alloc call … From<i32> for i64>::from` |
| `tree::set_parent` | refused at capture | `unsupported type: core::result::Result<(), tree::Error>` |
| `tree::reaches` | **accepted** (MIR Profile v2, slices) | stops at the open proof: `BodyVerifiedV2 … Captured.program …` for each captured body |

Anneal's hint for calls says Profile v2 allows calls only to `<[T]>::len`, `<[T]>::get_unchecked`,
pointer `add` and `usize::unchecked_sub`. So today the only Labyrinth function within reach is
`tree::reaches`, and only after someone writes its Lean proof (a loop with an invariant). To show a
real result beyond the starter, [`sandbox/anneal-clamp-nonzero`](../sandbox/anneal-clamp-nonzero)
holds one of Anneal's own test cases, unchanged: `clamp_nonzero(x: usize)` is proved, for every
input, free of undefined behaviour and to return `x` when `x` is not 0. It is labelled as an
example and is not Labyrinth code.

#### Later: a GitHub check

No workflow was added. A check on GitHub's `ubuntu-24.04` x86-64 runners could build the same
image (or run the same steps without Docker) and call `tools/anneal/verify.sh` with no
`--allow-unsandboxed-elaboration`, so receipts come out untainted. It would need: the 864 MB
toolchain download cached between runs (keyed on the `cargo-anneal` version), the olean cache
directory cached too, and bubblewrap allowed to create user namespaces. Ubuntu 24.04 restricts
that by default (`kernel.apparmor_restrict_unprivileged_userns=1`, the value colima's machine has
too), so the job either sets that sysctl to 0 or relies on Anneal's Landlock fallback; inside
Docker it also needs `--security-opt seccomp=unconfined` or a profile allowing `unshare`.
Untested here. The probes would also need to turn into a pass/fail rule (today they are expected
to fail) before a check means anything.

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
| Anneal image | `labyrinth-anneal:0.2.0-alpha.15`: Ubuntu 24.04 and `rust:1.100.0-slim-bookworm` by digest, bubblewrap `0.9.0-1ubuntu0.3`, Anneal toolchain `anneal-toolchain-73de4b1f8979-4f6a2996db53b8dd` (SHA-256 checked by `cargo-anneal`) | colima's Docker: the image (4.9 GB), volume `labyrinth-anneal-olean`, about 6.4 GB of build cache | `just anneal-image` (`tools/anneal/Dockerfile`) |
| Anneal example | Anneal corpus case `safe_fn_with_requires` at `73de4b1f8979…` | `sandbox/anneal-clamp-nonzero` (new files) | copied unchanged, plus `request.json` |
| Lanes and its CLI | v0.0.3, `9152c294a82b…` | `…/src/lanes` | `git clone --branch v0.0.3`, `lake build lanes` |
| Lanes sandbox app | requires `lanes` at tag `v0.0.3` | `sandbox/lanes-counter` (new files, made by `lanes new`); build in its `.lake` (500 MB, ignored by its own `.gitignore`) | `lake test` |

Downloads came from GitHub, releases.lean-lang.org, the Mathlib cache, Codeberg and crates.io, and
for the Anneal image Docker Hub, the Ubuntu archive and the Rust toolchain server.
Nothing from this repository was sent anywhere. The Lanes sandbox page loads htmx from
`unpkg.com` in the browser (the script is pinned with a Subresource Integrity hash); the page comes
from the Lanes template, not from these recipes.

To remove it all: `just uninstall` (asks first; deletes the tools directory,
`sandbox/lanes-counter/.lake` and the Anneal image, volume and build cache), `just clean-lean`
(asks; deletes `lean/.lake`), then delete `justfile`, this document, `tools/anneal` and `sandbox/`
if you do not keep them. Helix writes its own log to
`~/.cache/helix/helix.log`.

## What did not work or was skipped

- **Anneal on this Mac directly.** `cargo anneal setup` refuses on macOS and `verify` stops at the
  missing capture tool (see `just anneal-try`); the container route above works instead. Not
  tried: building the toolchain with Nix on this Mac (its `flake.nix` lists `aarch64-darwin`, but
  the docs only claim x86-64 Linux).
- **Anneal's Lean sandbox under emulation.** Neither bubblewrap nor Landlock starts in the
  emulated x86-64 container, so results there are `TAINTED` (see above). Turning on colima's
  Rosetta mode might change that; it was not tried because it changes colima's settings.
- **A proof about Labyrinth's own code.** Not written: `tree::reaches` is the only candidate Anneal
  accepts, and its proof needs a loop invariant over `Anneal.MirWp`/`Anneal.LoopInv`.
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

1. Anneal: is `tree::reaches` worth a hand-written Anneal proof (the only Labyrinth function its
   capture accepts today), or wait until the Aeneas bridge ships?
2. `sandbox/lanes-counter` has nothing to do with Labyrinth. Keep it here, move it next to a project
   that has a server, or delete it?
3. Should [README.md](../README.md) link this document? It was left unchanged.
4. The gate's `LABYRINTH_TOOLCHAINS` layout (`elan/`, `bin/`, `cargo/`) matches the tools
   directory, which is why `just lean-check` can use it. Install Charon and Aeneas there too, for the
   whole gate?
5. Helix is used because it is installed and Lean-Prism's author uses it. Do you want a Neovim or
   VS Code setup instead?
