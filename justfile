# Lean tooling for Labyrinth: lean-tui, Anneal and Lanes.
# Everything installed lives in one user directory (`tools` below); `just uninstall` removes it.
# See docs/lean-tooling-anneal-lanes-lean-tui.md.

set shell := ["bash", "-euo", "pipefail", "-c"]

tools := env("LABYRINTH_LEAN_TOOLS", home_directory() / ".local/share/labyrinth-lean-tools")
lean_toolchain := trim(read("lean/lean-toolchain"))
# elan's folder for that toolchain; doctor calls it directly so that elan never installs one.
lean_bin := tools / "elan/toolchains" / replace(replace(lean_toolchain, "/", "--"), ":", "---") / "bin"

# Pins. Change one, then rerun its install recipe.
elan_version := "v4.5.0"
elan_sha256 := "168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6"
prism_rev := "a2f6e0dd2ab38e49f7d70b7bf3ebac5cafac217a"
lean_tui_rev := "889a923e1adc3d5dbeffd24854d66ff384d52f61"
anneal_version := "0.2.0-alpha.15"
lanes_tag := "v0.0.3"
lanes_commit := "9152c294a82b38c46c76a06c0ba9940786285814"

prism := tools / "cache/lean-prism/4.35.0"
lanes_src := tools / "src/lanes"
lanes_app := "sandbox/lanes-counter"
tui_session := "labyrinth-lean-tui"
# Anneal in an x86-64 Linux container (colima/Docker); see tools/anneal/Dockerfile.
anneal_image := "labyrinth-anneal:" + anneal_version
anneal_volume := "labyrinth-anneal-olean"
anneal_run := "docker run --rm --platform linux/amd64 --network none -v " + anneal_volume + ":/var/cache/anneal-olean"
graph_jq := '"\(.block_kind) \(.block_name), shown as \(.display_style), \(.nodes | length) nodes", (.nodes[] | "  #\(.id) \(.kind) line \(.position.line + 1): \([.content | .. | objects | .text? | strings] | join("") | .[0:110]) -> \([.edges[].target])")'

export ELAN_HOME := tools / "elan"
export MATHLIB_CACHE_DIR := tools / "cache/mathlib"
export LEAN_PRISM_CACHE_DIR := tools / "cache/lean-prism"
export PATH := tools / "bin" + ":" + tools / "elan/bin" + ":" + env("PATH")

# List the recipes
default:
    @just --list --unsorted

# Report what is installed and at which version
[group('setup')]
doctor:
    #!/usr/bin/env bash
    set -uo pipefail
    show() { printf '%-14s %s\n' "$1" "$2"; }
    first() { "$@" 2>/dev/null | head -1; }
    show "tools dir" "{{tools}} ($(du -sh '{{tools}}' 2>/dev/null | cut -f1 || echo missing))"
    show "elan" "$(first elan --version || echo missing)"
    show "toolchains" "$(elan toolchain list 2>/dev/null | tr '\n' ' ' || echo none)"
    show "lean (lean/)" "$(first '{{lean_bin}}/lean' --version || echo "missing {{lean_toolchain}}")"
    show "lake (lean/)" "$(first '{{lean_bin}}/lake' --version || echo missing)"
    if [ -f lean/.lake/build/lib/lean/LabyrinthCore.olean ]; then b="built ($(du -sh lean/.lake | cut -f1) in lean/.lake)"; else b="not built (just install-lean, then just lean-build)"; fi
    show "LabyrinthCore" "$b"
    if [ -d '{{prism}}/.git' ]; then p="$(git -C '{{prism}}' rev-parse --short=12 HEAD)"; else p=missing; fi
    if ls '{{prism}}'/.lake/build/lib/*LeanPrism_shared.dylib >/dev/null 2>&1; then p="$p, plugin built"; fi
    show "lean-prism" "$p"
    show "lean-tui" "$(first lean-tui --version || echo missing)"
    show "cargo-anneal" "$(first cargo-anneal anneal --version || echo missing)"
    if i="$(docker image inspect --format '{{{{.Size}}' '{{anneal_image}}' 2>/dev/null)"; then
      i="{{anneal_image}}, $((i / 1000000)) MB compressed"
      docker volume inspect {{anneal_volume}} >/dev/null 2>&1 && i="$i, volume {{anneal_volume}}"
    else i="missing (just anneal-image)"; fi
    show "anneal image" "$i"
    if [ -d '{{lanes_src}}/.git' ]; then l="$(git -C '{{lanes_src}}' describe --tags) ($(git -C '{{lanes_src}}' rev-parse --short=12 HEAD))"; else l=missing; fi
    [ -x '{{lanes_src}}/.lake/build/bin/lanes' ] && l="$l, lanes CLI built"
    show "lanes" "$l"
    if [ -d '{{lanes_app}}/.lake' ]; then a="built ($(du -sh '{{lanes_app}}/.lake' | cut -f1))"; else a="not built (just lanes-test)"; fi
    show "lanes sandbox" "{{lanes_app}} $a"

# Install everything below (about 20 minutes and 10 GB the first time)
[group('setup')]
install: install-lean install-lean-tui install-anneal install-lanes

# Install elan, the pinned Lean toolchain, Labyrinth's Lake dependencies and the Mathlib cache
[group('setup')]
install-lean:
    #!/usr/bin/env bash
    set -euo pipefail
    [ "$(uname -sm)" = "Darwin arm64" ] || { echo "this recipe downloads the Apple silicon elan only"; exit 1; }
    if [ ! -x "$ELAN_HOME/bin/elan" ]; then
      tmp="$(mktemp -d)"
      curl -sSfL -o "$tmp/elan.tar.gz" \
        "https://github.com/leanprover/elan/releases/download/{{elan_version}}/elan-aarch64-apple-darwin.tar.gz"
      echo "{{elan_sha256}}  $tmp/elan.tar.gz" | shasum -a 256 -c -
      tar -xzf "$tmp/elan.tar.gz" -C "$tmp"
      "$tmp/elan-init" -y --no-modify-path --default-toolchain none
      rm -rf "$tmp"
    fi
    elan toolchain install {{lean_toolchain}}
    cd lean && lake exe cache get

# Build lean-prism (Lean server plugin, pinned) and lean-tui (pinned), and their Helix config
[group('setup')]
install-lean-tui: install-lean
    #!/usr/bin/env bash
    set -euo pipefail
    if [ ! -d '{{prism}}/.git' ]; then
      git clone --quiet https://codeberg.org/wvhulle/lean-prism '{{prism}}'
    fi
    git -C '{{prism}}' checkout --quiet --detach {{prism_rev}}
    (cd '{{prism}}' && lake build lean-prism lean-server-plugin print-proof-graph-json)
    mkdir -p '{{tools}}/bin'
    ln -sf '{{prism}}/.lake/build/bin/lean-prism' '{{tools}}/bin/lean-prism'
    ln -sf '{{prism}}/.lake/build/bin/print-proof-graph-json' '{{tools}}/bin/print-proof-graph-json'
    CARGO_HOME='{{tools}}/cargo' LEAN_DAG_SCHEMA='{{prism}}/protocol-schema.json' \
      cargo install --locked --root '{{tools}}' --git https://codeberg.org/wvhulle/lean-tui --rev {{lean_tui_rev}} lean-tui
    mkdir -p '{{tools}}/xdg/helix'
    # roots: start the server in lean/ (the Lake project), not at the git root.
    printf '%s\n' '[language-server.lean-prism]' 'command = "lean-prism"' 'args = ["serve"]' '' \
      '[[language]]' 'name = "lean"' 'roots = ["lakefile.toml", "lakefile.lean", "lean-toolchain"]' \
      'language-servers = ["lean-prism"]' > '{{tools}}/xdg/helix/languages.toml'
    printf '%s\n' '[editor.lsp]' 'display-progress-messages = true' > '{{tools}}/xdg/helix/config.toml'

# Install cargo-anneal from crates.io (pinned alpha)
[group('setup')]
install-anneal:
    CARGO_HOME='{{tools}}/cargo' cargo install --locked --root '{{tools}}' cargo-anneal@{{anneal_version}}

# Clone and build Lanes (pinned tag) and scaffold the sandbox app if it is missing
[group('setup')]
install-lanes:
    #!/usr/bin/env bash
    set -euo pipefail
    if [ ! -d '{{lanes_src}}/.git' ]; then
      git clone --quiet --branch {{lanes_tag}} https://github.com/tacitresearch/lanes '{{lanes_src}}'
    fi
    [ "$(git -C '{{lanes_src}}' rev-parse HEAD)" = {{lanes_commit}} ] || { echo "lanes checkout is not {{lanes_commit}}"; exit 1; }
    (cd '{{lanes_src}}' && lake build lanes)
    if [ ! -f '{{lanes_app}}/lakefile.toml' ]; then
      '{{lanes_src}}/.lake/build/bin/lanes' new lanes-counter --dir '{{lanes_app}}'
    fi

# Remove everything the install recipes put on this machine (keeps lean/.lake; see clean-lean)
[confirm("Delete the tools directory, the Lanes sandbox build and the Anneal image and volume? [y/N]")]
[group('setup')]
uninstall:
    rm -rf '{{tools}}' '{{lanes_app}}/.lake'
    @just --justfile '{{justfile()}}' _anneal-remove
    @echo "removed {{tools}}, {{lanes_app}}/.lake and the Anneal image; the sandbox sources in {{lanes_app}} and sandbox/anneal-clamp-nonzero stay (delete them by hand if unwanted)"

# Remove Labyrinth's Lake build and dependencies (lean/.lake, several GB)
[confirm("Delete lean/.lake? Rebuilding needs install-lean and lean-build again. [y/N]")]
[group('setup')]
clean-lean:
    rm -rf lean/.lake

# Build the Labyrinth proofs (lake build in lean/, warnings are errors)
[group('labyrinth')]
lean-build:
    cd lean && lake build

# Run the repository's gate steps that need no Charon/Aeneas: externals, kernel scan, build, axiom audit, axiom guard
[group('labyrinth')]
lean-check:
    LABYRINTH_TOOLCHAINS='{{tools}}' cargo run --quiet --release --manifest-path tools/check/Cargo.toml -- \
      --only repo-externals --only kernel-check --only build --only audit --only axiom-guard

# Print the lean-prism proof graph of one Labyrinth position as a short summary (file is relative to lean/)
[group('lean-tui')]
graph file="LabyrinthCore/Spec.lean" pos="17:3":
    @cd lean && lake env print-proof-graph-json {{file}} {{pos}} | jq -r '{{graph_jq}}'

# Open Helix (with lean-prism) on a Labyrinth file next to lean-tui, in tmux; press space k on a tactic
[group('lean-tui')]
tui file="LabyrinthCore/Spec.lean": tui-stop
    #!/usr/bin/env bash
    set -euo pipefail
    jf='{{justfile()}}'
    tmux new-session -d -s {{tui_session}} -x 240 -y 60 -c '{{justfile_directory()}}/lean' "just --justfile '$jf' _hx '{{file}}'"
    tmux split-window -h -l 45% -t {{tui_session}} -c '{{justfile_directory()}}/lean' "just --justfile '$jf' _viewer"
    tmux select-pane -t {{tui_session}}:0.0
    if [ -n "${TMUX:-}" ]; then tmux switch-client -t {{tui_session}}
    elif [ -t 0 ] && [ -t 1 ]; then tmux attach -t {{tui_session}}
    else echo "started tmux session {{tui_session}}; open it with: tmux attach -t {{tui_session}}"; fi

# Close the tmux session that `just tui` opened, with its editor and language servers
[group('lean-tui')]
tui-stop:
    #!/usr/bin/env bash
    set -uo pipefail
    # Helix and the Lean servers can outlive a plain kill-session, so end each pane's process tree.
    tree() { local child; for child in $(pgrep -P "$1"); do tree "$child"; done; echo "$1"; }
    pids="$(for pid in $(tmux list-panes -s -t {{tui_session}} -F '#{pane_pid}' 2>/dev/null); do tree "$pid"; done)"
    [ -n "$pids" ] && kill $pids 2>/dev/null
    tmux kill-session -t {{tui_session}} 2>/dev/null || true

[private]
_hx file:
    cd lean && XDG_CONFIG_HOME='{{tools}}/xdg' hx '{{file}}'

[private]
_viewer:
    lean-tui

# Print Anneal's bundled usage guide (works on this Mac without the Anneal toolchain)
[group('anneal')]
anneal-skill:
    cargo-anneal anneal skill

# Scaffold Anneal's starter proof in a temp dir, show it, then try to verify it (fails on macOS; see the doc)
[group('anneal')]
anneal-try:
    #!/usr/bin/env bash
    set -uo pipefail
    dir="$(mktemp -d)/unit"
    cargo-anneal anneal init --standalone --proof-dir "$dir"
    for f in lib.rs Spec.lean Proof.lean; do echo "--- $f"; cat "$dir/$f"; done
    cache="$(mktemp -d)"
    echo "--- cargo anneal setup"
    XDG_CACHE_HOME="$cache" cargo-anneal anneal setup || true
    echo "--- cargo anneal verify"
    XDG_CACHE_HOME="$cache" cargo-anneal anneal verify --request "$dir/request.json" || true
    rm -rf "$(dirname "$dir")" "$cache"

# Build the x86-64 Linux image with Anneal's pinned toolchain (about 6 GB of disk; needs Docker, e.g. colima)
[group('anneal')]
anneal-image:
    time docker build --platform linux/amd64 -t '{{anneal_image}}' tools/anneal
    @docker image ls '{{anneal_image}}'

# Verify Anneal's starter proof, then probe Labyrinth's scalar functions, in the container (offline)
[group('anneal')]
anneal-verify:
    #!/usr/bin/env bash
    set -uo pipefail
    docker image inspect '{{anneal_image}}' >/dev/null 2>&1 || { echo "no image {{anneal_image}}: run just anneal-image first"; exit 1; }
    flags=""
    # Under emulation (qemu) neither of Anneal's Lean sandboxes (bubblewrap, Landlock) can start,
    # so the run opts out and Anneal marks the result TAINTED; the container is the isolation.
    [ "$(uname -m)" = x86_64 ] || flags="--allow-unsandboxed-elaboration"
    # A copy goes in on stdin: colima shares only the home folder, and nothing under rust/ can be touched.
    time COPYFILE_DISABLE=1 tar -c --no-xattrs rust/src tools/anneal $(ls -d sandbox/anneal-* 2>/dev/null) \
      | {{anneal_run}} -i -e ANNEAL_VERIFY_FLAGS="$flags" '{{anneal_image}}' \
          bash -c 'mkdir -p work && tar -x -C work && exec work/tools/anneal/verify.sh'

# Open a shell in the Anneal container with this checkout read-only at /work (colima shares only the home folder)
[group('anneal')]
anneal-shell:
    {{anneal_run}} -it -v '{{justfile_directory()}}':/work:ro -w /work '{{anneal_image}}' bash

# Remove the Anneal image, its cache volume and the build-cache steps that match Anneal's Dockerfile (stop any anneal-shell first)
[confirm("Delete the Anneal image, its cache volume and its matching build cache? [y/N]")]
[group('anneal')]
anneal-clean:
    @just --justfile '{{justfile()}}' _anneal-remove

# Absent resources are skipped; any other Docker failure (daemon down, volume in use) stops the recipe.
# The prune filter matches step text, so another project's cached step with the same text can go too.
[private]
_anneal-remove:
    #!/usr/bin/env bash
    set -euo pipefail
    ! docker image inspect '{{anneal_image}}' >/dev/null 2>&1 || docker image rm '{{anneal_image}}'
    ! docker volume inspect {{anneal_volume}} >/dev/null 2>&1 || docker volume rm {{anneal_volume}}
    docker buildx prune -f --filter 'description~=anneal|gcc-x86-64-linux-gnu.libc6-dev-amd64-cross|rust:1.100.0-slim-bookworm@sha256:bb875b0f' >/dev/null

# Run the Lanes sandbox app's model check, counterexample search, proofs and in-memory tests
[group('lanes')]
lanes-test:
    cd {{lanes_app}} && lake test

# Break the sandbox invariant in a temp copy (< becomes <=) and watch the counterexample search catch it
[group('lanes')]
lanes-break:
    #!/usr/bin/env bash
    set -euo pipefail
    tmp="$(mktemp -d)"
    trap 'rm -rf "$tmp"' EXIT
    cp -cR '{{lanes_app}}' "$tmp/app"
    sed -i '' 's/c.value.toInt.toNat < config.limit/c.value.toInt.toNat ≤ config.limit/' "$tmp/app/LanesCounter/Counter.lean"
    grep -n 'config.limit then' "$tmp/app/LanesCounter/Counter.lean"
    cd "$tmp/app"
    lake build check
    status=0
    lake exe check find || status=$?
    echo "(exit $status)"
    [ "$status" -eq 1 ] || { echo "expected exit 1 (a counterexample found)"; exit 1; }

# Serve the Lanes sandbox app in memory at http://127.0.0.1:<port> (Ctrl+C stops it; 8080 is taken here)
[group('lanes')]
lanes-serve port="8787":
    cd {{lanes_app}} && lake exe lanes-counter --memory {{port}}
