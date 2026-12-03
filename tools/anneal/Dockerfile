# x86-64 Linux image for Anneal (`cargo anneal setup` and `verify` refuse other hosts).
# Build with `just anneal-image`; the build context is this folder only.

ARG ANNEAL_VERSION=0.2.0-alpha.15

# cargo-anneal is compiled on the build machine's own architecture for x86-64,
# because compiling it under emulation takes several times longer.
FROM --platform=$BUILDPLATFORM rust:1.100.0-slim-bookworm@sha256:bb875b0f8ce726053e259034848c471840e96bfe591fd52556178ae9a05e6126 AS build
ARG ANNEAL_VERSION
RUN set -eu; \
    case "$(dpkg --print-architecture)" in \
      amd64) pkgs="gcc libc6-dev" ;; \
      *) pkgs="gcc-x86-64-linux-gnu libc6-dev-amd64-cross" ;; \
    esac; \
    apt-get update; \
    apt-get install -y --no-install-recommends $pkgs; \
    rm -rf /var/lib/apt/lists/*; \
    rustup target add x86_64-unknown-linux-gnu
RUN set -eu; \
    if [ "$(dpkg --print-architecture)" != amd64 ]; then \
      export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=x86_64-linux-gnu-gcc \
             CC_x86_64_unknown_linux_gnu=x86_64-linux-gnu-gcc \
             AR_x86_64_unknown_linux_gnu=x86_64-linux-gnu-ar; \
    fi; \
    cargo install --locked --target x86_64-unknown-linux-gnu --root /out "cargo-anneal@${ANNEAL_VERSION}"

# Ubuntu 24.04 is the host Anneal's alpha guide names; build with --platform linux/amd64.
FROM ubuntu:24.04@sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391
ARG ANNEAL_VERSION
# bubblewrap is Anneal's first-choice sandbox for Lean. No CA bundle: cargo-anneal carries its own roots.
RUN set -eu; \
    apt-get update; \
    apt-get install -y --no-install-recommends bubblewrap=0.9.0-1ubuntu0.3; \
    rm -rf /var/lib/apt/lists/*; \
    useradd --create-home --shell /bin/bash anneal; \
    install -d -o anneal -g anneal /opt/anneal /var/cache/anneal-olean
COPY --from=build /out/bin/cargo-anneal /usr/local/bin/cargo-anneal

USER anneal
# setup and verify must share the user and XDG_CACHE_HOME (the toolchain lives there).
ENV XDG_CACHE_HOME=/opt/anneal/cache \
    ANNEAL_OLEAN_CACHE_DIR=/var/cache/anneal-olean
# Downloads Anneal's pinned toolchain (Rust capture driver, Rust sysroot, Lean v4.35.0);
# its URL and SHA-256 are compiled into cargo-anneal. Runs after this need no network.
RUN cargo-anneal anneal setup --clear-old </dev/null && cargo-anneal anneal --version
WORKDIR /home/anneal
LABEL org.opencontainers.image.title="labyrinth-anneal" \
      org.opencontainers.image.version="${ANNEAL_VERSION}"
CMD ["bash"]
