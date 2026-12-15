#!/usr/bin/env bash
# Download prebuilt Lean Pool build outputs, so a checkout needs no full build.
#
# Usage: scripts/lake-cache-get.sh [--max-revs=N]
#
# Run it from a Lean Pool checkout, then `lake build` (or `lake build
# LeanPool.<Project>`) unpacks what it needs instead of compiling it. It fetches
#
# * Mathlib's build, with Mathlib's own `lake exe cache get`;
# * Tau Ceti's build, from Tau Ceti's public cache;
# * the pool's own build, from the Lean Pool cache, which the `Lake cache`
#   workflow publishes daily from clean builds of `main`.
#
# The pool's outputs are looked up for HEAD and, failing that, for the nearest
# published commit at most N commits back (default 100). Modules whose
# sources changed since that commit are compiled by `lake build` as usual.
#
# Only Linux x86_64 builds are published. Downloads are anonymous: no account
# or token is needed. LEAN_POOL_CACHE_URL overrides the cache location.
# Point cache URL overrides only at publishers you trust to supply compiled
# Lean outputs, including loadable plugins. Lake checks artifact hashes
# against the revision map from the same publisher.
set -euo pipefail

CACHE_URL="${LEAN_POOL_CACHE_URL:-}"
TAU_CETI_CACHE_URL="${TAU_CETI_CACHE_URL:-https://cache.taucetiproject.org}"
MAX_REVS=100

for argument in "$@"; do
  case "$argument" in
    --max-revs=*) MAX_REVS="${argument#--max-revs=}" ;;
    -h|--help) sed -n '2,22p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "lake-cache-get: unknown argument '$argument' (try --help)" >&2; exit 2 ;;
  esac
done
case "$MAX_REVS" in
  ''|*[!0-9]*) echo "lake-cache-get: --max-revs takes a whole number" >&2; exit 2 ;;
esac

if [ "$(uname -s)-$(uname -m)" != Linux-x86_64 ]; then
  echo "lake-cache-get: the Lean Pool cache holds Linux x86_64 builds only." >&2
  echo "Build with 'lake build LeanPool.<Project>' on this machine instead." >&2
  exit 1
fi
if [ -z "$CACHE_URL" ]; then
  echo "lake-cache-get: the Lean Pool cache is not online yet; set LEAN_POOL_CACHE_URL." >&2
  exit 1
fi

cd "$(git rev-parse --show-toplevel)"

lake exe cache get

# Lake reads remote cache services only from its system configuration, so
# give it a private one for these downloads.
configuration="$(mktemp)"
trap 'rm -f "$configuration"' EXIT
cat > "$configuration" <<EOF
[[cache.service]]
name = "lean-pool"
kind = "s3"
artifactEndpoint = "${CACHE_URL%/}/artifacts"
revisionEndpoint = "${CACHE_URL%/}/revisions"

[[cache.service]]
name = "tauceti"
kind = "s3"
artifactEndpoint = "${TAU_CETI_CACHE_URL%/}/artifacts"
revisionEndpoint = "${TAU_CETI_CACHE_URL%/}/revisions"
EOF

# Lake keeps every artifact it verified, so a rerun fetches only what is missing.
if ! LAKE_CONFIG="$configuration" lake cache get --package TauCeti --service tauceti \
    --repo TauCetiProject/TauCeti; then
  echo "lake-cache-get: some Tau Ceti outputs were not downloaded;" \
    "lake build compiles those modules." >&2
fi
if ! LAKE_CONFIG="$configuration" lake cache get --service lean-pool \
    --repo LeanPool/lean-pool --max-revs="$MAX_REVS"; then
  echo "lake-cache-get: the pool's outputs were not all downloaded. Rerun to" \
    "fetch the rest, or pass a larger --max-revs if no commit was found." >&2
  exit 1
fi
echo "lake-cache-get: done. 'lake build' now unpacks these outputs instead of compiling them."
