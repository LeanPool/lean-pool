#!/usr/bin/env bash
# Download prebuilt Lean Pool build outputs, so a checkout needs no full build.
#
# Usage: scripts/lake-cache-get.sh [--max-revs=N] [TARGET...]
#
# With targets, such as `LeanPool.RowlandPrimes.Imports`, it downloads only what
# they need and builds them. Without, it downloads the whole pool (about 7 GB),
# and `lake build` then unpacks what it needs instead of compiling it.
# The whole pool takes about 130 GB unpacked.
#
# Run it from a Lean Pool checkout, or from a project that depends on Lean Pool,
# as `.lake/packages/lean-pool/scripts/lake-cache-get.sh`. It fetches
#
# * Mathlib's build, with Mathlib's own `lake exe cache get`;
# * Tau Ceti's build, from Tau Ceti's public cache;
# * the pool's own build, from the Lean Pool cache, which the `Lake cache`
#   workflow publishes daily from clean builds of `main`.
#
# The pool's outputs are looked up for its checked-out commit and, failing that,
# for the nearest published commit at most N commits back (default 100). Modules
# whose sources changed since that commit are compiled by `lake build` as usual.
# A publication is kept for 30 days.
#
# Only Linux x86_64 builds are published. Downloads are anonymous: no account
# or token is needed. LEAN_POOL_CACHE_URL overrides the cache location.
# Point cache URL overrides only at publishers you trust to supply compiled
# Lean outputs, including loadable plugins. Lake checks artifact hashes
# against the revision map from the same publisher.
set -euo pipefail

CACHE_URL="${LEAN_POOL_CACHE_URL:-https://leanpoolcache.blob.core.windows.net/lake}"
TAU_CETI_CACHE_URL="${TAU_CETI_CACHE_URL:-https://cache.taucetiproject.org}"
MAX_REVS=100
targets=()

for argument in "$@"; do
  case "$argument" in
    --max-revs=*) MAX_REVS="${argument#--max-revs=}" ;;
    -h|--help) sed -n '2,/^set /p' "$0" | sed -e '$d' -e 's/^# \{0,1\}//'; exit 0 ;;
    -*) echo "lake-cache-get: unknown option '$argument' (try --help)" >&2; exit 2 ;;
    *) targets+=("$argument") ;;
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

if [ ! -f lakefile.toml ] && [ ! -f lakefile.lean ]; then
  cd "$(git rev-parse --show-toplevel)"
fi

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
export LAKE_CONFIG="$configuration"

# With only the mappings, `lake build` downloads each output when it needs it.
get=(lake cache get)
if [ "${#targets[@]}" -gt 0 ]; then
  get+=(--mappings-only)
fi

# Lake keeps every artifact it verified, so a rerun fetches only what is missing.
if ! "${get[@]}" --package TauCeti --service tauceti --repo TauCetiProject/TauCeti; then
  echo "lake-cache-get: some Tau Ceti outputs were not downloaded;" \
    "lake build compiles those modules." >&2
fi
if ! "${get[@]}" --package lean-pool --service lean-pool \
    --repo LeanPool/lean-pool --max-revs="$MAX_REVS"; then
  echo "lake-cache-get: the pool's outputs were not all downloaded. Rerun to" \
    "fetch the rest, or pass a larger --max-revs if no commit was found." >&2
  exit 1
fi
if [ "${#targets[@]}" -gt 0 ]; then
  lake build "${targets[@]}"
else
  echo "lake-cache-get: done. 'lake build' now unpacks these outputs instead of compiling them."
fi
