/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

import LeanPool.TernaryGoldbach.CertificateGeneration.Mobius
import LeanPool.TernaryGoldbach.CertificateGeneration.Prime
import LeanPool.TernaryGoldbach.CertificateGeneration.Replay

/-!
# Reproducing the large Goldbach certificates

Pass a checkout of [calr3/ternary-goldbach](https://github.com/calr3/ternary-goldbach)
that contains the pinned commit and a new output directory. Run from the Lean Pool root.

```sh
lake build +LeanPool.TernaryGoldbach.RegenerateCertificates
lake env lean --run /dev/stdin UPSTREAM OUTPUT <<'LEAN'
import LeanPool.TernaryGoldbach.RegenerateCertificates

def main : List String → IO Unit
  | [source, output] => TernaryGoldbach.CertificateGeneration.regenerate ⟨source⟩ ⟨output⟩
  | _ => throw (IO.userError "Expected an upstream checkout and a new output directory")
LEAN
```

The output paths are relative to `LeanPool/TernaryGoldbach`. The prime and small Möbius
sieves reuse the exact upstream windows, counts, and boundary proofs. The larger Möbius
sieve derives intermediate states by independently factoring the integers between the
upstream checkpoints. The quadratic-form replays compute the full checkpoint states
and denominator tables from the integer transitions in `SmallG2Core` and `G2TailNumCore`.
The numerical endpoints are checked before the output is used. The two replay
assemblies retain their hand-maintained theorem statements and regenerate their import
lists and interval joins.

To bootstrap a checkout with missing certificate files, first build the
`CertificateGeneration.Prime` and `CertificateGeneration.Mobius` modules under this project.
Use `generatePrime`, `generateSmallPrime`, `generateSmallMobius`, and `generateMobius`
to restore the sieve files. The replay generator can then build its checker dependencies.

The prescribed prime layout keeps previously measured expensive chunks in separate
files. The quadratic-form layout shares identical trie branches and keeps replay
ranges bounded. After changing these layouts, regenerate the import index and build
the altered files with the repository's build-time and memory watchdog. Every emitted
witness still requires acceptance by the Lean kernel.
-/

open TernaryGoldbach.CertificateGeneration

/-- Regenerate the numerical source files into an unused directory. -/
public def TernaryGoldbach.CertificateGeneration.regenerate
    (checkout output : System.FilePath) : IO Unit := do
  require (!(← output.pathExists)) "Choose a new certificate output directory"
  if let some parent := output.parent then IO.FS.createDirAll parent
  IO.FS.createDir output
  generatePrime checkout output
  generateSmallPrime checkout output
  generateSmallMobius checkout output
  generateMobius checkout output
  generateSmallReplay output
  generateTailReplay output
