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
at commit `23b2d68ca344203d4384e0aff7affa4ec034bef9` and a new output directory.
Run from the Lean Pool root.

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

## Other numerical tables

Use the Lean sources in the same pinned checkout as the certificate data. Upstream scripts
that write Lean files should run in a separate upstream worktree. For each table below, keep
the Lean Pool module header, public imports, and ported checker. Reconcile the generated
declarations by name and compare the numeric fields before rebuilding the leaf and assembly
modules.

* **Weights.** The pinned `Prelim/WeightsData*.lean` files preserve the output of
  `scripts/gen_weights_walk.py`, whose helper `gen_e_walk.py` is absent at the pinned revision.
  Extract the 977 `chunkWn` declarations in numerical order. In `Prelim/WeightsChunks`, each
  `FromNNNN` file starts at index `NNNN` and ends just before the next file's start, with
  index 976 ending the last file. Import `Prelim.WeightsWalk` in each chunk and retain the
  contiguous-stage assembly in `Prelim.WeightsMain`.
* **Schoenfeld cells.** Use `scripts/gen_schoenfeld_cells.py` with the upstream `WeightsMain.lean`
  and preserve the partitions of `Prelim/SchoenfeldCells1.lean` through `SchoenfeldCells11.lean`.
  Compare the 213 `CellD` records by index. The port imports `Prelim.SchoenfeldGen` and uses
  its coverage lemmas in the `stN` proofs. Retain those proofs and rebuild every `ckN` check.
* **Chebyshev ψ ranges.** `scripts/gen_psi_ranges_1e8.py` emits the 22 `psi_range8_n` bounds
  into one `Explicit/PsiRanges1e8.lean` module. Keep that layout and the public import of
  `Explicit.PsiRangeCert`. Keep the explicit `hPlatt : PlattGRH` parameter of each bound
  and pass it to `rh_upto_1e8`.
* **Minor-arc cells.** `scripts/gen_cells.py` emits one `MinorArcs/NumericsCells.lean` module
  importing `MinorArcs.NumericsCore`. Keep that layout and compare the interval endpoints and
  inequalities as exact rationals. The port writes one endpoint as the exact decimal
  `4.9e101`.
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
