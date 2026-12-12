/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.JData

/-!
# C-B5 certificate: kernel check of the `J`-table (core only, no Mathlib)

`tabOK jtab n k (eI (pt (gridN k))) = true` for the six chunks `[574 i, 574 (i + 1))`, `i = 0, …, 5`, covering
all steps `k < K = 3444` of `stepOK` (midpoint lower / trapezoid upper increments of the `J`-table,
`QStab/Stage2/Cont/Cert/Iv.lean`). Each theorem is checked by kernel evaluation (`decide +kernel`, ≈ 5 s and
≈ 0.5 GB each). Soundness: `stepOK_of_tabOK` and `TabOK` (`FSound.lean`), assembled in `JOk.lean`.
-/

@[expose] public section

namespace QStab.Cont.Cert

open Iv

theorem jcheck_0 : tabOK jtab 574 0 (eI (pt (gridN 0))) = true := by decide +kernel

theorem jcheck_1 : tabOK jtab 574 574 (eI (pt (gridN 574))) = true := by decide +kernel

theorem jcheck_2 : tabOK jtab 574 1148 (eI (pt (gridN 1148))) = true := by decide +kernel

theorem jcheck_3 : tabOK jtab 574 1722 (eI (pt (gridN 1722))) = true := by decide +kernel

theorem jcheck_4 : tabOK jtab 574 2296 (eI (pt (gridN 2296))) = true := by decide +kernel

theorem jcheck_5 : tabOK jtab 574 2870 (eI (pt (gridN 2870))) = true := by decide +kernel

end QStab.Cont.Cert
