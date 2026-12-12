/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.BoxBridge
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M0
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M1
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M2
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M3
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M4
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M5
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M6
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M7
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M8
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Glue.M9

/-!
# C-B1 assembly: the pair certificate for the ten Stage B cells

`pairBoxCert_cell' k : QStab.Sec9.PairBoxCert (QStab.Sec9.cell k)` for every `k : Fin 10` ((M) Lemma
9.7,
Remark 9.8; (C) Prop. `induction`; `refs/check/programs/induction.py`, `verify_pair`, l. 187-238).

For each cell `k` and case `i`, `good_M{k}c{i}` (in `QStab/Cert/Pair/Glue/M{k}.lean`, generated)
states that both
expressions of the Stage B evaluator `evBi (cqB k)` are positive on the real box of the root box
`rootB12 k` /
`rootB3 k`; it is assembled from the kernel-checked subtree theorems of `QStab/Cert/Pair/Data/` by
`checkTree_sound` (soundness of the leaf test and coverage of every split) and `good_of_halves`.
`pairBoxCert_of_good` converts this into `PairBoxCert`: the evaluator at `realArith` is
`pair1R`/`pair2R`/`pair3R`
of the cell (the cell parameters agree with `cqB k` as real numbers), and the root boxes contain the
closed boxes
`InBox12`/`InBox3` (the `δ`-range `[d₀, d₁]` of the cell is exactly `[lo₂, lo₂ + 2h₂] / 2⁶⁴` with
`(lo₂, h₂) = dB k`).
-/

@[expose] public section

namespace QStab.Cert.Pair

open QStab.Sec9

/-! ## The ten Stage B cells -/

/-- Pair certificate of cell 0. -/
theorem pairBoxCert_M0 : PairBoxCert cell0 :=
  pairBoxCert_of_good cell0 (cqB 0) (dB 0).1 (dB 0).2 (by simp [cell0, cqB])
    (by simp [cell0, cqB]) (by simp [cell0, cqB]) (by simp [cell0, dB]; norm_num)
    (by simp [cell0, dB]; norm_num) good_M0c1 good_M0c2 good_M0c3

/-- Pair certificate of cell 1. -/
theorem pairBoxCert_M1 : PairBoxCert cell1 :=
  pairBoxCert_of_good cell1 (cqB 1) (dB 1).1 (dB 1).2 (by simp [cell1, cqB])
    (by simp [cell1, cqB]) (by simp [cell1, cqB]) (by simp [cell1, dB]; norm_num)
    (by simp [cell1, dB]; norm_num) good_M1c1 good_M1c2 good_M1c3

/-- Pair certificate of cell 2. -/
theorem pairBoxCert_M2 : PairBoxCert cell2 :=
  pairBoxCert_of_good cell2 (cqB 2) (dB 2).1 (dB 2).2 (by simp [cell2, cqB])
    (by simp [cell2, cqB]) (by simp [cell2, cqB]) (by simp [cell2, dB]; norm_num)
    (by simp [cell2, dB]; norm_num) good_M2c1 good_M2c2 good_M2c3

/-- Pair certificate of cell 3. -/
theorem pairBoxCert_M3 : PairBoxCert cell3 :=
  pairBoxCert_of_good cell3 (cqB 3) (dB 3).1 (dB 3).2 (by simp [cell3, cqB])
    (by simp [cell3, cqB]) (by simp [cell3, cqB]) (by simp [cell3, dB]; norm_num)
    (by simp [cell3, dB]; norm_num) good_M3c1 good_M3c2 good_M3c3

/-- Pair certificate of cell 4. -/
theorem pairBoxCert_M4 : PairBoxCert cell4 :=
  pairBoxCert_of_good cell4 (cqB 4) (dB 4).1 (dB 4).2 (by simp [cell4, cqB])
    (by simp [cell4, cqB]) (by simp [cell4, cqB]) (by simp [cell4, dB]; norm_num)
    (by simp [cell4, dB]; norm_num) good_M4c1 good_M4c2 good_M4c3

/-- Pair certificate of cell 5. -/
theorem pairBoxCert_M5 : PairBoxCert cell5 :=
  pairBoxCert_of_good cell5 (cqB 5) (dB 5).1 (dB 5).2 (by simp [cell5, cqB])
    (by simp [cell5, cqB]) (by simp [cell5, cqB]) (by simp [cell5, dB]; norm_num)
    (by simp [cell5, dB]; norm_num) good_M5c1 good_M5c2 good_M5c3

/-- Pair certificate of cell 6. -/
theorem pairBoxCert_M6 : PairBoxCert cell6 :=
  pairBoxCert_of_good cell6 (cqB 6) (dB 6).1 (dB 6).2 (by simp [cell6, cqB])
    (by simp [cell6, cqB]) (by simp [cell6, cqB]) (by simp [cell6, dB]; norm_num)
    (by simp [cell6, dB]; norm_num) good_M6c1 good_M6c2 good_M6c3

/-- Pair certificate of cell 7. -/
theorem pairBoxCert_M7 : PairBoxCert cell7 :=
  pairBoxCert_of_good cell7 (cqB 7) (dB 7).1 (dB 7).2 (by simp [cell7, cqB])
    (by simp [cell7, cqB]) (by simp [cell7, cqB]) (by simp [cell7, dB]; norm_num)
    (by simp [cell7, dB]; norm_num) good_M7c1 good_M7c2 good_M7c3

/-- Pair certificate of cell 8. -/
theorem pairBoxCert_M8 : PairBoxCert cell8 :=
  pairBoxCert_of_good cell8 (cqB 8) (dB 8).1 (dB 8).2 (by simp [cell8, cqB])
    (by simp [cell8, cqB]) (by simp [cell8, cqB]) (by simp [cell8, dB]; norm_num)
    (by simp [cell8, dB]; norm_num) good_M8c1 good_M8c2 good_M8c3

/-- Pair certificate of cell 9. -/
theorem pairBoxCert_M9 : PairBoxCert cell9 :=
  pairBoxCert_of_good cell9 (cqB 9) (dB 9).1 (dB 9).2 (by simp [cell9, cqB])
    (by simp [cell9, cqB]) (by simp [cell9, cqB]) (by simp [cell9, dB]; norm_num)
    (by simp [cell9, dB]; norm_num) good_M9c1 good_M9c2 good_M9c3

/-- The pair certificate for the ten Stage B cells (target of C-B1; same statement as
`QStab.Sec9.pairBoxCert_cell`). -/
theorem pairBoxCert_cell' (k : Fin 10) : PairBoxCert (cell k) := by
  fin_cases k
  · exact pairBoxCert_M0
  · exact pairBoxCert_M1
  · exact pairBoxCert_M2
  · exact pairBoxCert_M3
  · exact pairBoxCert_M4
  · exact pairBoxCert_M5
  · exact pairBoxCert_M6
  · exact pairBoxCert_M7
  · exact pairBoxCert_M8
  · exact pairBoxCert_M9

end QStab.Cert.Pair

namespace QStab.Sec9

/-- **Pair certificate C-B1** ((M) Remark 9.8, l. 2711-2880; (C) Prop. `induction`, l. 452-462;
`induction.py`,
`verify_pair`, l. 187-238): `PairBoxCert (cell k)` for each of the ten Stage B cells, by the
kernel-checked
split-tree certificate (`QStab.Cert.Pair.pairBoxCert_cell'`). Moved here from
`Stage2/PairReduction.lean`
(statement unchanged). -/
theorem pairBoxCert_cell (k : Fin 10) : PairBoxCert (cell k) := QStab.Cert.Pair.pairBoxCert_cell' k

end QStab.Sec9
