/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Conditions
public import LeanPool.YuHalfStability.QStab.Cert.Linkage
public import LeanPool.YuHalfStability.QStab.Cert.BaseCells
public import LeanPool.YuHalfStability.QStab.Cert.BaseBridge

/-!
# Certificate interface for the three-coordinate base case (S4) ((M) Section 9.7.3, Lemma 9.11,
Remark 9.12)

For each of the ten cells `cell k`, the interval certificate (target of task C-B3; `induction.py`,
`base`,
l. 352-379) certifies `baseReduced_cell`: for every `r ∈ [r₀, r₁]` and each of the seven
representative
functions on `{-1, 1}³` (the six biased up-sets and `Maj₃`), `E G((1 + T_ρ f)/2) > (r - 1) B̂(E f)`.
Combined with (M) Lemma 9.11 (`baseCase_of_reduced`), this yields `baseCase_cell : BaseCase (cell
k)` ((S4)).

Proof of `baseReduced_cell` (task C-B3): the gap `E G((1 + T_ρ f)/2) - (r - 1) B̂(E f)` is the
generic formula
`QStab.Sec9.CB3.baseGap` (`QStab/Cert/BaseExpr.lean`) at the real arithmetic
(`QStab/Cert/BaseBridge.lean`,
`baseGap_real_eq`), and it is positive on every cell by kernel-checked interval certificates
(`QStab/Cert/BaseIv.lean`, `BaseData0..9.lean`, soundness `BaseSound.lean`, assembly
`BaseCells.lean`, `gapPos`).

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 3050-3148.
* `refs/check/corrections_and_improvements.tex` lines 477-482.
* `refs/check/programs/induction.py` lines 346-379.
-/

@[expose] public section

namespace QStab.Sec9

universe u

/-- **Reduced base-case certificate** (target of task C-B3; (M) Lemma 9.11 (9.29) and Remark 9.12,
l. 3051-3148; (C) Prop. `induction`, l. 477-482; `induction.py`, `base`, l. 352-379):
`BaseReduced (cell k)` holds for all ten cells. -/
theorem baseReduced_cell (k : Fin 10) : BaseReduced (cell k) := by
  intro r hr0 hr1 idx
  have h := CB3.gapPos k idx r hr0 hr1
  rw [CB3.baseGap_real_eq] at h
  exact sub_pos.mp h

/-- **(S4) Base case** holds for all ten cells, by Lemma 9.11 (`baseCase_of_reduced`) and
`baseReduced_cell`
((M) l. 3051-3078). -/
theorem baseCase_cell (k : Fin 10) : BaseCase.{u} (cell k) :=
  baseCase_of_reduced (cellSane_cell k) (baseReduced_cell k)

end QStab.Sec9
