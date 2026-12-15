/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage1.Assembly
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Theorem
public import LeanPool.YuHalfStability.QStab.Stage2.Theorem91

/-!
# Stage 2 assembly: **S2** (`HalfOrderOld`) and **S2e** (`HalfOrderOldEquality`)

Combines:
* Stage 1 (`|ρ| ≤ 1/4`, `QStab.Stage1.Assembly`): `boolean_quarter_ineq`, `boolean_quarter_eq`;
* Semigroup continuation (`1/4 ≤ |ρ| ≤ 27/50`), [Section 4.3](https://arxiv.org/html/2612.11578v1#S4.SS3) and
  [Appendix D](https://arxiv.org/html/2612.11578v1#A4). The Lean results are `Cont.flow_ineq` and `Cont.flow_eq`.
* Dimension induction (`13/25 ≤ |ρ| ≤ R_old`), [Section 4.4](https://arxiv.org/html/2612.11578v1#S4.SS4) and
  [Appendix E](https://arxiv.org/html/2612.11578v1#A5). The Lean results are `Sec9.boolean_section9_ineq` and
  `Sec9.boolean_section9_eq`.
* `spec_of_boolean` (`QStab.Stage1.Assembly`) to lift from balanced Boolean functions to balanced
bounded functions `[-1, 1]` on `Fin N → Bool`.

These three regimes correspond to Theorems 4.6, 4.10 and 4.13 of
[arXiv:2612.11578v1](https://arxiv.org/abs/2612.11578v1).
-/

@[expose] public section

namespace QStab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `0 ≤ R_old ≤ 1`. -/
theorem R_old_bounds : 0 ≤ Spec.ROld ∧ Spec.ROld ≤ 1 := by
  refine ⟨by unfold Spec.ROld; positivity, ?_⟩
  unfold Spec.ROld
  rw [Real.sqrt_le_one]
  norm_num

/-- The Boolean inequality for `|ρ| ≤ R_old`. -/
theorem boolean_old_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : |ρ| ≤ Spec.ROld) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  rcases le_or_gt |ρ| (1 / 4) with h1 | h1
  · exact boolean_quarter_ineq hB hbal h1
  · rcases le_or_gt |ρ| (27 / 50) with h2 | h2
    · exact Cont.flow_ineq hB hbal h1.le h2
    · exact Sec9.boolean_section9_ineq hB hbal (by linarith) hρ

/-- Signed coordinate functions are the only equality cases for `0 < |ρ| ≤ R_old`. -/
theorem boolean_old_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ Spec.ROld)
    (heq : E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ|) :
    IsDictator f := by
  rcases le_or_gt |ρ| (1 / 4) with h1 | h1
  · exact boolean_quarter_eq hB hbal hρ0 h1 heq
  · rcases le_or_gt |ρ| (27 / 50) with h2 | h2
    · exact Cont.flow_eq hB hbal h1.le h2 heq
    · exact Sec9.boolean_section9_eq hB hbal (by linarith) hρ heq

/-- The bounded inequality and its interior equality theorem up to `R_old`. -/
theorem halfOrderOld_both :
    Spec.DictatorInequality Spec.ROld ∧ Spec.EqualityOnlyDictators Spec.ROld :=
  spec_of_boolean R_old_bounds.2
    (fun _ _ _ hB hbal hρ => boolean_old_ineq hB hbal hρ)
    (fun _ _ _ hB hbal hρ0 hρ heq => boolean_old_eq hB hbal hρ0 hρ heq)

end QStab
