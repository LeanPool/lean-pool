/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.BlockTables
public import LeanPool.ErdosNesetril.Certificate.VerifyDegree
public import LeanPool.ErdosNesetril.Certificate.Pentagon

/-! The final inequality from separately replayed certificate checks. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

universe u

/-- The fixed positive rational margin required away from the pentagon patterns. -/
def strictSlack : ℚ := mkRat 2998718 10000000000

theorem strictSlack_ge_c₀ : c₀ ≤ strictSlack := by
  norm_num [c₀, strictSlack, Rat.mkRat_eq_div]

/-- If the objective, degree rows, square blocks and coefficients have been
checked separately, they imply Proposition 3.6. -/
theorem mainInequality_of_replay (objective residual : CoefficientTable)
    (degree squares : List (ℚ × CoefficientTable))
    (hresidual : ∀ K : Pattern,
      coefficient residual K = coefficient objective K +
        (degree.map (fun (q, t) => q * coefficient t K)).sum +
        (squares.map (fun (q, t) => q * coefficient t K)).sum)
    (hinside : ∀ K ∈ P5, coefficient residual K = 0)
    (houtside : ∀ K ∉ P5, coefficient residual K ≤ -strictSlack)
    (hobj : ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ), w ≠ 0 →
      evaluate objective (fun K => tK K H w D) = objectiveExpansion H w D)
    (hdegree : ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ), 0 < D →
      (degree.map (fun (q, t) => (q : ℝ) * evaluate t (fun K => tK K H w D))).sum = 0)
    (hsquares : ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ), 0 < D → H.maxDegree ≤ D → w ≠ 0 →
      0 ≤ (squares.map (fun (q, t) => (q : ℝ) * evaluate t (fun K => tK K H w D))).sum) :
    MainInequality.{u} := by
  intro V _ _ H _ D hD hmax w hnonneg hw
  let t (K : Pattern) := tK K H w D
  have he : evaluate residual t = evaluate objective t +
      (degree.map (fun (q, m) => (q : ℝ) * evaluate m t)).sum +
      (squares.map (fun (q, m) => (q : ℝ) * evaluate m t)).sum := by
    let afterDegree := degree.foldl (fun out (q, m) => addScaledTable out q m) objective
    let all := squares.foldl (fun out (q, m) => addScaledTable out q m) afterDegree
    have h : evaluate residual t = evaluate all t := by
      unfold evaluate
      apply Finset.sum_congr rfl
      intro K _
      rw [hresidual,
        show coefficient all K = _ from coefficient_foldScaled afterDegree squares K,
        show coefficient afterDegree K = _ from coefficient_foldScaled objective degree K]
    rw [h, show evaluate all t = _ from evaluate_foldScaled afterDegree squares t,
      show evaluate afterDegree t = _ from evaluate_foldScaled objective degree t]
  have hle : evaluate objective t ≤ evaluate residual t := by
    have hd : (degree.map (fun (q, m) => (q : ℝ) * evaluate m t)).sum = 0 := hdegree H w D hD
    rw [he, hd, add_zero]
    exact le_add_of_nonneg_right (hsquares H w D hD hmax hw)
  have hbound : evaluate residual t ≤ -(c₀ : ℝ) * ∑ K : Pattern with K ∉ P5, t K := by
    rw [evaluate, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro K _
    by_cases hK : K ∈ P5
    · simp [hK, hinside K hK]
    · have hcoeff : (coefficient residual K : ℝ) ≤ -(c₀ : ℝ) := by
        exact_mod_cast (houtside K hK).trans (neg_le_neg strictSlack_ge_c₀)
      simpa [hK] using mul_le_mul_of_nonneg_right hcoeff (tK_nonneg K hmax hnonneg)
  apply loss_le_of_objective H D w (fun K => (coefficient objective K : ℝ)) hD hw
  · exact (objectiveExpansion_eq H w D).symm.trans (hobj H w D hw).symm
  · exact hle.trans hbound

end EN.Certificate
