/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-! Operator-norm rank-one expansions of the products in Appendix A.2. -/

@[expose] public section

open InnerProductSpace

namespace C112

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {ι : Type*}

/-- The product of two maps with square-summable basis images (the second
map taken in adjoint form) has an absolutely norm-summable rank-one expansion. -/
theorem hasSum_rankOne_hilbertSchmidt_product (b : HilbertBasis ι ℂ F)
    (S : F →L[ℂ] E) (T : F →L[ℂ] E)
    (hS : Summable (fun i => ‖S (b i)‖ ^ 2))
    (hT : Summable (fun i => ‖T (b i)‖ ^ 2)) :
    Summable (fun i => ‖S (b i)‖ * ‖T (b i)‖) ∧
      HasSum (fun i => rankOne ℂ (S (b i)) (T (b i))) (S.comp T.adjoint) := by
  have hm : Summable (fun i => ‖S (b i)‖ * ‖T (b i)‖) := by
    apply ((hS.add hT).div_const 2).of_nonneg_of_le
    · exact fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · intro i
      nlinarith [sq_nonneg (‖S (b i)‖ - ‖T (b i)‖)]
  refine ⟨hm, ?_⟩
  have hr : Summable (fun i => rankOne ℂ (S (b i)) (T (b i))) :=
    hm.of_norm_bounded (fun i => by simp)
  have heq : (∑' i, rankOne ℂ (S (b i)) (T (b i))) = S.comp T.adjoint := by
    ext x
    have hpoint := hr.hasSum.mapL (ContinuousLinearMap.apply ℂ E x)
    have hb := (b.hasSum_repr (T.adjoint x)).mapL S
    have hb' : HasSum (fun i => rankOne ℂ (S (b i)) (T (b i)) x)
        ((S.comp T.adjoint) x) := by
      convert hb using 1
      · ext i
        simp only [rankOne_apply, b.repr_apply_apply, map_smul,
          ContinuousLinearMap.adjoint_inner_right]
      · rfl
    exact hpoint.unique hb'
  exact heq ▸ hr.hasSum

/-- A summable diagonal in an actual Hilbert basis has a norm-summable
rank-one expansion, with mass equal to the sum of the absolute entries. -/
theorem hasSum_rankOne_diagonal (b : HilbertBasis ι ℂ E)
    (D : E →L[ℂ] E) (d : ι → ℂ) (hd : Summable (fun i => ‖d i‖))
    (hD : ∀ i, D (b i) = d i • b i) :
    (∀ i, ‖d i • b i‖ * ‖b i‖ = ‖d i‖) ∧
      HasSum (fun i => rankOne ℂ (d i • b i) (b i)) D := by
  have hmass (i : ι) : ‖d i • b i‖ * ‖b i‖ = ‖d i‖ := by
    rw [norm_smul, b.orthonormal.norm_eq_one i, mul_one, mul_one]
  refine ⟨hmass, ?_⟩
  have hr : Summable (fun i => rankOne ℂ (d i • b i) (b i)) :=
    hd.of_norm_bounded (fun i => (norm_rankOne _ _).le.trans (hmass i).le)
  have heq : (∑' i, rankOne ℂ (d i • b i) (b i)) = D := by
    ext x
    have hpoint := hr.hasSum.mapL (ContinuousLinearMap.apply ℂ E x)
    have hb := (b.hasSum_repr x).mapL D
    have hb' : HasSum (fun i => rankOne ℂ (d i • b i) (b i) x) (D x) := by
      convert hb using 1
      ext i
      rw [rankOne_apply, b.repr_apply_apply, map_smul, hD]
    exact hpoint.unique hb'
  exact heq ▸ hr.hasSum

end C112

end
