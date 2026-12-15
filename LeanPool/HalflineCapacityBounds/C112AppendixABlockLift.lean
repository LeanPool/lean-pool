/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112AppendixABlockTrace
public import LeanPool.HalflineCapacityBounds.C112HermiteTraceCancellation

/-! Trace bounds for the lifted Hermite blocks. -/

@[expose] public section

open InnerProductSpace ContinuousLinearMap
open scoped ENNReal ComplexOrder

namespace C112

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {H E F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {ι β : Type*} [Fintype β] {η : β → Type*}

/-- The two off-diagonal entries transported by the block inclusions. -/
noncomputable def blockOffDiagonal
    (e : E →L[ℂ] H) (o : F →L[ℂ] H) (U : F →L[ℂ] E) : H →L[ℂ] H :=
  (e.comp U).comp o.adjoint + ((e.comp U).comp o.adjoint).adjoint

omit [CompleteSpace E] in
private theorem blockOffDiagonal_add (e : E →L[ℂ] H) (o : F →L[ℂ] H)
    (U R : F →L[ℂ] E) :
    blockOffDiagonal e o (U + R) = blockOffDiagonal e o U + blockOffDiagonal e o R := by
  simp only [blockOffDiagonal, comp_add, add_comp, map_add]
  abel

omit [CompleteSpace E] in
private theorem blockOffDiagonal_scale (e : E →L[ℂ] H) (o : F →L[ℂ] H)
    (U : F →L[ℂ] E) (k : ℂ) (hk : (starRingEnd ℂ) k = k) :
    blockOffDiagonal e o (k • U) = k • blockOffDiagonal e o U := by
  simp only [blockOffDiagonal, comp_smul, smul_comp, map_smulₛₗ, hk, smul_add]

/-- A contraction between the even and odd coordinate spaces gives the
nonpositive reference block with the precise Appendix A.5 coefficient. -/
theorem blockReference_nonpos (e : E →L[ℂ] H) (o : F →L[ℂ] H)
    (U : F →L[ℂ] E) (hU : ‖U‖ ≤ 1) :
    (-(1 / 2 : ℂ)) • (e.comp e.adjoint + o.comp o.adjoint + blockOffDiagonal e o U) ≤ 0 := by
  let S := (e.comp U).comp o.adjoint
  have he : (e.comp e.adjoint).IsPositive := isPositive_self_comp_adjoint e
  have ho : (o.comp o.adjoint).IsPositive := isPositive_self_comp_adjoint o
  have hs : IsSelfAdjoint (S + S.adjoint) := by
    apply isSelfAdjoint_iff'.mpr
    simp [add_comm]
  have hp : (e.comp e.adjoint + o.comp o.adjoint + (S + S.adjoint)).IsPositive := by
    apply isPositive_def'.mpr
    refine ⟨(he.isSelfAdjoint.add ho.isSelfAdjoint).add hs, fun x => ?_⟩
    change 0 ≤ (⟪(e.comp e.adjoint + o.comp o.adjoint + (S + S.adjoint)) x, x⟫).re
    have heq : (⟪(e.comp e.adjoint) x, x⟫).re = ‖e.adjoint x‖ ^ 2 := by
      have h := (e.adjoint.apply_norm_sq_eq_inner_adjoint_left x).symm
      rw [adjoint_adjoint] at h
      exact h
    have hoq : (⟪(o.comp o.adjoint) x, x⟫).re = ‖o.adjoint x‖ ^ 2 := by
      have h := (o.adjoint.apply_norm_sq_eq_inner_adjoint_left x).symm
      rw [adjoint_adjoint] at h
      exact h
    have hsq : (⟪S.adjoint x, x⟫).re = (⟪S x, x⟫).re := by
      rw [adjoint_inner_left]
      exact inner_re_symm (𝕜 := ℂ) _ _
    have hcross : -(‖o.adjoint x‖ * ‖e.adjoint x‖) ≤ (⟪S x, x⟫).re := by
      have hin : ⟪S x, x⟫ = ⟪U (o.adjoint x), e.adjoint x⟫ :=
        (e.adjoint_inner_right _ _).symm
      have hh : ‖⟪S x, x⟫‖ ≤ ‖o.adjoint x‖ * ‖e.adjoint x‖ := by
        rw [hin]
        apply (norm_inner_le_norm _ _).trans
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h := mul_le_mul_of_nonneg_right hU (norm_nonneg (o.adjoint x))
        rw [one_mul] at h
        exact (U.le_opNorm _).trans h
      exact (neg_le_neg hh).trans (abs_le.mp (Complex.abs_re_le_norm _)).1
    simp only [add_apply, inner_add_left, Complex.add_re]
    rw [heq, hoq, hsq]
    nlinarith [sq_nonneg (‖e.adjoint x‖ - ‖o.adjoint x‖)]
  have hhalf : 0 ≤ (1 / 2 : ℂ) := by
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ)  := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [← hcast, Complex.zero_le_real]
    norm_num
  change (-(1 / 2 : ℂ)) • (e.comp e.adjoint + o.comp o.adjoint + (S + S.adjoint)) ≤ 0
  rw [neg_smul, neg_nonpos]
  exact nonneg_iff_isPositive.mpr (hp.smul_of_nonneg hhalf)

/-- Global Appendix A.9 bound. The diagonal cover yields the exact
minus-one-half identity term. The even and odd lifts may be partial
contractions, so a missing exceptional row can be removed at the lift. -/
theorem positiveTrace_of_lifted_hermite_blocks
    (b : HilbertBasis ι ℂ H) (D : H →L[ℂ] H) (hD : IsSelfAdjoint D)
    (e : β → E →L[ℂ] H) (o : β → F →L[ℂ] H)
    (he : ∀ s, ‖e s‖ ≤ 1) (ho : ∀ s, ‖o s‖ ≤ 1)
    (horth : ∀ s x y, ⟪e s x, o s y⟫ = 0)
    (hcover : (∑ s, ((e s).comp (e s).adjoint + (o s).comp (o s).adjoint)) = 1)
    (U R : β → F →L[ℂ] E) (hU : ∀ s, ‖U s‖ ≤ 1)
    (X : ∀ s, RankOneExpansion (η s) (R s))
    (hdecomp : D = (-(1 / 2 : ℂ)) • (1 + ∑ s, blockOffDiagonal (e s) (o s) (U s + R s))) :
    Hilbert.positiveParticleTrace b D⁺ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ s, ∑' i, ‖(X s).left i‖ * ‖(X s).right i‖) := by
  let k : ℂ := -(1 / 2)
  have hk : (starRingEnd ℂ) k = k := by simp [k, map_ofNat]
  let N (s : β) := k • ((e s).comp (e s).adjoint + (o s).comp (o s).adjoint +
    blockOffDiagonal (e s) (o s) (U s))
  let P (s : β) := blockOffDiagonal (e s) (o s) (k • R s)
  let u (s : β) (i : η s) := e s (k • (X s).left i)
  let v (s : β) (i : η s) := o s ((X s).right i)
  have hpair (s : β) := ((X s).smul k).hasSum_orthogonalPairs (e s) (o s) (horth s)
  have hsum : D = ∑ s, (N s + P s) := by
    rw [hdecomp, ← hcover, ← Finset.sum_add_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [N, P, blockOffDiagonal_add, blockOffDiagonal_scale _ _ _ _ hk,
      ← add_assoc, ← smul_add, k]
  refine (Hilbert.positiveTrace_of_finite_orthogonal_pairs b hD N P
    (fun s => blockReference_nonpos _ _ _ (hU s)) hsum u v
    (fun s => (hpair s).1) (fun s => (hpair s).2.1) (fun s => (hpair s).2.2)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← tsum_mul_left]
  refine (hpair s).2.2.tsum_le_tsum (fun i => ?_) ((X s).mass.mul_left _)
  have hne (i : η s) : ‖u s i‖ ≤ ‖k‖ * ‖(X s).left i‖ := by
    refine ((e s).le_opNorm _).trans ?_
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (he s)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (one_mul _)
  have hno (i : η s) : ‖v s i‖ ≤ ‖(X s).right i‖ := by
    have h := mul_le_mul_of_nonneg_right (ho s) (norm_nonneg ((X s).right i))
    rw [one_mul] at h
    exact ((o s).le_opNorm _).trans h
  have hkn : ‖k‖ = (1 / 2 : ℝ) := by norm_num [k, norm_div]
  simpa only [hkn, mul_assoc] using
    mul_le_mul (hne i) (hno i) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))


end C112
