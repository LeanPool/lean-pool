/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.NumberTheory.SumFourSquares
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.GoodReduction.HermitianAction

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of algebraic number theory (textbook or folklore).

Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric degeneration)
(known result; see Lib.Shimura.GoodReduction.ArcReduction).

This file: Mean of the theta kernel as Gauss sum times Gaussian integral; real fourth power. -/

@[expose] public section

namespace GRH

namespace IsHermitianAction

open Complex ComplexConjugate Matrix Module MeasureTheory ComplexOrder QuotientAddGroup Fintype
variable {V R} [FinComplexSpace V] [CommRing R] [StarRing R] {L : Submodule ℤ V} {B F} {β :
  R} (h : IsHermitianAction L B F β) {x y}

/-- Let κ ≠ 0 and r lie in R, and let q be a function on κ⁻¹L/L with q(z) = exp B(x, rx) for
every lift x of z. Then the fourth power of the Gauss sum ∑ q(z) is real. -/
lemma gauss_sum_pow_four_real [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]
    {κ r} [NeZero κ] (q : h.MulKernel κ → ℂ) (H : ∀ x : h.divLattice κ,
  q x = exp (B x (F r x))) : (∑ z, conj (q z)) ^ 4 = (∑ z, q z) ^ 4 := by
  choose a b c d e using (card (h.MulKernel κ) ^ 2 - 1).sum_four_squares
  let M := !![(a : ℤ), b, c, d; -b, a, -d, c; -c, d, a, -b; -d, -c, b, a]
  have T : ∀ {z}, 1 = q z ^ card (h.MulKernel κ) ^ 2 := by simpa [forall_mk, H, ← mk_zero,
          ← exp_nsmul, pow_mul, sq] using (H <| card (h.MulKernel κ) • ·)
  simp only [ne_eq, Nat.pow_eq_zero, card_ne_zero, OfNat.ofNat_ne_zero, not_false_eq_true,
    and_true, norm_eq_one_of_pow_eq_one T.symm, ← inv_eq_conj,
    inv_eq_of_mul_eq_one_left (T ▸ pow_sub_one_mul ..), sum_pow]
  refine Finset.sum_bijective (M • ·) (Finite.surjective_iff_bijective.1 fun p ↦ ⟨-Mᵀ • p, by
    linear_combination (norm := (ext j; fin_cases j <;> simp [M, Fin.sum_univ_four, sq, sub_nsmul,
    NeZero.one_le, mul_smul] <;> module)) -e • p⟩) (by simp) (mk_surjective.comp_left.forall.2 ?_)
  simp [← mk_zsmul, ← mk_add, H, ← e, ← exp_nsmul, ← exp_sum, M, Fin.sum_univ_four]
  grind

include h

lemma exp_eq_of_mem_lattice {s t} : x ∈ L → y ∈ L → s = t + B x y - B y x → exp s = exp t := by
  grind [exp_eq_exp_iff_exists_int, IsHermitianAction, h.isAppellHumbert.sub_eq_riemannForm,
    ofReal_intCast]

lemma poincareSeries_add l (hl : l ∈ L) : h.isAppellHumbert.poincareSeries (x + l) y =
  (h.multiplier l)⁻¹ * exp (-(B l x + B l l / 2)) * h.isAppellHumbert.poincareSeries x y :=
  ((Equiv.addRight ⟨l, hl⟩).tsum_eq _).symm.trans ((tsum_congr (by
  simp [IsAppellHumbert.poincareTerm, h.isAppellHumbert.semicharacter, *, ← exp_add,
    field]; grind [h.isAppellHumbert.sub_eq_riemannForm])).trans tsum_mul_left)

variable [IsFullRankLattice L]

lemma isContPeriodic_poincareSeries a w : IsContPeriodic L.toAddSubgroup fun x ↦
  h.isAppellHumbert.poincareSeries (F (star a) (x + w)) (F a (x + w)) :=
  (h.isAppellHumbert.poincareSeries_spec h.pos).2.elim fun _ A ↦
  ⟨by fun_prop, by simp_all [add_rotate _ _ w, poincareSeries_add,
  (A.1 _).2, multiplier_eq_exp, action_comm, h.adjoint, h.map_mem, exp_neg, exp_add, field]⟩

omit [IsFullRankLattice L] in
private lemma gaussTerm_eq_of_sub_mem {c κ : R} (k : κ = c - star c)
    (x : h.divLattice κ) (y : V) (l : (x : V) - y ∈ L) :
    exp (B x (F (κ * (star β * κ - c)) x)) = exp (B y (F (κ * (star β * κ - c)) y)) := by
  refine h.exp_eq_of_mem_lattice l
    (h.map_mem (star β * κ - c) _ (sub_mem x.property (h.map_mem (β * κ) _ l))) ?_
  simp [k, h.adjoint, action_comm, h.star_eq_one_sub]
  ring

seal Finset.sum in
private lemma hasSum_poincareSeries_mulKernel [IsDomain R] [Module.Finite ℤ R]
    {c κ : R} [NeZero κ] (k : κ = c - star c) (x : V) :
    HasSum (fun l : L ↦ ∑ z : h.MulKernel κ,
        exp (B z.out (F (κ * (star β * κ - c)) z.out)) *
          exp (B ((l : V) + x + z.out) (F (κ * c) ((l : V) + x + z.out))))
      (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) := by
  let representatives : L × h.MulKernel κ ≃ h.divLattice κ :=
    ((preimageMkEquivAddSubgroupProdSet (L.toAddSubgroup.addSubgroupOf (h.divLattice κ))
        Set.univ).trans
      (.prodCongr (L.toAddSubgroup.addSubgroupOfEquivOfLe (h.map_mem κ)).toEquiv
        (Equiv.Set.univ _))).symm.trans (Equiv.Set.univ _)
  let multiply : h.divLattice κ ≃ L :=
    (LinearEquiv.ofInjectiveEndo _ (action_injective κ)).subtypeEquivOfSubtype
  have reindexed : HasSum (fun p : L × h.MulKernel κ ↦
      h.isAppellHumbert.poincareTerm (F (star c) x) (F c x) (multiply (representatives p)))
      (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) :=
    (representatives.trans multiply).hasSum_iff.2
      ((h.isAppellHumbert.poincareSeries_spec h.pos).1 ..).hasSum
  refine reindexed.prod_fiberwise fun l ↦ (hasSum_fintype _).congr_fun fun z ↦ ?_
  change h.isAppellHumbert.poincareTerm _ _ ⟨F κ (z.out + l), _⟩ = _
  have sameClass : (z.out : V) - (z.out + l) ∈ L := by
    simp
  rw [IsAppellHumbert.poincareTerm, h.multiplier_eq_exp, ← exp_sub,
    h.gaussTerm_eq_of_sub_mem k z.out (z.out + l) sameClass, ← exp_add]
  apply congrArg exp
  simp [k, h.adjoint, action_comm, h.star_eq_one_sub]
  ring

/-- If c − cBar acts invertibly on V, the mean over V/L of x ↦ K(cBarx, cx), times the complex
conjugate of det(cBar | V), has real fourth power; K is the Poincaré series
`IsAppellHumbert.poincareSeries` for B and the canonical multiplier of β. -/
lemma isSelfAdjoint_quotMean_pow [IsDomain R] [Module.Finite ℤ R]
    c {κ} [NeZero κ] (k : κ = c - star c) :
  IsSelfAdjoint ((quotMean L.toAddSubgroup (fun x ↦
  h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) * conj (F (star c)).det) ^ 4) := by
  borelize V
  let ι := Fin (finrank ℂ V)
  let b : Basis ι ℂ V := finBasis ℂ V
  let e : (ι → ℂ) ≃L[ℂ] V := b.equivFun.symm.toContinuousLinearEquiv
  let μ : Measure V := (realMeasure ι).map e
  let M (a : R) : Matrix ι ι ℂ :=
      (.pi (B <| b ·) ∘ₗ (F a).toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap).toMatrix'
  have adjoint (a : R) : (M a)ᴴ = M (star a) := ext (by simp [M, e, ← h.conj_symm, h.adjoint])
  have quadratic (a : R) (x : ι → ℂ) :
      star x ⬝ᵥ M a *ᵥ x = conj (B (F a (e x)) (e x)) := by
    simp [M, e, dotProduct, ← h.conj_symm]
  have matrixProduct : M (κ * star c) = M κ * (F (star c)).toMatrix b b :=
    (Matrix.ext (by simp [M, e])).trans (LinearMap.toMatrix'_mul ..)
  have positive : ((M (κ * star c))ᴴ + (M (κ * star c))ᴴᴴ).PosDef := by
    refine .of_dotProduct_mulVec_pos (isHermitian_add_transpose_self _) fun x _ ↦ ?_
    have nonzero : F κ (e x) ≠ 0 := by simpa [map_eq_zero_iff, action_injective]
    refine (zero_lt_real.2 (h.pos _ nonzero)).trans_eq ?_
    simp [re_eq_add_conj, h.adjoint, ← h.conj_symm, adjoint, quadratic, k, add_mulVec]
    ring
  obtain ⟨matrixDetNonzero, actionDetNonzero⟩ : (M κ).det ≠ 0 ∧ (F (star c)).det ≠ 0 := by
    simpa [matrixProduct, and_comm] using IsAccretive.det_ne_zero positive
  have determinantReal : conj (M κ).det ^ 4 = (M κ).det ^ 4 := by
    have skew : (M κ)ᴴ = -M κ := by
      rw [adjoint, show star κ = -κ by rw [k, star_sub, star_star, neg_sub]]
      ext
      simp [M]
    have powers : (M κ)ᴴ ^ 4 = M κ ^ 4 := by rw [skew, Even.neg_pow (by decide)]
    simpa [det_pow] using congrArg det powers
  let g (a : R) (x : V) : ℂ := (B x (F (κ * a) x)).exp
  have integralGaussian :
      ∫ x, g c x ∂μ = (conj (M κ).det)⁻¹ * (conj (F (star c)).det)⁻¹ := by
    refine .trans ?_ ((integral_gauss positive 0).trans (by simp [matrixProduct]))
    simp (disch := fun_prop) [μ, integral_map, g, ← h.conj_symm, adjoint, quadratic, k]
  have integralNonzero : ∫ x, g c x ∂μ ≠ 0 := by
    simp [integralGaussian, matrixDetNonzero, actionDetNonzero]
  have translateIntegrable (z : V) (a : ℂ) : Integrable (fun x ↦ a * g c (x + z)) μ :=
    ((Integrable.of_integral_ne_zero integralNonzero).comp_add_right z).const_mul a
  let a : R := star β * κ - c
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have : IsFiniteMeasure (L.toAddSubgroup.qms μ) :=
    isFiniteMeasure_addOrbitMeasure μ (isCocompact_of_isFullRankLattice (L := L))
  rw [quotMean_tsum_eq_integral _ μ (integrable_finsetSum _ fun _ _ ↦ translateIntegrable ..)
    (by simpa using h.isContPeriodic_poincareSeries c 0) (h.hasSum_poincareSeries_mulKernel k)]
  have sumReal : (∑ z : h.MulKernel κ, conj (g a z.out)) ^ 4 =
      (∑ z : h.MulKernel κ, g a z.out) ^ 4 :=
    h.gauss_sum_pow_four_real (g a ·.out) fun z ↦
      h.gaussTerm_eq_of_sub_mem k _ z (eq_iff_sub_mem.1 (out_eq' (z : h.MulKernel κ)))
  have integralSum : ∫ x, ∑ z : h.MulKernel κ, g a z.out * g c (x + z.out) ∂μ =
      (∑ z : h.MulKernel κ, g a z.out) * ∫ x, g c x ∂μ := by
    rw [integral_finsetSum _ fun z _ ↦ translateIntegrable z.out (g a z.out), Finset.sum_mul]
    simp [integral_add_right_eq_self (g c)]
  rw [integralSum, integralGaussian, smul_mul_assoc, mul_assoc,
    inv_mul_cancel_right₀ (by simpa using actionDetNonzero)]
  simp [IsSelfAdjoint, mul_pow, sumReal, determinantReal]

end IsHermitianAction

end GRH
