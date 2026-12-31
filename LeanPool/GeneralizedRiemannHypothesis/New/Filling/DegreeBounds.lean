/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.BesselGeneric

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: size bookkeeping for the data of this proof.

Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Last step: pairing on the top group is a multiple of the branching restriction. Bounds
on the Bessel degree of the filling and on the number of Bessel coordinates. -/

@[expose] public section

namespace GRH

attribute [-simp] Fintype.card_pi

open Space Fintype Matrix Grading ProbabilityTheory

private lemma lastBessel_eq {P} (D : Data P) :
    (D.lastGrading rfl).ratBessel = (D.spaceY D.m).Γ := by
  apply inf_eq_left.2
  intro g _
  simp [mem_besselGroup_iff, Data.lastGrading]

private lemma lastSpace_inclX {P} (D : Data P) (g : GRH.G D.E (D.signsY D.m))
    (hs : D.signsY D.m ∘ D.lastIndexEquiv.symm = 1) :
    (D.lastGrading rfl).inclX (.reindex D.lastIndexEquiv hs g) = g := by
  have point : (D.spaceY D.m).x = 1 := D.isStd_spaceY.point_eq_one
  apply (D.spaceY D.m).isEmbedding_ratCoordMatrix.injective
  rw [ratCoordMatrix_inclX, ratCoordMatrix_eq, point]
  simp only [G.mat_reindex, Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  apply Matrix.ext
  intro i j
  simp [gradedBlocks, Data.lastGrading]

/-- Last step of the seesaw: a linear map R (restriction to Y_m) such that equality of the chains
through
R gives ι = B^Ψ, and each matrix coefficient of ψ, paired with a form x on Y_m, is a constant times
⟨x, Rψ⟩. -/
lemma Data.exists_last_stage_map {P} (D : Data P) {M} e : ∃ R : D.Stage M →ₗ[ℂ] _,
  (∀ {ϑ Ψ y} {φ : D.Column}, liftChainY ϑ M y = R (chainComb ϑ Ψ D.translateDatum M φ) → ι ϑ y =
  Bμ ϑ Ψ φ) ∧ ∀ t, ∃ C, ∀ x {ψ} {F : _ → ℂ}, (∀ k, F ((D.lastGrading e).inclX k) =
  algFormCoeff 1 t ψ (.blockEmb (e := .refl _) Sum.elim_one_one.symm (k, 1))) →
  (D.lastGrading e).ratBessel.qms[F * star x.val] = C * inner ℂ x (R ψ) := by
  obtain ⟨rfl, ⟨s⟩, w⟩ := e, D.isStd_spaceY, D.isHCParam_Y
  refine ⟨_ ∘ₗ D.restrictToY, (toAlgForm _ w).eq_symm_apply.1, fun t ↦
    (integral_algFormCoeff_blockEmb (D.spaceY D.m) ?_ D.branching.property.2.2 t
      (highestVector D.columnsY (D.paramY D.m))).imp'
      (fun C ↦ C * card (WeylIndex (D.Y D.m) D.columnsY) *
        ∏ τ, Φ τ (star (↑D.π : D.E)) ^ D.branchExp τ) fun C H x
    ψ F e ↦ ?_⟩
  swap
  · have k := ofAlgForm_toAlgForm w x ▸ star_ofAlgForm s
    rw [lastBessel_eq]
    change (∫ g, (F * star x.val) g ∂(D.spaceY D.m).quotMeasure) = _
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans
      ((H ψ _ 1 _ (Kf ..) x.property.conj.toIsAutomorphic k).trans (congr(_ *
          $(integral_mul_eq_classIntegral w (Kf ..)
        x.property.conj.toIsAutomorphic _ k)).trans
        (by simp [restrictToY]; field_simp [Finset.prod_ne_zero_iff]; rfl)).symm)
    refine (mul_comm ..).trans (congrArg _ ?_)
    convert e (.reindex D.lastIndexEquiv (s ▸ rfl) g) using 2
    · exact (lastSpace_inclX D g _).symm
    · apply G.ext_mat
      apply Matrix.ext
      intro a b
      cases a <;> cases b <;> simp [G.blockEmb, G.mat_reindex, *]
  simp [*]

open Nat Finset Real

namespace Data

variable {P} (D : Data P)

lemma card_besselCoord_mul_factorial_le : Fintype.card D.filling.BesselCoord * (D.k - 1)! ^ D.f ≤
  ((√√D.b ^ 5) ^ D.k) ^ D.f := by
  grw [Fintype.card_pi, prod_le_pow_card _ _ ((D.k + D.a) ^ D.k) fun v _ ↦ ?_, sub_le,
    factorial_le_pow]
  · simp only [← mul_pow, Finset.card_univ, cast_pow, cast_add]
    gcongr
    use D.le_of_hasLogBound
  · obtain ⟨_, A, h, ⟨⟩⟩ := (D.filling_fits.isBessel v).equiv_schur
    grw [A.square_of_invertible _ ‹_› h,
      ← card_eq_of_equiv_fintype (schur_one_row_eq_symPowMatrix (a := D.κ v 1) (.refl _)
      ..).choose.symm, card_finsuppAntidiag_nat_eq_choose, sub_le, ← choose_symm_add, choose_le_pow]
    on_goal 1 => gcongr
    all_goals grind [card_X₀, D.le_m, κ]

lemma rowParameter_sub_mem v {i l} (h : i < l) :
  (D.rowParameter v i - D.rowParameter v l : ℝ) ∈ Set.Icc 1 ↑(D.w (l + 2 - D.k) v) :=
  by simp; norm_cast; grind [D.varsigma_strictAnti v h, rowParameter]

local grind_pattern rowParameter_sub_mem => D.rowParameter v i, D.rowParameter v l

/-- With deg the degree `Filling.besselDegree` of `Data.filling` and w = `Data.nominalWeight`, the
number log deg + f Σ_{k−1 ≤ l < r} log l! lies between m(k−1) Σ_v log w(v) and mr Σ_v (log w(v) +
1/x), v over the f infinite places. -/
lemma log_filling_besselDegree_mem_Icc : log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r,
  .log l ! ∈ Set.Icc (∑ v, D.m * ((D.k - 1) * log (D.nominalWeight v))) (∑ v,
  D.m * (D.r * (log (D.nominalWeight v) + D.x⁻¹))) := by
  rw [(?_ : D.filling.besselDegree = exp (∑ v, ∑ l ∈ Ico (D.k - 1) D.r,
    (∑ i ∈ range l, log (D.rowParameter v i - D.rowParameter v l) - .log l !)))]
  · simp only [sum_sub_distrib, sum_const, Finset.card_univ, nsmul_eq_mul, log_exp,
      sub_add_cancel, Set.mem_Icc]
    constructor <;> gcongr
    on_goal 1 =>
      grw [← @range_mono (D.k - 1),
        ← (D.nominalWeight_le_w_sub 0 ‹_›).trans (c := _ - _)] <;> norm_cast
    on_goal 6 => grw [(rowParameter_sub_mem ..).2, @range_mono _ D.r, log_w_le]
    any_goals simp [(by grind : D.r - (D.k - 1) = D.m), HasLogBound.pos D]
    all_goals grind [log_nonneg, rowParameter]
  push_cast [Filling.besselDegree, (D.filling_fits.isBessel _).deg_eq, ↓card_rowIndex, exp_sum,
      exp_sub,
    weylDimensionPoly, ↓paramW_lt_iff, paramW]; congr!
  simp only [prod_filter, reindex_equiv D.basisNumber.symm, Equiv.apply_symm_apply,
    prod_fin_eq_prod_range, ← mem_range, prod_comm, prod_dite_irrel, Fin.mk_lt_mk, dite_eq_ite,
    Finset.prod_ite_mem, Std.le_refl, inf_of_le_left, range_inter_range, prod_const_one,
    ← prod_div_distrib]
  apply prod_congr_of_eq_on_inter
  on_goal 1 => field_simp; norm_cast; simp [← prod_range_add_one_eq_factorial]
  all_goals grind [rowParameter, prod_range_reflect, Finset.prod_congr, exp_log, cast_pos]

end Data

end GRH
