/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Law
import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Norm
import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Main.ExistsIsShapeNormOfAtomLtHalf
import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Infra.Shape.Law
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.Shape.Radial
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Main.StrictConvexShapeNorm
import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Companions.ExistsIsTimeConstant
import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Companions.IsTimeConstantUnique
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# The lattice time constant below the half-atom threshold

An exponential moment and mass less than one half at the essential infimum imply (W).
The strict convexity theorem of Armstrong and Bou-Rabee then gives (S) for the time
constant in CurvatureVariance coordinates (regularity.tex l.105).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem lintegral_sq_lt_top_of_exp {F : Measure ℝ≥0}
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) :
    ∫⁻ t, (t : ℝ≥0∞) ^ 2 ∂F < ∞ := by
  obtain ⟨b, hb, hExp⟩ := hexp
  have hSq : Integrable (fun t : ℝ≥0 => (t : ℝ) ^ 2) F := by
    refine (hExp.const_mul (2 / b ^ 2)).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (NNReal.continuous_coe.pow 2).aestronglyMeasurable
    · have ht := NNReal.coe_nonneg t
      have h := Real.pow_div_factorial_le_exp (b * (t : ℝ)) (mul_nonneg hb.le ht) 2
      norm_num [Nat.factorial] at h
      rw [Real.norm_of_nonneg (sq_nonneg _), div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hb)]
      calc
        (t : ℝ) ^ 2 * b ^ 2 = 2 * ((b * t) ^ 2 / 2) := by ring
        _ ≤ 2 * Real.exp (b * t) := mul_le_mul_of_nonneg_left h (by norm_num)
  have hfin := hSq.hasFiniteIntegral
  simp_rw [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _),
    ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2, ENNReal.ofReal_coe_nnreal] at hfin
  exact hfin

private theorem lintegral_min_edge_sq_lt_top
    {P : Measure AhlbergHoffman.Config} {F : Measure ℝ≥0}
    (hP : AhlbergHoffman.IsIIDWeights P F) (hSq : ∫⁻ t, (t : ℝ≥0∞) ^ 2 ∂F < ∞) :
    ∫⁻ ω, (AhlbergHoffman.Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞ := by
  have hmap := (hP.2 (AhlbergHoffman.hEdge 0)).map_eq
  have hedge : ∫⁻ ω, (ω (AhlbergHoffman.hEdge 0) : ℝ≥0∞) ^ 2 ∂P < ∞ := by
    rw [← hmap, lintegral_map (by fun_prop) (measurable_pi_apply _)] at hSq
    exact hSq
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hedge
  exact pow_le_pow_left (ENNReal.coe_le_coe.2
    ((min_le_left _ _).trans (min_le_left _ _))) 2

private noncomputable def planePtEquiv : AhlbergHoffman.Plane ≃ₗ[ℝ] Pt 1 :=
  LinearEquiv.ofBijective AhlbergHoffman.Shape.planeToPt
    ⟨(injective_iff_map_eq_zero _).2 fun _ => AhlbergHoffman.Shape.planeToPt_eq_zero,
      fun p => ⟨WithLp.toLp 2 ![p.fst, p.snd.ofLp 0], by
        refine CurvatureVariance.Infra.FPP.pt_ext ?_ ?_
        · simp [AhlbergHoffman.Shape.planeToPt]
        · ext i
          fin_cases i
          simp [AhlbergHoffman.Shape.planeToPt]⟩⟩

private noncomputable def shapeNormToPtNorm (ν : AhlbergHoffman.PlaneNorm) : PtNorm 1 :=
  ⟨ν.val.comp planePtEquiv.symm.toLinearMap, fun _ hx =>
    planePtEquiv.symm.injective ((ν.property _ hx).trans planePtEquiv.symm.map_zero.symm)⟩

private theorem isTimeConstant_shapeNormToPtNorm {P : Measure (Config 1)}
    {ν : AhlbergHoffman.PlaneNorm}
    (hν : AhlbergHoffman.IsShapeNorm (P.map AhlbergHoffman.Bridge.configEquiv.symm) ν) :
    IsTimeConstant P (shapeNormToPtNorm ν) := by
  intro x
  obtain ⟨z, rfl⟩ := AhlbergHoffman.Bridge.toVertex.surjective x
  have hm : MeasurePreserving AhlbergHoffman.Bridge.configEquiv.symm P
      (P.map AhlbergHoffman.Bridge.configEquiv.symm) :=
    ⟨AhlbergHoffman.Bridge.configEquiv.symm.measurable, rfl⟩
  have hpoint : planePtEquiv (AhlbergHoffman.toPlane z) = point (AhlbergHoffman.Bridge.toVertex z)
    :=
    AhlbergHoffman.Shape.planeToPt_toPlane z
  filter_upwards [hm.quasiMeasurePreserving.ae
    (AhlbergHoffman.Strict.MI.ae_tendsto_radial hν z)] with ω hω
  simpa only [AhlbergHoffman.Bridge.passageTime_eq, MeasurableEquiv.apply_symm_apply,
    AhlbergHoffman.Bridge.toVertex_zero, AhlbergHoffman.Shape.toVertex_nsmul,
    shapeNormToPtNorm, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap, ← hpoint,
    LinearEquiv.symm_apply_apply] using hω

/-- `ν({τ_*}) < 1/2` (with an exponential moment) implies (W) (Harris, `p_c(ℤ²) ≥ 1/2`). -/
theorem assumptionW_of_atom_lt_half (F : Measure ℝ≥0)
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) : AssumptionW 1 F :=
  ⟨hexp, AhlbergHoffman.Strict.Shape.measure_zero_lt_bondCriticalProb F hatom⟩

theorem exists_isTimeConstant_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) : ∃ μ : PtNorm 1, IsTimeConstant P μ :=
  CurvatureVariance.exists_isTimeConstant le_rfl F ⟨hexp, hzero⟩ P hP

/-- **ABG Theorem D** for the CurvatureVariance time constant (regularity.tex l.105): the unit ball
of `μ` is strictly convex (assumption (S) of the drafts). -/
theorem strictConvex_timeConstant_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1} := by
  let e := AhlbergHoffman.Bridge.configEquiv
  let P' := P.map e.symm
  let : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  have hmap : P'.map e = P := by
    rw [show P' = P.map e.symm from rfl, Measure.map_map e.measurable e.symm.measurable,
      e.self_comp_symm, Measure.map_id]
  have hP' : AhlbergHoffman.IsIIDWeights P' F :=
    (AhlbergHoffman.Bridge.isIIDWeights_map_iff P' F).2 (hmap.symm ▸ hP)
  have hSq := lintegral_sq_lt_top_of_exp hexp
  obtain ⟨ν, hν⟩ := AhlbergHoffman.exists_isShapeNorm_of_atom_lt_half P' F hP' hatom
    (lintegral_min_edge_sq_lt_top hP' hSq)
  have hStrict := AhlbergHoffman.Strict.strictConvex_shapeNorm P' F hP' 2 (by norm_num)
    (by simpa only [ENNReal.rpow_two] using hSq) hatom ν hν
  rw [hμ.unique (isTimeConstant_shapeNormToPtNorm hν)]
  exact hStrict.linear_preimage planePtEquiv.symm.toLinearMap
    planePtEquiv.symm.toLinearMap.continuous_of_finiteDimensional planePtEquiv.symm.injective

end FPPLattice

end
