/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from the weighted diffusion chart construction.

module

public import LeanPool.CutoffRigidity.Friedrichs.ChartCoefficients
public import LeanPool.CutoffRigidity.RiemannianSplitting.Statements
import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedIBPDensity
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # The weighted diffusion energy in preferred manifold coordinates -/

@[expose] public section

open Bundle Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CutoffRigidity.Riemann.Diff

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]

omit [FiniteDimensional ℝ F] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)] in
private theorem coord_inverseDerivative (center : M) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) center).target) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) center).symmL ℝ
        ((extChartAt 𝓘(ℝ, F) center).symm z) =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) center).symm z := by
  let e := extChartAt 𝓘(ℝ, F) center
  have hs : e.symm z ∈ (chartAt F center).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, F))]
    exact e.map_target hz
  have h := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, F)) hs
  rwa [e.right_inv hz, ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at h

private theorem chartMetric_coordinate_gradient (center : M) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) center).target)
    {u : M → ℝ} (hu : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u
      ((extChartAt 𝓘(ℝ, F) center).symm z)) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) center).symmL ℝ
        ((extChartAt 𝓘(ℝ, F) center).symm z)
        (chartCoeff F center z (gradient (u ∘ (extChartAt 𝓘(ℝ, F) center).symm) z)) =
      mgradient 𝓘(ℝ, F) u ((extChartAt 𝓘(ℝ, F) center).symm z) := by
  let e := extChartAt 𝓘(ℝ, F) center
  let x := e.symm z
  let t := trivializationAt F (TangentSpace 𝓘(ℝ, F)) center
  have hbase : x ∈ t.baseSet := by
    change e.symm z ∈ (chartAt F center).source
    rw [← extChartAt_source (I := 𝓘(ℝ, F))]
    exact e.map_target hz
  refine ext_inner_right ℝ fun w ↦ ?_
  obtain ⟨v, rfl⟩ := (t.continuousLinearEquivAt ℝ x hbase).symm.surjective w
  change inner ℝ _ (t.symm x v) = inner ℝ _ (t.symm x v)
  rw [← t.symmL_apply (R := ℝ) hbase]
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M
  let p := gradient (u ∘ e.symm) z
  have h := chartMetric_chartCoeff F center hz p v
  rw [diffusionChartMetric, g.chartMetric_apply hz,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    ← t.symmL_apply (R := ℝ) hbase, ← t.symmL_apply (R := ℝ) hbase,
    inner_gradient_left] at h
  rw [inner_mgradient]
  refine h.trans ?_
  rw [coord_inverseDerivative F center hz]
  have he : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm center).contMDiffAt (extChartAt_target_mem_nhds' hz)
  have hchain := mvfderiv_comp_apply z hu (he.mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at hchain
  exact hchain

/-- The inverse chart metric pairs coordinate gradients to recover the manifold energy. -/
theorem carre_chart_formula (center : M) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) center).target) {u v : M → ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u ((extChartAt 𝓘(ℝ, F) center).symm z))
    (hv : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) v ((extChartAt 𝓘(ℝ, F) center).symm z)) :
    CutCur.carre F u v ((extChartAt 𝓘(ℝ, F) center).symm z) =
      inner ℝ (chartCoeff F center z (gradient (u ∘ (extChartAt 𝓘(ℝ, F) center).symm) z))
        (gradient (v ∘ (extChartAt 𝓘(ℝ, F) center).symm) z) := by
  let e := extChartAt 𝓘(ℝ, F) center
  let t := trivializationAt F (TangentSpace 𝓘(ℝ, F)) center
  have hbase : e.symm z ∈ t.baseSet := by
    change e.symm z ∈ (chartAt F center).source
    rw [← extChartAt_source (I := 𝓘(ℝ, F))]
    exact e.map_target hz
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M
  let pu := gradient (u ∘ e.symm) z
  let pv := gradient (v ∘ e.symm) z
  change inner ℝ (mgradient 𝓘(ℝ, F) u _) (mgradient 𝓘(ℝ, F) v _) = _
  rw [← chartMetric_coordinate_gradient F center hz hu,
    ← chartMetric_coordinate_gradient F center hz hv,
    t.symmL_apply (R := ℝ) hbase, t.symmL_apply (R := ℝ) hbase]
  rw [← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, ← g.chartMetric_apply hz]
  change diffusionChartMetric F center z (chartCoeff F center z pu)
    (chartCoeff F center z pv) = _
  rw [chartMetric_chartCoeff F center hz, chartCoeff_symm F center hz]

/-- The principal coefficient multiplied by the density of the weighted volume in the chart. -/
noncomputable def weightedChartCoeff (V : M → ℝ) (center : M) (z : F) : F →L[ℝ] F :=
  (Real.exp (-V ((chartAt F center).symm z)) * CutCur.chartVolumeDensity F center z) •
    chartCoeff F center z

/-- The weighted principal coefficient is uniformly elliptic on compact parts of the chart. -/
theorem weightedChartCoeff_uniform_ellipticity {V : M → ℝ} (hV : Continuous V) (center : M)
    {K : Set F} (hK : IsCompact K) (hsub : K ⊆ (chartAt F center).target) :
    ∃ c > 0, ∀ z ∈ K, ∀ v : F, c * ‖v‖ ^ 2 ≤ inner ℝ (weightedChartCoeff F V center z v) v := by
  let rho := fun z ↦
    Real.exp (-V ((chartAt F center).symm z)) * CutCur.chartVolumeDensity F center z
  let bound := fun z ↦ rho z / (‖diffusionChartMetric F center z‖ + 1)
  have htarget : (extChartAt 𝓘(ℝ, F) center).target = (chartAt F center).target := by
    simp [extChartAt, OpenPartialHomeomorph.extend]
  have hrho : ContinuousOn rho (chartAt F center).target :=
    (hV.comp_continuousOn (chartAt F center).continuousOn_symm).neg.rexp.mul
      (CutCur.continuousOn_chartVolumeDensity F center)
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M
  have hmetric : ContinuousOn (diffusionChartMetric F center) (chartAt F center).target := by
    rw [← htarget]
    exact (g.contDiffOn_chartMetric center).continuousOn
  have hbound : ContinuousOn bound (chartAt F center).target :=
    hrho.div (hmetric.norm.add continuousOn_const) (fun z _ ↦ by positivity)
  have hpos : ∀ z ∈ (chartAt F center).target, 0 < rho z := fun z hz ↦
    mul_pos (Real.exp_pos _) (CutCur.chartVolumeDensity_pos F center hz)
  obtain ⟨c, hc, hmin⟩ := hK.exists_forall_le' (hbound.mono hsub)
    (fun z hz ↦ div_pos (hpos z (hsub hz)) (by positivity))
  refine ⟨c, hc, fun z hz v ↦ (mul_le_mul_of_nonneg_right (hmin z hz) (sq_nonneg _)).trans ?_⟩
  have hzt : z ∈ (extChartAt 𝓘(ℝ, F) center).target := htarget ▸ hsub hz
  have h₁ := norm_sq_le_chartCoeff F center hzt v
  have h₂ := inner_chartCoeff_self_nonneg F center hzt v
  change bound z * ‖v‖ ^ 2 ≤ inner ℝ ((rho z • chartCoeff F center z) v) v
  rw [smul_apply, real_inner_smul_left]
  change (rho z / (‖diffusionChartMetric F center z‖ + 1)) * ‖v‖ ^ 2 ≤
    rho z * inner ℝ (chartCoeff F center z v) v
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    rho z * ‖v‖ ^ 2 ≤ rho z * (‖diffusionChartMetric F center z‖ *
        inner ℝ (chartCoeff F center z v) v) :=
      mul_le_mul_of_nonneg_left h₁ (hpos z (hsub hz)).le
    _ ≤ rho z * ((‖diffusionChartMetric F center z‖ + 1) *
        inner ℝ (chartCoeff F center z v) v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h₂)
        (hpos z (hsub hz)).le
    _ = _ := by ring

end CutoffRigidity.Riemann.Diff
