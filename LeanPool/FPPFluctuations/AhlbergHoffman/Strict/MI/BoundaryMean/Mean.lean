/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BoundaryMean.UniformMoment
public import LeanPool.FPPFluctuations.AhlbergHoffman.Release.ShapeLimit
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Providers.StageA.AssumptionA1OfNoAtomsMoment

/-!
# Boundary mean from iid weights and the shape limit

Uniform second moments give uniform integrability. Convergence of the means is first obtained at
integer radii, then monotonicity and ceiling comparison give all real radii.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BoundaryMean

variable {P : Measure Config} [IsProbabilityMeasure P]
variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem tendsto_boundaryMean_nat (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    Tendsto (fun N : ℕ => (∫ ω, boundaryDeviation μ ω N ∂P) / (N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_boundaryDeviation_sq hP hMoment μ
  have hae : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => boundaryDeviation μ ω N / (N : ℝ)) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_boundaryDeviation_div hμ] with ω hω
    exact hω.comp tendsto_natCast_atTop_atTop
  have h := Release.tendsto_integral_of_ae_tendsto
    (fun N => ((measurable_boundaryDeviation μ N).div_const (N : ℝ)).aestronglyMeasurable)
    hK hbound hae
  simpa only [integral_div] using h

theorem tendsto_boundaryMean (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    Tendsto (fun L : ℝ≥0 => (∫ ω, boundaryDeviation μ ω L ∂P) / (L : ℝ)) atTop (𝓝 0) := by
  let g (L : ℝ≥0) := ∫ ω, boundaryDeviation μ ω L ∂P
  have hg0 L : 0 ≤ g L := integral_nonneg fun ω => boundaryDeviation_nonneg μ ω L
  have hgm : Monotone g := by
    intro L M hLM
    exact integral_mono (integrable_boundaryDeviation hP hMoment μ L)
      (integrable_boundaryDeviation hP hMoment μ M) (fun ω => boundaryDeviation_mono μ ω hLM)
  have hceil : Tendsto (fun L : ℝ≥0 => ⌈(L : ℝ)⌉₊) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    refine eventually_atTop.2 ⟨(N : ℝ≥0), fun L hL => ?_⟩
    have h : (N : ℝ) ≤ ⌈(L : ℝ)⌉₊ := (NNReal.coe_le_coe.2 hL).trans (Nat.le_ceil _)
    exact_mod_cast h
  have ht : Tendsto (fun L : ℝ≥0 =>
      2 * (g (⌈(L : ℝ)⌉₊ : ℝ≥0) / (⌈(L : ℝ)⌉₊ : ℝ))) atTop (𝓝 0) := by
    simpa only [g, Function.comp_apply, mul_zero] using (tendsto_boundaryMean_nat hP hMoment
      hμ).comp hceil |>.const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun L => div_nonneg (hg0 L) L.val_nonneg) ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with L hL
  have hLr : (1 : ℝ) ≤ L := hL
  have hLp : 0 < (L : ℝ) := zero_lt_one.trans_le hLr
  let N := ⌈(L : ℝ)⌉₊
  have hLN : (L : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hNp : 0 < (N : ℝ) := hLp.trans_le hLN
  have hN2 : (N : ℝ) ≤ 2 * L := by
    have hn := Nat.ceil_lt_add_one L.val_nonneg
    change (N : ℝ) < (L : ℝ) + 1 at hn
    linarith only [hn, hLr]
  have hNN : L ≤ (N : ℝ≥0) := by exact_mod_cast hLN
  have hgg := hgm hNN
  have hgp := div_nonneg (hg0 (N : ℝ≥0)) hNp.le
  have hcancel : (g (N : ℝ≥0) / (N : ℝ)) * N = g (N : ℝ≥0) :=
    div_mul_cancel₀ _ hNp.ne'
  apply (div_le_iff₀ hLp).2
  nlinarith only [hgg, hcancel, mul_nonneg hgp (sub_nonneg.2 hN2)]

/-- Boundary mean under the minimum-of-four moment and the actual shape norm. -/
theorem miBoundaryMean (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) : MIBoundaryMean P μ :=
  ⟨integrable_boundaryDeviation hP hMoment μ, tendsto_boundaryMean hP hMoment hμ⟩

/-- The boundary-mean estimate (`MIBoundaryMean`) for iid weights with a finite `p`-moment, `p > 1`.
No upper restriction on `p` or infimum-atom assumption is needed once the
supplied norm is identified by `IsShapeNorm`. -/
theorem miBoundaryMean_of_moment (hP : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    MIBoundaryMean P μ := by
  apply miBoundaryMean hP ?_ hμ
  apply (AhlbergHoffman.Strict.Providers.StageA.lintegral_sq_minEdge_le_moment P F hP p hp).trans_lt
  have hden : ENNReal.ofReal (4 * p - 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by linarith only [hp])).ne'
  have hnum : 2 * (∫⁻ t, (t : ℝ≥0∞) ^ p ∂F) ^ 4 < ∞ :=
    ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hMoment)
  exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.div_lt_top hnum.ne hden⟩

end AhlbergHoffman.Strict.BoundaryMean
