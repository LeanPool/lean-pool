/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1VertexFubini
import Mathlib.Tactic.Ring

/-! # The first quartic coefficient on the original physical clock -/
@[expose] public section
noncomputable section

open Matrix MeasureTheory Set
open scoped NNReal
namespace C173.Call47
open Call38 Call40 Call44 Pathwise
open StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private def zeroTime (H : ℝ≥0) : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
private def endTime (H : ℝ≥0) : Horizon (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩

/-- The printed physical integrated power of the original observation,
on the actual unnormalized Lebesgue window. -/
def nativeProfileReadoutPower {H : ℝ≥0} (y : Call34.BrightPath H) (n : ℕ) : ℝ :=
  ∫ t, (y t) ^ n ∂vertexTimeMeasure H .trace

/-- The native clock moment equals the usual interval integral on the
printed time window; the extension only supplies values off the interval. -/
theorem nativeProfileReadoutPower_eq_interval {H : ℝ≥0} (y : Call34.BrightPath H) (n : ℕ) :
    nativeProfileReadoutPower y n =
      ∫ t in 0..(H : ℝ), (y (projIcc 0 (H : ℝ) H.coe_nonneg t)) ^ n := by
  let x : StatePath Unit H := ⟨fun t _ ↦ y t, continuous_pi fun _ ↦ y.continuous⟩
  change (∫ t : Horizon (H : ℝ), (x t ()) ^ n ∂(volume : Measure ℝ).comap Subtype.val) = _
  exact closed_bulk_interval H x (fun p ↦ (p ()) ^ n)

private theorem bulk_mass (H : ℝ≥0) :
    (∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂vertexTimeMeasure H .trace) = H := by
  let x : StatePath Unit H := ContinuousMap.const _ 0
  change (∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂(volume : Measure ℝ).comap Subtype.val) = H
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] using
    (closed_bulk_interval H x (fun _ ↦ (1 : ℝ)))

/-- The actual signed homogeneous path action, averaged in the explicit
native conditional kernel, with both endpoint integrals and both bulk
integrals evaluated. The Boltzmann normalizer is not part of this action. -/
theorem nativeProfile_E1_action_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) :
    let K := pairStiffness G α k
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let v := nativeProfileDarkVariance α k T
    let w := (15/16) * T
    let N : ℝ := 16
    let y₀ := y ⟨0, le_rfl, H.coe_nonneg⟩
    let yH := y ⟨H, H.coe_nonneg, le_rfl⟩
    let s₂ := nativeProfileReadoutPower y 2
    let s₄ := nativeProfileReadoutPower y 4
    (∫ x, -physicalActionA K T H (extendPath H.coe_nonneg x) ∂μ) =
      nativeProfileFirstQuarticFromMoments α T N H v w y₀ yH s₂ s₄ -
        3 * N * (v + T/(N * α)) ^ 2/(4 * T) := by
  classical
  let K := pairStiffness G α k
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let ν := vertexTimeMeasure H .trace
  let v := nativeProfileDarkVariance α k T
  let w := (15/16) * T
  have hK : K.PosDef := by
    dsimp only [K]
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hk
  have hV := nativeProfile_vertexContribution_integral K hK hT path hind hH y
  have hM := nativeProfile_E1_vertex_moments G hα hk hT path hind hH y
  let b (t : Horizon (H : ℝ)) := y t/16
  let p (t : Horizon (H : ℝ)) := b t ^ 4 + 6 * v * b t ^ 2 + 3 * v ^ 2
  let q (t : Horizon (H : ℝ)) := b t ^ 2 + v
  let r (t : Horizon (H : ℝ)) := α * b t ^ 4 + 3 * (α * v + w) * b t ^ 2 + 3 * v * w
  have h0 : (∫ x, vertexContribution K T x .endpointZero ∂μ) =
      (8 * T)⁻¹ * 16 * p (zeroTime H) := by
    rw [(hV .endpointZero).2]
    have he (i : Site) (t : Horizon (H : ℝ)) :
        (∫ x, vertexValue K .endpointZero i (x t) ∂μ) = p t := (hM i t).2.1
    change (8 * T)⁻¹ * (∑ i : Site, ∫ t, (∫ x, vertexValue K .endpointZero i (x t) ∂μ)
      ∂Measure.dirac (zeroTime H)) = _
    simp_rw [he]
    simp only [integral_dirac]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Site]; ring
  have hH' : (∫ x, vertexContribution K T x .endpointHorizon ∂μ) =
      (8 * T)⁻¹ * 16 * p (endTime H) := by
    rw [(hV .endpointHorizon).2]
    have he (i : Site) (t : Horizon (H : ℝ)) :
        (∫ x, vertexValue K .endpointHorizon i (x t) ∂μ) = p t := (hM i t).2.1
    change (8 * T)⁻¹ * (∑ i : Site, ∫ t, (∫ x, vertexValue K .endpointHorizon i (x t) ∂μ)
      ∂Measure.dirac (endTime H)) = _
    simp_rw [he]
    simp only [integral_dirac]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Site]; ring
  have hQ : (∫ x, vertexContribution K T x .trace ∂μ) =
      -(3/2) * 16 * (∫ t, q t ∂ν) := by
    rw [(hV .trace).2]
    have he (i : Site) (t : Horizon (H : ℝ)) :
        (∫ x, vertexValue K .trace i (x t) ∂μ) = q t := (hM i t).1
    change -(3/2) * (∑ i : Site, ∫ t, (∫ x, vertexValue K .trace i (x t) ∂μ) ∂ν) = _
    simp_rw [he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Site]; ring
  have hR : (∫ x, vertexContribution K T x .force ∂μ) =
      (2 * T)⁻¹ * 16 * (∫ t, r t ∂ν) := by
    rw [(hV .force).2]
    have he (i : Site) (t : Horizon (H : ℝ)) :
        (∫ x, vertexValue K .force i (x t) ∂μ) = r t := (hM i t).2.2
    change (2 * T)⁻¹ * (∑ i : Site, ∫ t, (∫ x, vertexValue K .force i (x t) ∂μ) ∂ν) = _
    simp_rw [he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Site]; ring
  let _ : IsFiniteMeasure ν := vertex_time_finite H .trace
  have hpow (n : ℕ) : Integrable (fun t ↦ b t ^ n) ν :=
    ((y.continuous.div_const 16).pow n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hy (n : ℕ) :
      (∫ t, b t ^ n ∂ν) = nativeProfileReadoutPower y n / 16 ^ n := by
    simp only [b, div_pow, integral_div, nativeProfileReadoutPower, ν]
  have hc (c : ℝ) : (∫ _ : Horizon (H : ℝ), c ∂ν) = c * (H : ℝ) := by
    calc
      _ = c * (∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂ν) := by rw [← integral_const_mul]; simp
      _ = _ := congrArg (c * ·) (bulk_mass H)
  have hQi : (∫ t, q t ∂ν) = nativeProfileReadoutPower y 2 / 16 ^ 2 + v * (H : ℝ) := by
    simp only [q, integral_add (hpow 2) (integrable_const _), hy, hc]
  have hRi : (∫ t, r t ∂ν) = α * (nativeProfileReadoutPower y 4/16 ^ 4) +
      3 * (α * v + w) * (nativeProfileReadoutPower y 2/16 ^ 2) + 3 * v * w * (H : ℝ) := by
    let f (t : Horizon (H : ℝ)) := α * b t ^ 4
    let g (t : Horizon (H : ℝ)) := 3 * (α * v + w) * b t ^ 2
    have hf : Integrable f ν := (hpow 4).const_mul α
    have hg : Integrable g ν := (hpow 2).const_mul _
    change (∫ t, (f + g) t + 3 * v * w ∂ν) = _
    rw [integral_add (hf.add hg) (integrable_const _)]
    change (∫ t, f t + g t ∂ν) + (∫ _ : Horizon (H : ℝ), 3 * v * w ∂ν) = _
    rw [integral_add hf hg, hc]
    change (∫ t, α * b t ^ 4 ∂ν) + (∫ t, 3 * (α * v + w) * b t ^ 2 ∂ν) + _ = _
    rw [integral_const_mul, integral_const_mul, hy, hy]
  let A (x : StatePath Site H) := vertexContribution K T x .endpointZero
  let B (x : StatePath Site H) := vertexContribution K T x .endpointHorizon
  let C (x : StatePath Site H) := vertexContribution K T x .force
  let D (x : StatePath Site H) := vertexContribution K T x .trace
  have hAct (x : StatePath Site H) :
      physicalActionA K T H (extendPath H.coe_nonneg x) = A x + (B x + (C x + D x)) := by
    simpa only [linearKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      using physical_linear_action_vertices K hT x
  change (∫ x, -physicalActionA K T H (extendPath H.coe_nonneg x) ∂μ) =
    nativeProfileFirstQuarticFromMoments α T 16 H v w (y (zeroTime H)) (y (endTime H))
      (nativeProfileReadoutPower y 2) (nativeProfileReadoutPower y 4) - 3 * 16 * (v + T/(16
        * α)) ^ 2/(4 * T)
  simp_rw [hAct, integral_neg]
  have hAi : Integrable A μ := (hV .endpointZero).1
  have hBi : Integrable B μ := (hV .endpointHorizon).1
  have hCi : Integrable C μ := (hV .force).1
  have hDi : Integrable D μ := (hV .trace).1
  change -(∫ x, A x + (B + (C + D)) x ∂μ) = _
  rw [integral_add hAi (hBi.add (hCi.add hDi))]
  change -((∫ x, A x ∂μ) + (∫ x, B x + (C + D) x ∂μ)) = _
  rw [integral_add hBi (hCi.add hDi)]
  change -((∫ x, A x ∂μ) + ((∫ x, B x ∂μ) + (∫ x, C x + D x ∂μ))) = _
  rw [integral_add hCi hDi]
  change -((∫ x, vertexContribution K T x .endpointZero ∂μ) +
    ((∫ x, vertexContribution K T x .endpointHorizon ∂μ) +
      ((∫ x, vertexContribution K T x .force ∂μ) + (∫ x, vertexContribution K T x .trace ∂μ)))) = _
  rw [h0, hH', hQ, hR, hQi, hRi]
  simp only [nativeProfileFirstQuarticFromMoments, p, b, zeroTime, endTime]
  field_simp [hT.ne']
  ring

end C173.Call47
