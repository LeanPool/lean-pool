/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE2ScoreSeat
public import LeanPool.C173.C173NativeProfileE1LiteralShear
import Mathlib.Tactic.Ring

/-! # Integrate the exact signed trap path action on its original fibre -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace C173.Call47
open Pathwise Call38 Call40 Call44
open StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private def date0 (H : ℝ≥0) : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
private def dateH (H : ℝ≥0) : Horizon (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩

private theorem row_one (i : Site) (x : Site → ℝ) :
    Call27.linearMode ((1 : Matrix Site Site ℝ) i) x = x i := by
  change ((1 : Matrix Site Site ℝ) *ᵥ x) i = x i
  simp

private theorem clock_mass (H : ℝ≥0) :
    (∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂vertexTimeMeasure H .trace) = H := by
  let x : StatePath Unit H := ContinuousMap.const _ 0
  change (∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂(volume : Measure ℝ).comap Subtype.val) = H
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] using
    (closed_bulk_interval H x (fun _ ↦ (1 : ℝ)))

/-- The native harmonic conditional expectation of the actual trap path
action equals the true printed E2 polynomial less its original Gibbs
normalizing correction. Every endpoint and bulk clock stays physical. -/
theorem nativeProfile_E2_action_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) :
    let K := pairStiffness G α k
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let v := nativeProfileDarkVariance α k T
    Integrable (nativeProfileTrapAction K T) μ ∧
      (∫ x, nativeProfileTrapAction K T x ∂μ) =
        nativeProfileTrapScoreOnPath α T y - 16 * (v + T/(16 * α))/(2 * T) := by
  let K := pairStiffness G α k
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let ν := vertexTimeMeasure H .trace
  let v := nativeProfileDarkVariance α k T
  let w := (15/16) * T
  let m (t : Horizon (H : ℝ)) := y t / 16
  let e0 (i : Site) (x : StatePath Site H) := (x (date0 H) i) ^ 2
  let eH (i : Site) (x : StatePath Site H) := (x (dateH H) i) ^ 2
  let b (i : Site) (x : StatePath Site H) := ∫ t, x t i * (K *ᵥ x t) i ∂ν
  have hK : K.PosDef := by
    dsimp only [K]
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hk
  let _ : IsFiniteMeasure ν := vertex_time_finite H .trace
  let _ : IsProbabilityMeasure μ := by
    let Q := P.map (path.stateSegment H)
    let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
      (path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))).2 inferInstance
    change IsProbabilityMeasure (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘
      path.stateSegment H)) y)
    rw [native_shifted_kernel_eq_map K path hH y]
    change IsProbabilityMeasure (Q.map (shiftedPhysicalPath y))
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_shiftedPhysicalPath y).measurable.aemeasurable).2 inferInstance
  have hRow (i : Site) (z : Site → ℝ) : Call27.linearMode (K i) z = (K *ᵥ z) i := rfl
  have h0i (i : Site) : Integrable (e0 i) μ := by
    have hi := (nativeProfile_quadratic_clock_fubini hT K hK path hind hH y
      ((1 : Matrix Site Site ℝ) i) ((1 : Matrix Site Site ℝ) i) .endpointZero).1
    change Integrable (fun x : StatePath Site H ↦
      ∫ t, Call27.linearMode ((1 : Matrix Site Site ℝ) i) (x t) *
        Call27.linearMode ((1 : Matrix Site Site ℝ) i) (x t) ∂Measure.dirac (date0 H)) μ at hi
    simpa only [row_one, integral_dirac, ← pow_two, e0] using hi
  have hHi (i : Site) : Integrable (eH i) μ := by
    have hi := (nativeProfile_quadratic_clock_fubini hT K hK path hind hH y
      ((1 : Matrix Site Site ℝ) i) ((1 : Matrix Site Site ℝ) i) .endpointHorizon).1
    change Integrable (fun x : StatePath Site H ↦
      ∫ t, Call27.linearMode ((1 : Matrix Site Site ℝ) i) (x t) *
        Call27.linearMode ((1 : Matrix Site Site ℝ) i) (x t) ∂Measure.dirac (dateH H)) μ at hi
    simpa only [row_one, integral_dirac, ← pow_two, eH] using hi
  have hB (i : Site) : Integrable (b i) μ ∧
      (∫ x, b i x ∂μ) = ∫ t, (∫ x, x t i * (K *ᵥ x t) i ∂μ) ∂ν := by
    have hh := nativeProfile_quadratic_clock_fubini hT K hK path hind hH y
      ((1 : Matrix Site Site ℝ) i) (K i) .trace
    dsimp only at hh
    change Integrable (fun x : StatePath Site H ↦
      ∫ t, Call27.linearMode ((1 : Matrix Site Site ℝ) i) (x t) *
        Call27.linearMode (K i) (x t) ∂ν) μ ∧
      (∫ x : StatePath Site H, (∫ t, Call27.linearMode ((1 : Matrix Site Site ℝ) i) (x t) *
        Call27.linearMode (K i) (x t) ∂ν) ∂μ) =
        ∫ t, (∫ x : StatePath Site H, Call27.linearMode ((1 : Matrix Site Site ℝ) i) (x t) *
          Call27.linearMode (K i) (x t) ∂μ) ∂ν at hh
    simpa only [row_one, hRow, b] using hh
  let E (x : StatePath Site H) := (∑ i, e0 i x) + (∑ i, eH i x)
  let F (x : StatePath Site H) := ∑ i, b i x
  have hEi : Integrable E μ :=
    (integrable_finsetSum _ (fun i _ ↦ h0i i)).add (integrable_finsetSum _ (fun i _ ↦ hHi i))
  have hFi : Integrable F μ := integrable_finsetSum _ (fun i _ ↦ (hB i).1)
  have hExp (x : StatePath Site H) : nativeProfileTrapAction K T x =
      -E x/(4 * T) + 16 * (H : ℝ)/2-F x/(2 * T) := by
    let z := extendPath H.coe_nonneg x
    have hz : Continuous z := x.continuous.comp continuous_projIcc
    have hc (i : Site) : Continuous (fun t ↦ z t i * (K *ᵥ z t) i) := by
      have hd : Continuous (fun q : Site → ℝ ↦ (K *ᵥ q) i) := by
        change Continuous (fun q : Site → ℝ ↦ ∑ j, K i j * q j)
        exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))
      exact ((continuous_apply i).comp hz).mul (hd.comp hz)
    have hsum : (∫ t in 0..(H : ℝ), ∑ i, z t i * (K *ᵥ z t) i) = F x := by
      rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (hc i).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      intro i _
      symm
      exact closed_bulk_interval H x (fun q ↦ q i * (K *ᵥ q) i)
    have hz0 : z 0 = x (date0 H) := by
      unfold z extendPath date0
      rw [projIcc_of_mem H.coe_nonneg ⟨le_rfl, H.coe_nonneg⟩]
    have hzH : z H = x (dateH H) := by
      unfold z extendPath dateH
      rw [projIcc_of_mem H.coe_nonneg ⟨H.coe_nonneg, le_rfl⟩]
    change -((∑ i, (z 0 i) ^ 2) + (∑ i, (z H i) ^ 2))/(4 * T) + 16 * (H : ℝ)/2-
      (∫ t in 0..(H : ℝ), ∑ i, z t i * (K *ᵥ z t) i)/(2 * T) = _
    rw [hz0, hzH, hsum]
  have hE : (∫ x, E x ∂μ) = 16 * (m (date0 H) ^ 2 + m (dateH H) ^ 2 + 2 * v) := by
    have he0 (i : Site) : (∫ x, e0 i x ∂μ) = m (date0 H) ^ 2 + v :=
      (nativeProfile_E1_vertex_moments G hα hk hT path hind hH y i (date0 H)).1
    have heH (i : Site) : (∫ x, eH i x ∂μ) = m (dateH H) ^ 2 + v :=
      (nativeProfile_E1_vertex_moments G hα hk hT path hind hH y i (dateH H)).1
    change (∫ x, (∑ i, e0 i x) + (∑ i, eH i x) ∂μ) = _
    rw [integral_add (integrable_finsetSum _ (fun i _ ↦ h0i i))
      (integrable_finsetSum _ (fun i _ ↦ hHi i)),
      integral_finsetSum _ (fun i _ ↦ h0i i), integral_finsetSum _ (fun i _ ↦ hHi i)]
    simp_rw [he0, heH]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Site]; ring
  have hF : (∫ x, F x ∂μ) = 16 * (α * nativeProfileReadoutPower y 2/16 ^ 2 + w * (H : ℝ)) := by
    have he (i : Site) (t : Horizon (H : ℝ)) :
        (∫ x, x t i * (K *ᵥ x t) i ∂μ) = α * m t ^ 2 + w :=
      nativeProfile_E2_force_moment G hα hk hT path hind hH y i t
    change (∫ x, ∑ i, b i x ∂μ) = _
    rw [integral_finsetSum _ (fun i _ ↦ (hB i).1)]
    simp_rw [(fun i ↦ (hB i).2), he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hi : Integrable (fun t ↦ m t ^ 2) ν :=
      ((y.continuous.div_const 16).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hp : (∫ t, m t ^ 2 ∂ν) = nativeProfileReadoutPower y 2/16 ^ 2 := by
      simp only [m, div_pow, integral_div, nativeProfileReadoutPower, ν]
    have hh : (∫ _ : Horizon (H : ℝ), w ∂ν) = w * (H : ℝ) := by
      have heq : (∫ _ : Horizon (H : ℝ), w ∂ν) = w * (∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂ν) := by
        rw [← integral_const_mul]
        simp
      rw [heq, clock_mass]
    rw [integral_add (hi.const_mul α) (integrable_const w), integral_const_mul, hp, hh]
    norm_num [Site]; ring
  change Integrable (nativeProfileTrapAction K T) μ ∧
    (∫ x, nativeProfileTrapAction K T x ∂μ) =
      nativeProfileTrapScoreOnPath α T y - 16 * (v + T/(16 * α))/(2 * T)
  have heq : nativeProfileTrapAction K T = fun x ↦
      -E x/(4 * T) + 16 * (H : ℝ)/2-F x/(2 * T) := funext hExp
  rw [heq]
  let A (x : StatePath Site H) := -E x/(4 * T)
  let B (x : StatePath Site H) := F x/(2 * T)
  let C := 16 * (H : ℝ)/2
  have hAi : Integrable A μ := hEi.neg.div_const _
  have hBi : Integrable B μ := hFi.div_const _
  have hI : Integrable (fun x ↦ A x + C-B x) μ := (hAi.add (integrable_const _)).sub hBi
  refine ⟨hI, ?_⟩
  let CC : StatePath Site H → ℝ := fun _ ↦ C
  have hCC : Integrable CC μ := integrable_const C
  change (∫ x, ((A + CC : StatePath Site H → ℝ) x)-B x ∂μ) = _
  rw [integral_sub (hAi.add hCC) hBi]
  change (∫ x, A x + CC x ∂μ)-(∫ x, B x ∂μ) = _
  rw [integral_add hAi hCC]
  change (∫ x, A x ∂μ) + (∫ _ : StatePath Site H, C ∂μ)-(∫ x, B x ∂μ) = _
  rw [integral_const, probReal_univ, one_smul]
  change (∫ x, -E x/(4 * T) ∂μ) + C-(∫ x, F x/(2 * T) ∂μ) = _
  rw [integral_div, integral_neg, integral_div, hE, hF]
  simp only [nativeProfileTrapScoreOnPath, nativeProfileTrapScore, C, m, w, date0, dateH]
  field_simp [hα.ne', hT.ne']
  ring

end C173.Call47
