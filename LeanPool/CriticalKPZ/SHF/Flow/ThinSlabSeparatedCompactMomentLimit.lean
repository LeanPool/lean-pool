/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabSeparatedTensorIntegralLimit
public import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabSeparatedCompactApproximation
public import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabSeparatedMassBound
public import LeanPool.CriticalKPZ.SHF.Tsai.ProductMeasureKernels
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Compact-test convergence for separated blocks -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open ProbabilityTheory
open BoundedContinuousFunction
open Critical2DKPZ.SHF.Limit
open Critical2DKPZ.SHF.Tsai
open Critical2DKPZ.DeltaBose
open scoped CompactlySupported Topology BoundedContinuousFunction

namespace Critical2DKPZ.SHF.Flow

private instance instSeparatedBlockConfigurationBorel : BorelSpace (Configuration 2) := by
  infer_instance

private instance instSeparatedBlockConfigurationPairBorel : BorelSpace (Configuration 2 ×
  Configuration 2) := by
  infer_instance

private instance instSeparatedBlockEndpointArrayBorel :
    BorelSpace (Fin 2 → Configuration 2 × Configuration 2) := by
  infer_instance

private def separatedCompactTestToBoundedContinuous {X : Type*} [TopologicalSpace X]
    (f : C_c(X, ℝ)) : X →ᵇ ℝ :=
  ofCompactSupport f f.continuous f.hasCompactSupport

private theorem measurable_integral_compact_test_for_separated_moments {X : Type*} [TopologicalSpace
  X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : C_c(X, ℝ)) :
    Measurable (fun μ : Measure X => ∫ x, f x ∂μ) := by
  let κ : Kernel (Measure X) X := ⟨id, measurable_id⟩
  exact (((map_continuous f).measurable).stronglyMeasurable.integral_kernel
    (κ := κ)).measurable

/-- A two-block product of locally finite measures is locally finite. -/
theorem slab_two_block_locallyFinite
    (μ ν : Measure (Plane × Plane)) (hμ : IsLocallyFiniteMeasure μ)
    (hν : IsLocallyFiniteMeasure ν) : IsLocallyFiniteMeasure (slabTwoBlockPiMeasure μ ν) := by
  have hσμ := @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _ μ
    inferInstance inferInstance hμ
  have hσν := @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _ ν
    inferInstance inferInstance hν
  exact @MeasureTheory.Measure.pi.isLocallyFiniteMeasure
    (Fin 4) (fun _ => Plane × Plane) inferInstance (fun _ => inferInstance)
    (fun i => if i.val < 2 then μ else ν)
    (by intro i; split_ifs <;> assumption) (fun _ => inferInstance)
    (by intro i; split_ifs <;> assumption)

private theorem separated_moment_measure_locallyFinite (θ τ₁ τ₂ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    IsLocallyFiniteMeasure (slabSeparatedMomentPiMeasure θ τ₁ τ₂) := by
  let ν : Fin 2 → Measure (Configuration 2 × Configuration 2) := fun i =>
    if i.val = 0 then slabMomentKernelEndpointMeasure θ τ₁
    else slabMomentKernelEndpointMeasure θ τ₂
  have hloc (i : Fin 2) : IsLocallyFiniteMeasure (ν i) := by
    dsimp [ν, slabMomentKernelEndpointMeasure]
    split_ifs <;> apply locallyFinite_momentKernelMeasure <;> assumption
  have hσ (i : Fin 2) : SigmaFinite (ν i) :=
    @MeasureTheory.sigmaFinite_of_locallyFinite _ _ (ν i) inferInstance inferInstance (hloc i)
  exact @MeasureTheory.Measure.pi.isLocallyFiniteMeasure
    (Fin 2) (fun _ => Configuration 2 × Configuration 2) inferInstance (fun _ => inferInstance)
    ν hσ (fun _ => inferInstance) hloc

private theorem integral_compact_test_mono_majorant
    (π : ℕ → Disorder → Measure (Fin 4 → Plane × Plane))
    (hπm : ∀ N, Measurable (π N)) (hπloc : ∀ N ω, IsLocallyFiniteMeasure (π N ω))
    (T H : C_c((Fin 4 → Plane × Plane), ℝ)) (B : ℝ)
    (hH : ∀ q, ‖H q‖ ≤ B * T q) {N : ℕ}
    (hmass : Integrable (fun ω => ∫ q, T q ∂π N ω) disorderLaw) :
    Integrable (fun ω => ∫ q, H q ∂π N ω) disorderLaw := by
  apply (hmass.const_mul B).mono'
    (((measurable_integral_compact_test_for_separated_moments H).comp
      (hπm N)).aestronglyMeasurable)
  filter_upwards [] with ω
  have h := norm_integral_le_of_norm_le
    ((integrable_compactTest_of_locallyFinite _ (hπloc N ω) T).const_mul B)
    (Filter.Eventually.of_forall hH)
  rwa [integral_const_mul] at h

/-- Tensor convergence extends to compact tests when every compact tensor majorant has an
eventual uniform expectation bound and both the sample and limiting measures are locally finite. -/
theorem tendsto_slabCompactIntegral_of_tensor
    (π : ℕ → Disorder → Measure (Fin 4 → Plane × Plane))
    (hπm : ∀ N, Measurable (π N)) (hπloc : ∀ N ω, IsLocallyFiniteMeasure (π N ω))
    (θ τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hmass : ∀ g g' : C_c(Plane, ℝ), (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ g' x) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        Integrable (fun ω => ∫ q, slabCompactPiTensorTest
          (fun _ => compactTensorTest g g') q ∂π N ω) disorderLaw ∧
        ∫ ω, ∫ q, slabCompactPiTensorTest
          (fun _ => compactTensorTest g g') q ∂π N ω ∂disorderLaw ≤ C)
    (hTensor : ∀ φ : Fin 4 → C_c(Plane × Plane, ℝ),
      Tendsto (fun N => ∫ ω, ∫ q, slabCompactPiTensorTest φ q ∂π N ω ∂disorderLaw)
        atTop (𝓝 (slabSeparatedMomentIntegral θ τ₁ τ₂ (slabCompactPiTensorTest φ))))
    (F : C_c((Fin 4 → Plane × Plane), ℝ)) :
    Tendsto (fun N => ∫ ω, ∫ q, F q ∂π N ω ∂disorderLaw)
      atTop (𝓝 (slabSeparatedMomentIntegral θ τ₁ τ₂ F)) := by
  classical
  obtain ⟨K₀, hK₀, htensor⟩ := exists_compactTensorProduct_uniform_approx (n := 4) (by norm_num) F
  let Ksrc : Set (Plane × Plane) := ⋃ i : Fin 4,
    (fun q : Fin 4 → Plane × Plane => q i) '' tsupport (F : (Fin 4 → Plane × Plane) → ℝ)
  have hKsrc : IsCompact Ksrc :=
    isCompact_iUnion fun i => F.hasCompactSupport.image (continuous_apply i)
  let K := Ksrc ∪ K₀
  let R : Set (Fin 4 → Plane × Plane) := Set.univ.pi fun _ => K
  have hFK : ∀ q ∉ R, F q = 0 := by
    intro q hq
    apply image_eq_zero_of_notMem_tsupport
    intro hsupp
    exact hq (Set.mem_univ_pi.mpr fun i =>
      Or.inl (Set.mem_iUnion.mpr ⟨i, q, hsupp, rfl⟩))
  obtain ⟨g, g', hg, hg', hone⟩ := exists_compactTensor_majorant K (hKsrc.union hK₀)
  let Tψ := slabCompactPiTensorTest (fun _ : Fin 4 => compactTensorTest g g')
  have hT₀ (q : Fin 4 → Plane × Plane) : 0 ≤ Tψ q := by
    rw [slabCompactPiTensorTest_apply]
    exact Finset.prod_nonneg fun i _ => mul_nonneg (hg _) (hg' _)
  have hT₁ (q : Fin 4 → Plane × Plane) (hq : q ∈ R) : Tψ q = 1 := by
    rw [slabCompactPiTensorTest_apply]
    exact Finset.prod_eq_one fun i _ => hone (q i) (Set.mem_univ_pi.mp hq i)
  have hnorm (H : C_c((Fin 4 → Plane × Plane), ℝ)) (hHK : ∀ q ∉ R, H q = 0) (q) :
      ‖H q‖ ≤ ‖separatedCompactTestToBoundedContinuous H‖ * Tψ q := by
    by_cases hq : q ∈ R
    · rw [hT₁ q hq, mul_one]
      exact (separatedCompactTestToBoundedContinuous H).norm_coe_le_norm q
    · rw [hHK q hq, norm_zero]
      exact mul_nonneg (norm_nonneg _) (hT₀ q)
  obtain ⟨C, hC, hM⟩ := hmass g g' hg hg'
  let ν := slabSeparatedMomentPiMeasure θ τ₁ τ₂
  let L := slabSeparatedMomentIntegral θ τ₁ τ₂
  have hν := separated_moment_measure_locallyFinite θ τ₁ τ₂ hτ₁ hτ₂
  have hLInt (H : C_c((Fin 4 → Plane × Plane), ℝ)) :
      Integrable (slabSeparatedGroupedTest H : (Fin 2 → Configuration 2 × Configuration 2) → ℝ)
        ν := integrable_compactTest_of_locallyFinite _ hν (slabSeparatedGroupedTest H)
  have hL₀ : 0 ≤ L Tψ := integral_nonneg fun z => hT₀ (slabSeparatedArrayHomeomorph z)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / (3 * (C + L Tψ + 1))
  have hden : 0 < 3 * (C + L Tψ + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨m, φ, hφ, happrox⟩ := htensor δ hδ
  let T : Fin m → C_c((Fin 4 → Plane × Plane), ℝ) := fun b => slabCompactPiTensorTest (φ b)
  let G := ∑ b, T b
  have hTK (b : Fin m) : ∀ q ∉ R, T b q = 0 := by
    intro q hq
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, q i ∉ K := by
      by_contra! h
      exact hq (Set.mem_univ_pi.mpr h)
    rw [slabCompactPiTensorTest_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (image_eq_zero_of_notMem_tsupport (fun h => hi (Or.inr (hφ b i h))))
  have hGK : ∀ q ∉ R, G q = 0 := by
    intro q hq
    rw [CompactlySupportedContinuousMap.sum_apply]
    exact Finset.sum_eq_zero fun b _ => hTK b q hq
  have hpoint (q : Fin 4 → Plane × Plane) : ‖F q - G q‖ ≤ δ * Tψ q := by
    by_cases hq : q ∈ R
    · rw [Real.norm_eq_abs, abs_sub_comm, hT₁ q hq, mul_one]
      simpa only [G, T, CompactlySupportedContinuousMap.sum_apply,
        slabCompactPiTensorTest_apply] using (happrox q).le
    · rw [hFK q hq, hGK q hq, sub_self, norm_zero]
      exact mul_nonneg hδ.le (hT₀ q)
  have hLdiff : |L F - L G| ≤ δ * L Tψ := by
    change |(∫ z, slabSeparatedGroupedTest F z ∂ν) -
      ∫ z, slabSeparatedGroupedTest G z ∂ν| ≤ _
    rw [← integral_sub (hLInt F) (hLInt G), ← Real.norm_eq_abs]
    have hbound := norm_integral_le_of_norm_le ((hLInt Tψ).const_mul δ)
      (Filter.Eventually.of_forall fun z => hpoint (slabSeparatedArrayHomeomorph z))
    rwa [integral_const_mul] at hbound
  have hLsum : L G = ∑ b, L (T b) := by
    change ∫ z, slabSeparatedGroupedTest G z ∂ν = _
    simp only [G, slabSeparatedGroupedTest_apply, CompactlySupportedContinuousMap.sum_apply]
    exact integral_finsetSum _ fun b _ => hLInt (T b)
  have hInt {N : ℕ} (H : C_c((Fin 4 → Plane × Plane), ℝ))
      (hHK : ∀ q ∉ R, H q = 0)
      (hN : Integrable (fun ω => ∫ q, Tψ q ∂π N ω) disorderLaw) :
      Integrable (fun ω => ∫ q, H q ∂π N ω) disorderLaw :=
    integral_compact_test_mono_majorant π hπm hπloc Tψ H _ (hnorm H hHK) hN
  have hclose : ∀ᶠ N : ℕ in atTop,
      |(∫ ω, ∫ q, F q ∂π N ω ∂disorderLaw) - ∫ ω, ∫ q, G q ∂π N ω ∂disorderLaw| ≤
        δ * C := by
    filter_upwards [hM] with N hN
    rw [← integral_sub (hInt F hFK hN.1) (hInt G hGK hN.1), ← Real.norm_eq_abs]
    have hbound := norm_integral_le_of_norm_le
      (f := fun ω => (∫ q, F q ∂π N ω) - ∫ q, G q ∂π N ω) (hN.1.const_mul δ) <|
      Filter.Eventually.of_forall fun ω => by
        rw [← integral_sub (integrable_compactTest_of_locallyFinite _ (hπloc N ω) F)
          (integrable_compactTest_of_locallyFinite _ (hπloc N ω) G)]
        have h := norm_integral_le_of_norm_le
          ((integrable_compactTest_of_locallyFinite _ (hπloc N ω) Tψ).const_mul δ)
          (Filter.Eventually.of_forall hpoint)
        rwa [integral_const_mul] at h
    rw [integral_const_mul] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left hN.2 hδ.le)
  have hsum : ∀ᶠ N : ℕ in atTop,
      (∑ b, ∫ ω, ∫ q, T b q ∂π N ω ∂disorderLaw) =
        ∫ ω, ∫ q, G q ∂π N ω ∂disorderLaw := by
    filter_upwards [hM] with N hN
    rw [← integral_finsetSum _ (fun b _ => hInt (T b) (hTK b) hN.1)]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [G, CompactlySupportedContinuousMap.sum_apply]
    exact (integral_finsetSum _ fun b _ =>
      integrable_compactTest_of_locallyFinite _ (hπloc N ω) (T b)).symm
  have hmid := (tendsto_finsetSum Finset.univ (fun b _ => hTensor (φ b))).congr' hsum
  rw [← hLsum] at hmid
  have hmiddle := hmid.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 3))
  have hfirst : δ * C ≤ ε / 3 := by
    have h := mul_le_mul_of_nonneg_left (show C ≤ C + L Tψ + 1 by linarith) hδ.le
    exact h.trans_eq (by dsimp [δ]; field_simp)
  have hlast : δ * L Tψ ≤ ε / 3 := by
    have h := mul_le_mul_of_nonneg_left (show L Tψ ≤ C + L Tψ + 1 by linarith) hδ.le
    exact h.trans_eq (by dsimp [δ]; field_simp)
  apply eventually_atTop.mp
  filter_upwards [hclose, hmiddle] with N hN hmidN
  rw [Real.dist_eq] at hmidN
  rw [Real.dist_eq]
  let a := ∫ ω, ∫ q, F q ∂π N ω ∂disorderLaw
  let b := ∫ ω, ∫ q, G q ∂π N ω ∂disorderLaw
  have h₁ := abs_sub_le a b (L G)
  have h₂ := abs_sub_le a (L G) (L F)
  rw [abs_sub_comm (L G) (L F)] at h₂
  change |a - L F| < ε
  linarith

/-- The shared compact tensor majorant factors into two squared block masses. -/
theorem integral_slab_tensor_majorant_eq (μ ν : Measure (Plane × Plane))
    (hμ : IsLocallyFiniteMeasure μ) (hν : IsLocallyFiniteMeasure ν)
    (g g' : C_c(Plane, ℝ)) :
    ∫ q, slabCompactPiTensorTest (fun _ => compactTensorTest g g') q
      ∂slabTwoBlockPiMeasure μ ν =
      (∫ p, g p.1 * g' p.2 ∂μ) ^ 2 * (∫ p, g p.1 * g' p.2 ∂ν) ^ 2 := by
  have hσμ := @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _ μ
    inferInstance inferInstance hμ
  have hσν := @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _ ν
    inferInstance inferInstance hν
  have h := integral_slabCompactPiTensorTest_twoBlock hσμ hσν
    (fun _ => compactTensorTest g g')
  simpa [compactTensorTest_apply, pow_two] using h

/-- The product of polymer measures on two pairs of coordinates is measurable in the disorder. -/
theorem measurable_slab_two_block_polymer (ϑ : ℝ) (N : ℕ) (s t r u : ℝ) :
    Measurable (fun ω => slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
      (polymerMeasure ϑ N r u ω)) := by
  exact measurable_piMeasure_of_locallyFinite 4
    (fun i ω => if i.val < 2 then polymerMeasure ϑ N s t ω else polymerMeasure ϑ N r u ω)
    (by intro i; split_ifs <;> exact measurable_polymerMeasure ϑ N _ _)
    (by intro i ω; split_ifs <;> exact isLocallyFiniteMeasure_polymerMeasure ϑ N _ _ ω)

/-- Polymer-moment convergence and sixth-moment bounds extend from separated four-replica tensor
tests to every compactly supported
continuous test on the four replica coordinates. The eventual integrable mass majorant is supplied
by
`eventually_slabSeparatedTensorMass_sq_bound`. -/
theorem tendsto_slabSeparatedCompactIntegral (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t r u : ℝ} (hs : 0 ≤ s) (hst : s < t) (htr : t < r) (hru : r < u)
    (F : C_c((Fin 4 → Plane × Plane), ℝ)) :
    Tendsto
      (fun N => ∫ ω, ∫ q, F q ∂
        (slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
          (polymerMeasure ϑ N r u ω)) ∂disorderLaw)
      atTop
      (𝓝 (slabSeparatedMomentIntegral (ϑ - Real.eulerMascheroniConstant) (t - s) (u - r) F)) := by
  let π : ℕ → Disorder → Measure (Fin 4 → Plane × Plane) := fun N ω =>
    slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω) (polymerMeasure ϑ N r u ω)
  refine tendsto_slabCompactIntegral_of_tensor π
    (fun N => measurable_slab_two_block_polymer ϑ N s t r u)
    (fun N ω => slab_two_block_locallyFinite _ _
      (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
      (isLocallyFiniteMeasure_polymerMeasure ϑ N r u ω))
    (ϑ - Real.eulerMascheroniConstant) (t - s) (u - r)
    (sub_pos.mpr hst) (sub_pos.mpr hru) ?_ ?_ F
  · intro g g' hg hg'
    obtain ⟨C, hC, hM⟩ := eventually_slabSeparatedTensorMass_sq_bound
      ϑ hFlatSixthMomentInput hs hst htr hru g g' hg hg'
    refine ⟨C, hC, ?_⟩
    have heq (N : ℕ) (ω : Disorder) := integral_slab_tensor_majorant_eq
      _ _ (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
      (isLocallyFiniteMeasure_polymerMeasure ϑ N r u ω) g g'
    simpa only [π, heq] using hM
  · exact tendsto_slabSeparatedTensorIntegral ϑ hPolymerMomentInput hFlatSixthMomentInput
      hs hst htr hru

end Critical2DKPZ.SHF.Flow

end
