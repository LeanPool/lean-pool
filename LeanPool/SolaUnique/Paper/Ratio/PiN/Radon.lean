/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.PiN
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Ratio.Setup.BandEnergy
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Library.Common.Flux
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Topology.Order.ProjIcc

/-!
# Realization of the band measure (`eq:PiN#radon`)

Weight the Lebesgue measure restricted to the band by the
nonnegative principal-field energy, push it forward along the graph of the ratio, and normalize
by `1/N`. The bound from Step 1 of the proof of Proposition `ratiop` gives finiteness on compact
sets.
-/

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal

namespace PLaplace.Paper

private theorem principal_energy_bounds {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n} {hν : 0 < ν} {hνΛ : ν < Λ}
    {A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A)
    (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)),
      let G := ratioXi H₁ x + ratioZeta H₂ x
      0 ≤ dot (A x G) G ∧ dot (A x G) G ≤ Λ * ratioGradSum H₁ H₂ x ^ p := by
  have hΛ : 0 ≤ Λ := (hν.trans hνΛ).le
  filter_upwards [hA] with x hx
  dsimp only
  let G := ratioXi H₁ x + ratioZeta H₂ x
  have hzero : A x 0 = 0 := by
    simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using (hx 0 0 0 0 le_rfl).2.1
  have hmono : ν * len G ^ p ≤ dot (A x G) G := by
    simpa only [sub_zero, hzero] using (hx G G 0 0 le_rfl).1
  have hgrowth : len (A x G) ≤ Λ * len G ^ (p - 2) * len G := by
    simpa only [sub_zero, hzero, len_zero, add_zero] using (hx G G 0 0 le_rfl).2.2
  have hgrowth' : len (A x G) ≤ Λ * len G ^ (p - 1) := by
    calc
      len (A x G) ≤ Λ * len G ^ (p - 2) * len G := hgrowth
      _ = Λ * len G ^ (p - 1) := by
        rw [mul_assoc, ← Real.rpow_add_one' (len_nonneg G) (by linarith : p - 2 + 1 ≠ 0)]
        congr 2
        ring
  refine ⟨(mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg G) _)).trans hmono, ?_⟩
  calc
    dot (A x G) G ≤ len (A x G) * len G := dot_le _ _
    _ ≤ (Λ * len G ^ (p - 1)) * len G := mul_le_mul_of_nonneg_right hgrowth' (len_nonneg _)
    _ = Λ * len G ^ p := by
      rw [mul_assoc, ← Real.rpow_add_one' (len_nonneg G) (by linarith : p - 1 + 1 ≠ 0)]
      congr 2
      ring
    _ ≤ Λ * ratioGradSum H₁ H₂ x ^ p := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (len_nonneg _) (len_add_le _ _) (by linarith)) hΛ

public section

/-- `eq:PiN#radon`. For each `N ≥ 1` the band functional defines a
positive Radon measure on `Q' × [0,1]`, with the action in `eq:PiN`. -/
theorem eq_PiN.radon {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ)
    (hI : 2 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hAE : IsRecessionDecomposition Q p hp hpn b A E) (N : ℝ) (hN : 1 ≤ N) :
    ∃ Pi : Measure (↥Q' × unitInterval),
      IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset A E hAE N hN Pi
          := by
  classical
  let X := Fin n → ℝ
  let Ω : Set X := Q'
  let j : ↥Q' → X := Subtype.val
  let D := ratioBand Q' v₁ v₂ cStar N hN
  let G : X → X := fun x => ratioXi H₁ x + ratioZeta H₂ x
  let energy : X → ℝ := fun x => dot (A x (G x)) (G x)
  let μ : Measure X := volume.restrict D
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (energy x))
  let σ : Measure ↥Q' := ρ.comap j
  let graph : ↥Q' → ↥Q' × unitInterval := fun x =>
    (x, Set.projIcc 0 1 zero_le_one (ratioT v₁ v₂ cStar x))
  let graphMeasure := σ.map graph
  have hΩ : MeasurableSet Ω := Q'.isOpen.measurableSet
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hΩ
  have hDΩ : D ⊆ Ω := fun _ hx => hx.1
  have hΩQ : Ω ⊆ (Q : Set X) := subset_closure.trans hset.closure_subset
  have hμΩ : μ ≤ volume.restrict Ω := Measure.restrict_mono hDΩ le_rfl
  have hΩμQ : volume.restrict Ω ≤ volume.restrict (Q : Set X) := Measure.restrict_mono hΩQ le_rfl
  have hσ : σ.map j = ρ := by
    rw [hj.map_comap, show range j = Ω from Subtype.range_coe]
    rw [restrict_withDensity hΩ, Measure.restrict_restrict hΩ, inter_eq_right.mpr hDΩ]
  obtain ⟨ν, Λ, hν, hνΛ, _, ω, _, hAc, _, hA, _⟩ := hAE
  have h1 : (1 : ℝ) < sStar n p hp hpn := by
    linarith [(sStar_spec n p hp hpn).1]
  obtain ⟨hU, hV⟩ := hset.gradients 1 le_rfl h1
  have hUmeas := (hU.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hVmeas := (hV.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hGmeas : AEStronglyMeasurable G (volume.restrict Ω) :=
    (hU.2.1 Q' hset.compact_closure hset.closure_subset).aestronglyMeasurable.add
      (hV.2.1 Q' hset.compact_closure hset.closure_subset).aestronglyMeasurable
  have hAmeas := aestronglyMeasurable_comp_of_caratheodory
    (fun z => (hAc.1 z).mono_measure hΩμQ) (ae_mono hΩμQ hAc.2) hGmeas
  have hemeas : AEMeasurable energy μ :=
    (continuous_dot.comp_aestronglyMeasurable (hAmeas.prodMk hGmeas)).aemeasurable.mono_measure hμΩ
  have htm : AEMeasurable (ratioT v₁ v₂ cStar) (volume.restrict Ω) :=
    hUmeas.div (hUmeas.add hVmeas)
  have hgraph : AEMeasurable graph σ := by
    refine measurable_id.aemeasurable.prodMk ?_
    have htρ : AEMeasurable (ratioT v₁ v₂ cStar) ρ :=
      (htm.mono_measure hμΩ).mono_ac (withDensity_absolutelyContinuous μ _)
    rw [← hσ] at htρ
    have hproj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    exact hproj.measurable.comp_aemeasurable (hj.aemeasurable_map_iff.mp htρ)
  have hbounds := ae_mono (hμΩ.trans hΩμQ) (principal_energy_bounds hA H₁ H₂)
  have : IsFiniteMeasureOnCompacts graphMeasure := by
    constructor
    intro L hL
    let K := (j ∘ Prod.fst) '' L
    have hK : IsCompact K := hL.image (continuous_subtype_val.comp continuous_fst)
    have hKΩ : K ⊆ Ω := by
      rintro _ ⟨z, _, rfl⟩
      exact z.1.property
    obtain ⟨C, hC⟩ :=
      lem_setup.band_energy Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset K hK hKΩ
    calc
      graphMeasure L = σ (graph ⁻¹' L) := Measure.map_apply_of_aemeasurable hgraph hL.measurableSet
      _ ≤ σ (j ⁻¹' K) := measure_mono (fun x hx => ⟨graph x, hx, rfl⟩)
      _ = ρ K := by rw [← hσ, hj.map_apply]
      _ = ∫⁻ x in K, ENNReal.ofReal (energy x) ∂μ := withDensity_apply _ hK.measurableSet
      _ ≤ ∫⁻ x in K, ENNReal.ofReal Λ * ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_mono Measure.restrict_le_self hbounds] with x hx
        rw [← ENNReal.ofReal_mul (hν.le.trans hνΛ.le)]
        exact ENNReal.ofReal_le_ofReal hx.2
      _ = ENNReal.ofReal Λ * ∫⁻ x in K, ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal Λ * ENNReal.ofReal (C * N) := by
        gcongr
        rw [Measure.restrict_restrict hK.measurableSet]
        exact (lintegral_mono' (Measure.restrict_mono
          (inter_subset_inter_right K (show D ⊆ {x | ratioS v₁ v₂ cStar x < 2 * N}
            from fun _ hx => hx.2.2)) le_rfl) le_rfl).trans (hC N hN)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hgraphMeasure : IsLocallyFiniteMeasure graphMeasure := inferInstance
  let a := ENNReal.ofReal (1 / N)
  have ha : IsLocallyFiniteMeasure (a • graphMeasure) := by
    have : IsFiniteMeasureOnCompacts (a • graphMeasure) :=
      IsFiniteMeasureOnCompacts.smul graphMeasure ENNReal.ofReal_ne_top
    infer_instance
  have htests (φ : C_c(↥Q' × unitInterval, ℝ)) :
      IntegrableOn (bandIntegrand Q' A v₁ v₂ cStar H₁ H₂ φ) D ∧
        ∫ z, φ z ∂(a • graphMeasure) = (1 / N) * ∫ x in D,
          bandIntegrand Q' A v₁ v₂ cStar H₁ H₂ φ x := by
    let test : X → ℝ := fun x =>
      if hx : x ∈ Ω then φ (graph ⟨x, hx⟩) else 0
    have htest : test ∘ j = φ ∘ graph := by
      funext x
      simp [test, j]
    have hweight :
        (fun x => (ENNReal.ofReal (energy x)).toReal • test x)
          =ᵐ[μ] bandIntegrand Q' A v₁ v₂ cStar H₁ H₂ φ := by
      filter_upwards [hbounds] with x hx
      rw [ENNReal.toReal_ofReal hx.1]
      simp only [bandIntegrand, test, graph, Ω, smul_eq_mul, mul_comm]
    refine ⟨?_, ?_⟩
    · have hφ : Integrable (φ : ↥Q' × unitInterval → ℝ) graphMeasure :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      have htestσ : Integrable (test ∘ j) σ := by
        rw [htest]
        exact hφ.comp_aemeasurable hgraph
      have htestρ : Integrable test ρ := by
        rw [← hσ, hj.integrable_map_iff]
        exact htestσ
      exact ((integrable_withDensity_iff_integrable_smul₀' hemeas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp htestρ).congr hweight
    · have htestρ : ∫ x, test x ∂ρ = ∫ x : ↥Q', φ (graph x) ∂σ := by
        rw [← hσ, hj.integral_map]
        exact congrArg (fun f : ↥Q' → ℝ => ∫ x, f x ∂σ) htest
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / N), smul_eq_mul]
      congr 1
      change (∫ z, φ z ∂σ.map graph) = ∫ x, bandIntegrand Q' A v₁ v₂ cStar H₁ H₂ φ x ∂μ
      rw [integral_map hgraph (f := (φ : ↥Q' × unitInterval → ℝ))
        φ.continuous.aestronglyMeasurable, ← htestρ]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hemeas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae hweight
  exact ⟨a • graphMeasure, ha, fun φ => (htests φ).1, fun φ => (htests φ).2⟩

end

end PLaplace.Paper
