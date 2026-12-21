/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Inputs
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.Basic.Measurable
import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.BrownianLinear
import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.SupComp
import LeanPool.KPZDirectedLandscape.Identification.DZ.Glue.HorizonAgree
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepShape

/-!
# The profiles `H_i = R_i ◇ L_{0,s}` as random continuous functions

For `R` the stationary horizon and `L` the directed landscape, independent, almost surely every
`R_i ◇ L_{0,s}` is a genuine supremum and continuous, so it has a measurable `C(ℝ, ℝ)`-valued
version, a function of `(R, L_{0,s})`; by the invariance of the horizon (Dauvergne–Zhang
arXiv:2412.13032, Theorem 2.9) its increments from `0` are Brownian with diffusion coefficient `2`
and slope `a_i`, whatever `s` is (`exists_profile_version`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape KPZDirectedLandscape.Brownian KPZIdentification.Transport
  PathLaws.DL.Draft

/-- An almost surely continuous random function has a measurable continuous version. -/
theorem exists_continuous_version {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f : Ω → ℝ → ℝ} (hf : ∀ z, Measurable fun ω => f ω z) (hc : ∀ᵐ ω ∂ρ, Continuous (f ω)) :
    ∃ g : Ω → C(ℝ, ℝ), Measurable g ∧ ∀ᵐ ω ∂ρ, ∀ z, g ω z = f ω z := by
  classical
  set N := toMeasurable ρ {ω | ¬Continuous (f ω)}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ρ N = 0 := by rw [measure_toMeasurable]; exact hc
  have hcN : ∀ ω, ω ∉ N → Continuous (f ω) := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  refine ⟨fun ω => if h : ω ∉ N then ⟨f ω, hcN ω h⟩ else 0, ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
    have e : (fun ω => (if h : ω ∉ N then (⟨f ω, hcN ω h⟩ : C(ℝ, ℝ)) else 0) z) =
        Nᶜ.indicator fun ω => f ω z := by
      funext ω
      by_cases h : ω ∈ N <;> simp [h]
    rw [e]
    exact (hf z).indicator hN.compl
  · have h0 : ∀ᵐ ω ∂ρ, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp hN0
    filter_upwards [h0] with ω hω z
    simp [hω]

/-- A finite measure on `C(ℝ, ℝ)` is determined by its image in `ℝ → ℝ`. -/
theorem measure_eq_of_map_coe_eq {μ₁ μ₂ : Measure C(ℝ, ℝ)}
    (h : μ₁.map (fun (f : C(ℝ, ℝ)) (z : ℝ) => f z) = μ₂.map fun (f : C(ℝ, ℝ)) (z : ℝ) => f z) :
    μ₁ = μ₂ := by
  have hm : Measurable fun (f : C(ℝ, ℝ)) (z : ℝ) => f z :=
    Measurable.of_eval fun z => (continuous_eval_const z).measurable
  ext B hB
  have hB' : MeasurableSet[MeasurableSpace.comap (fun (f : C(ℝ, ℝ)) (z : ℝ) => f z)
      MeasurableSpace.pi] B := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval] at hB
    have e : ∀ z : ℝ, ((inferInstance : MeasurableSpace ℝ).comap fun g : ℝ → ℝ => g z).comap
        (fun (f : C(ℝ, ℝ)) (z : ℝ) => f z) =
          (inferInstance : MeasurableSpace ℝ).comap fun f : C(ℝ, ℝ) => f z := fun z =>
      MeasurableSpace.comap_comp
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_congr e]
    exact hB
  obtain ⟨T, hT, rfl⟩ := hB'
  rw [← Measure.map_apply hm hT, ← Measure.map_apply hm hT, h]

/-- Almost surely every horizon coordinate has linear growth. -/
theorem ae_horizon_growth {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    ∀ᵐ R ∂(horizonLaw a), ∀ i, ∃ n : ℕ, ∀ x, R i x ≤ (|a i| + 1) * |x| + n := by
  rw [ae_all_iff]
  intro i
  have hP : ∀ᵐ f ∂(brownianLaw 2 (a i) : Measure C(ℝ, ℝ)), ∃ n : ℕ, ∀ x,
      |f x - f 0 - a i * (x - 0)| ≤ n + 1 + 1 * |x - 0| := by
    rw [ae_iff, ← nonpos_iff_eq_zero]
    have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (4 * Real.exp (-(1 * ((n : ℝ) + 1)))))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 4
    refine ge_of_tendsto' hlim fun n => ?_
    refine (measure_mono fun f hf => ?_).trans
      (brownian_linear_tail (a i) 0 one_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1))
    simp only [mem_ofPred_eq, not_exists, not_forall, not_le] at hf ⊢
    exact hf n
  have hR : ∀ᵐ R ∂(horizonLaw a), ∃ n : ℕ, ∀ x,
      |R i x - R i 0 - a i * (x - 0)| ≤ n + 1 + 1 * |x - 0| := by
    rw [← horizonLaw_map_eval ha i] at hP
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hP
  filter_upwards [hR] with R ⟨n, hn⟩
  obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) + 1 + |R i 0|)
  refine ⟨m, fun x => ?_⟩
  have h1 := (abs_le.mp (hn x)).2
  have h2 : a i * x ≤ |a i| * |x| := by rw [← abs_mul]; exact le_abs_self _
  rw [sub_zero] at h1
  linarith [le_abs_self (R i 0)]

/-- Almost surely the slab `L_{0,s}` has the parabolic shape up to linear errors. -/
theorem ae_slab_shape {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∀ᵐ S ∂((dovFieldLaw P : Measure Field).map (fieldSlab 0 s hs)), ∃ n : ℕ, ∀ x z : ℝ,
      |S (x, z) + (x - z) ^ 2 / s| ≤ n * (1 + |x| + |z|) := by
  have hmeas : MeasurableSet {S : C(ℝ × ℝ, ℝ) | ∃ n : ℕ, ∀ x z : ℝ,
      |S (x, z) + (x - z) ^ 2 / s| ≤ n * (1 + |x| + |z|)} := by
    simp only [ofPred_exists, ofPred_forall]
    refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
    exact isClosed_iInter fun x => isClosed_iInter fun z =>
      isClosed_le ((continuous_eval_const _).add continuous_const).abs continuous_const
  refine (ae_map_iff (measurable_fieldSlab 0 s hs).aemeasurable hmeas).mpr ?_
  obtain ⟨-, -, -, -, Rg, -, hR0, -, hshape⟩ := tailStep_dov_shape hP
  filter_upwards [hshape] with K hK
  obtain ⟨n, hn⟩ := exists_nat_ge (136 * Rg K)
  refine ⟨n, fun x z => ?_⟩
  have h1 := hK 0 s hs le_rfl hs1 x z
  rw [sub_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (tailStepErr_le_lin hs hs1 (by positivity : 0 ≤ |x| + |z|)) (hR0 K)
  have h3 : Rg K * (136 + 16 * (|x| + |z|)) ≤ 136 * Rg K * (1 + |x| + |z|) := by
    nlinarith [mul_nonneg (hR0 K) (by positivity : 0 ≤ |x| + |z|)]
  exact (h1.trans (h2.trans h3)).trans (mul_le_mul_of_nonneg_right hn (by positivity))

/-- **The continuous version of `(R_i ◇ L_{0,s})_i`**, a measurable function of `(R, L_{0,s})`:
it is almost surely the genuine supremum, and its increments from `0` are Brownian. -/
theorem exists_profile_version {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (hSH : StationaryHorizonInvarianceStatement P) {k : ℕ}
    {a : Fin k → ℝ} (ha : StrictMono a) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ Hc : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) → Fin k → C(ℝ, ℝ), Measurable Hc ∧
      (∀ᵐ p ∂((horizonLaw a).prod ((dovFieldLaw P : Measure Field).map (fieldSlab 0 s hs))),
        ∀ i z, Hc p i z = leftComp (p.1 i) p.2 z ∧
          IsLUB (range fun x => p.1 i x + p.2 (x, z)) (leftComp (p.1 i) p.2 z)) ∧
      ∀ i, ((horizonLaw a).prod ((dovFieldLaw P : Measure Field).map (fieldSlab 0 s hs))).map
        (fun p => Hc p i - ContinuousMap.const ℝ (Hc p i 0)) =
          (brownianLaw 2 (a i) : Measure C(ℝ, ℝ)) := by
  set ν := (dovFieldLaw P : Measure Field).map (fieldSlab 0 s hs)
  set ρ := (horizonLaw a).prod ν
  have hgood : ∀ᵐ p ∂ρ, (∀ i, ∃ n : ℕ, ∀ x, p.1 i x ≤ (|a i| + 1) * |x| + n) ∧
      ∃ n : ℕ, ∀ x z : ℝ, |p.2 (x, z) + (x - z) ^ 2 / s| ≤ n * (1 + |x| + |z|) :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_horizon_growth ha)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_slab_shape hP hs hs1))
  have hmeas : ∀ i z, Measurable fun p : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) =>
      leftComp (p.1 i) p.2 z := fun i z =>
    (measurable_leftComp z).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      measurable_snd : Measurable fun p : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) => (p.1 i, p.2))
  have hver : ∀ i, ∃ g : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) → C(ℝ, ℝ), Measurable g ∧
      ∀ᵐ p ∂ρ, ∀ z, g p z = leftComp (p.1 i) p.2 z := fun i =>
    exists_continuous_version
      (f := fun p : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) => leftComp (p.1 i) p.2) (hmeas i) (by
      filter_upwards [hgood] with p hp
      obtain ⟨n, hn⟩ := hp.1 i
      obtain ⟨m, hm⟩ := hp.2
      exact continuous_leftComp (by positivity) (Nat.cast_nonneg m) hs hs1 hn hm)
  choose g hg hgeq using hver
  have hall := ae_all_iff.mpr hgeq
  refine ⟨fun p i => g i p, Measurable.of_eval hg, ?_, fun i => ?_⟩
  · filter_upwards [hgood, hall] with p hp hgp i z
    obtain ⟨n, hn⟩ := hp.1 i
    obtain ⟨m, hm⟩ := hp.2
    exact ⟨hgp i z, isLUB_leftComp (by positivity) (Nat.cast_nonneg m) hs hs1 hn hm z⟩
  · have hcen : Measurable fun p => g i p - ContinuousMap.const ℝ (g i p 0) := by
      refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
      exact ((continuous_eval_const z).measurable.comp (hg i)).sub
        ((continuous_eval_const 0).measurable.comp (hg i))
    have hcoe : Measurable fun (f : C(ℝ, ℝ)) (z : ℝ) => f z :=
      Measurable.of_eval fun z => (continuous_eval_const z).measurable
    have hi : Measurable fun (F : Fin k → ℝ → ℝ) => F i := measurable_pi_apply i
    refine measure_eq_of_map_coe_eq ?_
    rw [Measure.map_map hcoe hcen, ← horizonLaw_map_eval ha i,
      Measure.map_map hcoe (measurable_pi_apply i)]
    have hinv := congrArg (Measure.map fun F : Fin k → ℝ → ℝ => F i) (hSH k a ha 0 s hs)
    rw [Measure.map_map hi (measurable_horizonEvolve 0 s hs),
      Measure.map_map hi (measurable_horizon_coe k)] at hinv
    refine Eq.trans ?_ hinv
    have hρ : ρ = ((horizonLaw a).prod (dovFieldLaw P : Measure Field)).map
        (Prod.map id (fieldSlab 0 s hs)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_fieldSlab 0 s hs), Measure.map_id]
    have hid : Measurable (Prod.map id (fieldSlab 0 s hs) :
        (Fin k → C(ℝ, ℝ)) × Field → (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) :=
      measurable_id.prodMap (measurable_fieldSlab 0 s hs)
    have hae := hgeq i
    rw [hρ] at hae ⊢
    rw [Measure.map_map (hcoe.comp hcen) hid]
    refine Measure.map_congr ?_
    filter_upwards [ae_of_ae_map hid.aemeasurable hae] with p hp
    funext z
    simp only [Function.comp_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, hp]
    rfl

end KPZIdentification.DZ.Coupling

end
