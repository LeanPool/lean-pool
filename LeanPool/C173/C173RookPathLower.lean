/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookInitialLaw
public import LeanPool.C173.C173RookStaticProbe
import Mathlib.Tactic.Linarith

/-! # Frozen Theorem 5: the original fixed-window Hellinger lower separation -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
namespace C173.RookPath
open Pathwise RootDensity Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)

variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']

private theorem native_pair_observation_ac (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u)
    {H : ℝ≥0} (hH : 0 < H) :
    ∀ (R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T),
      R.InitialNoiseIndependent →
      ∀ (R' : GibbsQuarticPath M (pairStiffness G α κ) (fun _ ↦ u) 0 T),
      homogeneousObservedLaw (H := H) R' ≪ homogeneousObservedLaw (H := H) R := by
  let K : Site → Site → ℝ := pairStiffness G α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph G) α κ
  have hK : K = K' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix G α κ)
  change ∀ (R : GibbsQuarticPath P K 0 0 T), R.InitialNoiseIndependent →
    ∀ (R' : GibbsQuarticPath M K (fun _ ↦ u) 0 T),
      homogeneousObservedLaw (H := H) R' ≪ homogeneousObservedLaw (H := H) R
  rw [hK]
  intro R hiR R'
  have h := homogeneous_graph_observed_likelihood_shifted (pairSimpleGraph G)
    hα hκ hu hT R hiR R' hH
  dsimp only at h
  change homogeneousObservedLaw (H := H) R' = (homogeneousObservedLaw (H := H) R).withDensity _ at h
  rw [h]
  exact withDensity_absolutelyContinuous _ _

private theorem native_pair_common_observation {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H) :
    ∀ (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
      (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T),
      R.InitialNoiseIndependent → S.InitialNoiseIndependent →
      homogeneousObservedLaw (H := H) R = homogeneousObservedLaw (H := H) S := by
  let K : Site → Site → ℝ := pairStiffness .rook α κ
  let L : Site → Site → ℝ := pairStiffness .shrikhande α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph .rook) α κ
  let L' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ
  have hK : K = K' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix .rook α κ)
  have hL : L = L' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix .shrikhande α κ)
  change ∀ (R : GibbsQuarticPath P K 0 0 T) (S : GibbsQuarticPath P' L 0 0 T),
    R.InitialNoiseIndependent → S.InitialNoiseIndependent →
    homogeneousObservedLaw (H := H) R = homogeneousObservedLaw (H := H) S
  rw [hK, hL]
  intro R S hiR hiS
  exact native_harmonic_observation_law_eq (pairSimpleGraph .rook) (pairSimpleGraph .shrikhande)
    rfl hα hκ hκ hT R S hiR hiS hH

private theorem window_probability {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
    {K : Matrix Site Site ℝ} {T : ℝ} {v : Site → ℝ} (R : GibbsQuarticPath P K v 0 T)
    {H : ℝ≥0} (hH : 0 < H) :
    IsProbabilityMeasure (homogeneousObservedLaw (H := H) R) := by
  let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
    (Measure.isProbabilityMeasure_map_iff (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr
      hH))).2 inferInstance
  have hm : Measurable (Call34.observe (ι := Site) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- Strict eighth-power lower separation for the actual fixed-window Rook
and Shrikhande scalar observations. The witness is one bounded function of
their literal initial observation, with constants independent of target
realization. This does not assert the exact leading window coefficient. -/
theorem actual_rook_shrikhande_path_hellinger_lower {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ (R' : GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
        (S' : GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T),
      c * u ^ 8 ≤ hierarchySquaredHellinger (homogeneousObservedLaw (H := H) R)
        (homogeneousObservedLaw R') (homogeneousObservedLaw S') := by
  obtain ⟨b, δ, c, hm, hB, hδ, hc, hProbe⟩ := actual_static_fourth_probe hα hκ hT R S hiR hiS hH
  have hc' : 0 < c ^ 2/4 := by positivity
  refine ⟨δ, c ^ 2/4, hδ, hc', ?_⟩
  intro u hu huδ R' S'
  let Q := homogeneousObservedLaw (H := H) R
  let F := homogeneousObservedLaw (H := H) R'
  let G := homogeneousObservedLaw (H := H) S'
  let : IsProbabilityMeasure Q := window_probability R hH
  let : IsProbabilityMeasure F := window_probability R' hH
  let : IsProbabilityMeasure G := window_probability S' hH
  have hF : F ≪ Q := native_pair_observation_ac .rook hα hκ.le hT hu.le hH R hiR R'
  have hG : G ≪ Q := by
    have hQ := native_pair_common_observation hα hκ.le hT hH R S hiR hiS
    change G ≪ homogeneousObservedLaw (H := H) R
    rw [hQ]
    exact native_pair_observation_ac .shrikhande hα hκ.le hT hu.le hH S hiS S'
  let a := b ∘ readInitial H
  have ha : Measurable a := hm.comp (measurable_readInitial H)
  have ha₀ (y : Call34.BrightPath H) : |a y| ≤ 1 := hB (readInitial H y)
  have hL := probe_gap_sq_le_four_hellinger hF hG ha ha₀
  have hf : (∫ y, a y ∂F) = ∫ y, b y ∂actualStaticObservedLaw .rook α κ T u := by
    change (∫ y, b (readInitial H y) ∂F) = _
    have h : F.map (readInitial H) = _ := native_window_initial_law .rook R' hH
    rw [← integral_map (measurable_readInitial H).aemeasurable hm.aestronglyMeasurable, h]
  have hg : (∫ y, a y ∂G) = ∫ y, b y ∂actualStaticObservedLaw .shrikhande α κ T u := by
    change (∫ y, b (readInitial H y) ∂G) = _
    have h : G.map (readInitial H) = _ := native_window_initial_law .shrikhande S' hH
    rw [← integral_map (measurable_readInitial H).aemeasurable hm.aestronglyMeasurable, h]
  have hE : c * u ^ 4 ≤ (∫ y, a y ∂F)-(∫ y, a y ∂G) := by
    rw [hf, hg]
    exact hProbe u hu huδ
  have hSq := (pow_le_pow_left₀ (by positivity : 0 ≤ c * u ^ 4) hE 2).trans hL
  change (c ^ 2/4) * u ^ 8 ≤ hierarchySquaredHellinger Q F G
  rw [mul_pow, ← pow_mul, show (4 * 2 : ℕ) = 8 by decide] at hSq
  nlinarith only [hSq]

end C173.RookPath
