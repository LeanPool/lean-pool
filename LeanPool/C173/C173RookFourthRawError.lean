/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookFourthRaw
import Mathlib.Tactic.Linarith

/-! # Genuine order-five error for the native raw path contrast -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (harmonicGraphMatrix)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The exact common native harmonic law for the original graph witnesses. -/
theorem coefficient_common_reference {α κ T : ℝ}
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

private theorem graph_weight_bounds (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H) (m : ℕ) :
    ∀ (R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T), R.InitialNoiseIndependent →
      ∃ a e : ℝ≥0∞, a < ⊤ ∧ e < ⊤ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        let Q := homogeneousObservedLaw (H := H) R
        let f := homogeneousObservedWeight (H := H) R u
        let j := observedActionPolynomial (H := H) R m u
        eLpNorm (f-1) 2 Q ≤ ENNReal.ofReal u * a ∧
        eLpNorm (f-j) 2 Q ≤ ENNReal.ofReal (u ^ (m + 1)) * e := by
  let K : Site → Site → ℝ := pairStiffness G α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph G) α κ
  have hK : K = K' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix G α κ)
  change ∀ (R : GibbsQuarticPath P K 0 0 T), R.InitialNoiseIndependent →
      ∃ a e : ℝ≥0∞, a < ⊤ ∧ e < ⊤ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        let Q := homogeneousObservedLaw (H := H) R
        let f := homogeneousObservedWeight (H := H) R u
        let j := observedActionPolynomial (H := H) R m u
        eLpNorm (f-1) 2 Q ≤ ENNReal.ofReal u * a ∧
        eLpNorm (f-j) 2 Q ≤ ENNReal.ofReal (u ^ (m + 1)) * e
  rw [hK]
  intro R hiR
  obtain ⟨a, ha, hNear⟩ := native_observedWeight_near_one (pairSimpleGraph G) hα hκ hT R hiR
    hH 2 (by decide)
  obtain ⟨e, he, hJet⟩ := hierarchy_harmonic_observed_action_jet_error (pairSimpleGraph G)
    hα hκ hT R hiR hH m 2 (by decide)
  exact ⟨a, e, ha, he, fun u hu hU ↦ ⟨hNear u hu hU, hJet u hu hU⟩⟩

private theorem real_bound {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} {f : Y → ℝ}
    {A : ℝ≥0∞} (hA : A < ⊤) {v : ℝ} (hv : 0 ≤ v)
    (hh : eLpNorm f 2 Q ≤ ENNReal.ofReal v * A) :
    MemLp f 2 Q ∧ lpNorm f 2 Q ≤ v * A.toReal := by
  have hTop : ENNReal.ofReal v * A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA
  refine ⟨(memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)).2 (hh.trans_lt hTop), ?_⟩
  rw [← toReal_eLpNorm]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hv] using ENNReal.toReal_mono hTop.ne hh

/-- The literal raw coefficient is square-integrable; the actual two
conditional exponential actions have the stated fourth contrast with
order-five errors. Both individual first-order estimates use the same
fixed harmonic path reference. -/
theorem native_pair_fourth_raw_error
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    let Q := homogeneousObservedLaw (H := H) R
    let q := observedFourthPure (H := H) R - observedFourthPure (H := H) S
    MemLp q 2 Q ∧ ∃ a e : ℝ, 0 ≤ a ∧ 0 ≤ e ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      let f := homogeneousObservedWeight (H := H) R u
      let g := homogeneousObservedWeight (H := H) S u
      (MemLp f 2 Q ∧ lpNorm (f-1) 2 Q ≤ a * u) ∧
      (MemLp g 2 Q ∧ lpNorm (g-1) 2 Q ≤ a * u) ∧
      lpNorm (f-g-u ^ 4 • q) 2 Q ≤ e * u ^ 5 := by
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let q := observedFourthPure (H := H) R - observedFourthPure (H := H) S
  let f := fun u ↦ homogeneousObservedWeight (H := H) R u
  let g := fun u ↦ homogeneousObservedWeight (H := H) S u
  let j := fun u ↦ observedActionPolynomial (H := H) R 4 u
  let k := fun u ↦ observedActionPolynomial (H := H) S 4 u
  have hQ : Q = homogeneousObservedLaw (H := H) S := coefficient_common_reference hα hκ hT
    hH R S hiR hiS
  let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
    (Measure.isProbabilityMeasure_map_iff (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr
      hH))).2 inferInstance
  have hm : Measurable (Call34.observe (ι := Site) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    inferInstance
  obtain ⟨a₁, e₁, ha₁, he₁, hR⟩ := graph_weight_bounds .rook hα hκ hT hH 4 R hiR
  obtain ⟨a₂, e₂, ha₂, he₂, hS⟩ := graph_weight_bounds .shrikhande hα hκ hT hH 4 S hiS
  let a := max a₁.toReal a₂.toReal
  let e := e₁.toReal + e₂.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  have he : 0 ≤ e := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hOne : MemLp (1 : Call34.BrightPath H → ℝ) 2 Q := memLp_const 1
  have hBounds (u : ℝ) (hu : 0 ≤ u) (hU : u ≤ 1) :
      (MemLp (f u) 2 Q ∧ lpNorm (f u-1) 2 Q ≤ a * u) ∧
      (MemLp (g u) 2 Q ∧ lpNorm (g u-1) 2 Q ≤ a * u) ∧
      (MemLp (f u-j u) 2 Q ∧ lpNorm (f u-j u) 2 Q ≤ e₁.toReal * u ^ 5) ∧
      (MemLp (g u-k u) 2 Q ∧ lpNorm (g u-k u) 2 Q ≤ e₂.toReal * u ^ 5) := by
    have hr₁ : eLpNorm (f u-1) 2 Q ≤ ENNReal.ofReal u * a₁ := (hR u hu hU).1
    have hs₁ : eLpNorm (g u-1) 2 Q ≤ ENNReal.ofReal u * a₂ := by rw [hQ]; exact (hS u hu hU).1
    have hr₄ : eLpNorm (f u-j u) 2 Q ≤ ENNReal.ofReal (u ^ 5) * e₁ := (hR u hu hU).2
    have hs₄ : eLpNorm (g u-k u) 2 Q ≤ ENNReal.ofReal (u ^ 5) * e₂ := by
      rw [hQ]
      exact (hS u hu hU).2
    obtain ⟨hr, hrN⟩ := real_bound ha₁ hu hr₁
    obtain ⟨hs, hsN⟩ := real_bound ha₂ hu hs₁
    have hfM : MemLp (f u) 2 Q := by simpa only [sub_add_cancel] using hr.add hOne
    have hgM : MemLp (g u) 2 Q := by simpa only [sub_add_cancel] using hs.add hOne
    have hfr : lpNorm (f u-1) 2 Q ≤ a * u := hrN.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (le_max_left a₁.toReal a₂.toReal) hu)
    have hgr : lpNorm (g u-1) 2 Q ≤ a * u := hsN.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (le_max_right a₁.toReal a₂.toReal) hu)
    exact ⟨⟨hfM, hfr⟩, ⟨hgM, hgr⟩,
      by simpa only [mul_comm] using real_bound he₁ (pow_nonneg hu 5) hr₄,
      by simpa only [mul_comm] using real_bound he₂ (pow_nonneg hu 5) hs₄⟩
  have hPoly (u : ℝ) : j u-k u = u ^ 4 • q := by
    funext y
    change j u y-k u y = u ^ 4 * (observedFourthPure R y-observedFourthPure S y)
    exact native_pair_fourth_raw_polynomial hα hκ hT R S hiR hiS hH u y
  have hqM : MemLp q 2 Q := by
    obtain ⟨hf, hg, hj, hk⟩ := hBounds 1 zero_le_one le_rfl
    have hhj : MemLp (j 1) 2 Q := by simpa only [sub_sub_cancel] using hf.1.sub hj.1
    have hhk : MemLp (k 1) 2 Q := by simpa only [sub_sub_cancel] using hg.1.sub hk.1
    have hx := hhj.sub hhk
    rw [hPoly, one_pow, one_smul] at hx
    exact hx
  refine ⟨hqM, a, e, ha, he, ?_⟩
  intro u hu hU
  obtain ⟨hf, hg, hj, hk⟩ := hBounds u hu hU
  refine ⟨hf, hg, ?_⟩
  have hh : f u-g u-u ^ 4 • q = (f u-j u)-(g u-k u) := by rw [← hPoly]; abel
  change lpNorm (f u-g u-u ^ 4 • q) 2 Q ≤ e * u ^ 5
  rw [hh]
  apply (lpNorm_sub_le hj.1 (by norm_num)).trans
  simpa only [e, add_mul] using add_le_add hj.2 hk.2

end C173.RookPath
