/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookThreeNormalized
import Mathlib.Tactic.Linarith

/-! # Native pair-specific sharp fixed-window order -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (harmonicGraphMatrix)

variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']

private theorem harmonic_path_probability {K : Matrix Site Site ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) {H : ℝ≥0} (hH : 0 < H) :
    IsProbabilityMeasure (homogeneousObservedLaw (H := H) R) := by
  let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
    (Measure.isProbabilityMeasure_map_iff (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr
      hH))).2 inferInstance
  have hm : Measurable (Call34.observe (ι := Site) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

private theorem harmonic_path_rn_near_one (G : SimpleGraph Site) [DecidableRel G.Adj]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hiR : R.InitialNoiseIndependent)
    (p : ℕ) (hp : p ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ R' : GibbsQuarticPath M (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T,
      let Q := homogeneousObservedLaw (H := H) R
      let Q' := homogeneousObservedLaw (H := H) R'
      eLpNorm (fun y ↦ (Q'.rnDeriv Q y).toReal-1) p Q ≤ ENNReal.ofReal (C * u) := by
  obtain ⟨A, hA, hE⟩ := native_observedWeight_near_one G hα hκ hT R hiR hH p hp
  let a := A.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  let δ := min 1 (2 * (a + 1))⁻¹
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, 4 * a, hδ, by positivity, ?_⟩
  intro u hu hU R'
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let Q' := homogeneousObservedLaw (H := H) R'
  let : IsProbabilityMeasure Q := harmonic_path_probability R hH
  let f := homogeneousObservedWeight (H := H) R u
  have hp₁ : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hu₁ : u ≤ 1 := hU.trans (min_le_left _ _)
  have he : eLpNorm (f-1) p Q ≤ ENNReal.ofReal u * A := hE u hu.le hu₁
  have hfin : ENNReal.ofReal u * A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA
  have heM : MemLp (f-1) p Q := memLp_iff.2 (he.trans_lt hfin)
  have hOne : MemLp (1 : Call34.BrightPath H → ℝ) p Q := memLp_const 1
  have hf : MemLp f p Q := by simpa only [sub_add_cancel] using heM.add hOne
  have heN : lpNorm (f-1) p Q ≤ a * u := by
    rw [← toReal_eLpNorm]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le, a, mul_comm] using
      ENNReal.toReal_mono hfin.ne he
  have hsmall : a * u ≤ 1/2 := by
    have hh := hU.trans (min_le_right (1 : ℝ) (2 * (a + 1))⁻¹)
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * (a + 1))] at hh
    nlinarith only [hh, hu.le]
  let F := ∫ y, f y ∂Q
  let r (y : Call34.BrightPath H) := f y/F
  obtain ⟨_, hr, hrN⟩ := normalize_near_one hp₁ (by simp) hf heN hsmall
  obtain ⟨hF, hL⟩ := native_homogeneous_observed_quotient G hα hκ hT hu.le R hiR R' hH
    (hf.integrable hp₁)
  obtain ⟨hfMeas, hfNonneg⟩ := homogeneous_observedWeight_measurable_nonneg (H := H) R u
  have hLaw : Q' = Q.withDensity (ENNReal.ofReal ∘ r) := hL
  have hm : Measurable (ENNReal.ofReal ∘ r) := ENNReal.measurable_ofReal.comp (hfMeas.div_const _)
  have hAe : (fun y ↦ (Q'.rnDeriv Q y).toReal-1) =ᵐ[Q] (r-1) := by
    rw [hLaw]
    filter_upwards [Measure.rnDeriv_withDensity_left (μ := Q) (ν := Q)
      hm.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
        Measure.rnDeriv_self Q] with y hy hY
    rw [hy, hY, mul_one]
    change (ENNReal.ofReal (f y/F)).toReal-1 = f y/F-1
    rw [ENNReal.toReal_ofReal (div_nonneg (hfNonneg y) hF.le)]
  rw [eLpNorm_congr_ae hAe, ← ofReal_lpNorm (hr.sub hOne)]
  apply ENNReal.ofReal_le_ofReal
  change lpNorm (fun y ↦ r y-1) p Q ≤ 4 * a * u
  simpa only [mul_assoc] using hrN

private theorem pair_path_rn_near_one (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (p : ℕ) (hp : p ≠ 0) :
    ∀ R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T, R.InitialNoiseIndependent →
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
        ∀ R' : GibbsQuarticPath M (pairStiffness G α κ) (fun _ ↦ u) 0 T,
        let Q := homogeneousObservedLaw (H := H) R
        let Q' := homogeneousObservedLaw (H := H) R'
        eLpNorm (fun y ↦ (Q'.rnDeriv Q y).toReal-1) p Q ≤ ENNReal.ofReal (C * u) := by
  let K : Site → Site → ℝ := pairStiffness G α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph G) α κ
  have hK : K = K' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix G α κ)
  change ∀ R : GibbsQuarticPath P K 0 0 T, R.InitialNoiseIndependent →
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
        ∀ R' : GibbsQuarticPath M K (fun _ ↦ u) 0 T,
        let Q := homogeneousObservedLaw (H := H) R
        let Q' := homogeneousObservedLaw (H := H) R'
        eLpNorm (fun y ↦ (Q'.rnDeriv Q y).toReal-1) p Q ≤ ENNReal.ofReal (C * u)
  rw [hK]
  intro R hiR
  exact harmonic_path_rn_near_one (pairSimpleGraph G) hα hκ hT hH R hiR p hp

/-- Pair-specific matching native upper bound, with no general treewidth
agreement premise. The lower-order cancellation is on the original
positive window, not only at the initial observation. -/
theorem actual_rook_shrikhande_path_hellinger_upper {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ (R' : GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
        (S' : GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T),
      hierarchySquaredHellinger (homogeneousObservedLaw (H := H) R)
        (homogeneousObservedLaw R') (homogeneousObservedLaw S') ≤ C * u ^ 8 := by
  obtain ⟨_, δ, A, B, hδ, hA, hB, hAB⟩ := native_pair_three_normalized_jet (M := M) (M' := M')
    hα hκ hT R S hiR hiS hH
  obtain ⟨ε, C, hε, hC, hClose⟩ := pair_path_rn_near_one (M := M)
    .rook hα hκ hT hH 8 (by decide) R hiR
  refine ⟨min δ ε, 4 * (A + B) ^ 2 + (2 * C) ^ 8, lt_min hδ hε, by positivity, ?_⟩
  intro u hu hU R' S'
  let Q := homogeneousObservedLaw (H := H) R
  let Q₁ := homogeneousObservedLaw (H := H) R'
  let Q₂ := homogeneousObservedLaw (H := H) S'
  let : IsProbabilityMeasure Q := harmonic_path_probability R hH
  let r (y : Call34.BrightPath H) := (Q₁.rnDeriv Q y).toReal
  let s (y : Call34.BrightPath H) := (Q₂.rnDeriv Q y).toReal
  let j := normalizedObservedPolynomial (H := H) R 3 u
  obtain ⟨⟨hR, hRN⟩, ⟨hS, hSN⟩⟩ := hAB u hu (hU.trans (min_le_left _ _)) R' S'
  change MemLp (r-j) 2 Q at hR
  change MemLp (s-j) 2 Q at hS
  have hD : r-j-(s-j) = r-s := by abel
  have hRS : MemLp (r-s) 2 Q := hD ▸ hR.sub hS
  have hN : lpNorm (r-s) 2 Q ≤ (A + B) * u ^ 4 := by
    rw [← hD]
    apply (lpNorm_sub_le hR (by norm_num)).trans
    have hR' : lpNorm (r-j) 2 Q ≤ A * u ^ 4 := hRN
    have hS' : lpNorm (s-j) 2 Q ≤ B * u ^ 4 := hSN
    simpa only [add_mul] using add_le_add hR' hS'
  have hr : Measurable r := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hs : Measurable s := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have h₁ : eLpNorm (r-1) (8 : ℝ≥0∞) Q ≤ ENNReal.ofReal (C * u) :=
    hClose u hu (hU.trans (min_le_right _ _)) R'
  have hRoot := finite_hierarchy_hellinger_bound hr hs
    (fun _ ↦ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩)
      hRS (p := 8) (by decide) (mul_nonneg hC hu.le) h₁
  change (∫ y, (Real.sqrt (r y)-Real.sqrt (s y)) ^ 2 ∂Q) ≤ _
  calc
    _ ≤ 4 * (lpNorm (r-s) 2 Q) ^ 2 + (2 * (C * u)) ^ 8 := hRoot
    _ ≤ 4 * ((A + B) * u ^ 4) ^ 2 + (2 * (C * u)) ^ 8 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hN 2) (by
        norm_num : (0 : ℝ)≤4)) le_rfl
    _ = _ := by ring

/-- Actual two-sided order in the fixed-window experiment, keeping the
initial probe lower and the positive-time Wick/strong-jet upper distinct. -/
theorem actual_rook_shrikhande_path_hellinger_sharp_order {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ (R' : GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
        (S' : GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T),
      let K := hierarchySquaredHellinger (homogeneousObservedLaw (H := H) R)
        (homogeneousObservedLaw R') (homogeneousObservedLaw S')
      c * u ^ 8 ≤ K ∧ K ≤ C * u ^ 8 := by
  obtain ⟨δ, c, hδ, hc, hLower⟩ := actual_rook_shrikhande_path_hellinger_lower (M := M) (M' := M')
    hα hκ hT R S hiR hiS hH
  obtain ⟨ε, C, hε, hC, hUpper⟩ := actual_rook_shrikhande_path_hellinger_upper (M := M) (M' := M')
    hα hκ.le hT R S hiR hiS hH
  exact ⟨min δ ε, c, C, lt_min hδ hε, hc, hC, fun u hu hU R' S' ↦
    ⟨hLower u hu (hU.trans (min_le_left _ _)) R' S', hUpper u hu (hU.trans (min_le_right _
      _)) R' S'⟩⟩

end C173.RookPath
