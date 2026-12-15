/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookPathDensityEstimates
public import LeanPool.C173.C173RookThreeNormalized

/-! # Native pair-specific fixed-window upper bound -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace C173.RookPath
open Pathwise Hierarchy
open Call38 (pairStiffness)

variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']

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

end C173.RookPath
