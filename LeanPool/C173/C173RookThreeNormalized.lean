/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookThreeCenterJet
public import LeanPool.C173.C173RookPathLower
import Mathlib.Tactic.Linarith

/-! # The identical normalized degree-three approximation on the original pair -/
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

private theorem original_common_reference {α κ T : ℝ}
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

private theorem original_normalized_error (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H) (m : ℕ) :
    ∀ (R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T), R.InitialNoiseIndependent →
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
        ∀ (target : GibbsQuarticPath M (pairStiffness G α κ) (fun _ ↦ u) 0 T),
        let Q := homogeneousObservedLaw (H := H) R
        let Q' := homogeneousObservedLaw (H := H) target
        let F := fun y ↦ (Q'.rnDeriv Q y).toReal - normalizedObservedPolynomial (H := H) R m u y
        MemLp F 2 Q ∧ lpNorm F 2 Q ≤ C * u ^ (m + 1) := by
  let K : Site → Site → ℝ := pairStiffness G α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph G) α κ
  have hK : K = K' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix G α κ)
  change ∀ (R : GibbsQuarticPath P K 0 0 T), R.InitialNoiseIndependent →
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
        ∀ (target : GibbsQuarticPath M K (fun _ ↦ u) 0 T),
        let Q := homogeneousObservedLaw (H := H) R
        let Q' := homogeneousObservedLaw (H := H) target
        let F := fun y ↦ (Q'.rnDeriv Q y).toReal - normalizedObservedPolynomial (H := H) R m u y
        MemLp F 2 Q ∧ lpNorm F 2 Q ≤ C * u ^ (m + 1)
  rw [hK]
  intro R hiR
  exact native_normalized_polynomial_error (pairSimpleGraph G) hα hκ hT R hiR hH m

/-- On the same actual harmonic path reference, the two native path laws
have one finite normalized approximant with order-four strong remainders.
This is the original path lower-jet cancellation through order three. -/
theorem native_pair_three_normalized_jet
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    (∀ u : ℝ, normalizedObservedPolynomial (H := H) R 3 u = normalizedObservedPolynomial S 3 u) ∧
    ∃ δ A B : ℝ, 0 < δ ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ u : ℝ, 0 < u → u ≤ δ →
        ∀ (R' : GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
          (S' : GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T),
        let Q := homogeneousObservedLaw (H := H) R
        let Q₁ := homogeneousObservedLaw (H := H) R'
        let Q₂ := homogeneousObservedLaw (H := H) S'
        let J := normalizedObservedPolynomial (H := H) R 3 u
        let e₁ := fun y ↦ (Q₁.rnDeriv Q y).toReal - J y
        let e₂ := fun y ↦ (Q₂.rnDeriv Q y).toReal - J y
        (MemLp e₁ 2 Q ∧ lpNorm e₁ 2 Q ≤ A * u ^ 4) ∧
        (MemLp e₂ 2 Q ∧ lpNorm e₂ 2 Q ≤ B * u ^ 4) := by
  have hQ := original_common_reference hα hκ hT hH R S hiR hiS
  have hj (u : ℝ) : normalizedObservedPolynomial (H := H) R 3 u =
    normalizedObservedPolynomial S 3 u := by
    unfold normalizedObservedPolynomial
    rw [hQ, native_pair_three_observed_jet_cancel hα hκ hT R S hiR hiS hH u]
  refine ⟨hj, ?_⟩
  obtain ⟨δ, A, hδ, hA, hRA⟩ := original_normalized_error (M := M) .rook hα hκ hT hH 3 R hiR
  obtain ⟨ε, B, hε, hB, hSB⟩ := original_normalized_error (M := M') .shrikhande hα hκ hT hH 3 S hiS
  refine ⟨min δ ε, A, B, lt_min hδ hε, hA, hB, ?_⟩
  intro u hu hU R' S'
  dsimp only
  refine ⟨hRA u hu (hU.trans (min_le_left _ _)) R', ?_⟩
  rw [hQ, hj u]
  exact hSB u hu (hU.trans (min_le_right _ _)) S'

end C173.RookPath
