/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyNormalizedJet

/-! # C173 Theorem4 Headline -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace C173.Hierarchy
open Pathwise RootDensity Call04

variable {U V Ω Ω' X X' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Nonempty U] [Nonempty V] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'} {M : Measure X} {M' : Measure X'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure M]
    [IsProbabilityMeasure M']

/-- Theorem 4 on one fixed graph pair and one fixed positive observation window,
extended to allow zero spring coupling.
The two observed Radon–Nikodym derivatives have the same finite normalized
approximation through order `w+1`, with strong right remainders of order
`w+2`. The squared Hellinger integral uses the unhalved convention. -/
theorem native_regular_hierarchy_theorem4_joint {w : ℕ} (hw : 2 ≤ w)
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd' : G'.IsRegularOfDegree d)
    (hSize : Fintype.card U = Fintype.card V) (ha : Agree G.Adj G'.Adj w)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    let Q := homogeneousObservedLaw (H := H) R
    let J := normalizedObservedPolynomial (H := H) R (w + 1)
    Q = homogeneousObservedLaw S ∧
      J = normalizedObservedPolynomial S (w + 1) ∧
      ∃ δ A B E C : ℝ, 0 < δ ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ E ∧ 0 ≤ C ∧
        ∀ u : ℝ, 0 < u → u ≤ δ →
          ∀ (R' : GibbsQuarticPath M (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
            (S' : GibbsQuarticPath M' (harmonicGraphMatrix G' α κ) (fun _ ↦ u) 0 T),
          let Q₁ := homogeneousObservedLaw (H := H) R'
          let Q₂ := homogeneousObservedLaw (H := H) S'
          let f := fun y ↦ (Q₁.rnDeriv Q y).toReal
          let g := fun y ↦ (Q₂.rnDeriv Q y).toReal
          (MemLp (fun y ↦ f y - J u y) 2 Q ∧ lpNorm (fun y ↦ f y - J u y) 2 Q ≤ A * u ^ (w + 2)) ∧
          (MemLp (fun y ↦ g y - J u y) 2 Q ∧ lpNorm (fun y ↦ g y - J u y) 2 Q ≤ B * u ^ (w + 2)) ∧
          (MemLp (fun y ↦ f y - g y) 2 Q ∧ lpNorm (fun y ↦ f y - g y) 2 Q ≤ E * u ^ (w + 2)) ∧
          (∫ y, (Real.sqrt (f y) - Real.sqrt (g y)) ^ 2 ∂Q) ≤ C * u ^ (2 * w + 4) := by
  dsimp only
  have hQ : homogeneousObservedLaw (H := H) R = homogeneousObservedLaw S :=
    native_harmonic_observation_law_eq G G' hSize hα hκ hκ hT R S hiR hiS hH
  have hJ : normalizedObservedPolynomial (H := H) R (w + 1) =
      normalizedObservedPolynomial S (w + 1) :=
    funext (native_regular_hierarchy_normalized_jet_equal hw G G' hd hd' hSize ha
      hα hκ hT R S hiR hiS hH)
  obtain ⟨δR, A, hδR, hA, hR⟩ := native_normalized_polynomial_error (M := M)
    G hα hκ hT R hiR hH (w + 1)
  obtain ⟨δS, B, hδS, hB, hS⟩ := native_normalized_polynomial_error (M := M')
    G' hα hκ hT S hiS hH (w + 1)
  obtain ⟨δH, C, E, hδH, hC, hE, hRate⟩ := native_regular_hierarchy_theorem4 (M := M) (M' := M')
    hw G G' hd hd' hSize ha hα hκ hT R S hiR hiS hH
  refine ⟨hQ, hJ, min δR (min δS δH), A, B, E, C,
    lt_min hδR (lt_min hδS hδH), hA, hB, hE, hC, ?_⟩
  intro u hu huδ R' S'
  have huR := huδ.trans (min_le_left _ _)
  have huInner := huδ.trans (min_le_right _ _)
  have huS := huInner.trans (min_le_left _ _)
  have huH := huInner.trans (min_le_right _ _)
  have hLeft := hR u hu huR R'
  have hRight := hS u hu huS S'
  have hRates := hRate u hu huH R' S'
  dsimp only at hLeft hRight hRates ⊢
  rw [← hQ, ← hJ] at hRight
  exact ⟨hLeft, hRight, hRates.1, hRates.2⟩

end C173.Hierarchy
