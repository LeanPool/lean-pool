/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyObservedLikelihood
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Strong contrast after exact finite-window Wick and clock cancellation -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace C173.Hierarchy
open Pathwise Call04 RootDensity

variable {U V Ω Ω' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [Nonempty U] [Nonempty V]

/-- The actual two conditional exponential actions agree up to a uniform
strong remainder of order w+2 on the common native harmonic readout. -/
theorem native_regular_hierarchy_observedWeight_contrast {w : ℕ} (hw : 2 ≤ w)
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd' : G'.IsRegularOfDegree d)
    (hSize : Fintype.card U = Fintype.card V) (ha : Agree G.Adj G'.Adj w)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (p : ℕ) (hp : p ≠ 0) :
    ∃ E : ℝ≥0∞, E < ⊤ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      eLpNorm (homogeneousObservedWeight (H := H) R u - homogeneousObservedWeight (H := H) S u) p
        (homogeneousObservedLaw (H := H) R) ≤ ENNReal.ofReal (u ^ (w + 2)) * E := by
  let Q := homogeneousObservedLaw (H := H) R
  have hQ : Q = homogeneousObservedLaw (H := H) S :=
    native_harmonic_observation_law_eq G G' hSize hα hκ hκ hT R S hiR hiS hH
  obtain ⟨E, hE, he⟩ := hierarchy_harmonic_observed_action_jet_error
    G hα hκ hT R hiR hH (w + 1) p hp
  obtain ⟨F, hF, hf⟩ := hierarchy_harmonic_observed_action_jet_error
    G' hα hκ hT S hiS hH (w + 1) p hp
  refine ⟨E + F, ENNReal.add_lt_top.mpr ⟨hE, hF⟩, ?_⟩
  intro u hu hU
  let j (y : Call34.BrightPath H) := ∫ x, physicalActionJet (w + 1)
    (physicalActionA (harmonicGraphMatrix G α κ) T H (extendPath H.coe_nonneg x))
    (physicalActionB T H (extendPath H.coe_nonneg x)) u
    ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  let j' (y : Call34.BrightPath H) := ∫ x, physicalActionJet (w + 1)
    (physicalActionA (harmonicGraphMatrix G' α κ) T H (extendPath H.coe_nonneg x))
    (physicalActionB T H (extendPath H.coe_nonneg x)) u
    ∂Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y
  have hs : j = j' := funext (fun y ↦
    native_regular_hierarchy_observed_jet_cancel hw G G' hd hd' hSize ha hα hκ hT R S hiR
      hiS hH y u)
  have h₁ : eLpNorm (homogeneousObservedWeight R u-j) p Q ≤ _ := he u hu hU
  have h₂ : eLpNorm (homogeneousObservedWeight S u-j') p
      (homogeneousObservedLaw (H := H) S) ≤ _ := hf u hu hU
  rw [← hs, ← hQ] at h₂
  have hSub : (homogeneousObservedWeight R u-j)-(homogeneousObservedWeight S u-j) =
      homogeneousObservedWeight R u-homogeneousObservedWeight S u := by
    abel
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  rw [← hSub]
  exact (eLpNorm_sub_le hp1).trans ((add_le_add h₁ h₂).trans_eq (mul_add _ _ _).symm)

end C173.Hierarchy
