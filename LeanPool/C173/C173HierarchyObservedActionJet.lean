/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HierarchyHarmonicActionJet
public import LeanPool.C173.C173NativeHarmonicPathKernel
public import LeanPool.C173.C173ObservedActionContraction

/-! # Projecting the actual homogeneous path Taylor expansion -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C173

open Pathwise RootDensity

noncomputable section

variable {Ω : Type*} {ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {P : Measure Ω}

/-- The unnormalized exponential-action Taylor error has the same one-sided
order after averaging over the actual shifted-dark observation kernel. -/
theorem hierarchy_harmonic_observed_action_jet_error [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (m p : ℕ) (hp : p ≠ 0) :
    let X := path.stateSegment H
    let Q := P.map X
    let D := P.map (Call34.darkProject ∘ X)
    let A := fun x : StatePath ι H ↦ physicalActionA (harmonicGraphMatrix G α κ) T H
      (extendPath H.coe_nonneg x)
    let B := fun x : StatePath ι H ↦ physicalActionB T H (extendPath H.coe_nonneg x)
    ∃ E : ℝ≥0∞, E < ∞ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      eLpNorm (fun y ↦ (∫ x, Real.exp (-u * A x-u ^ 2 * B x) ∂Call34.shiftedDarkKernel D y) -
        ∫ x, physicalActionJet m (A x) (B x) u ∂Call34.shiftedDarkKernel D y) p (Q.map
          Call34.observe) ≤
          ENNReal.ofReal (u ^ (m + 1)) * E := by
  dsimp only
  let X := path.stateSegment H
  let Q := P.map X
  let obs := Call34.observe (ι := ι) (H := (H : ℝ))
  let D := P.map (Call34.darkProject ∘ X)
  let A := fun x : StatePath ι H ↦ physicalActionA (harmonicGraphMatrix G α κ) T H
    (extendPath H.coe_nonneg x)
  let B := fun x : StatePath ι H ↦ physicalActionB T H (extendPath H.coe_nonneg x)
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon (H : ℝ)) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  have hObs : Measurable obs := (ContinuousMap.continuous_postcomp _).measurable
  have hX := path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hp₁ : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hKernel : condDistrib id obs Q =ᵐ[Q.map obs] Call34.shiftedDarkKernel D :=
    harmonic_graph_native_conditional_kernel G hα hκ hT path hind hH
  obtain ⟨E, hE, hJet⟩ := hierarchy_harmonic_action_jet_error G hα hκ hT path hind hH m p hp
  refine ⟨E, hE, ?_⟩
  intro u hu hU
  obtain ⟨hF, hJ, hErr⟩ := hJet u hu hU
  let F := fun x : StatePath ι H ↦ Real.exp (-u * A x-u ^ 2 * B x)
  let J := fun x : StatePath ι H ↦ physicalActionJet m (A x) (B x) u
  have hBound := (condDistrib_integral_sub_eLpNorm_le hObs
    (hF.integrable hp₁) (hJ.integrable hp₁) hp₁).trans hErr
  have heq : (fun y ↦ (∫ x, F x ∂Call34.shiftedDarkKernel D y) -
      ∫ x, J x ∂Call34.shiftedDarkKernel D y) =ᵐ[Q.map obs]
    fun y ↦ (∫ x, F x ∂condDistrib id obs Q y) - ∫ x, J x ∂condDistrib id obs Q y := by
    filter_upwards [hKernel] with y hy
    rw [hy]
  exact (eLpNorm_congr_ae heq).le.trans hBound

end
end C173
