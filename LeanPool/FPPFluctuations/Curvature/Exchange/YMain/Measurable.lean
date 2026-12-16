/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Measurability of a channel-list entry's success for fixed approaching walks. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private instance yMain_countable_cls : Countable Cls :=
  Function.Injective.countable (f := fun J : Cls => match J with | .A => false | .B => true)
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- Full walks are countable, so simultaneous success can be recorded by a countable union
over fixed pairs of approaching witnesses. -/
theorem yMain_fullWalk_countable (L m : ℕ) : Countable (FullWalk L m) := by
  let code (W : FullWalk L m) :
      Σ y₀ : ℤ, Σ y₁ : ℤ, (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L m y₁) :=
    ⟨W.y₀, W.y₁, W.walk⟩
  apply Function.Injective.countable (f := code)
  rintro ⟨y₀, y₁, p, hp⟩ ⟨z₀, z₁, q, hq⟩ h
  change code ⟨y₀, y₁, p, hp⟩ = code ⟨z₀, z₁, q, hq⟩ at h
  dsimp only [code] at h
  cases h
  rfl

private theorem yMain_measurable_kernelCost (μ : PtNorm 1) (t : ℝ) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) : Measurable (fun ω : Config 1 => kernelCost μ t ω p) :=
  (CurvatureVariance.Infra.FPP.measurable_walkCost p).coe_nnreal_real.sub_const _

/-- The suffix offsets of fixed walks are measurable in the input sample. -/
theorem yMain_measurable_witZ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (o : Site)
    (π : Cls → FullWalk L pr.m) (J : Cls) (c : ℤ) :
    Measurable (fun ω : RSample => witZ μ t L pr o ω π J c) := by
  have hs (W : FullWalk L pr.m) (i : ℤ) :
      Measurable (fun ω : RSample => witSuffix μ t L pr (primaryField ω) W i) :=
    ((yMain_measurable_kernelCost μ t _).comp measurable_primaryField).sub_const _
  exact (hs (π J) c).sub (hs (π .A) o.1)

/-- The prefix offsets of fixed walks are measurable in the input sample. -/
theorem yMain_measurable_witX (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (o : Site)
    (π : Cls → FullWalk L pr.m) (J : Cls) (c : ℤ) :
    Measurable (fun ω : RSample => witX μ t L pr o ω π J c) := by
  have hp : Measurable (fun ω : RSample => witPrefix μ t L pr J (primaryField ω) (π J) c) :=
    measurable_const.add ((yMain_measurable_kernelCost μ t _).comp measurable_primaryField)
  have hc : Measurable (fun ω : RSample => witC0 μ t L pr o ω π) :=
    ((yMain_measurable_kernelCost μ t _).comp measurable_primaryField).sub_const _
  exact (hp.sub ((measurable_levelMin μ t L pr J).comp measurable_primaryField).ereal_toReal).add hc

/-- The approach inequalities for fixed walks define a measurable event. -/
theorem yMain_measurable_approach (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site)
    (ρQ ρW : ℝ) (π : Cls → FullWalk L pr.m) :
    MeasurableSet {ω : RSample | IsApproachWitness μ t L d pr o ρQ ρW ω π} := by
  unfold IsApproachWitness
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun J => ?_).inter (MeasurableSet.const _)
  rw [Set.ofPred_and]
  refine (measurableSet_le ?_ ?_).inter (MeasurableSet.const _)
  · exact (((measurable_arrival μ t L pr J 0 (π J).y₀).comp measurable_primaryField).add
      ((yMain_measurable_kernelCost μ t _).comp measurable_primaryField).coe_real_ereal).add_const _
  · exact ((measurable_levelMin μ t L pr J).comp measurable_primaryField).add_const _

/-- For fixed curves and box sites, channel success is measurable in the changed environment
and the real-valued offsets. -/
theorem yMain_measurable_prescribes {X : Type*} [MeasurableSpace X]
    (μ : PtNorm 1) (t r α S H ε : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ)
    {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → X → ℝ) (box : Set (Vertex 1))
    (ω : X → Config 1) (hb : ∀ l, Measurable (b l)) (hω : Measurable ω) :
    MeasurableSet {z | ChannelPrescribes μ t r α S H ε L i₀ ℓ y₀ f (fun l => b l z) box (ω z)} := by
  have hcost {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
      Measurable fun z => reducedCost μ t (deriv (slopeCost μ) t) (ω z) p / scaleR μ r t :=
    (((CurvatureVariance.Infra.FPP.measurable_walkCost p).coe_nnreal_real.sub_const _).comp
      hω).div_const _
  unfold ChannelPrescribes
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun l => ?_).inter (MeasurableSet.iInter fun u => ?_)
  · rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun p => ?_
    rw [Set.ofPred_and, Set.ofPred_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_le (hcost p) ((measurable_const.add (hb l)).add_const _)))
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun v => ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun p => ?_
    by_cases h : IsLayeredWalk L i₀ (i₀ + ℓ) p ∧ VisitsBox L box p
    · simp only [h.1, h.2, true_implies]
      simp_rw [imp_iff_not_or]
      rw [Set.ofPred_or, Set.ofPred_and, Set.ofPred_and, Set.ofPred_exists]
      exact (measurableSet_le (hcost p) measurable_const).compl.union <|
        (MeasurableSet.const _).inter <| (MeasurableSet.const _).inter <|
          MeasurableSet.iUnion fun l => by
            rw [Set.ofPred_and]
            exact (MeasurableSet.const _).inter
              (measurableSet_le ((measurable_const.add (hb l)).sub_const _) (hcost p))
    · have h' (z : X) : IsLayeredWalk L i₀ (i₀ + ℓ) p → VisitsBox L box p →
          reducedCost μ t (deriv (slopeCost μ) t) (ω z) p / scaleR μ r t ≤ -S + H →
          channelTime L r i₀ u ≤ ε ∧ α - ε ≤ channelTime L r i₀ v ∧
          ∃ l, (∀ a ∈ p.support, |channelHeight μ t r L i₀ y₀ a - f l (channelTime L r i₀ a)| ≤ ε) ∧
            -S + b l z - ε ≤ reducedCost μ t (deriv (slopeCost μ) t) (ω z) p / scaleR μ r t :=
        fun hp hv _ => (h ⟨hp, hv⟩).elim
      rw [show {z | _} = (univ : Set X) from eq_univ_of_forall (fun z => h' z)]
      exact MeasurableSet.univ

end FPPCurvature
