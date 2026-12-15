/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Profile.Mass.Supremum
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPFluctuations.Curvature.Profile.Mass.Feasible
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-! Outside locality of band covers and the conditional exceptional-mass estimate. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

/-- The support family only reads the weights of the strip containing the crossings. -/
theorem visitNet_crossingSupports_congr (ℓ : Vertex 1 → ℝ) {ω ω' : Config 1} (a : ℤ) (s : ℕ)
    (I : Set ℤ) (V : Finset (Vertex 1)) (L : ℝ)
    (he : ∀ e ∈ stripEdgeSet a (a + s), ω e = ω' e) :
    crossingSupports ℓ ω a s I V L = crossingSupports ℓ ω' a s I V L := by
  have hcost {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) (hp : IsStripWalk a (a + s) p) :
      walkCost ω p = walkCost ω' p := by
    apply Infra.FPP.walkCost_congr ω p
    intro e he'
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp he'
    have heq' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
    exact he e (heq' ▸ hp d hd)
  ext U
  constructor
  · rintro ⟨x, y, p, hp, hs, hx, hi, hy, hv, hl, hu⟩
    exact ⟨x, y, p, hp, hs, hx, hi, hy, hv, hcost p hs ▸ hl, hu⟩
  · rintro ⟨x, y, p, hp, hs, hx, hi, hy, hv, hl, hu⟩
    exact ⟨x, y, p, hp, hs, hx, hi, hy, hv, (hcost p hs).symm ▸ hl, hu⟩

/-- A bound on the supremum of minimal masses yields a strict bound on an actual cover. -/
theorem visitNet_exists_cover_of_massSup_le (ℓ : Vertex 1 → ℝ) (ω : Config 1) (a : ℤ) (s : ℕ)
    (I : Set ℤ) (V : Finset (Vertex 1)) (L : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hm : crossingCoverMassSup ℓ a s I L ω ≤ ENNReal.ofReal K) :
    ∃ A : Vertex 1 → ℝ, IsFracVertexCover V (crossingSupports ℓ ω a s I V L) A ∧
      ∑ x ∈ V, A x < K + 1 := by
  apply exists_isFracVertexCover_crossingSupports_sum_lt
  have h := (le_iSup (fun V => ENNReal.ofReal
    (fracCoverMass V (crossingSupports ℓ ω a s I V L))) V).trans hm
  exact ((ENNReal.ofReal_le_ofReal_iff hK).mp h).trans_lt (lt_add_one K)

/-- A pointwise choice of weights in each exterior suffices for the bound on exceptional mass. -/
theorem visitNet_measure_le_of_refill_mass (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (S : Set (Edge 1)) {α : Type*} (T : Finset α) (B : α → Set (Config 1))
    (hB : ∀ i ∈ T, MeasurableSet (B i)) (E : Set (Config 1)) (hE : MeasurableSet E)
    (K p : ℝ≥0∞) (hprobs : ∀ᵐ ω ∂Measure.infinitePi (fun _ : Edge 1 => F),
      ∀ i ∈ T, condOutside (fun _ : Edge 1 => F) S (B i) ω ≤ p)
    (hpoint : ∀ ω : Config 1, ∃ wt : α → ℝ≥0∞, ∑ i ∈ T, wt i ≤ K ∧
      ∀ ξ : Config 1, refill S ω ξ ∈ E →
        1 ≤ 2 * ∑ i ∈ T, wt i * (B i).indicator (1 : Config 1 → ℝ≥0∞) (refill S ω ξ)) :
    Measure.infinitePi (fun _ : Edge 1 => F) E ≤ 2 * (K * p) := by
  let ν : Edge 1 → Measure ℝ≥0 := fun _ => F
  have hν (e : Edge 1) : IsProbabilityMeasure (ν e) := inferInstanceAs (IsProbabilityMeasure F)
  let : ∀ e, IsProbabilityMeasure (ν e) := hν
  rw [← lintegral_condOutside ν S hE]
  calc
    _ ≤ ∫⁻ _, (2 * (K * p)) ∂Measure.infinitePi ν := by
      apply lintegral_mono_ae
      filter_upwards [hprobs] with ω hω
      obtain ⟨wt, hwt, hdom⟩ := hpoint ω
      have hm := (measurable_refill S).comp (measurable_prodMk_left (x := ω))
      let g (i : α) (ξ : Config 1) := wt i * (B i).indicator (1 : Config 1 → ℝ≥0∞) (refill S ω ξ)
      have hg (i : α) (hi : i ∈ T) : Measurable (g i) :=
        measurable_const.mul ((measurable_const.indicator (hB i hi)).comp hm)
      rw [← condOutsideLIntegral_indicator ν S hE]
      calc
        _ ≤ ∫⁻ ξ, 2 * ∑ i ∈ T, g i ξ ∂Measure.infinitePi ν := by
          apply lintegral_mono
          intro ξ
          by_cases h : refill S ω ξ ∈ E
          · simpa only [Set.indicator_of_mem h, Pi.one_apply] using hdom ξ h
          · simp only [Set.indicator_of_notMem h, zero_le]
        _ = 2 * ∑ i ∈ T, wt i * condOutside ν S (B i) ω := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ hg), lintegral_finsetSum _ hg]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          have hmi : Measurable (fun ξ : Config 1 =>
              (B i).indicator (1 : Config 1 → ℝ≥0∞) (refill S ω ξ)) :=
            (measurable_const.indicator (hB i hi)).comp hm
          change (∫⁻ ξ, wt i * (B i).indicator (1 : Config 1 → ℝ≥0∞) (refill S ω ξ)
            ∂Measure.infinitePi ν) = _
          rw [lintegral_const_mul _ hmi]
          exact congrArg (wt i * ·) (condOutsideLIntegral_indicator ν S (hB i hi) ω)
        _ ≤ 2 * (K * p) := by
          gcongr
          calc
            _ ≤ ∑ i ∈ T, wt i * p := Finset.sum_le_sum fun i hi => by
              exact mul_le_mul_right (hω i hi) _
            _ = (∑ i ∈ T, wt i) * p := (Finset.sum_mul ..).symm
            _ ≤ K * p := mul_le_mul_left hwt _
    _ = _ := by simp

end FPPCurvature
