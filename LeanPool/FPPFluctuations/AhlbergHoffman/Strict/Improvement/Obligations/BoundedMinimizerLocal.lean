/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoundedMinimizerLocalAux

/-!
# The bounded-length minimizer as a local selection (Part V, Proposition 3.4)

Source: Part V, Proposition 2.3 and Sections 2 and 3.3. For `z` and `L` with `|z|₁ ≤ L`, a selection
`γ` of walks from `0` to `z` (the first minimizer `boundedMinimizer`, which
exists because a simple path of at most `L` steps joins `0` and `z`) attains the bounded minimum,
lies in the `ℓ¹`-ball of
radius `L`, and has level sets measurable with respect to the weights of the edges `E₀` with both
ends in that ball
(translation covariance, locality and measurability of the proxy path, Part V, Section 4.3). Proof:
`boundedMinimizer_spec`,
`boundedMinimum_eq_walkCost_of_boundedMinimizer`; a path of at most `L` steps from `0` has all
vertices in the ball; the
level set `{γ ω = w}` is empty or the finite intersection (the set `boundedPaths 0 z L` is finite)
of the events that
`w` is a minimizer of the finitely many sums `∑ ω e` over the darts of the walks and that no
minimizer has a smaller
`walkCode`, each measurable in the coordinates of `E₀` (`firstMinimizer_eq_some_iff`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The first bounded-length minimizer is a measurable selection depending only on the weights
inside the ball.
-/
theorem boundedMinimizer_local (z : ℤ × ℤ) (L : ℕ) (hL : z.1.natAbs + z.2.natAbs ≤ L) :
    ∃ γ : Config → grid.Walk 0 z, ∃ E₀ : Set Edge,
      (∀ e ∈ E₀, ∀ v ∈ e.val, v.1.natAbs + v.2.natAbs ≤ L) ∧
      (∀ ω : Config, ((walkCost ω (γ ω) : ℝ≥0) : ℝ≥0∞) = boundedMinimum ω 0 z L) ∧
      (∀ (ω : Config), ∀ v ∈ (γ ω).support, v.1.natAbs + v.2.natAbs ≤ L) ∧
      (∀ w : grid.Walk 0 z, MeasurableSet[MeasurableSpace.comap
        (fun ω : Config => fun e : E₀ => ω e.val) inferInstance] {ω | γ ω = w}) := by
  classical
  have hne : (boundedPaths 0 z L).Nonempty := boundedPaths_nonempty (by simpa using hL)
  have hsome : ∀ ω : Config, boundedMinimizer ω 0 z L =
      some ((boundedMinimizer ω 0 z L).getD hne.some) ∧
        (boundedMinimizer ω 0 z L).getD hne.some ∈ boundedPaths 0 z L := by
    intro ω
    obtain ⟨γ, h1, h2, -⟩ := exists_boundedMinimizer (ω := ω) hne
    rw [h1]
    exact ⟨rfl, h2⟩
  refine ⟨fun ω => (boundedMinimizer ω 0 z L).getD hne.some, BoundedMinimizerLocalAux.ballEdges L,
    fun e he => he, fun ω => ?_, fun ω v hv => ?_, fun w => ?_⟩
  · exact (boundedMinimum_eq_walkCost_of_boundedMinimizer (hsome ω).1).symm
  · exact BoundedMinimizerLocalAux.mem_support_norm_le (hsome ω).2.2 hv
  · refine MeasurableSpace.measurableSet_comap.2
      ⟨{ξ | firstMinimizer (boundedPaths 0 z L)
          (fun p => (BoundedMinimizerLocalAux.costOn L ξ p : ℝ)) = some w},
        BoundedMinimizerLocalAux.measurableSet_firstMinimizer_eq (boundedPaths_finite 0 z L) _
          (fun p => (BoundedMinimizerLocalAux.measurable_costOn L p).coe_nnreal_real) w, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h3 : boundedMinimizer ω 0 z L = some w ↔ firstMinimizer (boundedPaths 0 z L)
        (fun p => (BoundedMinimizerLocalAux.costOn L (fun e : BoundedMinimizerLocalAux.ballEdges L
          =>
          ω e.val) p : ℝ)) = some w :=
      BoundedMinimizerLocalAux.firstMinimizer_eq_some_congr
        (fun p hp => by rw [BoundedMinimizerLocalAux.walkCost_eq_costOn hp.2 ω]) w
    rw [← h3]
    obtain ⟨γ, hγ, -⟩ := exists_boundedMinimizer (ω := ω) hne
    rw [hγ, Option.getD_some]
    exact Option.some_inj

end AhlbergHoffman.Strict.Improvement
