/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleTrackingAux

/-!
# Patch concatenation: tracking

Source: Part V, Definition 3.2 and Section 3.3. Field `tracking` of `AdmissibleRoad`, pathwise.
Suppose that every vertex of every patch is within `r` (in the frame
norm, scaled by `1/n`) of every nominal point `θ z` of the patch, `θ ∈ [0,1]` (Part V, Section 3.3:
"every point of the walk are within
`r/2` ... of every nominal point of the patch"), and that `m z = n d` (the period of the nominal
line is `m` patches). Then
the concatenated road tracks its nominal line at every occurrence coordinate. Proof: at occurrence
`u` of patch `k`, the
walk point is a convex combination of two consecutive vertices `k z + w_j`, `k z + w_{j+1}` and the
nominal level is
`(k + θ)/m` with the same `θ ∈ [0,1]` at both; since `(1/n) k z = (k/m) d` and `(θ/m) d = (θ/n) z`,
the difference
is `(1/n)(convex combination of w_j - θ z, w_{j+1} - θ z)`, of norm at most `r` by convexity of the
norm.

Description of the concatenated rule (`hrule`, common to all the pieces `concatRule_*`). `γ ω` is
the patch from `0` to
`z ≠ 0` read in the configuration `ω`; the patch `k ∈ ℤ` of the road in `ω` is the walk `γ (ω ∘
edgeShift (k z))`,
translated by `k z`, so that it runs from `k z` to `(k+1) z` and pays the weights of `ω`. Writing
`L_k` for its (positive)
length, the road has occurrence labels `S k` (`S 0 = 0`, `S (k+1) = S k + L_k`) at the start of
patch `k`, visits
`k z + (γ …).getVert j` at label `S k + j`, and gives each edge occurrence an equal share of the
nominal interval
`[k/m, (k+1)/m]` (nominal level `(k + (u - S k)/L_k)/m` at the occurrence coordinate `u`). These
conditions determine the
rule uniquely, so a piece quantified over every `rule` satisfying `hrule` is not vacuous
(`concatRule_exists`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Tracking of the concatenated road at every occurrence coordinate (field `tracking`). -/
theorem concatRule_tracking (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (r : ℝ)
    (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (hzd : (m : ℝ) • toPlane z = (n : ℝ) • d)
    (γ : Config → grid.Walk 0 z)
    (htrack : ∀ ω : Config, ∀ v ∈ (γ ω).support, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane z))‖ ≤ r)
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m)) :
    ∀ ω : Config, ∀ u : ℝ,
      ‖frame ((1 / (n : ℝ)) • walkPoint (rule ω) u - (rule ω).val.2 u • d)‖ ≤ r := by
  intro ω u
  obtain ⟨S, -, hSL, hv, hc⟩ := hrule ω
  have hL : ∀ k : ℤ, 1 ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length := fun k =>
    ConcatRuleClockAux.one_le_length hz _
  have hS : ∀ k : ℤ, S k + 1 ≤ S (k + 1) := fun k => by
    have := hL k
    rw [hSL k]; omega
  obtain ⟨k, hk1, hk2⟩ := ConcatRuleClockAux.exists_label_Ico S hS u
  have hS1 : (S (k + 1) : ℝ) = (S k : ℝ) + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ) := by
    exact_mod_cast hSL k
  exact ConcatRuleTrackingAux.tracking_in_patch n frame d r m hm z hzd k
    (γ (ω ∘ Bridge.edgeShift (k • z))) (htrack (ω ∘ Bridge.edgeShift (k • z))) (rule ω) (S k)
    (hL k) (fun j hj => hv k j hj)
    (fun u' h1 h2 => hc k u' h1 (by rw [hS1]; exact h2)) u hk1 (by rw [← hS1]; exact hk2)

end AhlbergHoffman.Strict.Improvement
