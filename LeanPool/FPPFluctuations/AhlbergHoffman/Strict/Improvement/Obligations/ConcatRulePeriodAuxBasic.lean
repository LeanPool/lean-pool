/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.OccurrenceCost

/-!
# Deterministic helpers for `concatRule_period`

Source: Part V, Definition 3.2 and Section 3.3. Two abstract facts, independent of the road:

* `sum_Ico_label`: a sum over the occurrence indices `[S a, S b)` is the sum over the blocks `[S j,
S (j + 1))`,
  `j ∈ [a, b)`, for a monotone label function `S`;
* `patch_cost_eq`: if the occurrences `[s, s + L)` of a parametrized walk are the vertices of a walk
`π` translated by
  `v`, the sum of their weights is the cost of `π` in the shifted configuration `ω ∘ edgeShift v`.
-/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.Strict.Improvement.ConcatRulePeriodAux

open AhlbergHoffman.Strict

/-- A sum over `[S a, S b)` splits over the blocks `[S j, S (j + 1))`, `a ≤ j < b`. -/
theorem sum_Ico_label {S : ℤ → ℤ} (hS : Monotone S) (w : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico (S a) (S b), w k =
      ∑ j ∈ Finset.Ico a b, ∑ k ∈ Finset.Ico (S j) (S (j + 1)), w k := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    have hb : b ≤ b + 1 := by omega
    rw [← Finset.Ico_union_Ico_eq_Ico (hS hab) (hS hb),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), ih,
      ← Finset.Ico_union_Ico_eq_Ico hab hb,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have h1 : Finset.Ico b (b + 1) = {b} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [h1, Finset.sum_singleton]

/-- The sum of the weights of the occurrences `[s, s + L)` of a parametrized walk whose vertices are
those of the
walk `π` translated by `v` is the cost of `π` in the shifted configuration. -/
theorem patch_cost_eq (ω : Config) (p : ParametrizedWalk) (v : ℤ × ℤ) {z : ℤ × ℤ}
    (π : grid.Walk 0 z) (s : ℤ)
    (hv : ∀ j : ℕ, j ≤ π.length → p.val.1 (s + j) = v + π.getVert j) :
    ∑ k ∈ Finset.Ico s (s + (π.length : ℤ)),
      (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ) =
        ((walkCost (ω ∘ Bridge.edgeShift v) π : ℝ≥0) : ℝ) := by
  rw [Roads.walkCost_eq_sum_getVert]
  symm
  refine Finset.sum_bij (fun (a : Fin π.length) _ => s + (a : ℕ)) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_Ico]
    have := a.isLt
    omega
  · intro a _ b _ hab
    apply Fin.ext
    simpa using hab
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    refine ⟨⟨(k - s).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · intro a _
    have h0 : p.val.1 (s + (a : ℕ)) = v + π.getVert a := hv a a.isLt.le
    have h1 : p.val.1 (s + (a : ℕ) + 1) = v + π.getVert (a + 1) := by
      have := hv (a + 1) a.isLt
      push_cast at this
      rwa [← add_assoc] at this
    congr 1
    simp only [Function.comp_apply]
    congr 1
    apply Subtype.ext
    rw [Bridge.coe_edgeShift]
    simp only [Sym2.map_mk, h0, h1, add_comm]

end AhlbergHoffman.Strict.Improvement.ConcatRulePeriodAux
