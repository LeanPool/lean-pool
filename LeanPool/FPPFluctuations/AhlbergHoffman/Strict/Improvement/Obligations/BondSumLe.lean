/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BondSumLeAux

/-!
# Each bond of the minimizer is charged once (Part V, Proposition 2.3)

Source: Part V, Section 2. Part V, Section 2: "The initial word is simple, so each bond is charged
at most once" and "`B_z` is the sum of the corresponding positive parts
over all possible original bonds in the radius-`kR` ball". For a path `γ` from `0` of at most `K`
steps and a choice `β i = (u, o)`
of base vertex and orientation of its `i`-th dart (the dart runs between `u` and `u + e_o`), the sum
of any nonnegative function
`g` of `(u, o)` over the darts of `γ` is at most its sum over all pairs `(u, o)` with `|u|₁ ≤ K`
(the index set of `B`).
Proof: the darts of a path have distinct edges (`IsPath`, `edges_nodup`), so `β` is injective on the
darts (an edge determines
its lower-left end and orientation); `|u|₁ ≤ K` because the base is one of the two ends of a dart of
a walk of at most `K`
steps from `0`; compare the sum over the image with the sum over the superset
(`Finset.sum_le_sum_of_subset`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The charges of the distinct bonds of a path from `0` of at most `K` steps are bounded by the sum
over all bonds with base in the `ℓ¹`-ball of radius `K`.
-/
theorem bond_sum_le (g : (ℤ × ℤ) × Bool → ℝ≥0) (z : ℤ × ℤ) (γ : grid.Walk 0 z) (hγ : γ.IsPath)
    (K : ℕ) (hK : γ.length ≤ K) (β : ℕ → (ℤ × ℤ) × Bool)
    (hβ : ∀ i : ℕ, i < γ.length →
      (γ.getVert i = (β i).1 ∧ γ.getVert (i + 1) = (β i).1 + (cond (β i).2 (0, 1) (1, 0) : ℤ × ℤ)) ∨
      (γ.getVert i = (β i).1 + (cond (β i).2 (0, 1) (1, 0) : ℤ × ℤ) ∧ γ.getVert (i + 1) =
        (β i).1)) :
    ∑ i ∈ Finset.range γ.length, g (β i) ≤
      ∑ x ∈ ((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K).filter
        (fun u : ℤ × ℤ => u.1.natAbs + u.2.natAbs ≤ K)) ×ˢ (Finset.univ : Finset Bool), g x := by
  classical
  have hedge : ∀ k : ℕ, k < γ.length →
      (s(γ.getVert k, γ.getVert (k + 1)) : Sym2 (ℤ × ℤ)) =
        s((β k).1, (β k).1 + (cond (β k).2 (0, 1) (1, 0) : ℤ × ℤ)) := by
    intro k hk
    rcases hβ k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
  have hinj : Set.InjOn β (↑(Finset.range γ.length) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    refine AhlbergHoffman.Strict.Improvement.BondSumLeAux.edge_injOn γ hγ hi hj ?_
    rw [hedge i hi, hedge j hj, hij]
  have hsub : (Finset.range γ.length).image β ⊆
      ((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K).filter
        (fun u : ℤ × ℤ => u.1.natAbs + u.2.natAbs ≤ K)) ×ˢ (Finset.univ : Finset Bool) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hi' : i < γ.length := Finset.mem_range.1 hi
    have hnorm : (β i).1.1.natAbs + (β i).1.2.natAbs ≤ K := by
      rcases hβ i hi' with ⟨h1, _⟩ | ⟨_, h1⟩
      · have := AhlbergHoffman.Strict.Improvement.BondSumLeAux.getVert_l1_le γ i hi'.le
        rw [← h1]
        omega
      · have := AhlbergHoffman.Strict.Improvement.BondSumLeAux.getVert_l1_le γ (i + 1) hi'
        rw [← h1]
        omega
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ,
      and_true]
    omega
  calc ∑ i ∈ Finset.range γ.length, g (β i)
      = ∑ x ∈ (Finset.range γ.length).image β, g x := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

end AhlbergHoffman.Strict.Improvement
