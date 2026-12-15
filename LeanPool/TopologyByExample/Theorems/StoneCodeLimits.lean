/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.StoneFiniteCode

/-!
# Coherent limits of finite coordinate codes

The assigned values of an increasing sequence of finite codes agree wherever
both are defined. A finite set of coordinates meets their union in an initial
support of the sequence. These facts permit the two distinguished default
values in Stone's separation argument to be compared inside finite cylinders.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set

namespace TopologyByExample.StoneProduct

variable {ι : Type*}

/-- Functions for which only one distinguished value may have a repeated fibre. -/
def exceptional (k : ℕ) : Set (ι → ℕ) :=
  {x | ∀ i j, x i = x j → x i ≠ k → i = j}

/-- A finite injective code with constant default lies in its exceptional-fibre set. -/
theorem Code.point_mem_exceptional (p : Code ι) (k : ℕ) : p.point k ∈ exceptional k := by
  intro i j hij hik
  have hi : i ∈ p.support := by
    by_contra hn
    exact hik (p.point_of_notMem k hn)
  have hj : j ∈ p.support := by
    by_contra hn
    exact hik (hij.trans (p.point_of_notMem k hn))
  rw [p.point_of_mem k hi, p.point_of_mem k hj] at hij
  exact p.injective hi hj hij

namespace Code

/-- Use the coherent assigned value when present, and a default elsewhere. -/
def limit (c : ℕ → Code ι) (k : ℕ) : ι → ℕ := by
  classical
  exact fun i ↦ if h : ∃ n, i ∈ (c n).support then (c h.choose).value i else k

/-- The limit agrees with every earlier assignment. -/
theorem limit_of_mem (c : ℕ → Code ι) (hc : Monotone c) (k : ℕ)
    {n : ℕ} {i : ι} (hi : i ∈ (c n).support) : limit c k i = (c n).value i := by
  classical
  have hex : ∃ m, i ∈ (c m).support := ⟨n, hi⟩
  simp only [limit, dite_eq_left hex]
  have h₁ := hc (le_max_left n hex.choose)
  have h₂ := hc (le_max_right n hex.choose)
  exact (h₂.2 i hex.choose_spec).symm.trans (h₁.2 i hi)

/-- The limit takes its default at unassigned coordinates. -/
theorem limit_of_notMem (c : ℕ → Code ι) (k : ℕ) {i : ι}
    (hi : ¬∃ n, i ∈ (c n).support) : limit c k i = k := by
  simp [limit, hi]

/-- The limit retains injectivity away from its distinguished default value. -/
theorem limit_mem_exceptional (c : ℕ → Code ι) (hc : Monotone c) (k : ℕ) :
    limit c k ∈ exceptional k := by
  intro i j hij hik
  have hi : ∃ n, i ∈ (c n).support := by
    by_contra hn
    exact hik (limit_of_notMem c k hn)
  have hj : ∃ n, j ∈ (c n).support := by
    by_contra hn
    exact hik (hij.trans (limit_of_notMem c k hn))
  obtain ⟨n, hn⟩ := hi
  obtain ⟨m, hm⟩ := hj
  have hi' := (hc (le_max_left n m)).1 hn
  have hj' := (hc (le_max_right n m)).1 hm
  rw [limit_of_mem c hc k hi', limit_of_mem c hc k hj'] at hij
  exact (c (max n m)).injective hi' hj' hij

/-- A finite set meets the union of increasing supports already in one support. -/
theorem exists_support_bound (c : ℕ → Code ι) (hc : Monotone c) (G : Finset ι) :
    ∃ n, ∀ i ∈ G, (∃ m, i ∈ (c m).support) → i ∈ (c n).support := by
  classical
  let N (i : ι) := if h : ∃ m, i ∈ (c m).support then h.choose else 0
  refine ⟨G.sup N, ?_⟩
  intro i hi hex
  have hmem : i ∈ (c (N i)).support := by
    simpa only [N, dite_eq_left hex] using hex.choose_spec
  exact (hc (Finset.le_sup (f := N) hi)).1 hmem

end Code
end TopologyByExample.StoneProduct
