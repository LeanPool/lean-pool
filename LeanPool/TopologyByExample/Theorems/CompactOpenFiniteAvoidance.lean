/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompactOpenRefinement

/-!
# Finite avoidance in discrete compact-open refinements

At a point in a discrete family, a compact clopen neighbourhood can avoid each
of finitely many earlier closed sets that do not contain that point. Increasing
the finite list along a sequence yields the eventual avoidance needed to preserve
all earlier closed sets at the next extension stage.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] [CollectionwiseNormalSpace X]
variable [T1Space X] [ZeroDimensionalSpace X] [WeaklyLocallyCompactSpace X]

/-- Simultaneous compact-open refinement with finitely many closed-set avoidance
    conditions at each point. -/
theorem discrete_compact_isClopen_expansion_avoiding {ι : Type*} (p : ι → X)
    (hp : IsDiscreteFamily (fun i ↦ {p i})) (O : ι → Set X)
    (hOo : ∀ i, IsOpen (O i)) (hpO : ∀ i, p i ∈ O i)
    (F : ℕ → Set X) (hFc : ∀ m, IsClosed (F m)) (depth : ι → ℕ) :
    ∃ K : ι → Set X, (∀ i, IsCompact (K i)) ∧ (∀ i, IsClopen (K i)) ∧
      (∀ i, p i ∈ K i) ∧ (∀ i, K i ⊆ O i) ∧ IsDiscreteFamily K ∧
      ∀ i m, m ≤ depth i → p i ∉ F m → Disjoint (K i) (F m) := by
  classical
  let Q (i : ι) (m : ℕ) : Set X := if p i ∈ F m then univ else (F m)ᶜ
  let V (i : ι) := O i ∩ ⋂ m ∈ Finset.range (depth i + 1), Q i m
  have hVo i : IsOpen (V i) := by
    refine (hOo i).inter (isOpen_biInter_finset fun m _ ↦ ?_)
    dsimp [Q]
    split_ifs
    · exact isOpen_univ
    · exact (hFc m).isOpen_compl
  have hpV i : p i ∈ V i := by
    refine ⟨hpO i, mem_iInter₂.2 fun m _ ↦ ?_⟩
    dsimp [Q]
    split_ifs with h
    · trivial
    · exact h
  obtain ⟨K, hKc, hKo, hpK, hKV, hK⟩ :=
    discrete_compact_isClopen_expansion p hp V hVo hpV
  refine ⟨K, hKc, hKo, hpK, fun i ↦ (hKV i).trans inter_subset_left, hK, ?_⟩
  intro i m hm hpF
  rw [disjoint_left]
  intro x hxK hxF
  have hxQ := mem_iInter₂.1 (hKV i hxK).2 m (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  have hnot : x ∉ F m := by simpa [Q, hpF] using hxQ
  exact hnot hxF

end TopologyByExample
