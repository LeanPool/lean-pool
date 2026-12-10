/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteNaturalsPower

/-!
# Finite injective coordinate codes for Stone's theorem

A finite code assigns distinct natural values at least two to finitely many
coordinates. It extends over any further finite set while preserving all
previous assignments. Increasing sequences therefore have coherent limits on
the union of their supports.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set

namespace TopologyByExample.StoneProduct

/-- A finite injective assignment avoiding the two distinguished values. -/
structure Code (ι : Type*) where
  /-- The assigned coordinates. -/
  support : Finset ι
  /-- Values at all coordinates; only those on the support are used. -/
  value : ι → ℕ
  /-- Assigned values distinguish coordinates. -/
  injective : Set.InjOn value support
  /-- Assigned values avoid zero and one. -/
  high : ∀ i ∈ support, 2 ≤ value i

namespace Code

variable {ι : Type*}

/-- The code with no assigned coordinates. -/
def empty : Code ι := ⟨∅, fun _ ↦ 2, by simp, by simp⟩

/-- One code extends another if it preserves its support and all assigned values. -/
def Extends (p q : Code ι) : Prop :=
  p.support ⊆ q.support ∧ ∀ i ∈ p.support, q.value i = p.value i

instance : Preorder (Code ι) where
  le := Extends
  le_refl _ := ⟨subset_rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1,
    fun i hi ↦ (hqr.2 i (hpq.1 hi)).trans (hpq.2 i hi)⟩

/-- Every finite code extends over an additional finite set. -/
theorem exists_extension (p : Code ι) (G : Finset ι) :
    ∃ q : Code ι, Extends p q ∧ G ⊆ q.support := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat (G : Set ι)
  let K := p.support.sup p.value + 2
  let v (i : ι) := if i ∈ p.support then p.value i else
    if hi : i ∈ G then K + e ⟨i, hi⟩ else 0
  have hold (i : ι) (hi : i ∈ p.support) : v i = p.value i := by simp [v, hi]
  have hnew (i : ι) (hi : i ∉ p.support) (hiG : i ∈ G) :
      v i = K + e ⟨i, hiG⟩ := by simp [v, hi, hiG]
  have hbound (i : ι) (hi : i ∈ p.support) : p.value i < K := by
    have hh := Finset.le_sup (f := p.value) hi
    dsimp [K]
    omega
  have hinj : Set.InjOn v (p.support ∪ G : Finset ι) := by
    intro i hi j hj hij
    have hi' := Finset.mem_union.1 hi
    have hj' := Finset.mem_union.1 hj
    by_cases hip : i ∈ p.support <;> by_cases hjp : j ∈ p.support
    · rw [hold i hip, hold j hjp] at hij
      exact p.injective hip hjp hij
    · have hjG := hj'.resolve_left hjp
      rw [hold i hip, hnew j hjp hjG] at hij
      have hb := hbound i hip
      omega
    · have hiG := hi'.resolve_left hip
      rw [hnew i hip hiG, hold j hjp] at hij
      have hb := hbound j hjp
      omega
    · have hiG := hi'.resolve_left hip
      have hjG := hj'.resolve_left hjp
      rw [hnew i hip hiG, hnew j hjp hjG] at hij
      exact congrArg Subtype.val (he (Nat.add_left_cancel hij))
  have hhigh : ∀ i ∈ p.support ∪ G, 2 ≤ v i := by
    intro i hi
    by_cases hip : i ∈ p.support
    · rw [hold i hip]
      exact p.high i hip
    · have hiG := (Finset.mem_union.1 hi).resolve_left hip
      rw [hnew i hip hiG]
      dsimp [K]
      omega
  exact ⟨⟨p.support ∪ G, v, hinj, hhigh⟩,
    ⟨Finset.subset_union_left, hold⟩, Finset.subset_union_right⟩

/-- The full point obtained by using a distinguished value off the finite support. -/
def point (p : Code ι) (k : ℕ) : ι → ℕ := by
  classical
  exact fun i ↦ if i ∈ p.support then p.value i else k

/-- On an assigned coordinate the point takes its assigned value. -/
theorem point_of_mem (p : Code ι) (k : ℕ) {i : ι} (hi : i ∈ p.support) :
    p.point k i = p.value i := by simp [point, hi]

/-- Outside the finite support the point takes the distinguished value. -/
theorem point_of_notMem (p : Code ι) (k : ℕ) {i : ι} (hi : i ∉ p.support) :
    p.point k i = k := by simp [point, hi]

end Code
end TopologyByExample.StoneProduct
