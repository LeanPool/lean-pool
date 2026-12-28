/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.Reachable
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Permutation orders as lower bounds

A reachable two-uniform morphism for every permutation order.
-/

@[expose] public section

namespace NP13

/-- Variable multiplicities and repeated lengths are allowed. -/
theorem list_witness (l : List ℕ) (ne : l ≠ []) (pos : ∀ a ∈ l, 0 < a) :
    Witness l.sum (l : Multiset ℕ).lcm := by
  let : NeZero l.length := ⟨(List.length_pos_of_ne_nil ne).ne'⟩
  let e : ZMod l.length ≃ Fin l.length := Fintype.equivOfCardEq (by
    rw [ZMod.card, Fintype.card_fin])
  let q : ZMod l.length → ℕ := fun i => l.get (e i)
  let : ∀ i, NeZero (q i) := fun i => ⟨(pos _ (l.get_mem (e i))).ne'⟩
  have total : (∑ i, q i) = l.sum := by
    unfold q
    rw [Equiv.sum_comp e l.get]
    simp only [List.get_eq_getElem, Fin.sum_univ_getElem]
  have period : Finset.univ.lcm q = (l : Multiset ℕ).lcm := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro i _
      exact Multiset.dvd_lcm (l.get_mem (e i))
    · apply Multiset.lcm_dvd.mpr
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (show a ∈ l from ha)
      have d : q (e.symm j) ∣ Finset.univ.lcm q := Finset.dvd_lcm (Finset.mem_univ _)
      simpa only [q, Equiv.apply_symm_apply] using d
  have result := Cycles.rings q
  rwa [total, period] at result

/-- Fixed points, which are omitted by cycleType, are restored as one-cycles. -/
theorem permutation_witness {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    Witness n (orderOf σ) := by
  let parts := σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1
  have total : parts.sum = n := by
    have le := σ.sum_cycleType_le
    rw [Fintype.card_fin] at le
    unfold parts
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.mul_one]
    omega
  have period : parts.lcm = orderOf σ := by
    apply Nat.dvd_antisymm
    · apply Multiset.lcm_dvd.mpr
      intro a ha
      rcases Multiset.mem_add.mp ha with cycle | fixed
      · exact Equiv.Perm.dvd_of_mem_cycleType cycle
      · rw [(Multiset.mem_replicate.mp fixed).2]
        exact one_dvd _
    · rw [← Equiv.Perm.lcm_cycleType]
      apply Multiset.lcm_dvd.mpr
      exact fun _ ha => Multiset.dvd_lcm (Multiset.mem_add.mpr (Or.inl ha))
  have ne : parts.toList ≠ [] := by
    intro empty
    have bad := parts.sum_toList
    rw [empty, List.sum_nil, total] at bad
    omega
  have pos (a : ℕ) (ha : a ∈ parts.toList) : 0 < a := by
    rcases Multiset.mem_add.mp (Multiset.mem_toList.mp ha) with cycle | fixed
    · exact lt_of_lt_of_le (by decide : 0 < 2) (Equiv.Perm.two_le_of_mem_cycleType cycle)
    · rw [(Multiset.mem_replicate.mp fixed).2]
      exact Nat.zero_lt_one
  have result := list_witness parts.toList ne pos
  rwa [Multiset.sum_toList, total, Multiset.coe_toList, period] at result

/-- Landau's function, with the symmetric group on exactly n letters. -/
noncomputable def landau (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).sup orderOf

theorem landau_witness (n : ℕ) (hn : 0 < n) : Witness n (landau n) := by
  obtain ⟨σ, _, eq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Equiv.Perm (Fin n))) Finset.univ_nonempty orderOf
  unfold landau
  rw [eq]
  exact permutation_witness hn σ

/-- Original alphabet size n, binary morphism and coding, all letters
    reachable from zero. Every eventual period is a multiple of g(n−1). -/
theorem lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ (φ : Fin n → List (Fin n)) (h : Fin n → Bool) (z : Fin n),
      (∀ x, (φ x).length = 2) ∧
      (∃ y, φ z = [z, y]) ∧
      (∀ x, ∃ r, x ∈ image φ r [z]) ∧
      (h z = false ∧ ∃ x, h x = true) ∧
      (∀ s d, (∀ r, s ≤ r → ∀ x y, At φ h r x y ↔ At φ h (r + d) x y) →
        landau (n - 1) ∣ d) ∧
      landau (n - 1) ≤ R φ h := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨φ, h, unif, start, reach, coded, sep, low⟩ :=
      landau_witness n (by omega)
    refine ⟨φ, h, 0, unif, start, reach, coded, ?_, low⟩
    intro s d per
    have eq : At φ h s = At φ h (s + d) := by
      funext x y
      exact propext (per s (le_refl _) x y)
    simpa only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] using
      sep _ _ (Nat.le_add_right s d) eq

end NP13
