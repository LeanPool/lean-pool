/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.ExactPeriod

/-!
# Realizing a prescribed permutation order

The same construction attains the *exact* prescribed eventual period.
-/

@[expose] public section

namespace NP13

/-- A reachable binary-coded witness with a prolongable start and the specified periods. -/
def Exact (n k d : ℕ) : Prop :=
  ∃ (φ : Fin n → List (Fin n)) (h : Fin n → Bool) (z : Fin n),
    (∀ x, (φ x).length = k) ∧
    (∃ u, φ z = z :: u) ∧
    (∀ x, ∃ r, x ∈ image φ r [z]) ∧
    (h z = false ∧ ∃ x, h x = true) ∧
    (∀ p, Tail φ h p ↔ d ∣ p) ∧
    d ≤ R φ h

theorem transport_exact {Q : Type} [Fintype Q] {n k d : ℕ} (hk : 2 ≤ k)
    (card : Fintype.card Q = n) (δ : Q → Bool → Q) (h : Q → Bool) (z : Q)
    (loop : δ z false = z) (reach : ∀ x, ∃ w : List Bool, w.foldl δ z = x)
    (blue : h z = false) (red : ∃ x, h x = true)
    (tail : ∀ p, Tail (binary δ) h p ↔ d ∣ p) :
    Exact n k d := by
  let e := Fintype.equivFinOfCardEq card
  let a := k - 2
  let ψ := widen (rename e δ) a
  let c := h ∘ e.symm
  have level (i : ℕ) (x y : Q) :
      At ψ c i (e x) (e y) ↔ At (binary δ) h i x y := by
    unfold ψ
    rw [widen_at]
    exact rename_at _ _ _ _ _ _
  have eq (i j : ℕ) : At ψ c i = At ψ c j ↔ At (binary δ) h i = At (binary δ) h j := by
    constructor
    · intro he
      funext x y
      apply propext
      rw [← level, ← level, he]
    · intro he
      funext x y
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      apply propext
      rw [level, level, he]
  refine ⟨ψ, c, e z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [show ψ = widen (rename e δ) a from rfl, widen_length, Nat.sub_add_cancel hk]
  · have s : rename e δ (e z) false = e z := by
      rw [rename, Equiv.symm_apply_apply, loop]
    exact ⟨_, by unfold ψ widen; rw [s]⟩
  · intro x
    obtain ⟨w, hw⟩ := reach (e.symm x)
    have hit := mem_image (rename e δ) w (e z)
    rw [rename_walk, hw, Equiv.apply_symm_apply] at hit
    exact ⟨w.length, widen_reach _ _ _ _ _ hit⟩
  · obtain ⟨x, hx⟩ := red
    exact ⟨by simp only [c, Function.comp_apply, Equiv.symm_apply_apply, blue],
      e x, by simp only [c, Function.comp_apply, Equiv.symm_apply_apply, hx]⟩
  · intro p
    rw [← tail p]
    simp only [Tail, eq]
  · apply count_ge
    intro i j le he
    apply (tail _).mp
    apply propagate δ h (s := i)
    rw [Nat.add_sub_of_le le]
    exact (eq i j).mp he

theorem exact_list {k : ℕ} (hk : 2 ≤ k) (l : List ℕ) (ne : l ≠ [])
    (pos : ∀ a ∈ l, 0 < a) : Exact (l.sum + 1) k (l : Multiset ℕ).lcm := by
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
      exact fun i _ => Multiset.dvd_lcm (l.get_mem (e i))
    · apply Multiset.lcm_dvd.mpr
      intro b hb
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (show b ∈ l from hb)
      have d : q (e.symm j) ∣ Finset.univ.lcm q := Finset.dvd_lcm (Finset.mem_univ _)
      simpa only [q, Equiv.apply_symm_apply] using d
  have pin : ∃ b, ∀ i, q i = 2 → q b = 2 := by
    by_cases hit : ∃ i, q i = 2
    · obtain ⟨b, hb⟩ := hit
      exact ⟨b, fun _ _ => hb⟩
    · exact ⟨0, fun i hi => (hit ⟨i, hi⟩).elim⟩
  obtain ⟨b, hb⟩ := pin
  rw [← total, ← period]
  apply transport_exact hk (Cycles.size q) (Cycles.step q Cycles.succIndex b)
    (Cycles.color q) none rfl (Cycles.reachable q b) rfl
  · exact ⟨Cycles.slot q b 0, by simp [Cycles.slot, Cycles.color]⟩
  · exact Cycles.exact_tail _ _ _ hb

theorem exact_permutation {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (σ : Equiv.Perm (Fin n)) :
    Exact (n + 1) k (orderOf σ) := by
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
  have result := exact_list hk parts.toList ne pos
  rwa [Multiset.sum_toList, total, Multiset.coe_toList, period] at result

/-- Specializing `exact_permutation` to an order-maximizing permutation gives
Landau's number on `n - 1` letters as an exact eventual period. -/
theorem exact_landau (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    Exact n k (landau (n - 1)) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨σ, _, eq⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Equiv.Perm (Fin n))) Finset.univ_nonempty orderOf
    change Exact (n + 1) k (landau n)
    unfold landau
    rw [eq]
    exact exact_permutation (by omega) hk σ

end NP13
