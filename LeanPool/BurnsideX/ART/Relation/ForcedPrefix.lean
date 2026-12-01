/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Find

/-! # Two finite histories with the same forced prefix -/

@[expose] public section

namespace ART

/-- If all next steps agree outside a stopping set, two histories from the
same source meet at the first stopping point of either history. -/
theorem exists_common_stopping_index {α : Type*} (F G : ℕ → α) (N M : ℕ)
    (bounded : α → Prop) (hstart : F 0 = G 0)
    (hN : bounded (F N)) (hM : bounded (G M))
    (hnext : ∀ k, k < N → k < M → ¬bounded (F k) → F k = G k →
      F (k + 1) = G (k + 1)) :
    ∃ k, k ≤ N ∧ k ≤ M ∧ F k = G k ∧ bounded (F k) := by
  classical
  have hex : ∃ k, bounded (F k) := ⟨N, hN⟩
  let k := Nat.find hex
  have hkN : k ≤ N := Nat.find_min' hex hN
  have hk : bounded (F k) := Nat.find_spec hex
  have halign : ∀ i, i ≤ k → i ≤ M ∧ F i = G i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨Nat.zero_le _, hstart⟩
    | succ i ih =>
      intro hi
      obtain ⟨hiM, heq⟩ := ih (by omega)
      have hbad : ¬bounded (F i) := Nat.find_min hex (by omega : i < k)
      have hiM' : i < M := by
        by_contra hnot
        have heqM : i = M := by omega
        exact hbad (by rw [heq, heqM]; exact hM)
      exact ⟨by omega, hnext i (by omega) hiM' hbad heq⟩
  exact ⟨k, hkN, (halign k le_rfl).1, (halign k le_rfl).2, hk⟩

/-- Any interval of a finite pointwise history is a directed chain. -/
theorem reflTransGen_of_finite_history {α : Type*} {R : α → α → Prop}
    (F : ℕ → α) (N : ℕ) (hstep : ∀ i, i < N → R (F i) (F (i + 1)))
    (k : ℕ) (hk : k ≤ N) : Relation.ReflTransGen R (F k) (F N) := by
  have aux : ∀ d k, k + d = N → Relation.ReflTransGen R (F k) (F N) := by
    intro d
    induction d with
    | zero =>
      intro k heq
      have hkN : k = N := by omega
      rw [hkN]
    | succ d ih =>
      intro k heq
      exact (Relation.ReflTransGen.single (hstep k (by omega))).trans
        (ih (k + 1) (by omega))
  exact aux (N - k) k (by omega)

end ART
