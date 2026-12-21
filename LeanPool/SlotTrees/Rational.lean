/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Completion
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Rational inputs for the completion lemma

Clear denominators in all three lists simultaneously. A single positive
factor preserves every admissible triple, not just the input plan.
-/

@[expose] public section

namespace SlotTree.ThreeLists
open Finset
noncomputable section

variable {k t m q : ℕ}

open scoped Classical in
private theorem clear_all {I : Type} [Finite I] (f : I → ℚ) (hf : ∀ i, 0 ≤ f i) :
    ∃ (D : ℕ) (g : I → ℕ), 0 < D ∧ ∀ i, (g i : ℚ) = D * f i := by
  let : Fintype I := Fintype.ofFinite I
  let D := ∏ i, (f i).den
  have pos : 0 < D := prod_pos fun i _ => (f i).den_pos
  have one (i : I) : ∃ n : ℕ, (n : ℚ) = D * f i := by
    obtain ⟨c, hc⟩ := dvd_prod_of_mem (fun j => (f j).den) (mem_univ i)
    refine ⟨c * (f i).num.toNat, ?_⟩
    change D = _ at hc
    rw [hc, Nat.cast_mul, Nat.cast_mul, mul_comm (↑(f i).den : ℚ), mul_assoc,
      Rat.den_mul_eq_num, ← Int.cast_natCast (f i).num.toNat,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hf i))]
  choose g h using one
  exact ⟨D, g, pos, h⟩

open scoped Classical in
theorem scale_rational (s l e : Fin k → ℚ) (nonneg : ∀ i, 0 ≤ s i ∧ 0 ≤ l i ∧ 0 ≤ e i) :
    ∃ P : ThreeLists k, ∀ i j u,
      s i + l j ≤ e u ↔ P.start i + P.duration j ≤ P.finish u := by
  let f : Fin k ⊕ Fin k ⊕ Fin k → ℚ := Sum.elim s (Sum.elim l e)
  have nn (a) : 0 ≤ f a := by
    rcases a with i|i|i
    · exact (nonneg i).1
    · exact (nonneg i).2.1
    · exact (nonneg i).2.2
  obtain ⟨D, g, hd, h⟩ := clear_all f nn
  refine ⟨⟨fun i => g (.inl i), fun j => g (.inr (.inl j)),
    fun u => g (.inr (.inr u))⟩, ?_⟩
  intro i j u
  rw [← mul_le_mul_iff_right₀ (show (0 : ℚ) < D by exact_mod_cast hd), mul_add]
  have hs : (g (.inl i) : ℚ) = D * s i := h _
  have hl : (g (.inr (.inl j)) : ℚ) = D * l j := h _
  have he : (g (.inr (.inr u)) : ℚ) = D * e u := h _
  rw [← hs, ← hl, ← he]
  norm_cast

open scoped Classical in
/-- §6, completion with arbitrary nonnegative rational input coordinates.
The completed coordinates can even be chosen to be natural numbers. -/
theorem complete_rational (s l e : Fin k → ℚ) (nonneg : ∀ i, 0 ≤ s i ∧ 0 ≤ l i ∧ 0 ≤ e i)
    (ht : 0 < t) (x y z : Fin (k * t) ≃ Fin k × Fin t)
    (plan : ∀ a, s (x a).1 + l (y a).1 ≤ e (z a).1)
    (loss : ∀ r (X Y Z : Fin r ↪ Fin k), (∀ a, s (X a) + l (Y a) ≤ e (Z a)) → r + q ≤ k)
    (room : k * (1 + t ^ 2) ≤ m) :
    ∃ Q : ThreeLists m, Q.TightPlan t ∧ Q.deficit ((q + 1) / 2) := by
  obtain ⟨P, h⟩ := scale_rational s l e nonneg
  apply complete_lists (P := P) ht _ _ room
  · exact ⟨x, y, z, fun a => (h _ _ _).mp (plan a)⟩
  · intro r N
    exact loss r N.x N.y N.z (fun a => (h _ _ _).mpr (N.fits a))

end
end SlotTree.ThreeLists
