/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Roles
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Positivity.Finset

/-!
# Full fractional solutions

The last r items form a separate fractional triple system: give each
cyclic triple weight 1/3. This variant needs just r ≥ 3 and yields
LP = n/3 even when 3 does not divide n.
-/

@[expose] public section

namespace SlotTree
open Bins Finset
noncomputable section

open scoped Classical in
private theorem triples {I B : Type} [Fintype I] [Fintype B] {w : I → ℕ} {C : ℕ}
    (a b c : B → I) (x : B → ℝ)
    (legal : ∀ j, w (a j) + w (b j) + w (c j) ≤ C)
    (diff : ∀ j, a j ≠ b j ∧ a j ≠ c j ∧ b j ≠ c j)
    (pos : ∀ j, 0 ≤ x j)
    (cover : ∀ F : I → ℝ, (∑ j, x j * (F (a j) + F (b j) + F (c j))) = ∑ i, F i) :
    Full C w := by
  let p := fun (j : B) (i : I) => (if a j = i then 1 else 0 : ℕ) +
    (if b j = i then 1 else 0) + (if c j = i then 1 else 0)
  refine ⟨B, inferInstance, p, x, ?_, pos, ?_, ?_⟩
  · intro j
    constructor
    · simpa [p, add_mul, sum_add_distrib, ite_mul] using legal j
    · intro _ i
      obtain ⟨h₁, h₂, h₃⟩ := diff j
      dsimp [p]
      split_ifs <;> first | decide | grind
  · intro i
    have := cover (fun u => if u = i then 1 else 0)
    simpa [p] using this
  · have := cover (fun _ => 1)
    simp only [← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    linarith

variable {k r G t : ℕ} {P : ThreeLists k}

open scoped Classical in
private theorem copies (ht : 0 < t) (u : Fin (k * t) ≃ Fin k × Fin t) (F : Fin k → ℝ) :
    (∑ i, (1 / (t : ℝ)) * F (u i).1) = ∑ i, F i := by
  rw [u.sum_comp (fun j => (1 / (t : ℝ)) * F j.1), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have hn : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp [hn]

open scoped Classical in
theorem fractional (h : Strong P G) (ht : 0 < t) (hp : P.Plan t) (hr : 3 ≤ r) :
    Full (144 * G) (weights P G r) := by
  obtain ⟨x, y, z, legal⟩ := hp
  let : NeZero r := ⟨by omega⟩
  let d : Fin r := ⟨1, by omega⟩
  let e : Fin r := ⟨2, by omega⟩
  let X : Fin k → Items k r := fun i => .inl (.inl i)
  let Y : Fin k → Items k r := fun i => .inl (.inr (.inl i))
  let Z : Fin k → Items k r := fun i => .inl (.inr (.inr i))
  let U : Fin r → Items k r := Sum.inr
  let A : Fin (k * t) ⊕ Fin r → Items k r := Sum.elim (fun i => X (x i).1) U
  let B : Fin (k * t) ⊕ Fin r → Items k r := Sum.elim (fun i => Y (y i).1) (fun a => U (a + d))
  let D : Fin (k * t) ⊕ Fin r → Items k r := Sum.elim (fun i => Z (z i).1) (fun a => U (a + e))
  refine triples A B D (Sum.elim (fun _ => 1 / (t : ℝ)) (fun _ => 1 / 3)) ?_ ?_ ?_ ?_
  · rintro (i|i)
    · exact (one_each h _ _ _).mpr (legal i)
    · change 48 * G + 48 * G + 48 * G ≤ 144 * G
      omega
  · rintro (i|i)
    · simp [A, B, D, X, Y, Z]
    · have hd : d ≠ 0 := by intro h'; have := congrArg Fin.val h'; simp [d] at this
      have he : e ≠ 0 := by intro h'; have := congrArg Fin.val h'; simp [e] at this
      have de : d ≠ e := by intro h'; have := congrArg Fin.val h'; simp [d, e] at this
      simp [A, B, D, U, hd, he, de]
  · rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity
  · intro F
    have shift (v : Fin r) : (∑ i, F (U (i + v))) = ∑ i, F (U i) :=
      Equiv.sum_comp (Equiv.addRight v) (fun i => F (U i))
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (f := F)]
    simp only [A, B, D, Sum.elim_inl, Sum.elim_inr, mul_add, sum_add_distrib]
    rw [copies ht x (fun i => F (X i)), copies ht y (fun i => F (Y i)),
        copies ht z (fun i => F (Z i))]
    simp only [← mul_sum, shift, Fintype.sum_sum_type]
    unfold X Y Z U
    ring

open scoped Classical in
/-- No padding: only the rows of the given plan are used. -/
theorem fractional_core (h : Strong P G) (ht : 0 < t) (hp : P.Plan t) :
    Full (144 * G) (weights P G 0) := by
  obtain ⟨x, y, z, legal⟩ := hp
  let X : Fin k → Items k 0 := fun i => .inl (.inl i)
  let Y : Fin k → Items k 0 := fun i => .inl (.inr (.inl i))
  let Z : Fin k → Items k 0 := fun i => .inl (.inr (.inr i))
  refine triples (fun i => X (x i).1) (fun i => Y (y i).1) (fun i => Z (z i).1)
    (fun _ => 1 / (t : ℝ)) (fun i => (one_each h _ _ _).mpr (legal i))
    (by simp [X, Y, Z]) (by intros; positivity) ?_
  intro F
  simp only [mul_add, sum_add_distrib]
  rw [copies ht x (fun i => F (X i)), copies ht y (fun i => F (Y i)),
      copies ht z (fun i => F (Z i))]
  simp [X, Y, Z, Fintype.sum_sum_type, add_assoc]

end
end SlotTree
