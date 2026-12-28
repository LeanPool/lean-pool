/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.AllLengths
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Eventual periods from a common return word

A common return word forces an eventual period. Here no assumption on the other binary column
is needed.
-/

@[expose] public section

namespace NP13
variable {Q B : Type}

/-- A shift that works on an entire tail of the actual coded substitutions. -/
def Tail (φ : Q → List Q) (h : Q → B) (d : ℕ) : Prop :=
  ∃ s, ∀ n, s ≤ n → At φ h n = At φ h (n + d)

/-- Determinism propagates equality between two layers through every later layer. -/
theorem propagate (δ : Q → Bool → Q) (h : Q → B) {s d : ℕ}
    (eq : At (binary δ) h s = At (binary δ) h (s + d)) :
    Tail (binary δ) h d := by
  refine ⟨s, ?_⟩
  intro n le
  induction le with
  | refl => exact eq
  | step i ih =>
    funext x y
    apply propext
    rw [Nat.succ_add, at_next, at_next, ih]

/-- If every state returns on the same word, its length is an eventual
    period, even if the other words induce arbitrary transitions. -/
theorem common_return [Finite Q] (δ : Q → Bool → Q) (h : Q → B)
    {w : List Bool} {d : ℕ} (len : w.length = d) (back : ∀ x, w.foldl δ x = x) :
    Tail (binary δ) h d := by
  let F := At (binary δ) h
  have cut (n : ℕ) (x y : Q) (a : F (n + d) x y) : F n x y := by
    apply (at_iff_rel δ h n x y).mpr
    intro u hu
    have b := (at_iff_rel δ h (n + d) x y).mp a (w ++ u)
      (by rw [List.length_append, hu, len, Nat.add_comm])
    simpa only [List.foldl_append, back] using b
  have mono (i j : ℕ) (le : i ≤ j) (x y : Q) (a : F (j * d) x y) : F (i * d) x y := by
    induction le with
    | refl => exact a
    | step j ih =>
      rw [Nat.succ_mul] at a
      exact ih (cut _ x y a)
  have rep : ∃ i j : ℕ, i < j ∧ F (i * d) = F (j * d) := by
    obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => F (i * d))
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i, j, lt, eq⟩
    · exact ⟨j, i, gt, eq.symm⟩
  obtain ⟨i, j, lt, eq⟩ := rep
  apply propagate δ h (s := i * d)
  change F (i * d) = F (i * d + d)
  funext x y
  apply propext
  refine ⟨?_, cut _ x y⟩
  intro a
  rw [eq] at a
  have b := mono (i + 1) j lt x y a
  rwa [Nat.succ_mul] at b

namespace Cycles
variable {I : Type} (q : I → ℕ) (next : I → I) (base : I)

theorem zeroes (i : I) (x : ZMod (q i)) (n : ℕ) :
    (List.replicate n false).foldl (step q next base) (slot q i x) =
      slot q i (x + n) := by
  induction n with
  | zero => rw [Nat.cast_zero, add_zero]; rfl
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append, ih, Nat.cast_succ, ← add_assoc]
    rfl

theorem zeroes_start (n : ℕ) :
    (List.replicate n false).foldl (step q next base) none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.foldl_append, ih]; rfl

theorem common_zeroes [Fintype I] (x : State q) :
    (List.replicate (Finset.univ.lcm q) false).foldl (step q next base) x = x := by
  rcases x with _ | ⟨i, u⟩
  · exact zeroes_start q next base _
  · have mod0 : ((Finset.univ.lcm q : ℕ) : ZMod (q i)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_lcm (Finset.mem_univ i))
    exact (zeroes q next base i u _).trans (by rw [mod0, add_zero]; rfl)

theorem exact_tail [Fintype I] [∀ i, NeZero (q i)]
    (pin : ∀ i, q i = 2 → q base = 2) (d : ℕ) :
    Tail (sub q next base) (color q) d ↔ Finset.univ.lcm q ∣ d := by
  constructor
  · rintro ⟨s, per⟩
    have a := recover pin (Nat.le_add_right s d) (per s (le_refl _))
    rwa [Nat.add_sub_cancel_left] at a
  · rintro ⟨k, rfl⟩
    have h := common_return (step q next base) (color q)
      (List.length_replicate (n := Finset.univ.lcm q) (a := false)) (common_zeroes q next base)
    obtain ⟨s, h⟩ := h
    refine ⟨s, ?_⟩
    intro n hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.trans (h _ (by omega))

end Cycles
end NP13
