/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Bins

/-!
# Removing ties

Multiply capacity and weights by M = 4(n+1); subtract the zero-based
rank of the item in an arbitrary enumeration. Even a triple with repeated
labels loses less than M. The equivalence below holds for every column.
-/
@[expose] public section

namespace SlotTree.Bins
open Finset
noncomputable section

variable {I : Type} [Fintype I] {C b : ℕ} {w v : I → ℕ}

open scoped Classical in
theorem separate_scaled (h : TwoThree C w) :
    ∃ D : ℕ, ∃ v : I → ℕ, D = 4 * (Fintype.card I + 1) * C ∧ TwoThree D v ∧ Function.Injective v ∧
      ∀ p : I → ℕ, ((∑ i, p i * v i) ≤ D ↔ (∑ i, p i * w i) ≤ C) := by
  let n := Fintype.card I
  let M := 4 * (n + 1)
  let a := fun i => (Fintype.equivFin I i).val
  let u := fun i => M * w i - a i
  have small (i) : a i < n := (Fintype.equivFin I i).isLt
  have big : M = 4 * (n + 1) := rfl
  have range : TwoThree (M * C) u := by
    intro i
    have hl := Nat.mul_le_mul_left M (show C + 1 ≤ 4 * w i from (h i).1)
    have hu := Nat.mul_le_mul_left M (show 2 * w i + 1 ≤ C from (h i).2)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm M 4] at hl
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm M 2] at hu
    have := small i
    unfold u
    omega
  have eq (i) : M * w i = u i + a i := by
    have := (range i).1
    unfold u at *
    omega
  have apart (i j) (hlt : w i < w j) : u i < u j := by
    have e := Nat.mul_le_mul_left M (show w i + 1 ≤ w j from hlt)
    rw [Nat.mul_add, Nat.mul_one, eq, eq] at e
    have := small j
    omega
  refine ⟨M * C, u, rfl, range, ?_, ?_⟩
  · intro i j hij
    rcases lt_trichotomy (w i) (w j) with l | l | l
    · exact absurd hij (apart i j l).ne
    · apply (Fintype.equivFin I).injective
      apply Fin.ext
      change a i = a j
      have := eq i
      rw [l, eq j, hij] at this
      omega
    · exact absurd hij.symm (apart j i l).ne
  · intro p
    have total : M * (∑ i, p i * w i) = (∑ i, p i * u i) + ∑ i, p i * a i := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [Nat.mul_left_comm, eq, Nat.mul_add]
    constructor
    · intro hv
      have h3 := at_most_three range hv
      have loss : (∑ i, p i * a i) ≤ 3 * n := by
        apply le_trans (sum_le_sum (s := univ) (fun i _ =>
          Nat.mul_le_mul_left (p i) (small i).le))
        rw [← sum_mul]
        exact Nat.mul_le_mul_right n h3
      by_contra! hbad
      have hi := Nat.mul_le_mul_left M (show C + 1 ≤ ∑ i, p i * w i from hbad)
      rw [Nat.mul_add, Nat.mul_one] at hi
      omega
    · intro hw
      have := Nat.mul_le_mul_left M hw
      omega

open scoped Classical in
theorem separate (h : TwoThree C w) :
    ∃ D : ℕ, ∃ v : I → ℕ, TwoThree D v ∧ Function.Injective v ∧
      ∀ p : I → ℕ, ((∑ i, p i * v i) ≤ D ↔ (∑ i, p i * w i) ≤ C) := by
  obtain ⟨D, v, _, rest⟩ := separate_scaled h
  exact ⟨D, v, rest⟩

open scoped Classical in
theorem distinct_scaled (range : TwoThree C w) (full : Full C w)
    (yes : Packs C w (b + 1)) (no : ¬ Packs C w b) :
    ∃ D : ℕ, ∃ v : I → ℕ, D = 4 * (Fintype.card I + 1) * C ∧
      TwoThree D v ∧ Function.Injective v ∧ Full D v ∧
      Packs D v (b + 1) ∧ ¬ Packs D v b := by
  obtain ⟨D, u, scale, hu, inj, eq⟩ := separate_scaled range
  have same {a : ℕ} (f : I → Fin a) : Fits D u f ↔ Fits C w f := by
    apply forall_congr'
    intro j
    have H := eq (fun i => if f i = j then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at H
    convert H using 2 <;> apply sum_congr rfl <;> intros <;> split_ifs <;> rfl
  refine ⟨D, u, scale, hu, inj, ?_, ?_, ?_⟩
  · obtain ⟨B, hB, p, x, hp, hx, hs, hc⟩ := full
    exact ⟨B, hB, p, x, fun j => ⟨(eq _).mpr (hp j).1, (hp j).2⟩, hx, hs, hc⟩
  · obtain ⟨f, h⟩ := yes
    exact ⟨f, (same f).mpr h⟩
  · rintro ⟨f, h⟩
    exact no ⟨f, (same f).mp h⟩

open scoped Classical in
theorem distinct_instance (range : TwoThree C w) (full : Full C w)
    (yes : Packs C w (b + 1)) (no : ¬ Packs C w b) :
    ∃ D : ℕ, ∃ v : I → ℕ, TwoThree D v ∧ Function.Injective v ∧ Full D v ∧
      Packs D v (b + 1) ∧ ¬ Packs D v b := by
  obtain ⟨D, v, _, rest⟩ := distinct_scaled range full yes no
  exact ⟨D, v, rest⟩

end
end SlotTree.Bins
