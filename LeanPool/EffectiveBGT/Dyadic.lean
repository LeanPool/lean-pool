/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Packing

/-! # Dyadic in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
open Finset
variable {G : Type} {L : Local G} (C : Chart L)

open Classical in
/-- Uniform packing at dyadic scales. Central removal consumes one
unit of D and can increase the leading coefficient P. -/
def Packing (D P : ℕ) : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1 / 10 → ∀ {α : Type} [Fintype α] (f : α → G),
    C.Packed a (a / 2 ^ n) f → Fintype.card α ≤ P * (2 ^ n) ^ D

open Classical in
theorem inv_total {x y : G} (le : C.d x + C.d y ≤ 1) :
    L.inv (L.total x y) = L.total (L.inv y) (L.inv x) := by
  have p := C.binary (x := x) (y := y) (by linarith)
  have q := C.binary (x := L.inv y) (y := L.inv x) (by rw [C.inv, C.inv]; linarith)
  exact C.cancel.2.2 _ trivial _ trivial _ trivial _ trivial p q

open Classical in
theorem dist_symm {x y : G} (le : C.d x + C.d y ≤ 1) : C.dist x y = C.dist y x := by
  unfold dist
  rw [← C.inv (L.total _ _), C.inv_total (by rw [C.inv]; exact le),
    inverse_of_left (L.rightInv _)]

open Classical in
theorem left_undo {x y : G} (le : 2 * C.d x + C.d y ≤ 1) :
    L.total (L.inv x) (L.total x y) = y := by
  rw [← C.assoc (by rw [C.inv]; linarith), L.total_eq (L.leftInv _), L.total_eq (L.left _)]

open Classical in
theorem left_isometry {x y z : G} (le : 3 * C.d x + 2 * C.d y + 2 * C.d z ≤ 1) :
    C.dist (L.total x y) (L.total x z) = C.dist y z := by
  have p := C.nn x
  have q := C.nn y
  have r := C.nn z
  have b := C.total_le (x := x) (y := z) (by linarith)
  unfold dist
  rw [C.inv_total (by linarith), C.assoc (by rw [C.inv, C.inv]; linarith),
    C.left_undo (by linarith)]

open Classical in
theorem cover_at {a s : ℝ} (pos : 0 < s) (le : a ≤ 1 / 10) {α : Type} [Finite α]
    (f : α → G) (small : ∀ i, C.d (f i) ≤ a) :
    ∃ B : Finset α, C.Packed a s (fun i : ↥B => f i.val) ∧
      ∀ i, ∃ j ∈ B, C.dist (f j) (f i) < s := by
  let := Fintype.ofFinite α
  let ok := fun B : Finset α => ∀ i ∈ B, ∀ j ∈ B, C.dist (f i) (f j) < s → i = j
  let S := univ.filter ok
  have emp : ∅ ∈ S := mem_filter.mpr ⟨mem_univ _, by simp [ok]⟩
  obtain ⟨B, hB, maximal⟩ := exists_max_image S Finset.card ⟨_, emp⟩
  have sep := (mem_filter.mp hB).2
  refine ⟨B, ⟨fun i => small _, fun i j d => Subtype.ext (sep i i.property j j.property d)⟩,?_⟩
  intro i
  by_contra! away
  have out : i ∉ B := by
    intro hi
    have d := away i hi
    rw [dist, L.total_eq (L.leftInv _), C.unit] at d
    linarith
  have add : insert i B ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj k hk near
    rcases mem_insert.mp hj with rfl|u <;> rcases mem_insert.mp hk with rfl|v
    · rfl
    · rw [C.dist_symm (by linarith [small j, small k])] at near
      exact False.elim (not_lt_of_ge (away k v) near)
    · exact False.elim (not_lt_of_ge (away j u) near)
    exact sep j u k v near
  have b := maximal _ add
  rw [card_insert_of_notMem out] at b
  omega

open Classical in
theorem cover {a : ℝ} (pos : 0 < a) (le : a ≤ 1 / 10) {α : Type} [Finite α]
    (f : α → G) (small : ∀ i, C.d (f i) ≤ a) :
    ∃ B : Finset α, C.Packed a (a / 2) (fun i : ↥B => f i.val) ∧
      ∀ i, ∃ j ∈ B, C.dist (f j) (f i) < a / 2 := by
  exact C.cover_at (by positivity) le f small

open Classical in
theorem dyadic_of_le_pow {P D : ℕ} (p : C.HalfPacking P) (hD : P ≤ 2 ^ D) :
    C.Packing D P := by
  intro n
  induction n with
  | zero =>
    intro a pos le α inst f hf
    simp only [pow_zero, one_pow, mul_one]
    exact p a pos le f ⟨hf.1, fun i j lt => hf.2 i j (by simp; linarith)⟩
  | succ n ih =>
    intro a pos le α inst f hf
    obtain ⟨B, pk, cover⟩ := C.cover pos le f hf.1
    have card : B.card ≤ P := by simpa using p a pos le _ pk
    have sub (j : α) : (univ.filter (fun i => C.dist (f j) (f i) < a / 2)).card ≤ P * (2 ^ n) ^ D
        := by
      let S := univ.filter (fun i => C.dist (f j) (f i) < a / 2)
      let g := fun i : ↥S => L.total (L.inv (f j)) (f i)
      have pack : C.Packed (a / 2) (a / 2 / 2 ^ n) g := by
        refine ⟨fun i => (mem_filter.mp i.property).2.le,?_⟩
        intro u v near
        have e : C.dist (g u) (g v) = C.dist (f u.val) (f v.val) := by
          apply C.left_isometry
          rw [C.inv]
          linarith [hf.1 j, hf.1 u, hf.1 v]
        rw [e, div_div] at near
        exact Subtype.ext (hf.2 _ _ (by rw [pow_succ']; exact near))
      simpa only [Fintype.card_coe] using ih (a / 2) (by positivity) (by linarith) g pack
    have bound : Fintype.card α ≤ ∑ j ∈ B, (univ.filter (fun i => C.dist (f j) (f i) < a /
        2)).card := by
      simp only [card_filter]
      rw [sum_comm]
      have e : Fintype.card α = ∑ _ : α, (1 : ℕ) := by simp
      rw [e]
      apply sum_le_sum
      intro i _
      obtain ⟨j, hj, b⟩ := cover i
      exact le_trans (by simp [b]) (single_le_sum
        (f := fun k => if C.dist (f k) (f i) < a / 2 then (1 : ℕ) else 0)
        (by intros; omega) hj)
    calc
      _ ≤ _ := bound
      _ ≤ ∑ _ ∈ B, P * (2 ^ n) ^ D := sum_le_sum fun j _ => sub j
      _ = B.card * (P * (2 ^ n) ^ D) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 ^ D * (P * (2 ^ n) ^ D) := Nat.mul_le_mul_right _ (card.trans hD)
      _ = _ := by rw [pow_succ, mul_pow]; ring

open Classical in
/-- A half-scale cover costs at most one factor of P per halving. -/
theorem dyadic_clog {P : ℕ} (p : C.HalfPacking P) :
    C.Packing (Nat.clog 2 P) P :=
  C.dyadic_of_le_pow p (Nat.le_pow_clog (by decide) P)

open Classical in
theorem dyadic {P : ℕ} (p : C.HalfPacking P) : C.Packing P P :=
  C.dyadic_of_le_pow p Nat.lt_two_pow_self.le

end BGT.Local.Chart
