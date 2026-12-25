/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Core
import all LeanPool.ColumnGeometry.Core
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy of the column sums

Pair counts are indexed by sums of two coordinate functionals. Character identities
relate the zero label to the number of codewords of weight 24.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.PairEnergy
open Finset

noncomputable section

/-- An additive functional on the code, including the zero functional. -/
abbrev Label (C : Code) := C →+ ZMod 2

variable (C : Code)

/-- Coordinate evaluation, viewed as an additive functional. -/
def col (i : Position) : Label C := ⟨⟨fun x => x.val i, rfl⟩, fun _ _ => rfl⟩

open scoped Classical in
/-- Number of pairs of distinct positions whose columns sum to the given label. -/
def count (l : Label C) : ℤ :=
  ∑ i : Position, ∑ j : Position, if i < j ∧ col C i + col C j = l then 1 else 0

section

variable [Fintype C] [Fintype (Label C)]

omit [Fintype (Label C)] in
open scoped Classical in
private theorem char (l : Label C) :
    ∑ x : C, sign (l x) = if l = 0 then (Fintype.card C : ℤ) else 0 := by
  have z : (∀ x, l x = 0) ↔ l = 0 := ⟨fun h => AddMonoidHom.ext h, by rintro rfl; intro; rfl⟩
  simp only [orthogonal, z]

open scoped Classical in
private theorem card : Fintype.card (Label C) = Fintype.card C := by
  have dual (x : C) : ∑ l : Label C, sign (l x) =
      if x = 0 then (Fintype.card (Label C) : ℤ) else 0 := by
    let f : Label C →+ ZMod 2 := ⟨⟨fun l => l x, rfl⟩, fun _ _ => rfl⟩
    have z : (∀ l, f l = 0) ↔ x = 0 := by
      constructor
      · intro h
        exact Subtype.ext (funext fun i => h (col C i))
      · intro h l
        change l x = 0
        rw [h, map_zero]
    exact (orthogonal f).trans (by simp only [z])
  have h := sum_comm (s := (univ : Finset C)) (t := (univ : Finset (Label C)))
    (f := fun x l => sign (l x))
  simp_rw [dual, char] at h
  simpa using h

open scoped Classical in
/-- Character sum of the column pair counts at a codeword. -/
private def wave (x : C) : ℤ := ∑ l : Label C, count C l * sign (l x)

omit [Fintype C] in
open scoped Classical in
private theorem square (x : C) :
    (signedWeight x.val) ^ 2 = 48 + 2 * wave C x := by
  let f (i j : Position) := if i < j then sign (x.val i) * sign (x.val j) else (0 : ℤ)
  have w : wave C x = ∑ i, ∑ j, f i j := by
    unfold wave count
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    change (∑ l : Label C, (if i < j ∧ col C i + col C j = l then (1 : ℤ) else 0) * sign (l x)) = _
    by_cases h : i < j
    · simp [h, f, ite_mul, AddMonoidHom.add_apply, sign_add, col]
    · simp [h, f]
  have part (i j : Position) : sign (x.val i) * sign (x.val j) =
      (if i = j then 1 else 0) + f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.ne, not_lt.mpr h.le]
    · subst j; simp [f, sign]; split <;> norm_num
    · simp [f, h, h.ne', not_lt.mpr h.le, mul_comm]
  have rev : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [w, signedWeight, sq, sum_mul]
  conv_lhs => simp only [mul_sum, part, sum_add_distrib, rev]
  simp
  ring

open scoped Classical in
private theorem transform (l : Label C) :
    ∑ x : C, wave C x * sign (l x) = (Fintype.card C : ℤ) * count C l := by
  have piece (u : Label C) :
      ∑ x : C, count C u * sign (u x) * sign (l x) =
        if u = l then count C u * (Fintype.card C : ℤ) else 0 := by
    have z : u + l = 0 ↔ u = l := by
      constructor
      · intro h
        apply AddMonoidHom.ext
        intro x
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (DFunLike.congr_fun h x)
      · rintro rfl
        apply AddMonoidHom.ext
        intro x
        exact (by decide : ∀ a : ZMod 2, a + a = 0) (u x)
    simp only [mul_assoc, ← sign_add, ← AddMonoidHom.add_apply, ← mul_sum]
    rw [char, z]
    split <;> simp
  unfold wave
  simp only [sum_mul]
  rw [sum_comm]
  simp_rw [piece]
  simp [mul_comm]

open scoped Classical in
private theorem energy (size : Fintype.card C = 256) (hw : AllowedWeights C) :
    ∑ l : Label C, (count C l) ^ 2 = 5232 - 16 * count C 0 := by
  have row (x : C) : wave C x ^ 2 =
      192 - 16 * wave C x + if x = 0 then 1290240 else 0 := by
    have e := square C x
    rw [signed_eq] at e
    by_cases h : x = 0
    · subst x
      simp [weight] at e
      rw [show wave C 0 = 1128 by omega]
      norm_num
    rw [ite_eq_right h]
    rcases hw x h with h | h | h <;> norm_num [h] at e
    · rw [show wave C x = 8 by omega]; norm_num
    · rw [show wave C x = -24 by omega]; norm_num
    · rw [show wave C x = 8 by omega]; norm_num
  have pl : ∑ x : C, wave C x ^ 2 =
      (Fintype.card C : ℤ) * ∑ l : Label C, (count C l) ^ 2 := by
    have expand (x : C) : wave C x ^ 2 =
        ∑ l : Label C, count C l * (wave C x * sign (l x)) := by
      simp_rw [mul_left_comm (count C _) (wave C x)]
      rw [← mul_sum, sq]
      rfl
    simp_rw [expand]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro l _
    rw [← mul_sum, transform]
    ring
  have av := transform C 0
  simp only [AddMonoidHom.zero_apply, sign, ite_true, mul_one, size] at av
  simp_rw [row] at pl
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at pl
  simp [size, av] at pl
  omega

omit [Fintype (Label C)] in
open scoped Classical in
private theorem maximum (size : Fintype.card C = 256) (hw : AllowedWeights C) :
    count C 0 ≤ 10 := by
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have mass : ∑ l : Label C, count C l = 1128 := by
    have t := square C 0
    rw [signed_eq] at t
    simp [weight, wave, sign] at t
    omega
  have gap (l : Label C) : 0 ≤ (count C l) ^ 2 - 9 * count C l + 20 := by
    rcases le_or_gt (count C l) 4 with h | h
    · nlinarith
    · have lo : 5 ≤ count C l := by omega
      nlinarith
  have h := single_le_sum (s := univ) (f := fun l => (count C l) ^ 2 - 9 * count C l + 20)
    (fun l _ => gap l) (mem_univ 0)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mass, energy C size hw] at h
  simp only [sum_const, card_univ, card C, size, nsmul_eq_mul] at h
  by_contra! high
  have lo : 11 ≤ count C 0 := by omega
  norm_num at h
  linarith [sq_nonneg (count C 0 - 11)]

omit [Fintype (Label C)] in
open scoped Classical in
private theorem central (size : Fintype.card C = 256) (hw : AllowedWeights C) :
    ((univ.filter (fun x : C => weight x.val = 24)).card : ℤ) + 8 * count C 0 = 99 := by
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have row (x : C) : wave C x =
      8 - (if weight x.val = 24 then 32 else 0) + if x = 0 then 1120 else 0 := by
    have e := square C x
    rw [signed_eq] at e
    by_cases h : x = 0
    · subst x; simp [weight] at e ⊢; omega
    rw [ite_eq_right h]
    rcases hw x h with h | h | h <;> norm_num [h] at e ⊢ <;> omega
  have av := transform C 0
  simp only [AddMonoidHom.zero_apply, sign, ite_true, mul_one, size] at av
  simp_rw [row] at av
  rw [sum_add_distrib, sum_sub_distrib] at av
  simp [sum_ite, size] at av
  omega

omit [Fintype (Label C)] in
open scoped Classical in
theorem weight24_at_least_nineteen (dim : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) :
    19 ≤ (univ.filter (fun x : C => weight x.val = 24)).card := by
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have hi := maximum C size hw
  have eq := central C size hw
  omega

end

open scoped Classical in
theorem equal_pairs_le_ten (dim : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) :
    (∑ i : Position, ∑ j : Position, if i < j ∧ (∀ x : C, x.val i = x.val j)
      then (1 : ℤ) else 0) ≤ 10 := by
  let : Fintype C := Fintype.ofFinite C
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have h := maximum C size hw
  have hit (i j : Position) : col C i + col C j = 0 ↔ ∀ x : C, x.val i = x.val j := by
    constructor
    · intro he x
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (DFunLike.congr_fun he x)
    · intro he
      apply AddMonoidHom.ext
      intro x
      exact (by decide : ∀ a b : ZMod 2, a = b → a + b = 0) _ _ (he x)
  refine le_trans (le_of_eq ?_) h
  unfold count
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs with a b b
  · rfl
  · exact (b ⟨a.1, (hit i j).mpr a.2⟩).elim
  · exact (a ⟨b.1, (hit i j).mp b.2⟩).elim
  · rfl

end

end LeanPool.ColumnGeometry.PairEnergy
