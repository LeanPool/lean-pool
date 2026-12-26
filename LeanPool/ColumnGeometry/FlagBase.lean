/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Extremal
public import LeanPool.ColumnGeometry.Flat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import all LeanPool.ColumnGeometry.Core
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Pi

/-!
# Support bounds through dimension five

We use the eight rows of the collision witness, in their original order. Subcodes
of its all-one extension with a blank position omit the all-one word.
-/

@[expose] public section

namespace Flag48
open LeanPool.ColumnGeometry LeanPool.ColumnGeometry.Sharp Finset Module

noncomputable section

open scoped Classical in
/-- The binary field. -/
abbrev K := ZMod 2

open scoped Classical in
/-- The row space of the fixed eight-row matrix. -/
abbrev C := generator.range

open scoped Classical in
/-- The row space extended by the all-one word. -/
def D : Code := C ⊔ Submodule.span K {(1 : Word)}

open scoped Classical in
/-- Coordinates that vanish identically on a subcode. -/
def blank (U : Code) : Finset Position := univ.filter fun i => ∀ x : U, x.val i = 0

open scoped Classical in
/-- Number of positions outside the common zero set. -/
def support (U : Code) : ℕ := 48 - (blank U).card

open scoped Classical in
/-- The two support tables, indexed by rank and including rank zero. -/
def required (extra : Bool) (r : ℕ) : ℕ :=
  [0, 20, 30, 35, 38, 40, 42, if extra then 44 else 46, if extra then 46 else 48, 48][r]?.getD 0

open scoped Classical in
lemma leCD : C ≤ D := le_sup_left

open scoped Classical in
lemma flipWt (x : Word) : (weight (x + 1) : ℤ) + weight x = 48 := by
  have v : signedWeight (x + 1) = - signedWeight x := by
    unfold signedWeight
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => (by decide : ∀ z : K, sign (z + 1) = -sign z) (x i)
  rw [signed_eq, signed_eq] at v
  omega

open scoped Classical in
lemma weights {U : Code} (sub : U ≤ D) (p : (blank U).Nonempty) : AllowedWeights U := by
  obtain ⟨j, hj⟩ := p
  intro u ne
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp (sub u.property)
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rcases (by decide : ∀ z : K, z = 0 ∨ z = 1) z with rfl | rfl
  · simp only [zero_smul, add_zero] at e
    exact spec.2.2 ⟨u.val, e ▸ hx⟩ (fun q => ne (Subtype.ext (congrArg (fun x : C => x.val) q)))
  · rw [one_smul] at e
    have nz : x ≠ 0 := by
      intro he
      have a := (mem_filter.mp hj).2 u
      rw [← e, he, zero_add] at a
      exact one_ne_zero (α := K) a
    have b := flipWt x
    have f : weight x = 20 ∨ weight x = 24 ∨ weight x = 28 :=
      spec.2.2 ⟨x, hx⟩ (fun t => nz (congrArg Subtype.val t))
    rw [← e]
    omega

private lemma average_sum (α : Type) [Fintype α] [Zero α] [DecidableEq α] :
    (∑ x : α, ((8 : ℤ) + if x = 0 then 40 else 0)) = 8 * Fintype.card α + 40 := by
  simp [sum_add_distrib, mul_comm]

private lemma zero_weight : weight (0 : Word) = 0 := by
  simp [weight]

private lemma low_rank_table (r z : ℕ) (b : Bool) (hr : r ≤ 4)
    (a : ((2 ^ r : ℕ) : ℤ) * z ≤ 8 * ((2 ^ r : ℕ) : ℤ) + 40) :
    required b r ≤ 48 - z := by
  interval_cases r <;> norm_num [required] at a ⊢ <;> omega

open scoped Classical in
lemma average (U : Code) (hw : AllowedWeights U) :
    (Fintype.card U : ℤ) * (blank U).card ≤ 8 * Fintype.card U + 40 := by
  have id : ∑ x : U, signedWeight x.val = (Fintype.card U : ℤ) * (blank U).card := by
    unfold signedWeight
    rw [sum_comm]
    have each (i : Position) : (∑ x : U, sign (x.val i)) =
        if ∀ x : U, x.val i = 0 then (Fintype.card U : ℤ) else 0 :=
      orthogonal (PairEnergy.col U i)
    simp only [each, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, blank]
    rw [mul_comm]
  rw [← id]
  calc
    _ ≤ ∑ x : U, ((8 : ℤ) + if x = 0 then 40 else 0) := by
      apply sum_le_sum
      intro x _
      rw [signed_eq]
      by_cases h : x = 0
      · rw [ite_eq_left h, h]
        change (48 : ℤ) - 2 * (weight (0 : Word) : ℤ) ≤ 8 + 40
        rw [zero_weight]
        norm_num
      rw [ite_eq_right h]
      rcases hw x h with t | t | t <;> rw [t] <;> norm_num
    _ = _ := average_sum U

open scoped Classical in
lemma low {U : Code} (sub : U ≤ D) {r : ℕ} (dim : finrank K U = r)
    (hr : r ≤ 5) (b : Bool) : required b r ≤ support U := by
  have n : Fintype.card U = 2 ^ r := by rw [Module.card_eq_pow_finrank (K := K), dim, ZMod.card]
  unfold support
  by_cases p : (blank U).Nonempty
  · have hw := weights sub p
    have a := average U hw
    rw [n] at a
    by_cases eq : r = 5
    · rw [eq] at n ⊢
      have hc : (blank U).card ≤ 8 := by
        refine le_trans (card_le_card ?_) (PairEnergy.fiber_bound U 0 (by exact n) hw)
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, AddMonoidHom.ext (mem_filter.mp hi).2⟩
      change 40 ≤ _
      omega
    exact low_rank_table r (blank U).card b (by omega) a
  · rw [not_nonempty_iff_eq_empty.mp p, card_empty]
    interval_cases r <;> cases b <;> decide

end

end Flag48
