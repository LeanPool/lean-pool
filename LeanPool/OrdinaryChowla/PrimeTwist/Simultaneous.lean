/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Families of simultaneous approximations

Partition fractional parts into cells and subtract one common anchor.
The multipliers remain one-separated even when different multipliers
give the same vector of integer coefficients.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] {B J : ℕ} {R a b : ℝ} {ℓ : α → ℝ}

/-- Simultaneous approximations with unit-separated multipliers. -/
structure Approximations (L : Finset ℕ) (h : ℕ → ℝ) (k : ℕ → α → ℤ)
    (ℓ : α → ℝ) (B : ℕ) (R : ℝ) : Prop where
  sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → 1 ≤ |h i - h j|
  height : ∀ i ∈ L, |h i| ≤ R
  close : ∀ i ∈ L, ∀ t, (B : ℝ) * |h i * ℓ t - (k i t : ℝ)| ≤ 1

/-- Index of the cell containing the fractional part of `a` among `B` equal cells. -/
def fractCell (hB : 0 < B) (a : ℝ) : Fin B :=
  ⟨⌊(B : ℝ) * Int.fract a⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _)
    (Int.fract_nonneg _))).mpr
    (mul_lt_of_lt_one_right (by exact_mod_cast hB) (Int.fract_lt_one _))⟩

theorem fractCell_dist (hB : 0 < B) (h : fractCell hB a = fractCell hB b) :
    (B : ℝ) * |(a - b) - ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ 1 := by
  have h₁ : ⌊(B : ℝ) * Int.fract a⌋₊ = ⌊(B : ℝ) * Int.fract b⌋₊ := congrArg Fin.val h
  have ha := Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg a))
  have hb := Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg b))
  have ha' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract a)
  have hb' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract b)
  rw [h₁] at ha ha'
  have hid : (a - b) - ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) = Int.fract a - Int.fract b := by
    rw [Int.cast_sub]
    linarith [Int.floor_add_fract a, Int.floor_add_fract b]
  rw [hid, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B), ← abs_mul, abs_le]
  constructor <;> linarith

theorem exists_approximations (ℓ : α → ℝ) (hB : 0 < B) (hJ : 0 < J) :
    ∃ (L : Finset ℕ) (h : ℕ → ℝ) (k : ℕ → α → ℤ), J ≤ L.card ∧
      Approximations L h k ℓ B ((B : ℝ) ^ Fintype.card α * J) := by
  classical
  let R := B ^ Fintype.card α * J
  let f := fun n : ℕ => fun t => fractCell hB ((n : ℝ) * ℓ t)
  have hcard : (univ : Finset (α → Fin B)).card * J ≤ (range R).card := by
    simp [R]
  obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun n _ => mem_univ _) ⟨f 0, mem_univ _⟩ hcard
  let L := (range R).filter fun n => f n = c
  obtain ⟨n₀, hn₀⟩ := card_pos.mp (hJ.trans_le hc)
  let h := fun n : ℕ => (n : ℝ) - n₀
  let k := fun (n : ℕ) (t : α) => ⌊(n : ℝ) * ℓ t⌋ - ⌊(n₀ : ℝ) * ℓ t⌋
  refine ⟨L, h, k, hc, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    unfold h
    rw [sub_sub_sub_cancel_right]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [abs_sub_comm]
      have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [le_abs_self ((j : ℝ) - i)]
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i : ℝ) - j)]
  · intro i hi
    have h₀ : (n₀ : ℝ) < (R : ℝ) := by
      exact_mod_cast mem_range.mp (mem_filter.mp hn₀).1
    have h₁ : (i : ℝ) < (R : ℝ) := by
      exact_mod_cast mem_range.mp (mem_filter.mp hi).1
    unfold R at h₀ h₁
    push_cast at h₀ h₁
    unfold h
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n₀, Nat.cast_nonneg (α := ℝ) i]
  · intro i hi t
    have he : f i = f n₀ := (mem_filter.mp hi).2.trans (mem_filter.mp hn₀).2.symm
    unfold h k
    rw [sub_mul]
    exact fractCell_dist hB (congrFun he t)

variable {L : Finset ℕ} {h : ℕ → ℝ} {k : ℕ → α → ℤ}

omit [Fintype α] in
theorem Approximations.coord (H : Approximations L h k ℓ B R) (hB : 0 < B)
    (hℓ : ∀ t, |ℓ t| ≤ 1) {i : ℕ} (hi : i ∈ L) (t : α) :
    |(k i t : ℝ)| ≤ R + 1 := by
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hs : |h i * ℓ t - (k i t : ℝ)| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) hB₁).trans (H.close i hi t)
  have hm : |h i * ℓ t| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hℓ t)).trans (H.height i hi)
  rw [abs_le] at hs hm ⊢
  constructor <;> linarith

omit [Fintype α] in
theorem Approximations.same_coord (H : Approximations L h k ℓ B R) {i j : ℕ}
    (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j) (he : k i = k j) (t : α) :
    (B : ℝ) * |ℓ t| ≤ 2 := by
  have hi' := H.close i hi t
  have hj' := H.close j hj t
  rw [he] at hi'
  have h₁ := H.sep i hi j hj hij
  calc
    _ ≤ (B : ℝ) * (|h i - h j| * |ℓ t|) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) h₁) (Nat.cast_nonneg _)
    _ = (B : ℝ) * |(h i * ℓ t - k j t) - (h j * ℓ t - k j t)| := by
      rw [← abs_mul, sub_mul, sub_sub_sub_cancel_right]
    _ ≤ (B : ℝ) * (|h i * ℓ t - k j t| + |h j * ℓ t - k j t|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _)
    _ ≤ _ := by linarith

end Chowla.PrimeTwist.Spectrum
