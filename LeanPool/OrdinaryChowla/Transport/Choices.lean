/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Matrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Finite lists of nearby rational vectors

The rational vectors have no bound on their numerators. Center each
coordinate at the nearest integer multiple of the prescribed global
coefficient before counting possibilities. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport

/-- Maximum distance from the rounded numerator in the search for a rational approximation. -/
def width (Q : ℕ) (E : ℝ) : ℕ := ⌈(Q : ℝ) * E + 1⌉₊
/-- Upper bound on the number of coordinate vectors in the rational search. -/
def choicesCost (D Q : ℕ) (E : ℝ) : ℕ := Q * (2 * width Q E + 1) ^ D

variable {ι : Type*} [Fintype ι] {q Q : ℕ} {E : ℝ} {v x : ι → ℝ}

/-- Candidate fractions of denominator `q` near the real coordinate `a`. -/
def options (Q q : ℕ) (E a : ℝ) : Finset ℝ :=
  let r := (width Q E : ℤ)
  let m := round ((q : ℝ) * a)
  (Icc (-r) r).image fun i : ℤ => ((↑(m + i) : ℝ) / (q : ℝ))

private theorem card_options (Q q : ℕ) (E a : ℝ) :
    (options Q q E a).card ≤ 2 * width Q E + 1 := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

private theorem mem_options {a b : ℝ} (hq : 0 < q) (hQ : q ≤ Q)
    (hb : Whole (q * b)) (he : |a - b| ≤ E) : b ∈ options Q q E a := by
  obtain ⟨z, hz⟩ := hb
  let m := round ((q : ℝ) * a)
  have ha : |(q : ℝ) * a - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have he' : |(q : ℝ) * a - (z : ℝ)| ≤ Q * E := by
    rw [hz, ← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul (Nat.cast_le.mpr hQ) he (abs_nonneg _) (Nat.cast_nonneg _)
  have hdiff : |(↑(z - m) : ℝ)| ≤ (width Q E : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Int.cast_sub, abs_le]
    rw [abs_le] at ha he'
    constructor <;> linarith
  have hi : |z - m| ≤ (width Q E : ℤ) := by exact_mod_cast hdiff
  refine mem_image.mpr ⟨z - m, mem_Icc.mpr (abs_le.mp hi), ?_⟩
  change (↑(m + (z - m)) : ℝ) / q = b
  rw [add_sub_cancel, hz, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')]

/-- All candidate coordinate tuples using one common admissible denominator. -/
def choices (Q : ℕ) (E : ℝ) (v : ι → ℝ) : Finset (ι → ℝ) := by
  classical
  exact (Icc 1 Q).biUnion (fun q => Fintype.piFinset fun i => options Q q E (v i))

theorem card_choices (Q : ℕ) (E : ℝ) (v : ι → ℝ) :
    (choices Q E v).card ≤ choicesCost (Fintype.card ι) Q E := by
  classical
  unfold choices
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, (2 * width Q E + 1) ^ Fintype.card ι := by
      refine sum_le_sum fun q _ => ?_
      rw [Fintype.card_piFinset]
      simpa only [prod_const, card_univ] using
        (prod_le_prod (s := univ) fun i _ => card_options Q q E (v i))
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; rfl

theorem mem_choices (hq : 0 < q) (hQ : q ≤ Q)
    (hx : OnGrid q x) (he : ∀ i, |v i - x i| ≤ E) : x ∈ choices Q E v := by
  classical
  unfold choices
  exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq, hQ⟩,
    Fintype.mem_piFinset.mpr fun i => mem_options hq hQ (hx i) (he i)⟩

end Chowla.Transport
