/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Strips

/-!
# Regrouping and heights

A polynomial in one distinguished variable is written in two digits,
of degrees below b in each of z and z^b. Sampling both digits at
integers of at most 2b bits increases log-height by at most 2b(2b+1).
The total degree in the other variables never increases.
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Interpolation
open Slopes.Total Slopes.Strips
variable {R : List ℚ} {s t r x y : ℚ} {b n d D h H c : ℕ}

open Classical in
lemma zero_eval (R : List ℚ) (d h : ℕ) : Eval R d h 0 := by
  simpa using eval_integer R d h (a := 0) (by simp)

open Classical in
lemma grow_eval (he : Eval R d h x) (hd : d ≤ D) (hh : h ≤ H) :
    Eval R D H x := by
  induction R generalizing d D x with
  | nil =>
    rw [Eval] at he ⊢
    obtain ⟨a, ha, rfl⟩ := he
    exact ⟨a, ha.trans (pow_le_pow_right₀ (by norm_num) hh), rfl⟩
  | cons t R ih =>
    rw [Eval] at he ⊢
    obtain ⟨m, a, hm, ha, rfl⟩ := he
    exact ⟨m, a, by omega, fun i hi ↦ ih (ha i hi) (by omega), rfl⟩

open Classical in
lemma expand_eval (he : Eval (t :: R) d h x) (hn : d < n) :
    ∃ a : ℕ → ℚ, (∀ i < n, Eval R (d - i) h (a i)) ∧ poly t n a = x := by
  rw [Eval] at he
  obtain ⟨m, a, hm, ha, rfl⟩ := he
  refine ⟨Strips.extend a m, ?_, ?_⟩
  · intro i hi
    unfold Strips.extend
    split
    · exact ha i (by assumption)
    · exact zero_eval ..
  · have ht := poly_extend t m (n - m) a
    rw [Nat.sub_add_cancel (show m ≤ n by omega)] at ht
    exact ht

open Classical in
lemma axpy_eval (hx : Eval R d h x) (hy : Eval R d h y)
    {z : ℤ} (hz : |z| ≤ 2 ^ c) : Eval R d (h + c + 1) (x + (z : ℚ) * y) := by
  induction R generalizing x y d with
  | nil =>
    rw [Eval] at hx hy ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    refine ⟨a + z * b, ?_, by push_cast; rfl⟩
    apply (abs_add_le _ _).trans
    rw [abs_mul, pow_succ, pow_add]
    have hv : (1 : ℤ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul hz hb (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hv (show (0 : ℤ) ≤ 2 ^ h by positivity)]
  | cons t R ih =>
    obtain ⟨a, ha, rfl⟩ := expand_eval hx (Nat.lt_succ_self d)
    obtain ⟨b, hb, rfl⟩ := expand_eval hy (Nat.lt_succ_self d)
    rw [Eval]
    exact ⟨d + 1, _, le_rfl, fun i hi ↦ ih (ha i hi) (hb i hi), poly_linear t z _ a b⟩

open Classical in
lemma eval_at {a : ℕ → ℚ} (ha : ∀ i < n, Eval R d h (a i))
    {z : ℤ} (hz : |z| ≤ 2 ^ c) :
    Eval R d (h + n * (c + 1)) (poly z n a) := by
  induction n generalizing a with
  | zero => simpa [poly] using zero_eval R d h
  | succ n ih =>
    have hh := ih (a := fun i ↦ a (i + 1)) (fun i hi ↦ ha _ (Nat.succ_lt_succ hi))
    have hv := grow_eval (ha 0 (by omega)) le_rfl (Nat.le_add_right h (n * (c + 1)))
    rw [poly_succ, add_comm _ (a 0), show h + (n + 1) * (c + 1) = h + n * (c + 1) + c + 1 by ring]
    exact axpy_eval hv hh hz

open Classical in
lemma block_sum (w : ℕ → ℚ) (b n : ℕ) :
    ∑ i ∈ range (n * b), w i = ∑ j ∈ range n, ∑ i ∈ range b, w (j * b + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

open Classical in
lemma regroup (a : ℕ → ℚ) (b : ℕ) (t : ℚ) :
    poly t (b * b) a =
      poly (t ^ b) b (fun j ↦ poly t b (fun i ↦ a (j * b + i))) := by
  unfold poly
  rw [block_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [pow_add, mul_comm j b, ← pow_mul, mul_assoc]

open Classical in
/-- Evaluate coefficients grouped into a b-by-b block using two independent variables. -/
def twoDigits (a : ℕ → ℚ) (b : ℕ) (u v : ℚ) :=
  poly u b (fun j ↦ poly v b (fun i ↦ a (j * b + i)))

open Classical in
lemma transpose (a : ℕ → ℚ) (b : ℕ) (u v : ℚ) :
    twoDigits a b u v = poly v b (fun i ↦ poly u b (fun j ↦ a (j * b + i))) := by
  simp only [twoDigits, poly, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

open Classical in
lemma specialize {a : ℕ → ℚ} (ha : ∀ i < b * b, Eval R (d - i) h (a i))
    {u v : ℤ} (hu : |u| ≤ 2 ^ (2 * b)) (hv : |v| ≤ 2 ^ (2 * b)) :
    Eval R d (h + 2 * b * (2 * b + 1)) (twoDigits a b u v) := by
  rw [show h + 2 * b * (2 * b + 1) = h + b * (2 * b + 1) + b * (2 * b + 1) by ring]
  apply eval_at _ hu
  intro j hj
  apply eval_at _ hv
  intro i hi
  have he : j * b + i < b * b := by
    calc
      _ < j * b + b := Nat.add_lt_add_left hi _
      _ = (j + 1) * b := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right b hj
  exact grow_eval (ha _ he) (Nat.sub_le ..) le_rfl

end Slopes.Interpolation
