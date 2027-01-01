/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Strips
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Direct recovery on consecutive samples

For a polynomial f of degree strictly below b, evaluation at 2b distinct
points determines Y - fX when X has b coefficients and Y has 2b.
Taking coefficients in powers of z-r makes the diagonal f(r).
We do not construct an inverse Vandermonde circuit.
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Interpolation
open Slopes.Strips

open Classical in
/-- A function represented by a rational polynomial of degree strictly less than b. -/
def Low (b : ℕ) (f : ℚ → ℚ) : Prop :=
  ∃ p : Polynomial ℚ, p.natDegree < b ∧ ∀ t, p.eval t = f t

variable {b n m : ℕ} {f g : ℚ → ℚ} {r : ℚ}

open Polynomial in
open Classical in
lemma low_series (a : ℕ → ℚ) (r : ℚ) (hn : n ≤ b) (hb : 0 < b) :
    Low b (fun t ↦ poly (t - r) n a) := by
  refine ⟨∑ i ∈ range n, (X - C r) ^ i * C (a i), ?_, ?_⟩
  · apply lt_of_le_of_lt _ (show b - 1 < b by omega)
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hm := mem_range.mp hi
    apply natDegree_mul_le.trans
    rw [natDegree_C, add_zero]
    apply natDegree_pow_le.trans
    rw [natDegree_X_sub_C, mul_one]
    omega
  · intro t
    simp [poly, Polynomial.eval_finsetSum]

open Classical in
lemma low_poly (a : ℕ → ℚ) (hb : 0 < b) : Low b (fun t ↦ poly t b a) := by
  simpa using low_series a 0 le_rfl hb

open Classical in
lemma Low.sub (hf : Low b f) (hg : Low b g) : Low b (fun t ↦ f t - g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hv⟩ := hg
  exact ⟨p - q, lt_of_le_of_lt (Polynomial.natDegree_sub_le ..) (max_lt hp hq),
    by simp [Polynomial.eval_sub, he, hv]⟩

open Classical in
lemma Low.mul (hf : Low n f) (hg : Low m g) : Low (n + m) (fun t ↦ f t * g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hv⟩ := hg
  exact ⟨p * q, lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega),
    by simp [Polynomial.eval_mul, he, hv]⟩

open Classical in
lemma sample (hf : Low b f) (hg : Low b g) {u : Fin b → ℚ}
    (hu : Function.Injective u) (he : ∀ i, f (u i) = g (u i)) :
    ∀ t, f t = g t := by
  obtain ⟨p, hp, h⟩ := hf.sub hg
  change ∀ t, p.eval t = f t - g t at h
  have hz : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hu
    (fun i ↦ by rw [h, he, sub_self]) (by simpa using hp)
  intro t
  apply sub_eq_zero.mp
  rw [← h, hz, Polynomial.eval_zero]

open Classical in
lemma constant_read (hf : Low b f) (hb : 0 < b) {u : Fin (b + b) → ℚ}
    (hu : Function.Injective u)
    (hn : n + 1 ≤ b) (hm : m + 1 ≤ b + b)
    (x y : ℕ → ℚ)
    (he : ∀ i, poly (u i - r) (m + 1) y = f (u i) * poly (u i - r) (n + 1) x) :
    y 0 = f r * x 0 := by
  have hh := sample (low_series y r hm (by omega))
    (hf.mul (low_series x r hn hb)) hu he r
  simpa [poly_succ] using hh

open Classical in
lemma decode (hf : Low b f) (hb : 0 < b) {u : Fin (b + b) → ℚ}
    (hu : Function.Injective u) (hr : ∀ i, u i ≠ r)
    (hn : n ≤ b) (hm : n ≤ m) (hl : m ≤ b + b)
    (x y : ℕ → ℚ)
    (he : ∀ i, poly (u i - r) m y = f (u i) * poly (u i - r) n x)
    (hxy : ∀ i < n, y i = f r * x i → x i = 0 ∧ y i = 0) :
    (∀ i < n, x i = 0) ∧ (∀ i < m, y i = 0) := by
  induction n generalizing x y m with
  | zero =>
    have hz : Low (b + b) (fun _ ↦ (0 : ℚ)) :=
      ⟨0, by simp only [Polynomial.natDegree_zero]; omega, by simp⟩
    have hpoly := sample (low_series y r hl (by omega)) hz hu
      (fun i ↦ by simpa [poly] using he i)
    refine ⟨by simp, ?_⟩
    intro i hi
    by_contra hne
    obtain ⟨c, hc, ht⟩ := grows y ⟨i, hi, hne⟩
    obtain ⟨t, h⟩ := ht.exists
    have hv := hpoly (t + r)
    rw [add_sub_cancel_right] at hv
    rw [hv, abs_zero] at h
    exact (not_lt_of_ge h) hc
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨hx, hy⟩ := hxy 0 (by omega) (constant_read hf hb hu hn hl x y he)
      have hh (i : Fin (b + b)) :
          poly (u i - r) m (fun j ↦ y (j + 1)) =
            f (u i) * poly (u i - r) n (fun j ↦ x (j + 1)) := by
        have ht := he i
        rw [poly_succ, poly_succ, hx, hy, add_zero, add_zero, mul_left_comm (f _)] at ht
        exact mul_left_cancel₀ (sub_ne_zero.mpr (hr i)) ht
      obtain ⟨h1, h2⟩ := ih (m := m) (by omega) (by omega) (by omega)
        (fun j ↦ x (j + 1)) (fun j ↦ y (j + 1)) hh (fun i hi ↦ hxy (i + 1) (by omega))
      constructor
      · intro i hi
        cases i with
        | zero => exact hx
        | succ i => exact h1 i (by omega)
      · intro i hi
        cases i with
        | zero => exact hy
        | succ i => exact h2 i (by omega)

end Slopes.Interpolation
