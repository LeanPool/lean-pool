/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Quadratic

/-!
# Injectivity for a quadratic form with simple spectrum
-/

@[expose] public section

noncomputable section
namespace Conic
open MvPolynomial
open Niven (Q)

/-- The three diagonal coefficients are nonzero and pairwise distinct. -/
structure Simple (a b c : ℝ) : Prop where
  na : a ≠ 0
  nb : b ≠ 0
  nc : c ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

/-- Determinant of the diagonal coefficient block in the quartic Laplacian equations. -/
def determinant (a b c : ℝ) :=
  (5 * a + b + c) * (a + 5 * b + c) * (a + b + 5 * c) + a * (a + 5 * b + c) * (a + b + 5 * c) +
    b * (5 * a + b + c) * (a + b + 5 * c) + c * (5 * a + b + c) * (a + 5 * b + c)

theorem det_nonzero {a b c : ℝ} (s : Simple a b c)
    (h : 3 * a + 3 * b + c = 0 ∨ 3 * a + b + 3 * c = 0 ∨ a + 3 * b + 3 * c = 0) :
    determinant a b c ≠ 0 := by
  have hc := s.nc; have hb := s.nb; have ha := s.na
  unfold determinant
  rcases h with h|h|h
  · have eq : c = -3 * (a + b) := by linarith
    have hn : a + b ≠ 0 := fun h => hc (by linarith)
    have hh : 96 * (a - b) ^ 2 * (a + b) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr s.ab))) hn
    rw [eq]
    convert hh using 2
    ring
  · have hn : a + c ≠ 0 := fun h' => hb (by linarith)
    have hh : 96 * (a - c) ^ 2 * (a + c) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr s.ac))) hn
    rw [show b = -3 * (a + c) by linarith]
    convert hh using 2
    ring
  · have hn : b + c ≠ 0 := fun h' => ha (by linarith)
    have hh : 96 * (b - c) ^ 2 * (b + c) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr s.bc))) hn
    rw [show a = -3 * (b + c) by linarith]
    convert hh using 2
    ring

theorem sparse {p q r x y z : ℝ} (hp : p * x = 0) (hq : q * y = 0) (hr : r * z = 0)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (h : x + y + z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases mul_eq_zero.mp hp with h₁|h₁ <;> rcases mul_eq_zero.mp hq with h₂|h₂ <;>
    rcases mul_eq_zero.mp hr with h₃|h₃ <;> constructor <;> try constructor
  all_goals
    first
    | linarith
    | exact (pq (by linarith)).elim
    | exact (pr (by linarith)).elim
    | exact (qr (by linarith)).elim

theorem kernel_injective {a b c x y z d e f : ℝ} (s : Simple a b c)
    (hx : (5 * a + b + c) * x + a * (x + y + z) = 0)
    (hy : (a + 5 * b + c) * y + b * (x + y + z) = 0)
    (hz : (a + b + 5 * c) * z + c * (x + y + z) = 0)
    (hd : (3 * a + 3 * b + c) * d = 0) (he : (3 * a + b + 3 * c) * e = 0)
    (hf : (a + 3 * b + 3 * c) * f = 0)
    (hs : x + y + z + d + e + f = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have ab := s.ab; have ac := s.ac; have bc := s.bc
  have ht : x + y + z = 0 := by
    by_cases h : 3 * a + 3 * b + c = 0 ∨ 3 * a + b + 3 * c = 0 ∨ a + 3 * b + 3 * c = 0
    · have h' : determinant a b c * (x + y + z) = 0 := by
        unfold determinant
        linear_combination (a + 5 * b + c) * (a + b + 5 * c) * hx +
          (5 * a + b + c) * (a + b + 5 * c) * hy +
          (5 * a + b + c) * (a + 5 * b + c) * hz
      exact (mul_eq_zero.mp h').resolve_left (det_nonzero s h)
    push Not at h
    linarith [(mul_eq_zero.mp hd).resolve_left h.1,
      (mul_eq_zero.mp he).resolve_left h.2.1, (mul_eq_zero.mp hf).resolve_left h.2.2]
  rw [ht, mul_zero, add_zero] at hx hy hz
  obtain ⟨hl, hm, hn⟩ := sparse hx hy hz (by intro h; apply ab; linarith)
    (by intro h; apply ac; linarith) (by intro h; apply bc; linarith) ht
  exact ⟨hl, hm, hn, sparse hd he hf (by intro h; apply bc; linarith)
    (by intro h; apply ac; linarith) (by intro h; apply ab; linarith) (by linarith)⟩
end Conic
end
