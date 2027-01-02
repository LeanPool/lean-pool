/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.ProductLap

/-!
# Quadratic factors in the Niven construction
-/

@[expose] public section

noncomputable section
namespace Niven
open MvPolynomial Conic Finset

/-- Diagonal ternary quadratic form with coefficients `a`, `b` and `c`. -/
def Q (a b c : ℝ) : Form := C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2
/-- Quadratic factor with coefficients reciprocal to the signed differences from the poles. -/
def K (t x : ℝ) : Form := Q (1 / x) (1 / (x - t)) (1 / (x - 1))
/-- Endpoint monomial in the first and last coordinates. -/
def W (e f : ℕ) : Form := X 0 ^ e * X 2 ^ f

theorem Q_homogeneous (a b c : ℝ) : (Q a b c).IsHomogeneous 2 := by
  have hh (r : ℝ) (i : Fin 3) : (C r * X i ^ 2 : Form).IsHomogeneous 2 := by
    simpa using (isHomogeneous_C (σ := Fin 3) r).mul ((isHomogeneous_X ℝ i).pow 2)
  exact ((hh a 0).add (hh b 1)).add (hh c 2)

theorem cross_Q (a b c d e f : ℝ) :
    cross (Q a b c) (Q d e f) = Q (8 * a * d) (8 * b * e) (8 * c * f) := by
  simp only [Q, cross, pow_two, map_add, map_mul, Derivation.leibniz, pderiv_C, pderiv_X_self,
    h01, h02, h10, h12, h20, h21, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, map_ofNat]
  ring

theorem resolve_Q (a x y : ℝ) (h : x ≠ y) (ha : x - a ≠ 0) (hb : y - a ≠ 0) :
    8 * (1 / (x - a)) * (1 / (y - a)) =
      (8 * (1 / (x - y))) * (1 / (y - a)) + (8 * (1 / (y - x))) * (1 / (x - a)) := by
  have hn := sub_ne_zero.mpr h
  have hm := sub_ne_zero.mpr h.symm
  field_simp
  ring

theorem cross_K {x y t : ℝ} (h : x ≠ y) (hx : x ≠ 0 ∧ x ≠ t ∧ x ≠ 1)
    (hy : y ≠ 0 ∧ y ≠ t ∧ y ≠ 1) :
    cross (K t x) (K t y) =
      C (8 * (1 / (x - y))) * K t y + C (8 * (1 / (y - x))) * K t x := by
  have h0 := resolve_Q 0 x y h (sub_ne_zero.mpr hx.1) (sub_ne_zero.mpr hy.1)
  simp only [sub_zero] at h0
  unfold K
  rw [cross_Q, h0, resolve_Q t x y h (sub_ne_zero.mpr hx.2.1) (sub_ne_zero.mpr hy.2.1),
    resolve_Q 1 x y h (sub_ne_zero.mpr hx.2.2) (sub_ne_zero.mpr hy.2.2)]
  simp only [Q, map_add, map_mul]
  ring

theorem lap_W {e f : ℕ} (he : e ≤ 1) (hf : f ≤ 1) :
    lap (W e f) = 0 := by
  have ce : e = 0 ∨ e = 1 := by omega
  have cf : f = 0 ∨ f = 1 := by omega
  rcases ce with rfl|rfl <;> rcases cf with rfl|rfl <;>
    simp [lap, W, Derivation.leibniz, smul_eq_mul]

theorem lap_WQ {e f : ℕ} (he : e ≤ 1) (hf : f ≤ 1) (a b c : ℝ) :
    lap (W e f * Q a b c) = C (2 * ((1 + 2 * e) * a + b + (1 + 2 * f) * c)) * W e f := by
  have ce : e = 0 ∨ e = 1 := by omega
  have cf : f = 0 ∨ f = 1 := by omega
  rcases ce with rfl|rfl <;> rcases cf with rfl|rfl <;>
    simp only [lap, W, Q, pow_zero, pow_one, pow_two, map_add, map_mul, Derivation.leibniz,
      pderiv_C, pderiv_X_self, h01, h02, h10, h12, h20, h21, smul_eq_mul, mul_zero,
      add_zero, zero_add, mul_one, one_mul, map_ofNat, Nat.cast_one, Nat.cast_zero,
        map_one] <;> ring
end Niven
end
