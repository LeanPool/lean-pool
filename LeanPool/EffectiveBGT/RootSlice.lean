/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootRotation

/-! Spectral cut and error estimates, keeping the inverse resolution,
commutator bound and walk speeds separate until the final substitution. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
  {a b d W δ τ : ℝ} {D : ℕ}

theorem projected_bound {x y z p : ℝ} (bp : 1 ≤ b) (ab : b ≤ a) (wp : 0 ≤ W) (dp : 0 ≤ δ)
    (budget : 3 * δ + 5 * (W / b) ≤ d) (hx : a * x ≤ 1) (hy : b * y ≤ 1) (hz : a * z ≤ 1)
    (h : p ≤ δ / a * 2 + W / a * x + (δ / a + 3 * (W / a)) * y + W / b * z) : a * p ≤ d := by
  have b0 : 0 < b := by linarith
  have a0 : 0 < a := b0.trans_le ab
  have xb : x ≤ 1 / b := (show x ≤ 1 / a by rwa [le_div_iff₀ a0, mul_comm]).trans
    (one_div_le_one_div_of_le b0 ab)
  have yb : y ≤ 1 / b := by rwa [le_div_iff₀ b0, mul_comm]
  have y1 : y ≤ 1 := yb.trans (one_div_le_one_div_of_le one_pos bp |>.trans_eq (one_div_one))
  have p1 : a * p ≤ δ * 2 + W * x + (δ + 3 * W) * y + W / b * (a * z) := by
    refine (mul_le_mul_of_nonneg_left h a0.le).trans_eq ?_
    field_simp
  have p2 : W * x ≤ W / b := (mul_le_mul_of_nonneg_left xb wp).trans_eq (by ring)
  have p3 : W * y ≤ W / b := (mul_le_mul_of_nonneg_left yb wp).trans_eq (by ring)
  linarith only [p1, p2, p3, mul_le_of_le_one_right dp y1,
    mul_le_of_le_one_right (div_nonneg wp b0.le) hz, budget]

theorem cut_turn_scalar {x y : ℝ} (ap : 0 < a) (dp : 0 < d) (tp : 0 < τ)
    (budget : 32 * d ^ 2 ≤ τ * W ^ 2) (cut : d⁻¹ ^ 2 * x ≤ y) (le : τ * a ^ 2 * y / 32 ≤ 1) :
    x ≤ (W / a) ^ 2 := by
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at cut
  rw [div_pow, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ tp
  linarith only [mul_le_mul_of_nonneg_left cut (show 0 ≤ τ * a ^ 2 by positivity),
    mul_le_mul_of_nonneg_left le (show 0 ≤ 32 * d ^ 2 by positivity), budget]

theorem cut_form_scalar {x y z : ℝ} (ap : 0 < a) (dp : 0 < d) (xp : 0 ≤ x) (yp : 0 ≤ y)
    (hx : a * x ≤ d⁻¹) (hy : a * y ≤ 1) (h : d * z ≤ d ^ 2 * x ^ 2 + 3 * y ^ 2) :
    a ^ 2 * z ≤ 4 * d⁻¹ := by
  have p := pow_le_pow_left₀ (by positivity) hx 2
  have q := pow_le_pow_left₀ (by positivity) hy 2
  have c := mul_le_mul_of_nonneg_left p (sq_nonneg d)
  rw [mul_pow, inv_pow, mul_inv_cancel₀ (by positivity)] at c
  rw [← div_eq_mul_inv, le_div_iff₀ dp]
  linarith only [c, q, mul_le_mul_of_nonneg_left h (sq_nonneg a)]

/-- A spectral projection with rank, commutation, and energy bounds. -/
structure Cut (Q P : Matrix ι ι ℝ) (D : ℕ) (τ W : ℝ) : Prop where
  idp : P * P = P
  st : star P = P
  rank : P.rank ≤ D ^ 2
  comm : ∀ {a : ℝ}, 0 < a → ∀ {s}, τ * a ^ 2 * turn Q s / 32 ≤ 1 → Commutes P s (W / a)
  quiet : ∀ {a : ℝ}, 0 < a → ∀ {w}, a * len w ≤ 1 → a * len (P *ᵥ w) ≤ (D : ℝ)⁻¹ →
    a ^ 2 * form Q w ≤ 4 * (D : ℝ)⁻¹

theorem select_cut (h : Q.IsHermitian) (m : mass Q ≤ 1) (dp : 0 < D) (tp : 0 < τ)
    (wp : 0 ≤ W) (budget : 32 * (2 * (D : ℝ) ^ 3) ^ 2 ≤ τ * W ^ 2) :
    ∃ P, Cut Q P D τ W := by
  have sm : ∑ i, h.eigenvalues i ^ 2 ≤ ((1 : ℕ) : ℝ) := by
    rw [spectral_mass h, Nat.cast_one]
    exact m
  obtain ⟨t, lo, hi, sep⟩ := Spectral.gap _ _ _ Nat.one_pos dp sm
  simp only [Nat.cast_one, mul_one] at hi sep
  have t0 : 0 ≤ t := le_trans (by positivity) lo
  have t1 : t ≤ 2 * (D : ℝ)⁻¹ := (le_add_of_nonneg_right (by positivity)).trans hi
  obtain ⟨i, s⟩ := projection_laws h t
  refine ⟨_, i, s, cut_rank h dp lo m,?_,?_⟩
  · intro a ap x le
    exact commutes_of_turn (by positivity) (cut_turn_scalar ap
      (by positivity) tp budget (cut_comm h (by positivity) sep (shift x)) le)
  intro a ap w small quiet
  exact cut_form_scalar ap (by positivity) (len_nn _) (len_nn _) quiet small
    (cut_charge h (by positivity) t0 t1 m w)

end BGT.Root
