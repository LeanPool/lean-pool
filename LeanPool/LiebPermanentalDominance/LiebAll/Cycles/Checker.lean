/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Interval
import Mathlib.Tactic.FieldSimp

/-! # Integer endpoint tests

Horner evaluation rounds up, and repeated squaring rounds down. Keeping
one coefficient list for every slope avoids a second rounding of the
coefficients. The exponential test uses its own fixed scale.
-/

public section

namespace LiebAll.Cycles

open Real

/-- Evaluate at `a/b` with divisions rounded upwards. -/
@[expose] def horner (p : List ℕ) (a b : ℕ) (k : ℕ := 0) : ℕ :=
  match p with
  | [] => 0
  | c :: q =>
    let d := (k+1)*b
    c + (horner q a b (k+1) * a + (d-1)) / d

theorem ceilDiv_ge (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d ≤ ((↑((n + (d-1)) / d) : ℝ)) := by
  have hn := Nat.lt_div_mul_add (a := n + (d-1)) hd
  have h : n ≤ (n + (d-1)) / d * d := by omega
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < d)).mpr
  exact_mod_cast h

theorem egf_le_horner (p : List ℕ) (a b k : ℕ) (hb : 0 < b) :
    egf p (a / (b : ℝ)) k ≤ horner p a b k := by
  induction p generalizing k with
  | nil => simp only [egf, horner, Nat.cast_zero, le_refl]
  | cons c q ih =>
    simp only [egf, horner, Nat.cast_add c]
    apply add_le_add_right
    apply le_trans (mul_le_mul_of_nonneg_left (ih (k+1)) (by positivity))
    apply le_trans _ (ceilDiv_ge _ _ (by positivity))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by field_simp)

/-- Scale used in repeated squaring. -/
@[expose] def scale : ℕ := 2^112

theorem scale_pos : 0 < scale := by decide +kernel

/-- A fixed-point lower power obtained by repeated squaring and downward rounding. -/
@[expose] def squareDown (v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 =>
    let y := squareDown v k
    y*y / scale

theorem squareDown_le (v : ℕ) {x : ℝ} (hv : (v : ℝ) ≤ scale * exp x) (k : ℕ) :
    (squareDown v k : ℝ) ≤ scale * exp (2^k * x) := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  induction k with
  | zero => simpa only [squareDown, pow_zero, one_mul] using hv
  | succ k ih =>
    have h : (squareDown v (k+1) : ℝ) * scale ≤ (squareDown v k : ℝ) * squareDown v k := by
      exact_mod_cast Nat.div_mul_le_self (squareDown v k * squareDown v k) scale
    apply le_of_mul_le_mul_right _ hs
    refine h.trans ((mul_self_le_mul_self (Nat.cast_nonneg _) ih).trans_eq ?_)
    rw [show (2:ℝ)^(k+1) * x = 2^k * x + 2^k * x by rw [pow_succ]; ring, exp_add]
    ring

/-- Lower bound on `scale * exp (a/b)`. -/
@[expose] def lower (a b : ℕ) : ℕ := squareDown (scale + a * 2^60 / b) 52

theorem lower_le (a b : ℕ) (hb : 0 < b) :
    (lower a b : ℝ) ≤ scale * exp (a / (b : ℝ)) := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let x := a / (b : ℝ) / 2^52
  have h : (↑(a * 2^60 / b : ℕ) : ℝ) ≤ scale * x := by
    apply le_of_mul_le_mul_right _ hb'
    have hdiv : (↑(a * 2^60 / b : ℕ) : ℝ) * b ≤ a * 2^60 := by
      exact_mod_cast Nat.div_mul_le_self (a * 2^60) b
    apply hdiv.trans_eq
    simp only [x, scale, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hbase : (↑(scale + a * 2^60 / b : ℕ) : ℝ) ≤ scale * exp x := by
    rw [Nat.cast_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp x) hs.le)
    linarith only [h]
  have hpow := squareDown_le _ hbase 52
  rw [show (2:ℝ)^52 * x = a / b by dsimp [x]; field_simp] at hpow
  exact hpow

/-- Integer endpoint check for the desired scale `S` and exponent `c/d`. -/
@[expose] def test (S : ℕ) (p : List ℕ) (a b c d : ℕ) : Bool :=
  decide (0 < b ∧ 0 < d ∧ horner p a b * scale ≤ S * lower c d)

theorem test_sound {S : ℕ} {p : List ℕ} {a b c d : ℕ} (h : test S p a b c d = true)
    {x z : ℝ} (hx : x = a / (b : ℝ)) (hz : c / (d : ℝ) ≤ z) :
    egf p x ≤ S * exp z := by
  obtain ⟨hb,hd,hcheck⟩ := of_decide_eq_true h
  subst x
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  apply (egf_le_horner p a b 0 hb).trans
  apply le_of_mul_le_mul_right _ hs
  have ht : (horner p a b : ℝ) * scale ≤ S * (lower c d : ℝ) := by exact_mod_cast hcheck
  rw [mul_assoc, mul_comm (exp _)]
  exact ht.trans (mul_le_mul_of_nonneg_left
    ((lower_le c d hd).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz) hs.le))
    (Nat.cast_nonneg _))

end LiebAll.Cycles
