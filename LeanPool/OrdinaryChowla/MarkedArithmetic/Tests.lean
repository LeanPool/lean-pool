/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tests -/

@[expose] public section
noncomputable section

/-! ## Range -/

section

open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- Small arithmetic parameters at r = log log log X. The location of the
averaging interval is unrestricted. Its integer length is n. -/
structure Range (i n : ℕ) (P U H N L r : ℝ) : Prop where
  large : 100 ≤ r
  slots : (i : ℝ) ≤ 2 * r
  pmin : 1 ≤ P
  pmax : P ≤ exp (exp (4 * r))
  umin : 0 ≤ U
  umax : U ≤ 2
  hmin : 1 ≤ H
  hmax : H ≤ exp (6 * r)
  nmin : 1 ≤ N
  nmax : N ≤ exp (exp (4 * r))
  lmin : 0 ≤ L
  lmax : L ≤ exp (4 * r)
  wide : exp (exp (7 * r)) ≤ n

variable {r U H L N P p : ℝ} {i T n : ℕ}

lemma exp_twice (hr : 100 ≤ r) : 2 * r ≤ exp r := by
  have h := add_one_le_exp (r / 2)
  have h0 : 0 < r := by linarith
  have hh := mul_le_mul h h (by positivity) (exp_pos _).le
  rw [← exp_add, add_halves] at hh
  nlinarith only [hh, hr]

lemma perSlot_bound (hr : 100 ≤ r) (hT : (T : ℝ) ≤ exp r) (hi : (i : ℝ) ≤ 2 * r)
    (hu : U ≤ 2) (hh0 : 0 ≤ H) (hh : H ≤ exp (6 * r))
    (hl : L ≤ exp (4 * r)) :
    perSlot T i U H L ≤ exp (14 * r) := by
  have hpos : 0 < r := by linarith
  have ht := mul_le_mul hT (hi.trans (exp_twice hr)) (Nat.cast_nonneg i) (exp_pos _).le
  rw [← exp_add] at ht
  have h1 : (↑(T * i : ℕ) : ℝ) ≤ exp (6 * r) := by
    rw [Nat.cast_mul]
    exact ht.trans (exp_le_exp.mpr (by linarith only [hpos]))
  have h2 : (T : ℝ) ^ 2 * L ≤ exp (6 * r) := by
    rw [show 6 * r=r + r + 4 * r by ring, exp_add, exp_add]
    apply le_trans (b := T ^ 2 * exp (4 * r)) (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hT) (by positivity)
  have h3 := one_le_exp_iff.mpr (show 0 ≤ 6 * r by positivity)
  have h4 : 6 ≤ exp (2 * r) := by linarith only [add_one_le_exp (2 * r), hr]
  have h5 : 1 + U + (↑(T * i : ℕ) : ℝ) + (T : ℝ) ^ 2 * (2 * L) ≤ exp (8 * r) := by
    rw [show 8 * r=2 * r + 6 * r by ring, exp_add]
    linarith only [h1, h2, h3, hu, mul_le_mul_of_nonneg_right h4 (exp_pos (6 * r)).le]
  unfold perSlot
  rw [show 14 * r=6 * r + 8 * r by ring, exp_add]
  exact (mul_le_mul_of_nonneg_left h5 hh0).trans
    (mul_le_mul_of_nonneg_right hh (exp_pos _).le)

lemma Range.rounding (w : Range i n P U H N L r) (hT : (T : ℝ) ≤ exp r) :
    P * (H * N) ^ (T * i) ≤ n := by
  have hr := w.large
  have hpos : 0 < r := by linarith
  have h4 : 6 * r ≤ exp (4 * r) := by
    have he := exp_twice (show 100 ≤ 4 * r by linarith)
    linarith only [he, hpos]
  have hn := zero_le_one.trans w.nmin
  have hh := zero_le_one.trans w.hmin
  have h5 := mul_le_mul (w.hmax.trans (exp_le_exp.mpr h4)) w.nmax hn (exp_pos _).le
  rw [← exp_add] at h5
  have h6 := mul_le_mul hT (w.slots.trans (exp_twice hr)) (Nat.cast_nonneg i) (exp_pos _).le
  have h7 : exp (4 * r) ≤ exp (6 * r) := exp_le_exp.mpr (by linarith)
  have h8 := mul_le_mul_of_nonneg_right h6 (exp_pos (4 * r)).le
  rw [← exp_add, ← exp_add, show r + r + 4 * r=6 * r by ring] at h8
  have h9 : 3 ≤ exp r := by linarith only [add_one_le_exp r, hr]
  have hw := mul_le_mul_of_nonneg_right h9 (exp_pos (6 * r)).le
  rw [← exp_add, show r + 6 * r=7 * r by ring] at hw
  apply le_trans _ w.wide
  apply (mul_le_mul w.pmax (pow_le_pow_left₀ (by positivity) h5 (T * i))
    (by positivity) (by positivity)).trans
  rw [← exp_natCast_mul, ← exp_add, exp_le_exp, Nat.cast_mul]
  linarith only [h7, h8, hw]

lemma Range.envelope (w : Range i n P U H N L r) (hT : (T : ℝ) ≤ exp r)
    (hp : 64 ≤ p) (hi : 1792 * r * i ≤ p) :
    Envelope T i n P U H N L p := by
  refine ⟨w.pmin, w.umin, w.hmin, w.nmin, w.lmin, w.rounding hT, ?_, hp⟩
  have h := perSlot_bound w.large hT w.slots w.umax (zero_le_one.trans w.hmin) w.hmax w.lmax
  have hr0 : 0 ≤ perSlot T i U H L := by
    have := zero_le_one.trans w.hmin
    have := w.umin
    have := w.lmin
    unfold perSlot
    positivity
  apply (pow_le_pow_left₀ hr0 h _).trans
  rw [← exp_natCast_mul, exp_le_exp]
  linarith only [hi]

/-- The dependence on the number i of slots is linear in the exponent. -/
lemma Range.budget_le (w : Range i n P U H N L r) (hT : (T : ℝ) ≤ exp r)
    {d : ℝ} (hd : P⁻¹ ≤ d) :
    budget T (T * i) n U H N L d ≤
      2 * n * d * exp (14 * r * ((i : ℝ) + 1) * T) := by
  let p := 1792 * r * ((i : ℝ) + 1)
  have hp : 64 ≤ p := by
    unfold p
    linarith only [w.large, mul_nonneg (show 0 ≤ r by linarith only [w.large])
      (Nat.cast_nonneg i)]
  have h' := w.envelope hT hp (by unfold p; linarith only [w.large])
  rw [show 14 * r * ((i : ℝ) + 1)=p / 128 by unfold p; ring]
  exact h'.raw le_rfl w.lmin le_rfl hd

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : ι → Finset ℕ}

omit [DecidableEq κ] in
theorem Range.shifted (w : Range (Fintype.card ι) n P U H N L r)
    (h : Data A P U H N) (hκ : (Fintype.card κ : ℝ) ≤ exp r)
    (z : κ → ℤ) (hz : Function.Injective z)
    (hz' : ∀ i j, ((z i - z j).natAbs : ℝ) ≤ Real.exp L) (a : ℤ) :
    |moment A z a n - n| ≤
      2 * n * P⁻¹ * exp (14 * r * ((Fintype.card ι : ℝ) + 1) * Fintype.card κ) := by
  classical
  exact (h.moment_distinct le_rfl (show Fintype.card (κ × ι) = Fintype.card κ * Fintype.card
    ι by rw [Fintype.card_prod]).le w.lmin z hz hz' a n).trans
    (w.budget_le hκ le_rfl)

omit [DecidableEq κ] in
theorem Range.repeated (w : Range (Fintype.card ι) n P U H N L r)
    (h : Data A P U H N) (hκ : (Fintype.card κ : ℝ) ≤ exp r)
    (z : κ → ℤ) (a : ℤ) :
    moment A z a n ≤
      2 * n * exp (14 * r * ((Fintype.card ι : ℝ) + 1) * Fintype.card κ) := by
  classical
  have he := w.budget_le hκ (inv_le_one_of_one_le₀ w.pmin)
  rw [mul_one] at he
  exact (h.moment_upper (show Fintype.card (κ × ι) = Fintype.card κ * Fintype.card
    ι by rw [Fintype.card_prod]).le w.lmin z a n).trans he

end Chowla.MarkedArithmetic

end

open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- The window detector only needs a low power of log log X as its log budget.
In particular p can be any sufficiently large fixed power of r. -/
structure Tests (R C : ℕ) (p B r : ℝ) : Prop where
  large : 100 ≤ r
  exponent : 2 ≤ C
  vertices : 1 ≤ R
  logBound : 4096 * r ^ 2 ≤ p
  maxLog : p + C ≤ exp (r / (16 * C))
  maxPeriod : B ≤ exp (r / 16)
  period : 0 ≤ B
  size : (R : ℝ) ≤ exp (r / 16)

variable {R C : ℕ} {p B r : ℝ}

/-- Moment order large enough for the given witness complexity and periodic weight. -/
def highOrder (R C : ℕ) (p B : ℝ) := ⌈4 * (R : ℝ) * ((p + C) ^ C + B)⌉₊

lemma Tests.p_lower (h : Tests R C p B r) : 64 ≤ p := by
  nlinarith only [h.large, h.logBound]

lemma Tests.loss (h : Tests R C p B r) :
    (p + C) ^ C + B ≤ 2 * exp (r / 16) := by
  have hc : 0 < (C : ℝ) := Nat.cast_pos.mpr (by have := h.exponent; omega)
  have hp : 0 ≤ p + C := by linarith only [h.p_lower, hc]
  have he := pow_le_pow_left₀ hp h.maxLog C
  rw [← exp_natCast_mul, show (C : ℝ) * (r / (16 * C))=r / 16 by field_simp] at he
  linarith only [he, h.maxPeriod]

lemma Tests.power (h : Tests R C p B r) :
    5 * (R : ℝ) * ((p + C) ^ C + B) ≤ 10 * exp (r / 8) := by
  have hp : 0 ≤ p := by linarith only [h.p_lower]
  have := h.period
  have he := mul_le_mul h.size h.loss (by positivity) (exp_pos _).le
  rw [show r / 8 = r / 16 + r / 16 by ring, exp_add]
  linarith only [he]

lemma ten_mul (hr : 100 ≤ r) : 10 * exp (r / 8) * r ≤ exp r := by
  have h0 : 0 ≤ r := by linarith
  have he := add_one_le_exp (7 * r / 16)
  have h1 := mul_self_le_mul_self (by positivity) he
  rw [← exp_add, show 7 * r / 16 + 7 * r / 16=7 * r / 8 by ring] at h1
  have h2 : 10 * r ≤ exp (7 * r / 8) := by nlinarith only [hr, h1]
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (r / 8)).le
  rw [← exp_add, show 7 * r / 8 + r / 8 = r by ring] at h3
  linarith only [h3]

lemma Tests.power_bound (h : Tests R C p B r) :
    5 * (R : ℝ) * ((p + C) ^ C + B) ≤ exp r / r := by
  rw [le_div_iff₀ (by linarith only [h.large])]
  exact (mul_le_mul_of_nonneg_right h.power (show 0 ≤ r by linarith only [h.large])).trans
    (ten_mul h.large)

lemma Tests.slots (h : Tests R C p B r) :
    (↑(R + highOrder R C p B : ℕ) : ℝ) ≤ exp r := by
  have hp : 0 ≤ p := by linarith only [h.p_lower]
  have h0 := h.period
  have hpos : 0 ≤ 4 * (R : ℝ) * ((p + C) ^ C + B) := by positivity
  have he := Nat.ceil_lt_add_one hpos
  have h1 : (R : ℝ) ≤ exp (r / 8) := h.size.trans
    (exp_le_exp.mpr (by linarith only [h.large]))
  have h2 := ten_mul h.large
  have h3 := mul_le_mul_of_nonneg_right h.large (exp_pos (r / 8)).le
  unfold highOrder
  rw [Nat.cast_add]
  linarith only [h1, h2, h3, he, h.power, add_one_le_exp (r / 8), h.large]

lemma Tests.high (h : Tests R C p B r) :
    4 * (R : ℝ) * ((p + C) ^ C + B) ≤ p * (highOrder R C p B : ℝ) := by
  apply (Nat.le_ceil _).trans
  exact le_mul_of_one_le_left (by positivity) (by linarith only [h.p_lower])

variable {i n : ℕ} {P U H N L : ℝ}

lemma Range.test_envelope (w : Range i n P U H N L r) (h : Tests R C p B r) :
    Envelope (R + highOrder R C p B) i n P U H N L p := by
  apply w.envelope h.slots h.p_lower
  have hr : 0 ≤ r := by linarith only [w.large]
  linarith only [h.logBound, mul_le_mul_of_nonneg_left w.slots hr, sq_nonneg r]

end Chowla.MarkedArithmetic
