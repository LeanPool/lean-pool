/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import LeanPool.YuHalfStability.QStab.Cert.NatRatCore

/-!
# Exact rational arithmetic over `Nat`: real-number semantics and soundness (toolkit)

`NQ.val`, `ZP.val` and the `val` lemmas of the operations of `QStab.Cert.NatRatCore`, and the
soundness of the
validated upper roots: `x < ru(x, k)^k`, hence `√y ≤ ru(x, 2)` and `y^{1/k} ≤ ru(x, k)` for `0 ≤ y ≤
x`.
-/

@[expose] public section

namespace QStab.Cert

namespace NQ

/-- The real value `n / d`. -/
noncomputable def val (x : NQ) : ℝ := (x.n : ℝ) / (x.d : ℝ)

lemma d_pos (x : NQ) : (0 : ℝ) < x.d := by exact_mod_cast x.hd

lemma d_ne (x : NQ) : (x.d : ℝ) ≠ 0 := (d_pos x).ne'

lemma val_nonneg (x : NQ) : 0 ≤ x.val := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

@[simp] lemma val_ofNat (k : Nat) : (ofNat k).val = k := by simp [val, ofNat]

@[simp] lemma val_mk (a b : Nat) (h : 0 < b) : (⟨a, b, h⟩ : NQ).val = (a : ℝ) / b := rfl

@[simp] lemma val_add (x y : NQ) : (add x y).val = x.val + y.val := by
  have := x.d_ne; have := y.d_ne
  simp only [val, add, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
  field_simp

@[simp] lemma val_mul (x y : NQ) : (mul x y).val = x.val * y.val := by
  simp only [val, mul, Nat.mul_eq, Nat.cast_mul]
  rw [mul_div_mul_comm]

@[simp] lemma val_pow (x : NQ) (k : Nat) : (pow x k).val = x.val ^ k := by
  simp only [val, pow, Nat.pow_eq, Nat.cast_pow, div_pow]

@[simp] lemma val_half (x : NQ) : (half x).val = x.val / 2 := by
  simp only [val, half, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm, div_div]

lemma val_tsub (x y : NQ) : (tsub x y).val = Max.max 0 (x.val - y.val) := by
  have hx := x.d_pos; have hy := y.d_pos
  simp only [val, tsub, Nat.sub_eq, Nat.mul_eq]
  rcases le_total (y.n * x.d) (x.n * y.d) with h | h
  · rw [Nat.cast_sub h, max_eq_right]
    · push_cast; field_simp
    · rw [sub_nonneg, div_le_div_iff₀ hy hx]; exact_mod_cast h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left]
    · simp
    · rw [sub_nonpos, div_le_div_iff₀ hx hy]; exact_mod_cast h

lemma val_tsub_of_le {x y : NQ} (h : y.val ≤ x.val) : (tsub x y).val = x.val - y.val := by
  rw [val_tsub, max_eq_right (sub_nonneg.2 h)]

lemma le_val_tsub (x y : NQ) : x.val - y.val ≤ (tsub x y).val := by
  rw [val_tsub]; exact le_max_right _ _

lemma ble_iff (x y : NQ) : ble x y = true ↔ x.val ≤ y.val := by
  simp only [ble, Nat.ble_eq, Nat.mul_eq, val]
  rw [div_le_div_iff₀ x.d_pos y.d_pos]
  exact_mod_cast Iff.rfl

lemma blt_iff (x y : NQ) : blt x y = true ↔ x.val < y.val := by
  simp only [blt, Nat.blt_eq, Nat.mul_eq, val]
  rw [div_lt_div_iff₀ x.d_pos y.d_pos]
  exact_mod_cast Iff.rfl

@[simp] lemma val_max (x y : NQ) : (max x y).val = Max.max x.val y.val := by
  unfold max
  cases h : ble x y
  · rw [Bool.cond_false, max_eq_left]
    have := (ble_iff x y).not.1 (by simp [h])
    exact (lt_of_not_ge this).le
  · rw [Bool.cond_true, max_eq_right ((ble_iff x y).1 h)]

@[simp] lemma val_min (x y : NQ) : (min x y).val = Min.min x.val y.val := by
  unfold min
  cases h : ble x y
  · rw [Bool.cond_false, min_eq_right]
    have := (ble_iff x y).not.1 (by simp [h])
    exact (lt_of_not_ge this).le
  · rw [Bool.cond_true, min_eq_left ((ble_iff x y).1 h)]

@[simp] lemma val_norm (x : NQ) : (norm x).val = x.val := by
  have hg : 0 < Nat.gcd x.n x.d := Nat.gcd_pos_of_pos_right _ x.hd
  have hg' : ((Nat.gcd x.n x.d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  simp only [val, norm]
  change ((x.n / Nat.gcd x.n x.d : ℕ) : ℝ) / ((x.d / Nat.gcd x.n x.d : ℕ) : ℝ) = _
  rw [Nat.cast_div (Nat.gcd_dvd_left _ _) hg', Nat.cast_div (Nat.gcd_dvd_right _ _) hg']
  have := x.d_ne
  field_simp

end NQ

namespace ZP

/-- The real value `p - n`. -/
noncomputable def val (z : ZP) : ℝ := (z.p : ℝ) - z.n

@[simp] lemma val_mk (a b : Nat) : (⟨a, b⟩ : ZP).val = (a : ℝ) - b := rfl

@[simp] lemma val_add (x y : ZP) : (add x y).val = x.val + y.val := by
  simp only [val, add, Nat.add_eq, Nat.cast_add]; ring

@[simp] lemma val_neg (x : ZP) : (neg x).val = -x.val := by
  simp only [val, neg]; ring

@[simp] lemma val_mulNat (x : ZP) (c : Nat) : (mulNat x c).val = x.val * c := by
  simp only [val, mulNat, Nat.mul_eq, Nat.cast_mul]; ring

lemma leNat_iff (x : ZP) (T : Nat) : leNat x T = true ↔ x.val ≤ T := by
  simp only [leNat, Nat.ble_eq, Nat.add_eq, val]
  constructor
  · intro h
    have : (x.p : ℝ) ≤ T + x.n := by exact_mod_cast h
    linarith
  · intro h
    have : (x.p : ℝ) ≤ T + x.n := by linarith
    exact_mod_cast this

end ZP

lemma ruOfT_spec (k t : Nat) (hk : 0 < k) : t < ruOfT k t ^ k := by
  unfold ruOfT
  simp only [Nat.add_eq, Nat.pow_eq]
  cases h : Nat.blt t ((iroot k t + 1) ^ k)
  · rw [Bool.cond_false]
    calc t < t + 1 := Nat.lt_succ_self t
      _ ≤ (t + 1) ^ k := Nat.le_self_pow hk.ne' _
  · rw [Bool.cond_true]
    simpa using h

lemma ruNum_spec (k : Nat) (hk : 0 < k) (x : NQ) :
    x.n * 2 ^ (40 * k) < ruNum k x ^ k * x.d := by
  have h1 : x.n * 2 ^ (40 * k) / x.d < ruNum k x ^ k := ruOfT_spec k _ hk
  calc x.n * 2 ^ (40 * k) < x.d * (x.n * 2 ^ (40 * k) / x.d + 1) := Nat.lt_mul_div_succ _ x.hd
    _ ≤ x.d * ruNum k x ^ k := Nat.mul_le_mul_left _ h1
    _ = ruNum k x ^ k * x.d := Nat.mul_comm _ _

/-- `x < ru(x, k)^k`. -/
lemma ru_spec (k : Nat) (hk : 0 < k) (x : NQ) : x.val < (ru k x).val ^ k := by
  have h := ruNum_spec k hk x
  have hd := x.d_pos
  simp only [NQ.val, ru, Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat, div_pow]
  rw [div_lt_div_iff₀ hd (by positivity), ← pow_mul]
  exact_mod_cast h

lemma ru_nonneg (k : Nat) (x : NQ) : 0 ≤ (ru k x).val := NQ.val_nonneg _

/-- `√y ≤ ru(x, 2)` whenever `y ≤ x`. -/
lemma sqrt_le_ru {y : ℝ} (x : NQ) (h : y ≤ x.val) : Real.sqrt y ≤ (ru 2 x).val := by
  have h2 := (ru_spec 2 (by norm_num) x).le
  calc Real.sqrt y ≤ Real.sqrt ((ru 2 x).val ^ 2) := Real.sqrt_le_sqrt (h.trans h2)
    _ = (ru 2 x).val := Real.sqrt_sq (ru_nonneg _ _)

/-- `y^{1/k} ≤ ru(x, k)` whenever `0 ≤ y ≤ x`. -/
lemma rpow_le_ru {y : ℝ} (k : Nat) (hk : 0 < k) (x : NQ) (hy : 0 ≤ y) (h : y ≤ x.val) :
    y ^ ((1 : ℝ) / k) ≤ (ru k x).val := by
  have h2 := (ru_spec k hk x).le
  have hr := ru_nonneg k x
  calc y ^ ((1 : ℝ) / k) ≤ ((ru k x).val ^ k) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow hy (h.trans h2) (by positivity)
    _ = (ru k x).val := by rw [one_div, Real.pow_rpow_inv_natCast hr hk.ne']

end QStab.Cert
