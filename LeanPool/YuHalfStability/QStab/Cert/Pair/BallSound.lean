/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.Ball
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Generic
public import LeanPool.YuHalfStability.QStab.Stage2.RealArithmetic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# C-B1 arithmetic core: real semantics of the balls (soundness)

Semantics of the fixed-point balls of `QStab/Cert/Pair/Ball.lean` (design `tasks/L3_CB1_DESIGN.md`;
AI-assisted design audit,
§4): `B.mid a = (M - 2^128)/2^64`, `B.rad a = R/2^64`, the conditional membership
`Bmem a x :↔ (a.ok = true → |x - mid| ≤ rad)` (exported), and the raw membership `Bin a x :↔ |x -
mid| ≤ rad`
(the flag is not inspected) used for the raw operations of the jets.

* Raw soundness, for EVERY input ball (saturation residuals are part of the radii): `Bin_addR`,
`Bin_negR`,
  `Bin_mulR`, `Bin_dot2`; under the validity conditions: `Bin_invR` (`B.invV`, symmetric enclosure
  `m/(m²-r²) ± r/(m²-r²)`, `inv_err`), `Bin_sqrtR` (`B.sqrtV`, a-posteriori Newton error `sqrtE`,
  `sqrt_err`);
  `ne_zero_of_invV`, `pos_of_sqrtV`; constants `Bmem_ofRat` (`n/d`, also for `d = 0`).
* Exports: `ballArith_rel : ArithRel realArith ballArith (fun x b => Bmem b x)`, `B.pos_sound`,
`B.sup_sound`.

All lemmas are stated with numerical premises; no tactic ever unfolds the Newton iteration
`B.newton` or the
quotients on symbolic arguments (they are generalized first). This file contains no `sorry`.
-/

@[expose] public section

/-! (scratch, W5) BallSound for W1's variant-N balls: semantics, raw soundness lemmas,
`ballArith_rel`. -/

namespace QStab.Cert.Pair

open QStab.Sec9

/-! ## Semantics -/

/-- Midpoint `m = (M - 2^128) / 2^64`. -/
noncomputable def B.mid (a : B) : ℝ := ((a.M : ℝ) - 2 ^ 128) / 2 ^ 64

/-- Radius `r = R / 2^64`. -/
noncomputable def B.rad (a : B) : ℝ := (a.R : ℝ) / 2 ^ 64

/-- Conditional membership (`ok = false` means no information). -/
def Bmem (a : B) (x : ℝ) : Prop := a.ok = true → |x - a.mid| ≤ a.rad

/-- Raw membership (the flag is not inspected). -/
def Bin (a : B) (x : ℝ) : Prop := |x - a.mid| ≤ a.rad

/-! ## Arithmetic helpers -/

theorem band_eq_true' {x y : Bool} : band x y = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> simp [band]

theorem natsub_cast (p q : ℕ) : ((p - q : ℕ) : ℝ) = (p : ℝ) - q + ((q - p : ℕ) : ℝ) := by
  rcases le_total p q with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

theorem cO_cast : ((B.cO : ℕ) : ℝ) = 2 ^ 128 := by unfold B.cO; norm_num

theorem cO2_cast : ((B.cO2 : ℕ) : ℝ) = 2 * 2 ^ 128 := by unfold B.cO2; norm_num

theorem cC_cast : ((B.cC : ℕ) : ℝ) = 2 ^ 128 * 2 ^ 128 + 2 ^ 128 * 2 ^ 64 := by
  unfold B.cC; norm_num

theorem cC2_cast : ((B.cC2 : ℕ) : ℝ) = 2 * (2 ^ 128 * 2 ^ 128) + 2 ^ 128 * 2 ^ 64 := by
  unfold B.cC2; norm_num

theorem shl_cast (x n : ℕ) : ((Nat.shiftLeft x n : ℕ) : ℝ) = (x : ℝ) * 2 ^ n := by
  rw [show Nat.shiftLeft x n = x * 2 ^ n from Nat.shiftLeft_eq x n]
  push_cast; ring

/-- Floor bounds for `x >>> n`. -/
theorem shr_bounds (x n : ℕ) :
    ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧ (x : ℝ) < ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n
      := by
  rw [show Nat.shiftRight x n = x / 2 ^ n from Nat.shiftRight_eq_div_pow x n]
  have h1 := Nat.div_mul_le_self x (2 ^ n)
  have h2 := Nat.lt_div_mul_add (a := x) (b := 2 ^ n) (by positivity)
  constructor
  · have : (((x / 2 ^ n) * 2 ^ n : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
    push_cast at this; exact this
  · have : (x : ℝ) < (((x / 2 ^ n) * 2 ^ n + 2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith

/-- Floor bounds for `x / d`, `d > 0`. -/
theorem div_bounds (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) < ((x / d : ℕ) + 1) * d := by
  have h1 := Nat.div_mul_le_self x d
  have h2 := Nat.lt_div_mul_add (a := x) (b := d) hd
  constructor
  · exact_mod_cast h1
  · have : (x : ℝ) < (((x / d) * d + d : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith

theorem am_cast (a : B) : (B.am a : ℝ) = |(a.M : ℝ) - 2 ^ 128| := by
  unfold B.am
  change ((a.M - B.cO + (B.cO - a.M) : ℕ) : ℝ) = _
  rcases le_total a.M B.cO with h | h
  · have h' : (a.M : ℝ) ≤ 2 ^ 128 := by rw [← cO_cast]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonpos (by linarith), cO_cast]
    push_cast; ring
  · have h' : (2 : ℝ) ^ 128 ≤ a.M := by rw [← cO_cast]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonneg (by linarith), cO_cast]
    push_cast; ring

/-- Scaled form of the raw membership: `|x·2^64 - (M - 2^128)| ≤ R`. -/
theorem Bin_iff (a : B) (x : ℝ) :
    Bin a x ↔ |x * 2 ^ 64 - ((a.M : ℝ) - 2 ^ 128)| ≤ (a.R : ℝ) := by
  unfold Bin B.mid B.rad
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  have e : x * 2 ^ 64 - ((a.M : ℝ) - 2 ^ 128) = (x - ((a.M : ℝ) - 2 ^ 128) / 2 ^ 64) * 2 ^ 64 := by
    field_simp
  rw [e, abs_mul, abs_of_pos hS, le_div_iff₀ hS]

/-- `|xy - ab| ≤ |a| s + (|b| + s) r` for `|x - a| ≤ r`, `|y - b| ≤ s`. -/
theorem mul_err {x y a b r s : ℝ} (hx : |x - a| ≤ r) (hy : |y - b| ≤ s) :
    |x * y - a * b| ≤ |a| * s + (|b| + s) * r := by
  have hy' : |y| ≤ |b| + s := by
    have := abs_sub_abs_le_abs_sub y b
    linarith
  have e : x * y - a * b = a * (y - b) + (x - a) * y := by ring
  rw [e]
  calc |a * (y - b) + (x - a) * y| ≤ |a * (y - b)| + |(x - a) * y| := abs_add_le _ _
    _ = |a| * |y - b| + |x - a| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * s + r * (|b| + s) := by
        gcongr
        exact (abs_nonneg _).trans hx
    _ = |a| * s + (|b| + s) * r := by ring

/-! ## Raw soundness: sum, negation -/

theorem Bin_addR {a b : B} {x y : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b y) :
    Bin (B.addR a b k) (x + y) := by
  rw [Bin_iff] at *
  change |(x + y) * 2 ^ 64 - (((a.M + b.M - B.cO : ℕ) : ℝ) - 2 ^ 128)| ≤
    ((a.R + b.R + (B.cO - (a.M + b.M)) : ℕ) : ℝ)
  rw [natsub_cast, cO_cast]
  push_cast
  have hr : (0 : ℝ) ≤ ((B.cO - (a.M + b.M) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem Bin_negR {a : B} {x : ℝ} (k : Bool) (ha : Bin a x) : Bin (B.negR a k) (-x) := by
  rw [Bin_iff] at *
  change |(-x) * 2 ^ 64 - (((B.cO2 - a.M : ℕ) : ℝ) - 2 ^ 128)| ≤ ((a.R + (a.M - B.cO2) : ℕ) : ℝ)
  rw [natsub_cast, cO2_cast]
  push_cast
  have hr : (0 : ℝ) ≤ ((a.M - B.cO2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2]

/-! ## Raw soundness: product and fused dot product -/

theorem Bin_mulR {a b : B} {x y : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b y) :
    Bin (B.mulR a b k) (x * y) := by
  rw [Bin_iff] at *
  have hm := mul_err ha hb
  rw [← am_cast, ← am_cast] at hm
  -- abstract the integer data
  change |x * y * 2 ^ 64 - (((Nat.shiftRight (a.M * b.M + B.cC - Nat.shiftLeft (a.M + b.M) 128) 64
    : ℕ) :
      ℝ) - 2 ^ 128)| ≤ (((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 64 + 3 +
        Nat.shiftRight (Nat.shiftLeft (a.M + b.M) 128 - (a.M * b.M + B.cC)) 64 : ℕ) : ℝ))
  have hQ := shl_cast (a.M + b.M) 128
  push_cast at hQ
  generalize hPd : a.M * b.M + B.cC = P at *
  generalize hQd : Nat.shiftLeft (a.M + b.M) 128 = Q at *
  have hP : (P : ℝ) = (a.M : ℝ) * b.M + (2 ^ 128 * 2 ^ 128 + 2 ^ 128 * 2 ^ 64) := by
    rw [← hPd]; push_cast; rw [cC_cast]
  generalize hTd : B.am a * b.R + (B.am b + b.R) * a.R = T at *
  have hT : (T : ℝ) = (B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R := by
    rw [← hTd]
    push_cast
    ring
  obtain ⟨f1, f2⟩ := shr_bounds (P - Q) 64
  obtain ⟨f3, f4⟩ := shr_bounds (Q - P) 64
  obtain ⟨f5, f6⟩ := shr_bounds T 64
  have hPQ := natsub_cast P Q
  generalize Nat.shiftRight (P - Q) 64 = M' at *
  generalize Nat.shiftRight (Q - P) 64 = V' at *
  generalize Nat.shiftRight T 64 = T' at *
  push_cast
  -- the exact product of the midpoints
  set A := (a.M : ℝ) - 2 ^ 128
  set Bb := (b.M : ℝ) - 2 ^ 128
  have hAB : A * Bb = (P : ℝ) - Q - 2 ^ 128 * 2 ^ 64 := by
    rw [hP, hQ]; simp only [A, Bb]; ring
  have key : x * y * 2 ^ 64 = (x * 2 ^ 64) * (y * 2 ^ 64) / 2 ^ 64 := by field_simp
  rw [key]
  have hm' : |(x * 2 ^ 64) * (y * 2 ^ 64) - A * Bb| ≤ (T : ℝ) := by rw [hT]; exact hm
  rw [abs_le] at hm' ⊢
  have hV : (0 : ℝ) ≤ ((Q - P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hV' : (0 : ℝ) ≤ (V' : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hm'.1, hm'.2]

end QStab.Cert.Pair


namespace QStab.Cert.Pair

open QStab.Sec9

theorem Bin_dot2 {x1 y1 x2 y2 : B} {a b c d : ℝ} (k : Bool) (h1 : Bin x1 a) (h2 : Bin y1 b)
    (h3 : Bin x2 c) (h4 : Bin y2 d) : Bin (B.dot2 x1 y1 x2 y2 k) (a * b + c * d) := by
  rw [Bin_iff] at *
  have hm1 := mul_err h1 h2
  have hm2 := mul_err h3 h4
  rw [← am_cast, ← am_cast] at hm1 hm2
  change |(a * b + c * d) * 2 ^ 64 - (((Nat.shiftRight (x1.M * y1.M + x2.M * y2.M + B.cC2 -
      Nat.shiftLeft (x1.M + y1.M + (x2.M + y2.M)) 128) 64 : ℕ) : ℝ) - 2 ^ 128)| ≤
    (((Nat.shiftRight (B.am x1 * y1.R + (B.am y1 + y1.R) * x1.R + (B.am x2 * y2.R + (B.am y2 +
      y2.R) * x2.R))
      64 + 3 + Nat.shiftRight (Nat.shiftLeft (x1.M + y1.M + (x2.M + y2.M)) 128 -
        (x1.M * y1.M + x2.M * y2.M + B.cC2)) 64 : ℕ) : ℝ))
  have hQ := shl_cast (x1.M + y1.M + (x2.M + y2.M)) 128
  push_cast at hQ
  generalize hPd : x1.M * y1.M + x2.M * y2.M + B.cC2 = P at *
  generalize hQd : Nat.shiftLeft (x1.M + y1.M + (x2.M + y2.M)) 128 = Q at *
  have hP : (P : ℝ) = (x1.M : ℝ) * y1.M + (x2.M : ℝ) * y2.M +
      (2 * (2 ^ 128 * 2 ^ 128) + 2 ^ 128 * 2 ^ 64) := by
    rw [← hPd]; push_cast; rw [cC2_cast]
  generalize hTd : B.am x1 * y1.R + (B.am y1 + y1.R) * x1.R + (B.am x2 * y2.R + (B.am y2 + y2.R) *
    x2.R) = T
    at *
  have hT : (T : ℝ) = ((B.am x1 : ℝ) * y1.R + ((B.am y1 : ℝ) + y1.R) * x1.R) +
      ((B.am x2 : ℝ) * y2.R + ((B.am y2 : ℝ) + y2.R) * x2.R) := by
    rw [← hTd]; push_cast; ring
  obtain ⟨f1, f2⟩ := shr_bounds (P - Q) 64
  obtain ⟨f3, f4⟩ := shr_bounds (Q - P) 64
  obtain ⟨f5, f6⟩ := shr_bounds T 64
  have hPQ := natsub_cast P Q
  generalize Nat.shiftRight (P - Q) 64 = M' at *
  generalize Nat.shiftRight (Q - P) 64 = V' at *
  generalize Nat.shiftRight T 64 = T' at *
  push_cast
  set A1 := (x1.M : ℝ) - 2 ^ 128
  set B1 := (y1.M : ℝ) - 2 ^ 128
  set A2 := (x2.M : ℝ) - 2 ^ 128
  set B2 := (y2.M : ℝ) - 2 ^ 128
  have hAB : A1 * B1 + A2 * B2 = (P : ℝ) - Q - 2 ^ 128 * 2 ^ 64 := by
    rw [hP, hQ]; simp only [A1, B1, A2, B2]; ring
  have key : (a * b + c * d) * 2 ^ 64 =
      ((a * 2 ^ 64) * (b * 2 ^ 64) + (c * 2 ^ 64) * (d * 2 ^ 64)) / 2 ^ 64 := by field_simp
  rw [key]
  have hm' : |((a * 2 ^ 64) * (b * 2 ^ 64) + (c * 2 ^ 64) * (d * 2 ^ 64)) - (A1 * B1 + A2 * B2)| ≤
    (T : ℝ) := by
    rw [hT]
    calc |((a * 2 ^ 64) * (b * 2 ^ 64) + (c * 2 ^ 64) * (d * 2 ^ 64)) - (A1 * B1 + A2 * B2)|
        = |((a * 2 ^ 64) * (b * 2 ^ 64) - A1 * B1) + ((c * 2 ^ 64) * (d * 2 ^ 64) - A2 * B2)| := by
          ring_nf
      _ ≤ |(a * 2 ^ 64) * (b * 2 ^ 64) - A1 * B1| + |(c * 2 ^ 64) * (d * 2 ^ 64) - A2 * B2| :=
          abs_add_le _ _
      _ ≤ _ := add_le_add hm1 hm2
  rw [abs_le] at hm' ⊢
  have hV : (0 : ℝ) ≤ ((Q - P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hV' : (0 : ℝ) ≤ (V' : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hm'.1, hm'.2]

/-! ## Inverse -/

/-- Symmetric enclosure of the inverse: `|1/X - A/(A² - R²)| ≤ R/(A² - R²)` for `|X - A| ≤ R < |A|`.
-/
theorem inv_err {X A R : ℝ} (hx : |X - A| ≤ R) (hR : 0 ≤ R) (hRA : R < |A|) :
    |X⁻¹ - A / (A ^ 2 - R ^ 2)| ≤ R / (A ^ 2 - R ^ 2) := by
  have hA2 : R ^ 2 < A ^ 2 := by
    rw [← sq_abs A]
    exact pow_lt_pow_left₀ hRA hR (by norm_num)
  have hD : 0 < A ^ 2 - R ^ 2 := by linarith
  have hXpos : 0 < |X| := by
    have := abs_sub_abs_le_abs_sub A X
    rw [abs_sub_comm] at this
    linarith
  have hX : X ≠ 0 := abs_pos.mp hXpos
  have key : |A ^ 2 - R ^ 2 - A * X| ≤ R * |X| := by
    have he : (X - A) ^ 2 ≤ R ^ 2 := by
      have h := abs_le.mp hx
      nlinarith [h.1, h.2]
    have hsq : (A ^ 2 - R ^ 2 - A * X) ^ 2 ≤ (R * |X|) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [he, hA2, sq_nonneg (X - A), mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hA2.le)]
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have e : X⁻¹ - A / (A ^ 2 - R ^ 2) = (A ^ 2 - R ^ 2 - A * X) / (X * (A ^ 2 - R ^ 2)) := by
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hD, div_le_div_iff₀ (by positivity) hD]
  calc |A ^ 2 - R ^ 2 - A * X| * (A ^ 2 - R ^ 2) ≤ R * |X| * (A ^ 2 - R ^ 2) :=
        mul_le_mul_of_nonneg_right key hD.le
    _ = R * (|X| * (A ^ 2 - R ^ 2)) := by ring

theorem ne_zero_of_invV {a : B} {x : ℝ} (hv : B.invV a = true) (ha : Bin a x) : x ≠ 0 := by
  rw [Bin_iff] at ha
  have hlt : a.R < B.am a := Eq.mp Nat.blt_eq hv
  have hlt' : (a.R : ℝ) < |(a.M : ℝ) - 2 ^ 128| := by rw [← am_cast]; exact_mod_cast hlt
  intro hx
  rw [hx, zero_mul, zero_sub, abs_neg] at ha
  linarith

theorem Bin_invR {a : B} {x : ℝ} (k : Bool) (hv : B.invV a = true) (ha : Bin a x) :
    Bin (B.invR a k) x⁻¹ := by
  have hne := ne_zero_of_invV hv ha
  rw [Bin_iff] at *
  have hlt : a.R < B.am a := Eq.mp Nat.blt_eq hv
  have hlt' : (a.R : ℝ) < |(a.M : ℝ) - 2 ^ 128| := by rw [← am_cast]; exact_mod_cast hlt
  have hRR : a.R * a.R ≤ B.am a * B.am a := Nat.mul_le_mul hlt.le hlt.le
  have hDcast : ((B.invD a : ℕ) : ℝ) = ((a.M : ℝ) - 2 ^ 128) ^ 2 - (a.R : ℝ) ^ 2 := by
    change ((B.am a * B.am a - a.R * a.R : ℕ) : ℝ) = _
    rw [Nat.cast_sub hRR]
    push_cast
    rw [am_cast]
    have : |(a.M : ℝ) - 2 ^ 128| * |(a.M : ℝ) - 2 ^ 128| = ((a.M : ℝ) - 2 ^ 128) ^ 2 := by
      rw [← sq, sq_abs]
    rw [this]; ring
  have hDpos : 0 < B.invD a := by
    change 0 < B.am a * B.am a - a.R * a.R
    have : a.R * a.R < B.am a * B.am a := Nat.mul_self_lt_mul_self hlt
    omega
  have hpn : ((a.M - B.cO : ℕ) : ℝ) - ((B.cO - a.M : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 128 := by
    rw [natsub_cast a.M B.cO, cO_cast]; ring
  change |x⁻¹ * 2 ^ 64 - (((B.cO + Nat.shiftLeft (a.M - B.cO) 128 / B.invD a -
      Nat.shiftLeft (B.cO - a.M) 128 / B.invD a : ℕ) : ℝ) - 2 ^ 128)| ≤
    ((Nat.shiftLeft a.R 128 / B.invD a + 3 +
      (Nat.shiftLeft (B.cO - a.M) 128 / B.invD a - (B.cO + Nat.shiftLeft (a.M - B.cO) 128 / B.invD
        a)) :
        ℕ) : ℝ)
  generalize hDd : B.invD a = D at *
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  obtain ⟨q1, q2⟩ := div_bounds (Nat.shiftLeft (a.M - B.cO) 128) D hDpos
  obtain ⟨q3, q4⟩ := div_bounds (Nat.shiftLeft (B.cO - a.M) 128) D hDpos
  obtain ⟨q5, q6⟩ := div_bounds (Nat.shiftLeft a.R 128) D hDpos
  rw [shl_cast] at q1 q2 q3 q4 q5 q6
  have hres := natsub_cast (B.cO + Nat.shiftLeft (a.M - B.cO) 128 / D) (Nat.shiftLeft (B.cO - a.M)
    128 / D)
  generalize Nat.shiftLeft (a.M - B.cO) 128 / D = pq at *
  generalize Nat.shiftLeft (B.cO - a.M) 128 / D = nq at *
  generalize Nat.shiftLeft a.R 128 / D = rq at *
  generalize hp : a.M - B.cO = pn at *
  generalize hn : B.cO - a.M = nn at *
  rw [hres]
  push_cast
  rw [cO_cast]
  -- real variables
  set A := (a.M : ℝ) - 2 ^ 128
  set X := x * 2 ^ 64
  have hR0 : (0 : ℝ) ≤ a.R := Nat.cast_nonneg _
  have hinv := inv_err ha hR0 hlt'
  rw [← hDcast] at hinv
  -- scale by `O = 2^128`
  have hxinv : x⁻¹ * 2 ^ 64 = 2 ^ 128 * X⁻¹ := by
    simp only [X]; field_simp
  rw [hxinv]
  have hO : (0 : ℝ) < 2 ^ 128 := by positivity
  have hinvO : |2 ^ 128 * X⁻¹ - A * 2 ^ 128 / D| ≤ (a.R : ℝ) * 2 ^ 128 / D := by
    have e1 : 2 ^ 128 * X⁻¹ - A * 2 ^ 128 / D = 2 ^ 128 * (X⁻¹ - A / D) := by ring
    rw [e1, abs_mul, abs_of_pos hO]
    calc 2 ^ 128 * |X⁻¹ - A / D| ≤ 2 ^ 128 * ((a.R : ℝ) / D) :=
          mul_le_mul_of_nonneg_left hinv hO.le
      _ = (a.R : ℝ) * 2 ^ 128 / D := by ring
  -- quotient bounds in divided form
  have hq1 : (pq : ℝ) ≤ (pn : ℝ) * 2 ^ 128 / D := by rw [le_div_iff₀ hDr]; exact q1
  have hq2 : (pn : ℝ) * 2 ^ 128 / D < pq + 1 := by rw [div_lt_iff₀ hDr]; exact q2
  have hq3 : (nq : ℝ) ≤ (nn : ℝ) * 2 ^ 128 / D := by rw [le_div_iff₀ hDr]; exact q3
  have hq4 : (nn : ℝ) * 2 ^ 128 / D < nq + 1 := by rw [div_lt_iff₀ hDr]; exact q4
  have hq6 : (a.R : ℝ) * 2 ^ 128 / D < rq + 1 := by rw [div_lt_iff₀ hDr]; exact q6
  have hc : A * 2 ^ 128 / D = (pn : ℝ) * 2 ^ 128 / D - (nn : ℝ) * 2 ^ 128 / D := by
    rw [← hpn]; ring
  rw [hc] at hinvO
  rw [abs_le] at hinvO ⊢
  have hres0 : (0 : ℝ) ≤ ((nq - (B.cO + pq) : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hinvO.1, hinvO.2]

/-! ## Square root -/

/-- `|√(XS) - √(pS)| (2p - R) ≤ R √(pS)` for `|X - p| ≤ R < p`, `S > 0`. -/
theorem sqrt_err {X p R S : ℝ} (hx : |X - p| ≤ R) (hR : 0 ≤ R) (hRp : R < p) (hS : 0 < S) :
    |Real.sqrt (X * S) - Real.sqrt (p * S)| * (2 * p - R) ≤ R * Real.sqrt (p * S) := by
  have hX : p - R ≤ X := by linarith [(abs_le.mp hx).1]
  have hXpos : 0 < X := by linarith
  have hppos : 0 < p := by linarith
  set u := Real.sqrt (X * S)
  set w := Real.sqrt (p * S)
  have hu2 : u ^ 2 = X * S := Real.sq_sqrt (by positivity)
  have hw2 : w ^ 2 = p * S := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have huw : (p - R) * S ≤ u * w := by
    have h1 : ((p - R) * S) ^ 2 ≤ (u * w) ^ 2 := by
      rw [mul_pow, mul_pow u w, hu2, hw2]
      have h2 : (p - R) ^ 2 ≤ X * p := by nlinarith
      nlinarith [sq_nonneg S]
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h1 (by positivity))
  have hdiff : |u - w| * (u + w) ≤ S * R := by
    have e : |u - w| * (u + w) = |u ^ 2 - w ^ 2| := by
      rw [show u ^ 2 - w ^ 2 = (u - w) * (u + w) by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ u + w)]
    rw [e, hu2, hw2, show X * S - p * S = (X - p) * S by ring, abs_mul, abs_of_pos hS]
    nlinarith [hx]
  have hsum : (2 * p - R) * S ≤ (u + w) * w := by nlinarith [huw, hw2]
  have h1 : |u - w| * ((2 * p - R) * S) ≤ |u - w| * ((u + w) * w) :=
    mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have h2 : |u - w| * ((u + w) * w) ≤ S * R * w := by
    calc |u - w| * ((u + w) * w) = (|u - w| * (u + w)) * w := by ring
      _ ≤ (S * R) * w := mul_le_mul_of_nonneg_right hdiff hw0
  have h3 : |u - w| * (2 * p - R) * S ≤ R * w * S := by nlinarith
  exact le_of_mul_le_mul_right h3 hS

theorem pos_of_sqrtV {a : B} {x : ℝ} (hv : B.sqrtV a = true) (ha : Bin a x) : 0 < x := by
  rw [Bin_iff] at ha
  have hv1 := (band_eq_true'.mp hv).1
  have hlt : a.R < a.M - B.cO := Eq.mp Nat.blt_eq hv1
  have hMO : B.cO ≤ a.M := by omega
  have hp : ((a.M - B.cO : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 128 := by rw [Nat.cast_sub hMO, cO_cast]
  have hlt' : (a.R : ℝ) < (a.M : ℝ) - 2 ^ 128 := by rw [← hp]; exact_mod_cast hlt
  have h := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  have : 0 < x * 2 ^ 64 := by linarith
  exact (mul_pos_iff_of_pos_right hS).mp this

theorem Bin_sqrtR {a : B} {x : ℝ} (k : Bool) (hv : B.sqrtV a = true) (ha : Bin a x) :
    Bin (B.sqrtR a k) (Real.sqrt x) := by
  have hxpos := pos_of_sqrtV hv ha
  rw [Bin_iff] at *
  obtain ⟨hv1, hv2⟩ := band_eq_true'.mp hv
  have hlt : a.R < a.M - B.cO := Eq.mp Nat.blt_eq hv1
  have hs : 0 < B.newton (B.sqrtN a) := Eq.mp Nat.blt_eq hv2
  have hMO : B.cO ≤ a.M := by omega
  have hp : ((a.M - B.cO : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 128 := by rw [Nat.cast_sub hMO, cO_cast]
  change |Real.sqrt x * 2 ^ 64 - (((B.cO + B.newton (B.sqrtN a) : ℕ) : ℝ) - 2 ^ 128)| ≤
    ((a.R * (B.newton (B.sqrtN a) + B.sqrtE (B.newton (B.sqrtN a)) (B.sqrtN a)) /
      (a.M - B.cO + (a.M - B.cO) - a.R) + 1 + B.sqrtE (B.newton (B.sqrtN a)) (B.sqrtN a) : ℕ) : ℝ)
  have hN : ((B.sqrtN a : ℕ) : ℝ) = ((a.M - B.cO : ℕ) : ℝ) * 2 ^ 64 := shl_cast _ _
  generalize B.newton (B.sqrtN a) = s at *
  generalize B.sqrtN a = N at *
  generalize hpd : a.M - B.cO = p at *
  -- the Newton error `e`
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hE : |(s : ℝ) ^ 2 - N| / s < (B.sqrtE s N : ℝ) := by
    change |(s : ℝ) ^ 2 - N| / s < ((((s * s - N) + (N - s * s)) / s + 1 : ℕ) : ℝ)
    have hsum : (((s * s - N) + (N - s * s) : ℕ) : ℝ) = |(s : ℝ) ^ 2 - N| := by
      rcases le_total (s * s) N with h | h
      · have h' : ((s : ℝ)) ^ 2 ≤ N := by rw [sq]; exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
        push_cast; ring
      · have h' : (N : ℝ) ≤ (s : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]
        push_cast; ring
    obtain ⟨_, d2⟩ := div_bounds ((s * s - N) + (N - s * s)) s hs
    rw [hsum] at d2
    push_cast
    rw [div_lt_iff₀ hsr]
    linarith
  generalize B.sqrtE s N = e at *
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  -- `|√N - s| < e`
  have hNs : |Real.sqrt N - s| < e := by
    have hw0 := Real.sqrt_nonneg (N : ℝ)
    have hw2 := Real.sq_sqrt hN0
    have h1 : |Real.sqrt N - s| * (Real.sqrt N + s) = |(s : ℝ) ^ 2 - N| := by
      have hid : (s : ℝ) ^ 2 - N = -((Real.sqrt N - s) * (Real.sqrt N + s)) := by
        linear_combination hw2
      rw [hid, abs_neg, abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos hw0 hsr)]
    have h2 : |Real.sqrt N - s| * s ≤ |Real.sqrt N - s| * (Real.sqrt N + s) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h3 : |Real.sqrt N - s| ≤ |(s : ℝ) ^ 2 - N| / s := by
      rw [le_div_iff₀ hsr]; linarith
    linarith
  -- the main bound
  have hpR : (a.R : ℝ) < p := by exact_mod_cast hlt
  have hR0 : (0 : ℝ) ≤ a.R := Nat.cast_nonneg _
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  have hxS : Real.sqrt x * 2 ^ 64 = Real.sqrt (x * 2 ^ 64 * 2 ^ 64) := by
    rw [mul_assoc, Real.sqrt_mul hxpos.le, Real.sqrt_mul_self hS.le]
  rw [← hp] at ha
  have herr := sqrt_err ha hR0 hpR hS
  rw [← hN] at herr
  rw [hxS]
  have hden : (0 : ℝ) < 2 * p - a.R := by linarith
  have hdnat : 0 < p + p - a.R := by omega
  have hdcast : ((p + p - a.R : ℕ) : ℝ) = 2 * p - a.R := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨_, d2⟩ := div_bounds (a.R * (s + e)) (p + p - a.R) hdnat
  rw [hdcast] at d2
  push_cast at d2 ⊢
  rw [cO_cast]
  -- `|√(XS) - √N| ≤ R √N / (2p - R) ≤ R (s + e) / (2p - R)`
  have hw : Real.sqrt N ≤ s + e := by linarith [(abs_lt.mp hNs).2]
  have hmain : |Real.sqrt (x * 2 ^ 64 * 2 ^ 64) - Real.sqrt N| * (2 * p - a.R) ≤ a.R * (s + e) :=
    le_trans herr (mul_le_mul_of_nonneg_left hw hR0)
  have hq : a.R * (s + e) < ((a.R * (s + e) / (p + p - a.R) : ℕ) + 1 : ℝ) * (2 * p - a.R) := by
    exact d2
  generalize ((a.R * (s + e) / (p + p - a.R) : ℕ) : ℝ) = Q at hq ⊢
  have hmain' : |Real.sqrt (x * 2 ^ 64 * 2 ^ 64) - Real.sqrt N| < Q + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hmain hq) hden.le
  have htri : |Real.sqrt (x * 2 ^ 64 * 2 ^ 64) - ((2 ^ 128 + s) - 2 ^ 128)| ≤
      |Real.sqrt (x * 2 ^ 64 * 2 ^ 64) - Real.sqrt N| + |Real.sqrt N - s| := by
    rw [show (2 : ℝ) ^ 128 + s - 2 ^ 128 = s by ring]
    exact abs_sub_le _ _ _
  linarith

/-! ## Constants -/

/-- Floor/remainder facts for `x = q d + r`, `r < d`: `|x/d - q| = r/d ≤ R` where `R` is the
inexactness ulp. -/
theorem frac_le_bsel {x d q r : ℕ} (hd : 0 < d) (hdm : d * q + r = x) (hr : r < d) :
    |(x : ℝ) / d - q| ≤ ((bsel (Nat.beq r 0) 0 1 : ℕ) : ℝ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm' : (d : ℝ) * q + r = x := by exact_mod_cast hdm
  have hr' : (r : ℝ) < d := by exact_mod_cast hr
  have e : (x : ℝ) / d - q = (r : ℝ) / d := by
    rw [← hdm']; field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]
  cases hb : Nat.beq r 0
  · rw [show bsel false (0 : ℕ) 1 = 1 from rfl, div_le_iff₀ hdr]; push_cast; linarith
  · have h0 : r = 0 := Nat.eq_of_beq_eq_true hb
    rw [h0]; simp

/-- A ball with midpoint `0` contains `0`. -/
theorem Bin_of_M_eq {a : B} (hM : a.M = B.cO) : Bin a 0 := by
  unfold Bin B.mid B.rad
  rw [hM, cO_cast]
  simp only [sub_self, zero_div, abs_zero]
  positivity

theorem Bin_ofRat_nat (k d : ℕ) : Bin (B.ofRat (Int.ofNat k) d) ((k : ℝ) / d) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : Nat.div (Nat.shiftLeft k 64) 0 = 0 := Nat.div_zero _
    have hM : (B.ofRat (Int.ofNat k) 0).M = B.cO := by
      change Nat.add B.cO (Nat.div (Nat.shiftLeft k 64) 0) = B.cO
      rw [h0]; rfl
    have hv : (k : ℝ) / ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero, div_zero]
    rw [hv]; exact Bin_of_M_eq hM
  rw [Bin_iff]
  simp only [B.ofRat]
  have hk : ((Nat.shiftLeft k 64 : ℕ) : ℝ) = (k : ℝ) * 2 ^ 64 := shl_cast k 64
  rcases Nat.eq_zero_or_pos d with _ | _
  · omega
  · have hdm : d * Nat.div (Nat.shiftLeft k 64) d + Nat.mod (Nat.shiftLeft k 64) d =
        Nat.shiftLeft k 64 := Nat.div_add_mod _ _
    have hmod : Nat.mod (Nat.shiftLeft k 64) d < d := Nat.mod_lt _ hd
    generalize Nat.div (Nat.shiftLeft k 64) d = q at *
    generalize Nat.mod (Nat.shiftLeft k 64) d = r at *
    generalize Nat.shiftLeft k 64 = x at *
    have h := frac_le_bsel hd hdm hmod
    simp only [Nat.add_eq]
    push_cast
    rw [cO_cast]
    have e : (k : ℝ) / d * 2 ^ 64 - (2 ^ 128 + (q : ℝ) - 2 ^ 128) = (x : ℝ) / d - q := by
      rw [hk]; ring
    rw [e]; exact h

theorem Bin_ofRat_neg (k d : ℕ) : Bin (B.ofRat (Int.negSucc k) d) (-((k : ℝ) + 1) / d) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : Nat.div (Nat.shiftLeft (Nat.add k 1) 64) 0 = 0 := Nat.div_zero _
    have hM : (B.ofRat (Int.negSucc k) 0).M = B.cO := by
      change Nat.sub B.cO (Nat.div (Nat.shiftLeft (Nat.add k 1) 64) 0) = B.cO
      rw [h0]; rfl
    have hv : -((k : ℝ) + 1) / ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero, div_zero]
    rw [hv]; exact Bin_of_M_eq hM
  rw [Bin_iff]
  simp only [B.ofRat]
  have hk : ((Nat.shiftLeft (Nat.add k 1) 64 : ℕ) : ℝ) = ((k : ℝ) + 1) * 2 ^ 64 := by
    rw [shl_cast]; push_cast; ring
  rcases Nat.eq_zero_or_pos d with _ | _
  · omega
  · have hdm : d * Nat.div (Nat.shiftLeft (Nat.add k 1) 64) d + Nat.mod (Nat.shiftLeft (Nat.add k
    1) 64) d =
        Nat.shiftLeft (Nat.add k 1) 64 := Nat.div_add_mod _ _
    have hmod : Nat.mod (Nat.shiftLeft (Nat.add k 1) 64) d < d := Nat.mod_lt _ hd
    generalize Nat.div (Nat.shiftLeft (Nat.add k 1) 64) d = q at *
    generalize Nat.mod (Nat.shiftLeft (Nat.add k 1) 64) d = r at *
    generalize Nat.shiftLeft (Nat.add k 1) 64 = x at *
    have h := frac_le_bsel hd hdm hmod
    simp only [Nat.sub_eq, Nat.add_eq]
    rw [natsub_cast, cO_cast]
    push_cast
    have hres : (0 : ℝ) ≤ ((q - B.cO : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : -((k : ℝ) + 1) / d * 2 ^ 64 - (2 ^ 128 - q + ((q - B.cO : ℕ) : ℝ) - 2 ^ 128) =
        -((x : ℝ) / d - q) - ((q - B.cO : ℕ) : ℝ) := by
      rw [hk]; ring
    rw [e]
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]

theorem Bmem_ofRat (n : Int) (d : Nat) : Bmem (B.ofRat n d) ((n : ℝ) / (d : ℝ)) := by
  intro _
  rcases n with k | k
  · have h := Bin_ofRat_nat k d
    have e : ((Int.ofNat k : ℤ) : ℝ) = (k : ℝ) := by simp
    rw [e]; exact h
  · have h := Bin_ofRat_neg k d
    have e : ((Int.negSucc k : ℤ) : ℝ) = -((k : ℝ) + 1) := by simp [Int.cast_negSucc]
    rw [e]; exact h

/-! ## Tests -/

theorem B.pos_sound {a : B} {x : ℝ} (h : B.pos a = true) (hx : Bmem a x) : 0 < x := by
  obtain ⟨hok, hlt⟩ := band_eq_true'.mp h
  have ha := hx hok
  change Bin a x at ha
  rw [Bin_iff] at ha
  have hlt' : B.cO + a.R < a.M := Eq.mp Nat.blt_eq hlt
  have hlt'' : (2 : ℝ) ^ 128 + a.R < a.M := by rw [← cO_cast]; exact_mod_cast hlt'
  have h1 := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  have : 0 < x * 2 ^ 64 := by linarith
  exact (mul_pos_iff_of_pos_right hS).mp this

theorem B.sup_sound {a : B} {x : ℝ} (hok : a.ok = true) (hx : Bmem a x) :
    |x| ≤ (B.sup a : ℝ) / 2 ^ 64 := by
  have ha := hx hok
  change Bin a x at ha
  rw [Bin_iff] at ha
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  change |x| ≤ ((B.am a + a.R : ℕ) : ℝ) / 2 ^ 64
  push_cast
  rw [am_cast, le_div_iff₀ hS]
  have h1 : |x * 2 ^ 64| ≤ |(a.M : ℝ) - 2 ^ 128| + (a.R : ℝ) := by
    have := abs_sub_abs_le_abs_sub (x * 2 ^ 64) ((a.M : ℝ) - 2 ^ 128)
    linarith
  rw [abs_mul, abs_of_pos hS] at h1
  exact h1

/-! ## The relation -/

theorem ballArith_rel : ArithRel realArith ballArith (fun x b => Bmem b x) where
  ofRat n d := Bmem_ofRat n d
  add := @fun _ _ b b' ha hb hok => by
    have hk : band b.ok b'.ok = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_addR _ (ha h.1) (hb h.2)
  neg := fun ha hok => Bin_negR _ (ha hok)
  mul := @fun _ _ b b' ha hb hok => by
    have hk : band b.ok b'.ok = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_mulR _ (ha h.1) (hb h.2)
  inv := @fun _ b ha hok => by
    have hk : band b.ok (B.invV b) = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_invR _ h.2 (ha h.1)
  sqrt := @fun _ b ha hok => by
    have hk : band b.ok (B.sqrtV b) = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_sqrtR _ h.2 (ha h.1)
  sq := @fun _ b ha hok => by
    have hk : band b.ok b.ok = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_mulR _ (ha h.1) (ha h.2)

end QStab.Cert.Pair
