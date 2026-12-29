/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Assembly.QualAssembly
public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ContinuousGoodSet
public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.SharpDerangement
public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.SharpPermanentCap

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Matrix.Normed

/-!
# The certified explicit-order engine at `N₀ = 10^132`

This file proves that no bounded-box partition violates permanental dominance at any order
`n ≥ 10^132`, given the sharp spike bound `C_spike = 3` as a hypothesis.

The argument splits the spectrum above `n^{0.118}` into the 21 bands in `paper/paper.tex`, splits
each band into heavy and light parts (Regime A for bands 1–10, Regime B for bands 11–21), bounds
the light parts in Frobenius norm by a Lagrangian (AM-GM) form of the simplex Cauchy–Schwarz/Hölder
step, and bounds the heavy parts by the two-group form in `paper/paper.tex`. All numerical
constants are certified for every `L = log n ≥ 303.92` by monotonicity in `L` and explicit
rational bounds on `exp`.

## Main results

* `Lieb.no_boundedBox_violation_10_132`: for `n ≥ 10^132`, a PSD correlation matrix `A` and a
  bounded-box partition `p ⊢ n` of width at most `(1019/250) h`, the sharp spike bound implies
  `I_p(A) ≤ per A`.
-/

open Finset Matrix
open scoped ComplexOrder

public section

namespace Lieb

namespace Cert0431

/-! ### Real-variable toolkit -/

section RealToolkit

/-- `x^β ≤ exp(β (x - 1))` for `x > 0`, `β ≥ 0`. -/
theorem rpow_le_exp_mul_sub_one {x β : ℝ} (hx : 0 < x) (hβ : 0 ≤ β) :
    x ^ β ≤ Real.exp (β * (x - 1)) := by
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  calc x ^ β ≤ (Real.exp (x - 1)) ^ β := Real.rpow_le_rpow hx.le h1 hβ
    _ = Real.exp (β * (x - 1)) := by rw [← Real.exp_mul]; ring_nf

/-- **Decay lemma.** For `L ≥ L₀ > 0` and `0 ≤ β ≤ α L₀`, `L^β e^{-αL} ≤ L₀^β e^{-αL₀}`. -/
theorem decay_le {L L₀ α β : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hβ : 0 ≤ β)
    (hαβ : β ≤ α * L₀) :
    L ^ β * Real.exp (-(α * L)) ≤ L₀ ^ β * Real.exp (-(α * L₀)) := by
  have hLpos : 0 < L := lt_of_lt_of_le hL₀ hL
  have hx : 0 < L / L₀ := div_pos hLpos hL₀
  have hsplit : L ^ β = L₀ ^ β * (L / L₀) ^ β := by
    rw [Real.div_rpow hLpos.le hL₀.le]
    field_simp
  have h1 := rpow_le_exp_mul_sub_one hx hβ
  have h2 : β * (L / L₀ - 1) ≤ α * (L - L₀) := by
    have : β * (L / L₀ - 1) = β / L₀ * (L - L₀) := by field_simp
    rw [this]
    have hb : β / L₀ ≤ α := by rw [div_le_iff₀ hL₀]; linarith
    exact mul_le_mul_of_nonneg_right hb (by linarith)
  have hα : 0 ≤ α := by
    by_contra h
    have h' := not_le.1 h
    nlinarith
  rw [hsplit, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL₀.le _)
  calc (L / L₀) ^ β * Real.exp (-(α * L)) ≤ Real.exp (α * (L - L₀)) * Real.exp (-(α * L)) :=
        mul_le_mul_of_nonneg_right (h1.trans (Real.exp_le_exp.2 h2)) (Real.exp_pos _).le
    _ = Real.exp (-(α * L₀)) := by rw [← Real.exp_add]; ring_nf

theorem decay_le_one {L L₀ α : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hαβ : 1 ≤ α * L₀) :
    L * Real.exp (-(α * L)) ≤ L₀ * Real.exp (-(α * L₀)) := by
  have h := decay_le hL₀ hL zero_le_one hαβ
  simpa using h

theorem decay_le_two {L L₀ α : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hαβ : 2 ≤ α * L₀) :
    L ^ 2 * Real.exp (-(α * L)) ≤ L₀ ^ 2 * Real.exp (-(α * L₀)) := by
  have h := decay_le hL₀ hL zero_le_two hαβ
  have e1 : L ^ (2 : ℝ) = L ^ 2 := by exact_mod_cast Real.rpow_natCast L 2
  have e2 : L₀ ^ (2 : ℝ) = L₀ ^ 2 := by exact_mod_cast Real.rpow_natCast L₀ 2
  rwa [e1, e2] at h

theorem decay_le_half {L L₀ α : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hαβ : 1 / 2 ≤ α * L₀) :
    Real.sqrt L * Real.exp (-(α * L)) ≤ Real.sqrt L₀ * Real.exp (-(α * L₀)) := by
  have h := decay_le hL₀ hL (by norm_num : (0 : ℝ) ≤ 1 / 2) hαβ
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h

theorem decay_le_zero {L L₀ α : ℝ} (hL : L₀ ≤ L) (hα : 0 ≤ α) :
    Real.exp (-(α * L)) ≤ Real.exp (-(α * L₀)) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- Lower bound for `exp q` with `q = k + f`, `0 ≤ f`. -/
theorem exp_ge_of (k : ℕ) {q f : ℝ} (hf : 0 ≤ f) (hq : q = k + f) :
    (27182818283 / 10 ^ 10 : ℝ) ^ k *
        (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 + f ^ 5 / 120 + f ^ 6 / 720 +
          f ^ 7 / 5040) ≤ Real.exp q := by
  have h1 : (27182818283 / 10 ^ 10 : ℝ) ^ k ≤ Real.exp 1 ^ k :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k
  have h2 := Real.sum_le_exp_of_nonneg hf 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  have h2' : 1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 + f ^ 5 / 120 + f ^ 6 / 720 +
      f ^ 7 / 5040 ≤ Real.exp f := by linarith
  rw [hq, Real.exp_add, ← Real.exp_one_pow]
  exact mul_le_mul h1 h2' (by positivity) (by positivity)

/-- Upper bound for `exp x` with `0 ≤ x ≤ 1`. -/
theorem exp_le_of {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 + x ^ 8 * (9 / (40320 * 8)) := by
  have h := Real.exp_bound' h0 h1 (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  norm_num
  linarith

theorem eulerMascheroni_lt : Real.eulerMascheroniConstant < 5851 / 10000 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  have hs : Real.eulerMascheroniSeq' 64 = harmonic 64 - Real.log 64 := by
    rw [Real.eulerMascheroniSeq']; norm_num
  have hl : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have hH : (harmonic 64 : ℝ) < 47439 / 10000 := by
    have : harmonic 64 < 47439 / 10000 := by
      rw [harmonic]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    calc (harmonic 64 : ℝ) < ((47439 / 10000 : ℚ) : ℝ) := Rat.cast_lt.2 this
      _ = 47439 / 10000 := by norm_num
  linarith

/-- `e^γ ≤ 1.7952`. -/
theorem exp_euler_le : Real.exp Real.eulerMascheroniConstant ≤ 17952 / 10000 := by
  refine (Real.exp_le_exp.2 eulerMascheroni_lt.le).trans ?_
  refine (exp_le_of (by norm_num) (by norm_num)).trans ?_
  norm_num

theorem exp_one_le : Real.exp 1 ≤ 27182818286 / 10 ^ 10 := by
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

theorem exp_quarter_le : Real.exp (1 / 4) ≤ 12841 / 10000 := by
  refine (exp_le_of (by norm_num) (by norm_num)).trans ?_
  norm_num

/-- `log 10 > 2.30249`. -/
theorem log_ten_gt : (230249 / 100000 : ℝ) < Real.log 10 := by
  have h2 := Real.log_two_gt_d9
  have h1000 : Real.log 1000 = 3 * Real.log 10 := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h1024 : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  have hq : Real.log (1000 / 1024) = Real.log 1000 - Real.log 1024 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlb : 1 - 1 / (1000 / 1024 : ℝ) ≤ Real.log (1000 / 1024) := by
    have := Real.one_sub_inv_le_log_of_pos (x := (1000 / 1024 : ℝ)) (by norm_num)
    simpa [one_div] using this
  norm_num at hlb h2
  linarith

/-- `log n ≥ 303.92` for `n ≥ 10^132`. -/
theorem log_ge_of_ge {n : ℕ} (hn : 10 ^ 132 ≤ n) : (30392 / 100 : ℝ) ≤ Real.log n := by
  have hpos : (0 : ℝ) < (10 : ℝ) ^ 132 := by positivity
  have hcast : ((10 : ℝ) ^ 132) ≤ n := by exact_mod_cast hn
  have h1 := Real.log_le_log hpos hcast
  rw [Real.log_pow] at h1
  have h2 := log_ten_gt
  push_cast at h1
  linarith

/-- `u^a log(1/u) ≤ (1 - u^a) / a` for `0 < u`, `a > 0`. -/
theorem rpow_mul_log_inv_le {u a : ℝ} (hu : 0 < u) (ha : 0 < a) :
    u ^ a * Real.log (1 / u) ≤ (1 - u ^ a) / a := by
  have hua : 0 < u ^ a := Real.rpow_pos_of_pos hu a
  have h1 : Real.log (1 / u ^ a) ≤ 1 / u ^ a - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / u ^ a) = a * Real.log (1 / u) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_rpow hu]; ring
  rw [h2] at h1
  rw [le_div_iff₀ ha]
  have := mul_le_mul_of_nonneg_left h1 hua.le
  have e : u ^ a * (1 / u ^ a - 1) = 1 - u ^ a := by field_simp
  nlinarith

/-- **The monotonicity trick.** If `0 < P ≤ Ph`, `Λ ≤ Λh + log (Ph / P)` and `Λh ≥ 1 / a`, then
`P^a Λ ≤ Ph^a Λh`. -/
theorem pl_trick {P Ph Λ Λh a : ℝ} (hP : 0 < P) (hPh : P ≤ Ph) (ha : 0 < a)
    (hΛ : Λ ≤ Λh + Real.log (Ph / P)) (hΛh : 1 / a ≤ Λh) :
    P ^ a * Λ ≤ Ph ^ a * Λh := by
  have hPh0 : 0 < Ph := lt_of_lt_of_le hP hPh
  set u := P / Ph with hu
  have hu0 : 0 < u := div_pos hP hPh0
  have hu1 : u ≤ 1 := (div_le_one hPh0).2 hPh
  have hua : u ^ a ≤ 1 := Real.rpow_le_one hu0.le hu1 ha.le
  have hua0 : 0 < u ^ a := Real.rpow_pos_of_pos hu0 a
  have hPa : P ^ a = Ph ^ a * u ^ a := by
    rw [hu, Real.div_rpow hP.le hPh0.le]
    field_simp [(Real.rpow_pos_of_pos hPh0 a).ne']
  have hlog : Real.log (Ph / P) = Real.log (1 / u) := by
    rw [hu, one_div, inv_div]
  have h1 := rpow_mul_log_inv_le hu0 ha
  have hPha : 0 < Ph ^ a := Real.rpow_pos_of_pos hPh0 a
  rw [hPa, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hPha.le
  rw [hlog] at hΛ
  calc u ^ a * Λ ≤ u ^ a * (Λh + Real.log (1 / u)) := mul_le_mul_of_nonneg_left hΛ hua0.le
    _ = u ^ a * Λh + u ^ a * Real.log (1 / u) := by ring
    _ ≤ u ^ a * Λh + (1 - u ^ a) / a := by linarith
    _ ≤ u ^ a * Λh + (1 - u ^ a) * Λh := by
        have : (1 - u ^ a) / a ≤ (1 - u ^ a) * Λh := by
          rw [div_le_iff₀ ha]
          have := mul_le_mul_of_nonneg_left hΛh (sub_nonneg.2 hua)
          rw [mul_one_div, div_le_iff₀ ha] at this
          linarith
        linarith
    _ = Λh := by ring

/-- The monotonicity trick with exponent `1`. -/
theorem pl_trick_one {P Ph Λ Λh : ℝ} (hP : 0 < P) (hPh : P ≤ Ph)
    (hΛ : Λ ≤ Λh + Real.log (Ph / P)) (hΛh : 1 ≤ Λh) : P * Λ ≤ Ph * Λh := by
  have h := pl_trick hP hPh one_pos hΛ (by simpa using hΛh)
  simpa using h

/-- The monotonicity trick with exponent `2`. -/
theorem pl_trick_two {P Ph Λ Λh : ℝ} (hP : 0 < P) (hPh : P ≤ Ph)
    (hΛ : Λ ≤ Λh + Real.log (Ph / P)) (hΛh : 1 ≤ Λh) : P ^ 2 * Λ ≤ Ph ^ 2 * Λh := by
  have h := pl_trick hP hPh two_pos hΛ (by linarith)
  have e1 : P ^ (2 : ℝ) = P ^ 2 := by exact_mod_cast Real.rpow_natCast P 2
  have e2 : Ph ^ (2 : ℝ) = Ph ^ 2 := by exact_mod_cast Real.rpow_natCast Ph 2
  rwa [e1, e2] at h

/-- The monotonicity trick with exponent `3/2`. -/
theorem pl_trick_three_halves {P Ph Λ Λh : ℝ} (hP : 0 < P) (hPh : P ≤ Ph)
    (hΛ : Λ ≤ Λh + Real.log (Ph / P)) (hΛh : 1 ≤ Λh) :
    P * Real.sqrt P * Λ ≤ Ph * Real.sqrt Ph * Λh := by
  have h := pl_trick hP hPh (by norm_num : (0 : ℝ) < 3 / 2) hΛ (by linarith)
  have e : ∀ x : ℝ, 0 ≤ x → x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    intro x hx
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rwa [e P hP.le, e Ph (lt_of_lt_of_le hP hPh).le] at h

/-- AM-GM: `a √w ≤ λ w + a² / (4 λ)`. -/
theorem amgm_sqrt {a w lam : ℝ} (hw : 0 ≤ w) (hlam : 0 < lam) :
    a * Real.sqrt w ≤ lam * w + a ^ 2 / (4 * lam) := by
  have hs := Real.sq_sqrt hw
  have hw' : lam * w = lam * Real.sqrt w ^ 2 := by rw [hs]
  have : 0 ≤ (2 * lam * Real.sqrt w - a) ^ 2 / (4 * lam) := by positivity
  have e : (2 * lam * Real.sqrt w - a) ^ 2 / (4 * lam) =
      lam * Real.sqrt w ^ 2 + a ^ 2 / (4 * lam) - a * Real.sqrt w := by
    field_simp; ring
  linarith

/-- `√(c w) ≤ λ w + c / (4 λ)`. -/
theorem sqrt_mul_le_lin {c w lam : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) (hlam : 0 < lam) :
    Real.sqrt (c * w) ≤ lam * w + c / (4 * lam) := by
  rw [Real.sqrt_mul hc]
  have := amgm_sqrt (a := Real.sqrt c) hw hlam
  rwa [Real.sq_sqrt hc] at this

/-- AM-GM for the `3/4` power: `b z³ ≤ λ z⁴ + 27 b⁴ / (256 λ³)`. -/
theorem amgm_cube {b z lam : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z) (hlam : 0 < lam) :
    b * z ^ 3 ≤ lam * z ^ 4 + 27 * b ^ 4 / (256 * lam ^ 3) := by
  have hl3 : 0 < 256 * lam ^ 3 := by positivity
  rw [← sub_nonneg]
  have key : 0 ≤ (4 * lam * z - 3 * b) ^ 2 * ((4 * lam * z) ^ 2 + 2 * b * (4 * lam * z) +
      3 * b ^ 2) := by positivity
  have e : lam * z ^ 4 + 27 * b ^ 4 / (256 * lam ^ 3) - b * z ^ 3 =
      (4 * lam * z - 3 * b) ^ 2 * ((4 * lam * z) ^ 2 + 2 * b * (4 * lam * z) +
        3 * b ^ 2) / (256 * lam ^ 3) := by
    field_simp; ring
  rw [e]
  positivity

/-- `√(B w √w) ≤ λ w + 27 B² / (256 λ³)` for `B, w ≥ 0`. -/
theorem sqrt_three_halves_le_lin {B w lam : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w) (hlam : 0 < lam) :
    Real.sqrt (B * (w * Real.sqrt w)) ≤ lam * w + 27 * B ^ 2 / (256 * lam ^ 3) := by
  set z := Real.sqrt (Real.sqrt w) with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = Real.sqrt w := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hw' : w = z ^ 4 := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz2, Real.sq_sqrt hw]
  have hlhs : Real.sqrt (B * (w * Real.sqrt w)) = Real.sqrt B * z ^ 3 := by
    rw [← hz2, hw']
    rw [show B * (z ^ 4 * z ^ 2) = (Real.sqrt B * z ^ 3) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hB]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hlhs]
  have h := amgm_cube (b := Real.sqrt B) (Real.sqrt_nonneg B) hz0 hlam
  rw [show Real.sqrt B ^ 4 = B ^ 2 by
    rw [show Real.sqrt B ^ 4 = (Real.sqrt B ^ 2) ^ 2 by ring, Real.sq_sqrt hB]] at h
  rw [hw']
  exact h

/-- The degree-7 Taylor polynomial of `exp`. -/
@[expose] noncomputable def taylor7 (f : ℝ) : ℝ :=
  1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 + f ^ 5 / 120 + f ^ 6 / 720 + f ^ 7 / 5040

theorem exp_ge_taylor (k : ℕ) {q f : ℝ} (hf : 0 ≤ f) (hq : q = k + f) :
    (27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f ≤ Real.exp q :=
  exp_ge_of k hf hq

theorem taylor7_pos {f : ℝ} (hf : 0 ≤ f) : 0 < taylor7 f := by
  unfold taylor7; positivity

/-- `exp (-(α L)) ≤ r` for all `L ≥ 303.92`. -/
theorem expneg_le {L α r : ℝ} (k : ℕ) (f : ℝ) (hL : 30392 / 100 ≤ L) (hα : 0 ≤ α)
    (hf : 0 ≤ f) (hq : α * (30392 / 100) = k + f)
    (hr : 1 ≤ r * ((27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f)) :
    Real.exp (-(α * L)) ≤ r := by
  have hE := exp_ge_taylor k hf hq
  have hlb : 0 < (27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f := by
    have := taylor7_pos hf; positivity
  refine (decay_le_zero hL hα).trans ?_
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc (1 : ℝ) ≤ r * ((27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f) := hr
    _ ≤ r * Real.exp (α * (30392 / 100)) := by
        have hr0 : 0 ≤ r := by
          by_contra h
          have := mul_neg_of_neg_of_pos (not_le.1 h) hlb
          linarith
        exact mul_le_mul_of_nonneg_left hE hr0

theorem exp_neg_L0_le {α r : ℝ} (k : ℕ) (f : ℝ) (hf : 0 ≤ f) (hq : α * (30392 / 100) = k + f)
    (hr : 1 ≤ r * ((27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f)) :
    Real.exp (-(α * (30392 / 100))) ≤ r := by
  have hE := exp_ge_taylor k hf hq
  have hlb : 0 < (27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f := by
    have := taylor7_pos hf; positivity
  have hr0 : 0 ≤ r := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hlb
    linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc (1 : ℝ) ≤ r * ((27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f) := hr
    _ ≤ r * Real.exp (α * (30392 / 100)) := mul_le_mul_of_nonneg_left hE hr0

/-- `L e^{-αL} ≤ r` for all `L ≥ 303.92`. -/
theorem dec1_le {L α r : ℝ} (k : ℕ) (f : ℝ) (hL : 30392 / 100 ≤ L) (hα : 1 ≤ α * (30392 / 100))
    (hf : 0 ≤ f) (hq : α * (30392 / 100) = k + f)
    (hr : 30392 / 100 ≤ r * ((27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f)) :
    L * Real.exp (-(α * L)) ≤ r := by
  refine (decay_le_one (by norm_num) hL hα).trans ?_
  have hlb : 0 < (27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f := by
    have := taylor7_pos hf; positivity
  have h := exp_neg_L0_le (r := r / (30392 / 100)) k f hf hq (by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith)
  calc 30392 / 100 * Real.exp (-(α * (30392 / 100))) ≤ 30392 / 100 * (r / (30392 / 100)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = r := by field_simp

/-- `L² e^{-αL} ≤ r` for all `L ≥ 303.92`. -/
theorem dec2_le {L α r : ℝ} (k : ℕ) (f : ℝ) (hL : 30392 / 100 ≤ L) (hα : 2 ≤ α * (30392 / 100))
    (hf : 0 ≤ f) (hq : α * (30392 / 100) = k + f)
    (hr : (30392 / 100) ^ 2 ≤ r * ((27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f)) :
    L ^ 2 * Real.exp (-(α * L)) ≤ r := by
  refine (decay_le_two (by norm_num) hL hα).trans ?_
  have h := exp_neg_L0_le (r := r / (30392 / 100) ^ 2) k f hf hq (by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith)
  calc (30392 / 100) ^ 2 * Real.exp (-(α * (30392 / 100))) ≤
        (30392 / 100) ^ 2 * (r / (30392 / 100) ^ 2) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = r := by field_simp

/-- `√L e^{-αL} ≤ r` for all `L ≥ 303.92`. -/
theorem decH_le {L α r : ℝ} (k : ℕ) (f sl : ℝ) (hL : 30392 / 100 ≤ L)
    (hα : 1 / 2 ≤ α * (30392 / 100)) (hf : 0 ≤ f) (hq : α * (30392 / 100) = k + f)
    (hsl0 : 0 ≤ sl) (hsl : 30392 / 100 ≤ sl ^ 2)
    (hr : sl ≤ r * ((27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f)) :
    √L * Real.exp (-(α * L)) ≤ r := by
  refine (decay_le_half (by norm_num) hL hα).trans ?_
  have hs : √(30392 / 100 : ℝ) ≤ sl := Real.sqrt_le_iff.2 ⟨hsl0, hsl⟩
  have hsl1 : 0 < sl := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hs
  have h := exp_neg_L0_le (r := r / sl) k f hf hq (by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsl1]; linarith)
  calc √(30392 / 100 : ℝ) * Real.exp (-(α * (30392 / 100))) ≤ sl * (r / sl) :=
        mul_le_mul hs h (Real.exp_pos _).le hsl0
    _ = r := by field_simp

end RealToolkit

/-! ### Matrix lemmas -/

section MatrixLemmas

variable {n : ℕ}

/-- The entries of a PSD matrix satisfy `‖Q_ij‖² ≤ Q_ii Q_jj`. -/
theorem norm_sq_le_diag_mul {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) (i j : Fin n) :
    ‖Q i j‖ ^ 2 ≤ (Q i i).re * (Q j j).re := by
  obtain ⟨V, hV⟩ := exists_gram_of_rank_le hQ (Matrix.rank_le_width Q)
  have he : ∀ a b, Q a b = ∑ r, V a r * star (V b r) := fun a b => by
    rw [hV, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
  have hd : ∀ a, (Q a a).re = ∑ r, ‖V a r‖ ^ 2 := fun a => by
    rw [he, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h1 : ‖Q i j‖ ≤ ∑ r, ‖V i r‖ * ‖V j r‖ := by
    rw [he]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
    rw [norm_mul, norm_star]
  rw [hd, hd]
  calc ‖Q i j‖ ^ 2 ≤ (∑ r, ‖V i r‖ * ‖V j r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem diag_re_nonneg {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) (i : Fin n) :
    0 ≤ (Q i i).re :=
  (Complex.nonneg_iff.1 (hQ.diag_nonneg (i := i))).1

theorem diag_eq_re {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) (i : Fin n) :
    Q i i = ((Q i i).re : ℂ) :=
  Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hQ.diag_nonneg (i := i))

/-- **Heavy set from the layer-cake lemma.** The `M` largest diagonal entries of `Q` form a set
`H` whose complement carries at most `e^γ k (log (n/M) + 3 + P/M)` of the trace. -/
theorem exists_heavy_layerCake {k M : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef) {V : Matrix (Fin n) (Fin k) ℂ}
    (hQV : Q = V * Vᴴ) (hP : 0 < Real.log A.permanent.re) (hM1 : 1 ≤ M)
    (hPM : Real.log A.permanent.re ≤ M) (hMn : M < n) :
    ∃ H : Finset (Fin n), H.card ≤ M ∧
      ∑ i ∈ Hᶜ, (Q i i).re ≤ Real.exp Real.eulerMascheroniConstant * k *
        (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M) := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine ⟨∅, by simp, ?_⟩
    have hQ0 : ∀ i, Q i i = 0 := fun i => by
      rw [hQV, Matrix.mul_apply]; simp
    simp [hQ0]
  set σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -(Q i i).re) with hσdef
  have hmono := Tuple.monotone_sort (fun i => -(Q i i).re)
  have hanti : Antitone fun m => (Q (σ m) (σ m)).re := by
    have := hmono.neg
    simpa [Function.comp_def] using this
  have h := layerCake_light_tail_le_0431_of_gram hA hdiag hAQ hQV hk σ hanti hP hM1 hPM hMn
  set H := (Finset.Iio (⟨M, hMn⟩ : Fin n)).map σ.toEmbedding with hH
  refine ⟨H, by rw [hH, Finset.card_map, Fin.card_Iio], le_trans (le_of_eq ?_) h⟩
  have hmem : ∀ m : Fin n, σ m ∈ H ↔ (m : ℕ) < M := by
    intro m
    simp only [hH, Finset.mem_map, Finset.mem_Iio, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨m', hm', he⟩
      rw [σ.injective he] at hm'
      exact hm'
    · intro hm
      exact ⟨m, Fin.mk_lt_mk.2 hm |>.trans_le' le_rfl, rfl⟩
  have e1 : ∑ i ∈ Hᶜ, (Q i i).re = ∑ i, if i ∈ Hᶜ then (Q i i).re else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e1, ← Equiv.sum_comp σ (fun i => if i ∈ Hᶜ then (Q i i).re else 0)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.mem_compl, hmem, not_lt]

/-- Frobenius bound for the reweighted light part `Q₂` of the heavy/light split. -/
theorem frob_Q2_le {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) {U : ℝ} (hU0 : 0 ≤ U)
    (hQU : ((U : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q).PosSemidef) (H : Finset (Fin n))
    (ε : ℝ) :
    ∑ i, ∑ j, ‖heavyLightQ2 H ε Q i j‖ ^ 2 ≤
      ε ^ 2 * (U * ∑ i, (Q i i).re) + 2 * (U * ∑ i ∈ Hᶜ, (Q i i).re) +
        ε⁻¹ ^ 2 * ((∑ i ∈ Hᶜ, (Q i i).re) * min U (∑ i ∈ Hᶜ, (Q i i).re)) := by
  rw [frob_sq_heavyLightQ2 hQ.isHermitian H ε]
  have hd0 := diag_re_nonneg hQ
  have hcol : ∀ G : Finset (Fin n), ∑ i ∈ G, ∑ j ∈ G, ‖Q i j‖ ^ 2 ≤ U * ∑ j ∈ G, (Q j j).re := by
    intro G
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i ∈ G, ‖Q i j‖ ^ 2 ≤ ∑ i, ‖Q i j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      _ ≤ U * (Q j j).re := sum_norm_sq_col_le hQ hQU j
  have hHH : ∑ i ∈ H, ∑ j ∈ H, ‖Q i j‖ ^ 2 ≤ U * ∑ i, (Q i i).re :=
    (hcol H).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg fun i => hd0 i) hU0)
  have hHL := frob_offDiag_le hQ hQU H
  set TL := ∑ i ∈ Hᶜ, (Q i i).re with hTL
  have hTL0 : 0 ≤ TL := Finset.sum_nonneg fun i _ => hd0 i
  have hLL1 : ∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 ≤ U * TL := hcol Hᶜ
  have hLL2 : ∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 ≤ TL * TL := by
    calc ∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 ≤ ∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, (Q i i).re * (Q j j).re :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_sq_le_diag_mul hQ i j
      _ = TL * TL := by rw [hTL, Finset.sum_mul_sum]
  have hLL : ∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 ≤ TL * min U TL := by
    rcases le_total U TL with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; exact hLL2
  have he2 : 0 ≤ ε ^ 2 := sq_nonneg _
  have hi2 : 0 ≤ ε⁻¹ ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left hHH he2
  have := mul_le_mul_of_nonneg_left hLL hi2
  linarith

theorem Q2_diag_re (H : Finset (Fin n)) (ε : ℝ) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (i : Fin n) :
    (heavyLightQ2 H ε Q i i).re = (if i ∈ H then ε else ε⁻¹) * (Q i i).re := by
  rw [heavyLightQ2_apply, diag_eq_re hQ i]
  split_ifs <;> simp [← Complex.ofReal_inv]

theorem Q1_diag_re (H : Finset (Fin n)) (ε : ℝ) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (i : Fin n) :
    (heavyLightQ1 H ε Q i i).re = if i ∈ H then (1 - ε) * (Q i i).re else 0 := by
  rw [heavyLightQ1_apply, diag_eq_re hQ i]
  by_cases h : i ∈ H <;> simp [h]

/-- **Frobenius Minkowski inequality.** -/
theorem frob_sum_le {ι : Type*} (t : Finset ι) (X : ι → Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (∑ i, ∑ j, ‖(∑ s ∈ t, X s) i j‖ ^ 2) ≤
      ∑ s ∈ t, Real.sqrt (∑ i, ∑ j, ‖X s i j‖ ^ 2) := by
  let _ : SeminormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  have hf : ∀ M : Matrix (Fin n) (Fin n) ℂ, ‖M‖ = Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) := by
    intro M
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact_mod_cast Real.rpow_natCast ‖M i j‖ 2
  rw [← hf]
  simp_rw [← hf]
  exact norm_sum_le _ _

theorem frob_add_le (X Y : Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (∑ i, ∑ j, ‖(X + Y) i j‖ ^ 2) ≤
      Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2) + Real.sqrt (∑ i, ∑ j, ‖Y i j‖ ^ 2) := by
  have h := frob_sum_le (Finset.univ : Finset (Fin 2)) ![X, Y]
  simpa [Fin.sum_univ_two] using h

/-- The spike side of the decoupling with `θ_i = (3 q_i)^{-1/2}`. -/
theorem spike_facts3 {k : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (q : Fin n → Fin k → ℂ)
    (hgram : ∀ i j, Q i j = ∑ r, q i r * star (q j r)) (θ : Fin n → ℝ)
    (hθ : ∀ i, θ i = (√(3 * (Q i i).re))⁻¹) :
    (∀ i, 0 ≤ (Q i i).re) ∧ (∀ i, Q i i ≠ 0 → 0 < θ i) ∧
      (∀ i, decoupleWeightY Q θ i = 1 + √(3 * (Q i i).re)) ∧
      ∃ W : Matrix (Fin k) (Fin n) ℂ, decoupleQ Q θ = Wᴴ * W ∧ (decoupleQ Q θ).PosSemidef ∧
        3 * (decoupleQ Q θ).trace.re ≤ 3 * ∑ i, (Q i i).re + ∑ i, √(3 * (Q i i).re) := by
  set Wq : Matrix (Fin n) (Fin k) ℂ := Matrix.of q with hWq
  have hQ_eq : Q = Wq * Wqᴴ := by
    ext i j
    simp [hWq, Matrix.mul_apply, Matrix.conjTranspose_apply, hgram]
  have hQpsd : Q.PosSemidef := hQ_eq ▸ Matrix.posSemidef_self_mul_conjTranspose Wq
  have hqd0 : ∀ i, 0 ≤ (Q i i).re := fun i => diag_re_nonneg hQpsd i
  have hQii : ∀ i, Q i i = ((Q i i).re : ℂ) := fun i => diag_eq_re hQpsd i
  have hre_ne : ∀ i, Q i i ≠ 0 → (Q i i).re ≠ 0 := fun i hi h =>
    hi (by rw [hQii, h, Complex.ofReal_zero])
  have hθpos : ∀ i, Q i i ≠ 0 → 0 < θ i := fun i hi => by
    rw [hθ]
    refine inv_pos.2 (Real.sqrt_pos.2 ?_)
    have := lt_of_le_of_ne (hqd0 i) (Ne.symm (hre_ne i hi))
    linarith
  have hwY : ∀ i, decoupleWeightY Q θ i = 1 + √(3 * (Q i i).re) := fun i => by
    unfold decoupleWeightY
    split_ifs with h
    · simp [h]
    · simp [hθ]
  have hwQ0 : ∀ i, 0 ≤ decoupleWeightQ Q θ i := fun i => by
    unfold decoupleWeightQ
    split_ifs
    · exact le_rfl
    · have : 0 ≤ θ i := by rw [hθ]; exact inv_nonneg.2 (Real.sqrt_nonneg _)
      linarith
  refine ⟨hqd0, hθpos, hwY, Matrix.of fun r i =>
    star (((√(decoupleWeightQ Q θ i) : ℝ) : ℂ) * q i r), ?_, ?_, ?_⟩
  · ext i j
    simp only [decoupleQ, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_star, hgram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hs : star (((√(decoupleWeightQ Q θ j) : ℝ) : ℂ)) =
        ((√(decoupleWeightQ Q θ j) : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [star_mul', hs]
    push_cast
    ring
  · unfold decoupleQ
    have : (Matrix.of fun i j => ((√(decoupleWeightQ Q θ i) * √(decoupleWeightQ Q θ j) : ℝ) : ℂ) *
        Q i j) = Matrix.diagonal (fun i => ((√(decoupleWeightQ Q θ i) : ℝ) : ℂ)) * Q *
          (Matrix.diagonal (fun i => ((√(decoupleWeightQ Q θ i) : ℝ) : ℂ)))ᴴ := by
      ext i j
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose]
      ring
    rw [this]
    exact hQpsd.mul_mul_conjTranspose_same _
  · rw [Matrix.trace, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.diag, decoupleQ, Matrix.of_apply]
    rw [Complex.re_ofReal_mul, Real.mul_self_sqrt (hwQ0 i)]
    unfold decoupleWeightQ
    split_ifs with h
    · rw [zero_mul, mul_zero]
      linarith [hqd0 i, Real.sqrt_nonneg (3 * (Q i i).re)]
    · have hqpos : 0 < (Q i i).re := lt_of_le_of_ne (hqd0 i) (Ne.symm (hre_ne i h))
      have h3 : 0 < 3 * (Q i i).re := by linarith
      have hs := Real.sqrt_pos.2 h3
      have hss := Real.mul_self_sqrt h3.le
      rw [hθ, add_mul, one_mul]
      have : 3 * ((√(3 * (Q i i).re))⁻¹ * (Q i i).re) = √(3 * (Q i i).re) := by
        rw [← mul_assoc, mul_comm 3, mul_assoc, inv_mul_eq_div, div_eq_iff hs.ne']
        linarith
      linarith

/-- The bulk side of the decoupling, for one principal block, with general weights
`1 + r_i`. -/
theorem bulk_block_gen {N : ℕ} (β : Nat.Partition N) {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (θ : Fin n → ℝ) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hwY : ∀ i, decoupleWeightY Q θ i = 1 + r i) (e : Fin N → Fin n)
    (he : Function.Injective e) {B c F2 : ℝ} (hc : 0 ≤ c) (hF20 : 0 ≤ F2)
    (hF2 : ∑ i, ∑ j, (if i = j then 0 else ‖P i j‖ ^ 2) ≤ F2) (hF2B : √F2 ≤ B)
    (hder : ∀ E : Matrix (Fin N) (Fin N) ℂ, (∀ i, E i i = 0) → frobNorm E ≤ B →
        (normImmanant β (1 + E)).re ≤ Real.exp (c * frobNorm E ^ 2)) :
    (normImmanant β ((decoupleY P Q θ).submatrix e e)).re ≤
      Real.exp (∑ i, (r i + max ((P i i).re - 1) 0) + c * F2) := by
  have h := QualAssembly.normImmanant_weighted_submatrix_le β hP (decoupleWeightY Q θ)
    (fun i => r i + max ((P i i).re - 1) 0)
    (fun i => by rw [hwY]; linarith [hr i])
    (fun i => by
      rw [hwY, Real.exp_add]
      have ha : 1 + r i ≤ Real.exp (r i) := by linarith [Real.add_one_le_exp (r i)]
      have hb : max (P i i).re 1 ≤ Real.exp (max ((P i i).re - 1) 0) := by
        have h1 := Real.add_one_le_exp (max ((P i i).re - 1) 0)
        have h2 : max (P i i).re 1 ≤ max ((P i i).re - 1) 0 + 1 := by
          rcases le_total (P i i).re 1 with h | h
          · rw [max_eq_right h]; linarith [le_max_right ((P i i).re - 1) 0]
          · rw [max_eq_left h]; linarith [le_max_left ((P i i).re - 1) 0]
        linarith
      exact mul_le_mul ha hb (by positivity) (Real.exp_pos _).le)
    e he hc (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hF20]; exact hF2) hF2B hder
  rwa [Real.sq_sqrt hF20] at h

end MatrixLemmas

/-! ### The smooth Good-Set bound in weighted form -/

section GoodSet

variable {n : ℕ}

open QualAssembly in
/-- **Weighted Good-Set bound.** A lower bound for the smooth-`ε(t)` Good-Set summand of each
eigenvalue above `a₀`, summed: `∑_j κ' (log α_j - K') cut a₀ α_j ≤ log per A`. -/
theorem gs_weighted {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    {θ δ t K κ : ℝ} (hθ : 0 < θ) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht : t = (1 - 2 * δ) / (2 * (1 - δ))) (hK : K = θ * (1 + θ) * (1 / 2 - δ) / (16 * δ ^ 2))
    (hκ : κ = θ / (1 + θ) * ((1 / 2 - δ) / 2)) {a₀ κ' K' : ℝ}
    (ha₀ : 1 + θ + K / t ^ 2 < a₀) (hη : (1 + θ) / a₀ < 1)
    (hκ'0 : 0 ≤ κ') (hκ' : κ' ≤ κ * (1 - (1 + θ) / a₀))
    (hK' : 1 + Real.log (K / t ^ 2) - Real.log (1 - t) / (1 / 2 - δ) -
      Real.log (1 - (1 + θ) / a₀) ≤ K') :
    ∑ j, κ' * (Real.log (hA.isHermitian.eigenvalues j) - K') *
        cut a₀ (hA.isHermitian.eigenvalues j) ≤ Real.log A.permanent.re := by
  set ev := hA.isHermitian.eigenvalues with hev
  have hgs := log_permanent_ge_smoothGoodSet hA hdiag hθ hδ ht hK hκ
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hd : 0 < 1 / 2 - δ := by linarith
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := by
    rw [ht, div_lt_one (by linarith)]
    linarith
  have hKpos : 0 < K := by rw [hK]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hKt : 0 < K / t ^ 2 := by positivity
  have ha₀pos : 0 < a₀ := by linarith
  set η := (1 + θ) / a₀ with hηdef
  have hη0 : 0 ≤ η := by positivity
  set thr := 1 + θ + K / t ^ 2 with hthr
  set X : ℝ → ℝ := fun α => Real.log ((α - 1 - θ) * t ^ 2 / (Real.exp 1 * K)) +
    Real.log (1 - t) / (1 / 2 - δ) with hX
  have hpt : ∀ j, κ' * (Real.log (ev j) - K') * cut a₀ (ev j) ≤
      κ * (if thr < ev j then (ev j - 1 - θ) * max 0 (X (ev j)) else 0) := by
    intro j
    set α := ev j
    have hite0 : 0 ≤ (if thr < α then (α - 1 - θ) * max 0 (X α) else 0) := by
      split_ifs with h
      · have : 0 < α - 1 - θ := by
          have : 0 < K / t ^ 2 := hKt
          linarith
        exact mul_nonneg this.le (le_max_left _ _)
      · exact le_rfl
    by_cases hα : a₀ < α
    · have hcut : cut a₀ α = α := by unfold cut; simp [hα]
      have hthrα : thr < α := lt_trans ha₀ hα
      simp only [hcut, hthrα, ↓reduceIte]
      have hαpos : 0 < α := lt_trans ha₀pos hα
      have hsub : (1 - η) * α ≤ α - 1 - θ := by
        have : 1 + θ ≤ η * α := by
          rw [hηdef, div_mul_eq_mul_div, le_div_iff₀ ha₀pos]
          nlinarith
        nlinarith
      have h1η : 0 < 1 - η := by linarith
      have hsubpos : 0 < (1 - η) * α := by positivity
      have hX_ge : Real.log α - K' ≤ X α := by
        have hl1 : Real.log ((1 - η) * α) ≤ Real.log (α - 1 - θ) :=
          Real.log_le_log hsubpos hsub
        rw [Real.log_mul h1η.ne' hαpos.ne'] at hl1
        have hl2 : Real.log ((α - 1 - θ) * t ^ 2 / (Real.exp 1 * K)) =
            Real.log (α - 1 - θ) - Real.log (K / t ^ 2) - 1 := by
          have hp : 0 < α - 1 - θ := lt_of_lt_of_le hsubpos hsub
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul hp.ne' (by positivity),
            Real.log_mul (Real.exp_pos 1).ne' hKpos.ne', Real.log_exp,
            Real.log_div hKpos.ne' (by positivity)]
          ring
        simp only [hX]
        rw [hl2]
        linarith
      by_cases hneg : Real.log α - K' ≤ 0
      · have : κ' * (Real.log α - K') * α ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hκ'0 hneg) hαpos.le
        have h2 : 0 ≤ κ * ((α - 1 - θ) * max 0 (X α)) :=
          mul_nonneg hκ0.le (mul_nonneg (lt_of_lt_of_le hsubpos hsub).le (le_max_left _ _))
        linarith
      · have hpos := not_le.1 hneg
        have hmax : Real.log α - K' ≤ max 0 (X α) := hX_ge.trans (le_max_right _ _)
        calc κ' * (Real.log α - K') * α ≤ κ * (1 - η) * (Real.log α - K') * α := by
              have := mul_le_mul_of_nonneg_right hκ' (mul_nonneg hpos.le hαpos.le)
              nlinarith
          _ = κ * ((1 - η) * α) * (Real.log α - K') := by ring
          _ ≤ κ * (α - 1 - θ) * max 0 (X α) := by
              have := mul_le_mul hsub hmax hpos.le (lt_of_lt_of_le hsubpos hsub).le
              have := mul_le_mul_of_nonneg_left this hκ0.le
              nlinarith
          _ = κ * ((α - 1 - θ) * max 0 (X α)) := by ring
    · have hcut : cut a₀ α = 0 := cut_eq_zero (not_lt.1 hα)
      rw [hcut, mul_zero]
      exact mul_nonneg hκ0.le hite0
  calc ∑ j, κ' * (Real.log (ev j) - K') * cut a₀ (ev j)
      ≤ ∑ j, κ * (if thr < ev j then (ev j - 1 - θ) * max 0 (X (ev j)) else 0) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = κ * ∑ j, (if thr < ev j then (ev j - 1 - θ) * max 0 (X (ev j)) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ Real.log A.permanent.re := hgs

end GoodSet

/-! ### Spectral bands -/

section Bands

open QualAssembly

variable {n : ℕ}

/-- The band weight of an eigenvalue `x` in band `s`: `x` if `a_s < x ≤ a_{s+1}`, else `0`. -/
@[expose] noncomputable def bandW (a : ℕ → ℝ) (x : ℝ) (s : ℕ) : ℝ :=
  cut (a s) x - cut (a (s + 1)) x

/-- The band matrix `U diag(bandW) Uᴴ`. -/
@[expose] noncomputable def bandMat (U : Matrix (Fin n) (Fin n) ℂ) (a : ℕ → ℝ) (ev : Fin n → ℝ)
    (s : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  specMat U (fun j => bandW a (ev j) s)

/-- The band trace. -/
@[expose] noncomputable def bandT (a : ℕ → ℝ) (ev : Fin n → ℝ) (s : ℕ) : ℝ :=
  ∑ j, bandW a (ev j) s

/-- The bulk matrix `U diag(ev - cut a₀ ev) Uᴴ`. -/
@[expose] noncomputable def bulkMat (U : Matrix (Fin n) (Fin n) ℂ) (a : ℕ → ℝ) (ev : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  specMat U (fun j => ev j - cut (a 0) (ev j))

/-- The light part of the heavy/light split of all bands plus the bulk. -/
@[expose] noncomputable def ptotMat {J : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (a : ℕ → ℝ)
    (ev : Fin n → ℝ) (H : Fin J → Finset (Fin n)) (ε : Fin J → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  bulkMat U a ev + ∑ s : Fin J, heavyLightQ2 (H s) (ε s) (bandMat U a ev s)

/-- The heavy part of the heavy/light split of the bands in `G`. -/
@[expose] noncomputable def qtotMat {J : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (a : ℕ → ℝ)
    (ev : Fin n → ℝ) (H : Fin J → Finset (Fin n)) (ε : Fin J → ℝ) (G : Finset (Fin J)) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ s ∈ G, heavyLightQ1 (H s) (ε s) (bandMat U a ev s)

theorem bandW_props {a : ℕ → ℝ} (ha0 : 0 ≤ a 0) (hmono : Monotone a) {x : ℝ} (hx : 0 ≤ x)
    (s : ℕ) :
    0 ≤ bandW a x s ∧ bandW a x s ≤ x ∧ bandW a x s ≤ a (s + 1) ∧
      (bandW a x s ≠ 0 → a s ≤ bandW a x s) :=
  band_props (ha0.trans (hmono (Nat.zero_le s))) (hmono (Nat.le_succ s)) hx

theorem sum_bandW (a : ℕ → ℝ) (J : ℕ) (x : ℝ) :
    ∑ s : Fin J, bandW a x s = cut (a 0) x - cut (a J) x := by
  simp only [bandW]
  rw [Fin.sum_univ_eq_sum_range (fun s => cut (a s) x - cut (a (s + 1)) x) J,
    Finset.sum_range_sub']

theorem sum_bandW_le {a : ℕ → ℝ} (ha0 : 0 ≤ a 0) (hmono : Monotone a) {J : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (G : Finset (Fin J)) : ∑ s ∈ G, bandW a x s ≤ x := by
  have h1 : ∑ s ∈ G, bandW a x s ≤ ∑ s : Fin J, bandW a x s :=
    Finset.sum_le_univ_sum_of_nonneg fun s => (bandW_props ha0 hmono hx s).1
  rw [sum_bandW] at h1
  have h2 := cut_le_self (t := a 0) hx
  have h3 := cut_nonneg (t := a J) hx
  linarith

theorem bandMat_psd (U : Matrix (Fin n) (Fin n) ℂ) {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (hmono : Monotone a) {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) (s : ℕ) :
    (bandMat U a ev s).PosSemidef :=
  specMat_posSemidef U fun j => (bandW_props ha0 hmono (hev0 j) s).1

theorem bandMat_op (U : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) {a : ℕ → ℝ}
    (ha0 : 0 ≤ a 0) (hmono : Monotone a) {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) (s : ℕ) :
    (((a (s + 1) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - bandMat U a ev s).PosSemidef := by
  rw [← specMat_const U hU]
  exact specMat_sub_posSemidef U fun j => (bandW_props ha0 hmono (hev0 j) s).2.2.1

theorem bandMat_gram (U : Matrix (Fin n) (Fin n) ℂ) {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (hmono : Monotone a) {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) (s : ℕ) :
    ∃ V : Matrix (Fin n) (Fin (Fintype.card {j // bandW a (ev j) s ≠ 0})) ℂ,
      bandMat U a ev s = V * Vᴴ := by
  obtain ⟨q, hq⟩ := exists_fin_gram_of_support
    (fun i j => ((√(bandW a (ev j) s) : ℝ) : ℂ) * U i j) (fun j => bandW a (ev j) s ≠ 0)
    (fun i j hj => by
      simp only [not_not] at hj
      simp [hj])
  refine ⟨Matrix.of q, ?_⟩
  ext i l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← hq i l]
  exact specMat_gram U (fun j => (bandW_props ha0 hmono (hev0 j) s).1) i l

theorem bandK_mul_le {a : ℕ → ℝ} (ha0 : 0 ≤ a 0) (hmono : Monotone a) {ev : Fin n → ℝ}
    (hev0 : ∀ j, 0 ≤ ev j) (s : ℕ) :
    (Fintype.card {j // bandW a (ev j) s ≠ 0} : ℝ) * a s ≤ bandT a ev s := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
    Finset.sum_filter, bandT]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · simpa using (bandW_props ha0 hmono (hev0 j) s).2.2.2 h
  · exact (bandW_props ha0 hmono (hev0 j) s).1

theorem bandMat_trace (U : Matrix (Fin n) (Fin n) ℂ) (hU' : Uᴴ * U = 1) (a : ℕ → ℝ)
    (ev : Fin n → ℝ) (s : ℕ) :
    ∑ i, (bandMat U a ev s i i).re = bandT a ev s := by
  have h := congrArg Complex.re (specMat_trace U hU' (fun j => bandW a (ev j) s))
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.ofReal_re] at h
  exact h

theorem bandT_nonneg {a : ℕ → ℝ} (ha0 : 0 ≤ a 0) (hmono : Monotone a) {ev : Fin n → ℝ}
    (hev0 : ∀ j, 0 ≤ ev j) (s : ℕ) : 0 ≤ bandT a ev s :=
  Finset.sum_nonneg fun j _ => (bandW_props ha0 hmono (hev0 j) s).1

theorem sub_sum_bandMat_psd {A U : Matrix (Fin n) (Fin n) ℂ} {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (hmono : Monotone a) {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) (hAspec : A = specMat U ev)
    {J : ℕ} (G : Finset (Fin J)) :
    (A - ∑ s ∈ G, bandMat U a ev s).PosSemidef := by
  have h : ∑ s ∈ G, bandMat U a ev s = specMat U (∑ s ∈ G, fun j => bandW a (ev j) (s : ℕ)) := by
    rw [specMat_sum]; rfl
  rw [h, hAspec]
  refine specMat_sub_posSemidef U fun j => ?_
  rw [Finset.sum_apply]
  exact sum_bandW_le ha0 hmono (hev0 j) G

theorem sum_bandMat_gram (U : Matrix (Fin n) (Fin n) ℂ) {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (hmono : Monotone a) {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) {J : ℕ} (G : Finset (Fin J)) :
    ∃ V : Matrix (Fin n)
        (Fin (Fintype.card {x : Fin J × Fin n // x.1 ∈ G ∧ bandW a (ev x.2) x.1 ≠ 0})) ℂ,
      ∑ s ∈ G, bandMat U a ev s = V * Vᴴ := by
  classical
  obtain ⟨q, hq⟩ := exists_fin_gram_of_support (X := Fin J × Fin n)
    (fun i x => (if x.1 ∈ G then (1 : ℂ) else 0) *
      (((√(bandW a (ev x.2) x.1) : ℝ) : ℂ) * U i x.2))
    (fun x => x.1 ∈ G ∧ bandW a (ev x.2) x.1 ≠ 0)
    (fun i x hx => by
      by_cases h1 : x.1 ∈ G
      · have h2 : bandW a (ev x.2) x.1 = 0 := by
          by_contra h2; exact hx ⟨h1, h2⟩
        simp [h2]
      · simp [h1])
  refine ⟨Matrix.of q, ?_⟩
  ext i l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← hq i l, Fintype.sum_prod_type, Matrix.sum_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => s ∈ G)]
  have h0 : ∑ s ∈ Finset.univ.filter (fun s => s ∉ G), ∑ j,
      (if s ∈ G then (1 : ℂ) else 0) * (((√(bandW a (ev j) s) : ℝ) : ℂ) * U i j) *
        star ((if s ∈ G then (1 : ℂ) else 0) * (((√(bandW a (ev j) s) : ℝ) : ℂ) * U l j)) = 0 :=
    Finset.sum_eq_zero fun s hs => by
      rw [Finset.mem_filter] at hs
      simp [hs.2]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [bandMat, specMat_gram U (fun j => (bandW_props ha0 hmono (hev0 j) s).1) i l]
  simp [hs]

theorem card_band_support_le {a : ℕ → ℝ} (ha0 : 0 < a 0) (hmono : Monotone a)
    {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) {J : ℕ} (G : Finset (Fin J)) :
    (Fintype.card {x : Fin J × Fin n // x.1 ∈ G ∧ bandW a (ev x.2) x.1 ≠ 0} : ℝ) ≤
      ∑ s ∈ G, bandT a ev s / a s := by
  classical
  have has : ∀ s : ℕ, 0 < a s := fun s => lt_of_lt_of_le ha0 (hmono (Nat.zero_le s))
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    Fintype.sum_prod_type]
  have : ∀ s : Fin J, (∑ j : Fin n, (if s ∈ G ∧ bandW a (ev j) s ≠ 0 then ((1 : ℕ) : ℝ) else 0))
      ≤ if s ∈ G then bandT a ev s / a s else 0 := by
    intro s
    by_cases hs : s ∈ G
    · simp only [hs, true_and, ↓reduceIte, bandT, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h
      · rw [Nat.cast_one, le_div_iff₀ (has s), one_mul]
        exact (bandW_props ha0.le hmono (hev0 j) s).2.2.2 h
      · exact div_nonneg (bandW_props ha0.le hmono (hev0 j) s).1 (has s).le
    · simp [hs]
  calc _ ≤ ∑ s : Fin J, (if s ∈ G then bandT a ev s / a s else 0) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h := this s
        convert h using 2
    _ = ∑ s ∈ G, bandT a ev s / a s := by rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Heavy sets.** For each band, the `M_s` largest diagonal entries carry all but
`ρ_s T_s` of the trace. -/
theorem exists_band_heavy {A U : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {a : ℕ → ℝ} (ha0 : 0 < a 0) (hmono : Monotone a) {ev : Fin n → ℝ}
    (hev0 : ∀ j, 0 ≤ ev j) (hAspec : A = specMat U ev) (hP : 0 < Real.log A.permanent.re)
    (s : ℕ) {M : ℕ} {ρ : ℝ} (hM1 : 1 ≤ M) (hPM : Real.log A.permanent.re ≤ M) (hMn : M < n)
    (hρ : Real.exp Real.eulerMascheroniConstant *
      (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M) ≤ ρ * a s) :
    ∃ H : Finset (Fin n), H.card ≤ M ∧
      ∑ i ∈ Hᶜ, (bandMat U a ev s i i).re ≤ ρ * bandT a ev s := by
  obtain ⟨V, hV⟩ := bandMat_gram U ha0.le hmono hev0 s
  have hAQ : (A - bandMat U a ev s).PosSemidef := by
    have h := sub_sum_bandMat_psd (J := s + 1) ha0.le hmono hev0 hAspec {⟨s, by omega⟩}
    simpa using h
  obtain ⟨H, hH, hT⟩ := exists_heavy_layerCake hA hdiag hAQ hV hP hM1 hPM hMn
  refine ⟨H, hH, hT.trans ?_⟩
  have hk := bandK_mul_le ha0.le hmono hev0 s
  have hlog : 0 ≤ Real.log ((n : ℝ) / M) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by exact_mod_cast hM1), one_mul]
    exact_mod_cast (by omega : M ≤ n)
  have hΛ0 : 0 ≤ Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M := by
    have : 0 ≤ Real.log A.permanent.re / M := div_nonneg hP.le (by positivity)
    linarith
  have hρ0 : 0 ≤ ρ := by
    have h1 : 0 ≤ Real.exp Real.eulerMascheroniConstant *
        (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M) :=
      mul_nonneg (Real.exp_pos _).le hΛ0
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) ha0
    have h2 : ρ * a s ≤ ρ * a 0 := by
      have := hmono (Nat.zero_le s)
      nlinarith
    linarith
  set k := Fintype.card {j // bandW a (ev j) s ≠ 0}
  calc Real.exp Real.eulerMascheroniConstant * k *
        (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M)
      = (k : ℝ) * (Real.exp Real.eulerMascheroniConstant *
        (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M)) := by ring
    _ ≤ (k : ℝ) * (ρ * a s) := mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _)
    _ = ρ * ((k : ℝ) * a s) := by ring
    _ ≤ ρ * bandT a ev s := mul_le_mul_of_nonneg_left hk hρ0

theorem gram_sqrt {c : ℝ} (hc : 0 ≤ c) (x y : ℂ) :
    (((√c : ℝ) : ℂ) * x) * star (((√c : ℝ) : ℂ) * y) = (c : ℂ) * (x * star y) := by
  have hs : star ((√c : ℝ) : ℂ) = ((√c : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [star_mul', hs]
  have h2 : ((√c : ℝ) : ℂ) * ((√c : ℝ) : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  linear_combination (x * star y) * h2

theorem qtot_gram (U : Matrix (Fin n) (Fin n) ℂ) {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (hmono : Monotone a) {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) {J : ℕ}
    (H : Fin J → Finset (Fin n)) (ε : Fin J → ℝ) (hε1 : ∀ s, ε s < 1) (G : Finset (Fin J)) :
    ∃ q : Fin n →
        Fin (Fintype.card {x : Fin J × Fin n // x.1 ∈ G ∧ bandW a (ev x.2) x.1 ≠ 0}) → ℂ,
      ∀ i l, qtotMat U a ev H ε G i l = ∑ r, q i r * star (q l r) := by
  classical
  obtain ⟨q, hq⟩ := exists_fin_gram_of_support (X := Fin J × Fin n)
    (fun i x => (if x.1 ∈ G ∧ i ∈ H x.1 then ((√(1 - ε x.1) : ℝ) : ℂ) else 0) *
      (((√(bandW a (ev x.2) x.1) : ℝ) : ℂ) * U i x.2))
    (fun x => x.1 ∈ G ∧ bandW a (ev x.2) x.1 ≠ 0)
    (fun i x hx => by
      by_cases h1 : x.1 ∈ G
      · have h2 : bandW a (ev x.2) x.1 = 0 := by
          by_contra h2; exact hx ⟨h1, h2⟩
        simp [h2]
      · simp [h1])
  refine ⟨q, fun i l => ?_⟩
  rw [← hq i l, Fintype.sum_prod_type, qtotMat, Matrix.sum_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => s ∈ G)]
  have h0 : ∑ s ∈ Finset.univ.filter (fun s => s ∉ G), ∑ j,
      (if s ∈ G ∧ i ∈ H s then ((√(1 - ε s) : ℝ) : ℂ) else 0) *
        (((√(bandW a (ev j) s) : ℝ) : ℂ) * U i j) *
        star ((if s ∈ G ∧ l ∈ H s then ((√(1 - ε s) : ℝ) : ℂ) else 0) *
          (((√(bandW a (ev j) s) : ℝ) : ℂ) * U l j)) = 0 :=
    Finset.sum_eq_zero fun s hs => by
      rw [Finset.mem_filter] at hs
      simp [hs.2]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [heavyLightQ1_apply, bandMat, specMat_gram U (fun j => (bandW_props ha0 hmono
    (hev0 j) s).1) i l]
  have h1e : 0 ≤ 1 - ε s := by linarith [hε1 s]
  by_cases hi : i ∈ H s
  · by_cases hl : l ∈ H s
    · simp only [hs, hi, hl, and_self, ↓reduceIte]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (gram_sqrt h1e _ _).symm
    · simp [hs, hi, hl]
  · simp [hs, hi]

theorem qtot_diag_re (U : Matrix (Fin n) (Fin n) ℂ) {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (hmono : Monotone a) {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) {J : ℕ}
    (H : Fin J → Finset (Fin n)) (ε : Fin J → ℝ) (G : Finset (Fin J)) (i : Fin n) :
    (qtotMat U a ev H ε G i i).re =
      ∑ s ∈ G, (if i ∈ H s then (1 - ε s) * (bandMat U a ev s i i).re else 0) := by
  rw [qtotMat, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Q1_diag_re (H s) (ε s) (bandMat_psd U ha0 hmono hev0 s) i

theorem A_decomp {A U : Matrix (Fin n) (Fin n) ℂ} {a : ℕ → ℝ} {ev : Fin n → ℝ}
    (hAspec : A = specMat U ev) {J : ℕ} (hop : ∀ j, ev j ≤ a J) :
    A = bulkMat U a ev + ∑ s : Fin J, bandMat U a ev s := by
  have h : ∑ s : Fin J, bandMat U a ev s = specMat U (∑ s : Fin J, fun j => bandW a (ev j) s) := by
    rw [specMat_sum]; rfl
  rw [h, bulkMat, ← specMat_add, hAspec]
  congr 1
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, sum_bandW, cut_eq_zero (hop j)]
  ring

theorem F2b_mono {ε U T TL TLb : ℝ} (hU : 0 ≤ U) (hTL : 0 ≤ TL) (h : TL ≤ TLb) :
    ε ^ 2 * (U * T) + 2 * (U * TL) + ε⁻¹ ^ 2 * (TL * min U TL) ≤
      ε ^ 2 * (U * T) + 2 * (U * TLb) + ε⁻¹ ^ 2 * (TLb * min U TLb) := by
  have h1 : U * TL ≤ U * TLb := mul_le_mul_of_nonneg_left h hU
  have h2 : TL * min U TL ≤ TLb * min U TLb :=
    mul_le_mul h (min_le_min_left U h) (le_min hU hTL) (hTL.trans h)
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε⁻¹)
  linarith

/-- **The split frame**: positivity, domination, Gram factor, Frobenius, diagonal excess and
trace of the split of all bands. -/
theorem band_frame {A U : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) {a : ℕ → ℝ} (ha0 : 0 < a 0) (hmono : Monotone a)
    {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) (hAspec : A = specMat U ev) {J : ℕ}
    (hop : ∀ j, ev j ≤ a J) (H : Fin J → Finset (Fin n)) (ε : Fin J → ℝ)
    (hε0 : ∀ s, 0 < ε s) (hε1 : ∀ s, ε s < 1) (ρ : Fin J → ℝ)
    (hTL : ∀ s, ∑ i ∈ (H s)ᶜ, (bandMat U a ev s i i).re ≤ ρ s * bandT a ev s) :
    (ptotMat U a ev H ε).PosSemidef ∧
    (ptotMat U a ev H ε + qtotMat U a ev H ε Finset.univ - A).PosSemidef ∧
    ∑ i, ∑ j, (if i = j then 0 else ‖ptotMat U a ev H ε i j‖ ^ 2) ≤
      (√(∑ j, (ev j - cut (a 0) (ev j) - 1) ^ 2) +
        ∑ s : Fin J, √(ε s ^ 2 * (a (s + 1) * bandT a ev s) +
          2 * (a (s + 1) * (ρ s * bandT a ev s)) +
          (ε s)⁻¹ ^ 2 * ((ρ s * bandT a ev s) * min (a (s + 1)) (ρ s * bandT a ev s)))) ^ 2 ∧
    ∑ i, max ((ptotMat U a ev H ε i i).re - 1) 0 ≤
      ∑ s : Fin J, ((ε s)⁻¹ - 1) * (ρ s * bandT a ev s) ∧
    ∑ i, (qtotMat U a ev H ε Finset.univ i i).re ≤ ∑ s : Fin J, bandT a ev s := by
  classical
  have hQb := fun (s : ℕ) => bandMat_psd U ha0.le hmono hev0 s
  have has : ∀ s : ℕ, 0 < a s := fun s => lt_of_lt_of_le ha0 (hmono (Nat.zero_le s))
  have hcb0 : ∀ j, 0 ≤ ev j - cut (a 0) (ev j) := fun j => sub_nonneg.2 (cut_le_self (hev0 j))
  have hbulk : (bulkMat U a ev).PosSemidef := specMat_posSemidef U hcb0
  have hAdec := A_decomp (J := J) hAspec hop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hbulk.add (Matrix.posSemidef_sum _ fun s _ => posSemidef_heavyLightQ2 (hQb s) _ (hε0 s))
  · have h : ptotMat U a ev H ε + qtotMat U a ev H ε Finset.univ - A =
        ∑ s : Fin J, (heavyLightQ1 (H s) (ε s) (bandMat U a ev s) +
          heavyLightQ2 (H s) (ε s) (bandMat U a ev s) - bandMat U a ev s) := by
      rw [hAdec, ptotMat, qtotMat, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    rw [h]
    exact Matrix.posSemidef_sum _ fun s _ =>
      posSemidef_heavyLightQ1_add_heavyLightQ2_sub (hQb s) _ (hε0 s) (hε1 s).le
  · -- Frobenius
    set X : Matrix (Fin n) (Fin n) ℂ := bulkMat U a ev - 1 with hX
    set Y : Matrix (Fin n) (Fin n) ℂ := ∑ s : Fin J, heavyLightQ2 (H s) (ε s) (bandMat U a ev s)
      with hY
    have hentry : ∀ i j, (if i = j then 0 else ‖ptotMat U a ev H ε i j‖ ^ 2) ≤
        ‖(X + Y) i j‖ ^ 2 := by
      intro i j
      split_ifs with hij
      · positivity
      · have : ptotMat U a ev H ε i j = (X + Y) i j := by
          simp only [hX, hY, ptotMat, Matrix.add_apply, Matrix.sub_apply,
            Matrix.one_apply_ne hij, sub_zero]
        rw [this]
    have hsum : ∑ i, ∑ j, (if i = j then 0 else ‖ptotMat U a ev H ε i j‖ ^ 2) ≤
        ∑ i, ∑ j, ‖(X + Y) i j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    have hXfrob : ∑ i, ∑ j, ‖X i j‖ ^ 2 = ∑ j, (ev j - cut (a 0) (ev j) - 1) ^ 2 := by
      have : X = specMat U (fun j => ev j - cut (a 0) (ev j) - 1) := by
        rw [hX, bulkMat, show (fun j => ev j - cut (a 0) (ev j) - 1) =
          (fun j => ev j - cut (a 0) (ev j)) - fun _ => (1 : ℝ) from rfl, specMat_sub,
          specMat_const U hU 1, Complex.ofReal_one, one_smul]
      rw [this, specMat_frob U hU']
    have hQ2 : ∀ s : Fin J, √(∑ i, ∑ j, ‖heavyLightQ2 (H s) (ε s) (bandMat U a ev s) i j‖ ^ 2) ≤
        √(ε s ^ 2 * (a (s + 1) * bandT a ev s) + 2 * (a (s + 1) * (ρ s * bandT a ev s)) +
          (ε s)⁻¹ ^ 2 * ((ρ s * bandT a ev s) * min (a (s + 1)) (ρ s * bandT a ev s))) := by
      intro s
      refine Real.sqrt_le_sqrt ?_
      have h := frob_Q2_le (hQb s) (has _).le (bandMat_op U hU ha0.le hmono hev0 s) (H s) (ε s)
      rw [bandMat_trace U hU'] at h
      refine h.trans (F2b_mono (has _).le
        (Finset.sum_nonneg fun i _ => diag_re_nonneg (hQb s) i) (hTL s))
    have hY' : √(∑ i, ∑ j, ‖Y i j‖ ^ 2) ≤ ∑ s : Fin J,
        √(ε s ^ 2 * (a (s + 1) * bandT a ev s) + 2 * (a (s + 1) * (ρ s * bandT a ev s)) +
          (ε s)⁻¹ ^ 2 * ((ρ s * bandT a ev s) * min (a (s + 1)) (ρ s * bandT a ev s))) :=
      (frob_sum_le Finset.univ _).trans (Finset.sum_le_sum fun s _ => hQ2 s)
    have hXY := frob_add_le X Y
    rw [hXfrob] at hXY
    have h0 : 0 ≤ ∑ i, ∑ j, ‖(X + Y) i j‖ ^ 2 := by positivity
    calc _ ≤ ∑ i, ∑ j, ‖(X + Y) i j‖ ^ 2 := hsum
      _ = (√(∑ i, ∑ j, ‖(X + Y) i j‖ ^ 2)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ _ := by
        refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
        linarith
  · -- diagonal excess
    have hpt : ∀ i, max ((ptotMat U a ev H ε i i).re - 1) 0 ≤
        ∑ s : Fin J, (if i ∈ H s then 0 else ((ε s)⁻¹ - 1) * (bandMat U a ev s i i).re) := by
      intro i
      have hA1 : (A i i).re = (bulkMat U a ev i i).re + ∑ s : Fin J, (bandMat U a ev s i i).re := by
        conv_lhs => rw [hAdec]
        rw [Matrix.add_apply, Complex.add_re, Matrix.sum_apply, Complex.re_sum]
      have hP1 : (ptotMat U a ev H ε i i).re = (bulkMat U a ev i i).re +
          ∑ s : Fin J, (if i ∈ H s then ε s else (ε s)⁻¹) * (bandMat U a ev s i i).re := by
        rw [ptotMat, Matrix.add_apply, Complex.add_re, Matrix.sum_apply, Complex.re_sum]
        congr 1
        exact Finset.sum_congr rfl fun s _ => Q2_diag_re (H s) (ε s) (hQb s) i
      rw [hdiag i, Complex.one_re] at hA1
      refine max_le ?_ (Finset.sum_nonneg fun s _ => ?_)
      · have : ∑ s : Fin J, (if i ∈ H s then ε s else (ε s)⁻¹) * (bandMat U a ev s i i).re -
            ∑ s : Fin J, (bandMat U a ev s i i).re ≤
            ∑ s : Fin J, (if i ∈ H s then 0 else ((ε s)⁻¹ - 1) * (bandMat U a ev s i i).re) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun s _ => ?_
          have := diag_re_nonneg (hQb s) i
          have := hε1 s
          split_ifs <;> nlinarith
        linarith
      · have hinv : 1 ≤ (ε s)⁻¹ := one_le_inv₀ (hε0 s) |>.2 (hε1 s).le
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by linarith) (diag_re_nonneg (hQb s) i)
    calc ∑ i, max ((ptotMat U a ev H ε i i).re - 1) 0
        ≤ ∑ i, ∑ s : Fin J, (if i ∈ H s then 0 else ((ε s)⁻¹ - 1) * (bandMat U a ev s i i).re) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = ∑ s : Fin J, ((ε s)⁻¹ - 1) * ∑ i ∈ (H s)ᶜ, (bandMat U a ev s i i).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_sum_compl (H s)]
          have h0 : ∑ i ∈ H s, (if i ∈ H s then 0 else
              ((ε s)⁻¹ - 1) * (bandMat U a ev s i i).re) = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [hi]
          rw [h0, zero_add]
          exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]
      _ ≤ ∑ s : Fin J, ((ε s)⁻¹ - 1) * (ρ s * bandT a ev s) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hTL s) ?_
          have hinv : 1 ≤ (ε s)⁻¹ := one_le_inv₀ (hε0 s) |>.2 (hε1 s).le
          linarith
  · -- trace of the spike
    calc ∑ i, (qtotMat U a ev H ε Finset.univ i i).re
        = ∑ i, ∑ s : Fin J, (if i ∈ H s then (1 - ε s) * (bandMat U a ev s i i).re else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [qtot_diag_re U ha0.le hmono hev0]
      _ ≤ ∑ i, ∑ s : Fin J, (bandMat U a ev s i i).re := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => ?_
          have := diag_re_nonneg (hQb s) i
          have := hε0 s
          split_ifs <;> nlinarith
      _ = ∑ s : Fin J, bandT a ev s := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => bandMat_trace U hU' a ev s

/-- **Square-root sum of one group of bands**. -/
theorem band_sqrt {A U : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (hU' : Uᴴ * U = 1) {a : ℕ → ℝ} (ha0 : 0 < a 0) (hmono : Monotone a)
    {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) (hAspec : A = specMat U ev) {J : ℕ}
    (H : Fin J → Finset (Fin n)) (ε : Fin J → ℝ) (hε0 : ∀ s, 0 < ε s) (hε1 : ∀ s, ε s < 1)
    (M : Fin J → ℕ) (hHM : ∀ s, (H s).card ≤ M s) (hn : 0 < n)
    (hP : 0 < Real.log A.permanent.re) (G : Finset (Fin J)) {u : ℝ} (hu : 6 < u)
    (huP : u ≤ Real.log A.permanent.re) :
    ∑ i, √((qtotMat U a ev H ε G i i).re) ≤
      √(Real.log A.permanent.re / u * ∑ s ∈ G, bandT a ev s) +
        √(Real.exp (1 + Real.eulerMascheroniConstant) * ∑ s ∈ G, bandT a ev s / a s) *
          (√(u / Real.log A.permanent.re) * Real.exp (u / 2) +
            √(Real.log A.permanent.re / 2) *
              (2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
                2 * Real.exp (1 / 4) *
                  √(2 * ((∑ s ∈ G, (M s : ℝ)) + 1) / Real.log A.permanent.re))) := by
  classical
  set P := Real.log A.permanent.re with hPdef
  have hQb := fun (s : ℕ) => bandMat_psd U ha0.le hmono hev0 s
  obtain ⟨V, hV⟩ := sum_bandMat_gram U ha0.le hmono hev0 G
  have hAQ := sub_sum_bandMat_psd ha0.le hmono hev0 hAspec G
  set Qt := qtotMat U a ev H ε G with hQt
  have hQt : Qt.PosSemidef := Matrix.posSemidef_sum _ fun s _ =>
    posSemidef_heavyLightQ1 (hQb s) _ (hε1 s).le
  have hdiagQt := qtot_diag_re U ha0.le hmono hev0 H ε G
  have hle : ∀ i, (Qt i i).re ≤ ((∑ s ∈ G, bandMat U a ev s) i i).re := by
    intro i
    rw [hdiagQt, Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have := diag_re_nonneg (hQb s) i
    have := hε1 s
    have := hε0 s
    split_ifs
    · nlinarith
    · exact diag_re_nonneg (hQb s) i
  set i0 : Fin n := ⟨0, hn⟩
  set HG := G.biUnion H ∪ {i0} with hHG
  have hsupp : ∀ i, (Qt i i).re ≠ 0 → i ∈ HG := by
    intro i hi
    rw [hdiagQt] at hi
    obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have his : i ∈ H s := by
      by_contra h
      simp [h] at hne
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨s, hs, his⟩)
  have hM1 : 1 ≤ HG.card := Finset.card_pos.2 ⟨i0, Finset.mem_union_right _ (by simp)⟩
  have h := unified_prefix_sqrt_sum_le_0431_of_gram hA hdiag hAQ hV hQt hle hsupp rfl hM1 hP hu huP
  refine h.trans ?_
  -- monotonicity in the trace, the rank and the heavy size
  have htr : Qt.trace.re ≤ ∑ s ∈ G, bandT a ev s := by
    rw [Matrix.trace, Complex.re_sum]
    calc ∑ i, (Qt.diag i).re ≤ ∑ i, ((∑ s ∈ G, bandMat U a ev s) i i).re :=
          Finset.sum_le_sum fun i _ => hle i
      _ = ∑ s ∈ G, bandT a ev s := by
          simp only [Matrix.sum_apply, Complex.re_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => bandMat_trace U hU' a ev s
  have hk := card_band_support_le ha0 hmono hev0 G
  have hMcard : (HG.card : ℝ) ≤ (∑ s ∈ G, (M s : ℝ)) + 1 := by
    have h1 : HG.card ≤ (G.biUnion H).card + 1 := by
      have := Finset.card_union_le (G.biUnion H) {i0}
      rwa [Finset.card_singleton] at this
    have h2 : (G.biUnion H).card ≤ ∑ s ∈ G, (H s).card := Finset.card_biUnion_le
    have h3 : ∑ s ∈ G, (H s).card ≤ ∑ s ∈ G, M s := Finset.sum_le_sum fun s _ => hHM s
    have : HG.card ≤ (∑ s ∈ G, M s) + 1 := by omega
    exact_mod_cast this
  have hu0 : 0 < u := by linarith
  have hP0 := hP
  gcongr

/-- **Band-weighted Good-Set sums.** If `w_s ≤ κ' (log a_s - K')`, then
`∑_s w_s T_s ≤ ∑_j κ' (log α_j - K') cut a₀ α_j`. -/
theorem band_weighted_sum {a : ℕ → ℝ} (ha0 : 0 < a 0) (hmono : Monotone a) {ev : Fin n → ℝ}
    (hev0 : ∀ j, 0 ≤ ev j) {J : ℕ} (hop : ∀ j, ev j ≤ a J) {κ' K' : ℝ} (hκ' : 0 ≤ κ')
    (w : Fin J → ℝ) (hw : ∀ s : Fin J, w s ≤ κ' * (Real.log (a s) - K')) :
    ∑ s : Fin J, w s * bandT a ev s ≤ ∑ j, κ' * (Real.log (ev j) - K') * cut (a 0) (ev j) := by
  have has : ∀ s : ℕ, 0 < a s := fun s => lt_of_lt_of_le ha0 (hmono (Nat.zero_le s))
  simp only [bandT, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpt : ∀ s : Fin J, w s * bandW a (ev j) s ≤
      κ' * (Real.log (ev j) - K') * bandW a (ev j) s := by
    intro s
    obtain ⟨h0, h1, -, h3⟩ := bandW_props ha0.le hmono (hev0 j) s
    by_cases hz : bandW a (ev j) s = 0
    · rw [hz, mul_zero, mul_zero]
    · have hle : a s ≤ ev j := (h3 hz).trans h1
      have hlog : Real.log (a s) ≤ Real.log (ev j) := Real.log_le_log (has s) hle
      have : w s ≤ κ' * (Real.log (ev j) - K') :=
        (hw s).trans (mul_le_mul_of_nonneg_left (by linarith) hκ')
      exact mul_le_mul_of_nonneg_right this h0
  calc ∑ s : Fin J, w s * bandW a (ev j) s
      ≤ ∑ s : Fin J, κ' * (Real.log (ev j) - K') * bandW a (ev j) s :=
        Finset.sum_le_sum fun s _ => hpt s
    _ = κ' * (Real.log (ev j) - K') * cut (a 0) (ev j) := by
        rw [← Finset.mul_sum, sum_bandW, cut_eq_zero (hop j), sub_zero]

theorem bulk_pointwise2 {a0 ah x : ℝ} (h8 : 8 ≤ ah) (hah : ah ≤ a0) (hx : 0 ≤ x) :
    (x - cut a0 x - 1) ^ 2 ≤ (if x ≤ 8 then (x - 1) ^ 2 else 0) +
      2 * ah * (if 2 * 2 < x then x - 2 * 2 else 0) + a0 * (cut ah x - cut a0 x) +
        cut a0 x / a0 := by
  have ha0 : 0 < a0 := by linarith
  unfold cut
  by_cases h1 : a0 < x
  · have h2 : ah < x := lt_of_le_of_lt hah h1
    have h3 : ¬ x ≤ 8 := by linarith
    have h4 : (2 : ℝ) * 2 < x := by linarith
    simp only [h1, h2, h3, h4, ↓reduceIte, sub_self, zero_sub]
    have : 1 ≤ x / a0 := (one_le_div ha0).2 h1.le
    have : 0 ≤ 2 * ah * (x - 2 * 2) := by nlinarith
    nlinarith
  · simp only [h1, ↓reduceIte, sub_zero, zero_div, add_zero]
    have hxa : x ≤ a0 := not_lt.1 h1
    by_cases h2 : ah < x
    · have h3 : ¬ x ≤ 8 := by linarith
      have h4 : (2 : ℝ) * 2 < x := by linarith
      simp only [h2, h3, h4, ↓reduceIte, zero_add]
      nlinarith
    · simp only [h2, ↓reduceIte, mul_zero, add_zero]
      have hxh : x ≤ ah := not_lt.1 h2
      by_cases h3 : x ≤ 8
      · simp only [h3, ↓reduceIte]
        split_ifs <;> nlinarith
      · have h4 : (2 : ℝ) * 2 < x := by linarith
        simp only [h3, h4, ↓reduceIte, zero_add]
        nlinarith

/-- **Bulk eigenvalue bound** for `‖A_bulk - I‖_F²`. -/
theorem bulk_eig_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {a0 ah : ℝ} (h8 : 8 ≤ ah) (hah : ah ≤ a0) :
    ∑ j, (hA.isHermitian.eigenvalues j - cut a0 (hA.isHermitian.eigenvalues j) - 1) ^ 2 ≤
      (1 + (8 - 1) ^ 2) / (19 / 500 : ℝ) * Real.log A.permanent.re +
        2 * ah * (12 * Real.log A.permanent.re / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) +
        a0 * ∑ j, (cut ah (hA.isHermitian.eigenvalues j) - cut a0 (hA.isHermitian.eigenvalues j)) +
        (∑ j, cut a0 (hA.isHermitian.eigenvalues j)) / a0 := by
  set ev := hA.isHermitian.eigenvalues with hev
  have hev0 : ∀ j, 0 ≤ ev j := fun j => hA.eigenvalues_nonneg j
  have hmid := log_permanent_ge_mid_range_0431 hA hdiag (M := 8) (by norm_num)
  have htail := log_permanent_ge_upper_tail hA hdiag (L_thr := 2) (by norm_num)
  have hc0 : 0 < Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) := Real.log_pos (by norm_num)
  set T4 := ∑ j, (if 2 * 2 < ev j then ev j - 2 * 2 else 0) with hT4
  have hT4le : T4 ≤ 12 * Real.log A.permanent.re / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) := by
    rw [le_div_iff₀ hc0]
    linarith
  have hah0 : 0 ≤ ah := by linarith
  calc ∑ j, (ev j - cut a0 (ev j) - 1) ^ 2
      ≤ ∑ j, ((if ev j ≤ 8 then (ev j - 1) ^ 2 else 0) +
          2 * ah * (if 2 * 2 < ev j then ev j - 2 * 2 else 0) +
          a0 * (cut ah (ev j) - cut a0 (ev j)) + cut a0 (ev j) / a0) :=
        Finset.sum_le_sum fun j _ => bulk_pointwise2 h8 hah (hev0 j)
    _ = ∑ j, (if ev j ≤ 8 then (ev j - 1) ^ 2 else 0) + 2 * ah * T4 +
          a0 * ∑ j, (cut ah (ev j) - cut a0 (ev j)) + (∑ j, cut a0 (ev j)) / a0 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ _ := by gcongr

end Bands

/-! ### The decoupling step -/

section Decouple

variable {n : ℕ}

/-- **The decoupling step.** Monotonicity, weighted Gram decoupling at `θ_i = (3 q_i)^{-1/2}`,
the sharp derangement bound on the bulk blocks, and the sharp spike bound. -/
theorem decouple_final (hn : 10 ^ 20 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (p : Nat.Partition n)
    (hcol : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ √(n : ℝ))
    (hrowW : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * √(n : ℝ))
    (hSpike : ∀ (Q : Matrix (Fin n) (Fin n) ℂ), Q.PosSemidef →
      Q.rank * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 1000 →
      (normImmanant p (1 + Q)).re ≤ Real.exp ((3 : ℝ) * Q.trace.re))
    {k : ℕ} {Ptot Qtot : Matrix (Fin n) (Fin n) ℂ} (hPtot : Ptot.PosSemidef)
    (hdom : (Ptot + Qtot - A).PosSemidef) (q : Fin n → Fin k → ℂ)
    (hgram : ∀ i j, Qtot i j = ∑ r, q i r * star (q j r))
    (hk : k * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 1000) {F2 : ℝ} (hF20 : 0 ≤ F2)
    (hF2 : ∑ i, ∑ j, (if i = j then 0 else ‖Ptot i j‖ ^ 2) ≤ F2)
    (hF2B : √F2 ≤ 201 / 1000 * ((999 / 1000 : ℝ) * n) ^ ((1 : ℝ) / 3)) :
    (normImmanant p A).re ≤ Real.exp (3 * ∑ i, (Qtot i i).re + 2 * ∑ i, √(3 * (Qtot i i).re) +
      ∑ i, max ((Ptot i i).re - 1) 0 + 75 / √((999 / 1000 : ℝ) * n) * F2) := by
  set θ : Fin n → ℝ := fun i => (√(3 * (Qtot i i).re))⁻¹ with hθ
  obtain ⟨hqd0, hθpos, hwY, W, hWeq, hQtil, htrQ⟩ := spike_facts3 q hgram θ (fun i => rfl)
  set c := 75 / √((999 / 1000 : ℝ) * n) with hc
  have hc0 : 0 ≤ c := by positivity
  set M := Real.exp (∑ i, (√(3 * (Qtot i i).re) + max ((Ptot i i).re - 1) 0) + c * F2) with hM
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℕ) ≤ n := le_trans (by norm_num) hn
    exact_mod_cast this
  have hbulkM : ∀ S : Finset (Fin n), S.card ≤ k * (YoungDiagram.ofPartition p).rowLen 0 →
      ∀ β : Nat.Partition (n - S.card),
        (YoungDiagram.ofPartition β).rowLen 0 ≤ (YoungDiagram.ofPartition p).rowLen 0 →
        (YoungDiagram.ofPartition β).colLen 0 ≤ (YoungDiagram.ofPartition p).colLen 0 →
        (normImmanant β ((decoupleY Ptot Qtot θ).submatrix (complEmb S) (complEmb S))).re ≤
          M := by
    intro S hS β hβr hβc
    have hSn : S.card ≤ n / 1000 := hS.trans hk
    have hSn' : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
    have hN1 : (999 : ℝ) / 1000 * n ≤ (n - S.card : ℕ) := by
      rw [Nat.cast_sub hSn']
      have : (S.card : ℝ) ≤ n / 1000 := by
        have h1 : (S.card : ℝ) ≤ ((n / 1000 : ℕ) : ℝ) := by exact_mod_cast hSn
        have h2 : ((n / 1000 : ℕ) : ℝ) ≤ (n : ℝ) / 1000 := Nat.cast_div_le
        linarith
      linarith
    have hN2 : n - S.card ≤ n := Nat.sub_le _ _
    have hNpos : (0 : ℝ) < (n - S.card : ℕ) := lt_of_lt_of_le (by positivity) hN1
    have hW : ((YoungDiagram.ofPartition β).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * √(n : ℝ) :=
      (Nat.cast_le.2 hβr).trans hrowW
    have hH : ((YoungDiagram.ofPartition β).colLen 0 : ℝ) ≤ √(n : ℝ) :=
      (Nat.cast_le.2 hβc).trans hcol
    have hB : √F2 ≤ 201 / 1000 * ((n - S.card : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
      refine hF2B.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h := bulk_block_gen β hPtot θ (fun i => √(3 * (Qtot i i).re)) (fun i => Real.sqrt_nonneg _)
      hwY (complEmb S) (complEmb S).injective (c := 75 / √((n - S.card : ℕ) : ℝ))
      (by positivity) hF20 hF2 hB
      (fun E hE hEB => derangement_bound_0431 hn hN1 hN2 β hW hH E hE hEB)
    refine h.trans (Real.exp_le_exp.2 ?_)
    have hcc : 75 / √((n - S.card : ℕ) : ℝ) ≤ c := by
      rw [hc]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) (Real.sqrt_le_sqrt hN1)
    have := mul_le_mul_of_nonneg_right hcc hF20
    linarith
  have hrank : (decoupleQ Qtot θ).rank * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 1000 := by
    have h1 : (decoupleQ Qtot θ).rank ≤ k := by
      rw [hWeq]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height W)
    exact (Nat.mul_le_mul_right _ h1).trans hk
  have hchain : (normImmanant p A).re ≤ M * Real.exp (3 * (decoupleQ Qtot θ).trace.re) := by
    refine (normImmanant_mono_of_le p hA hdom).trans ?_
    refine (normImmanant_add_le_decouple_of_shape p hPtot q hgram θ hθpos M hbulkM).trans ?_
    exact mul_le_mul_of_nonneg_left (hSpike _ hQtil hrank) (Real.exp_pos _).le
  refine hchain.trans ?_
  rw [hM, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [Finset.sum_add_distrib]
  linarith

end Decouple

/-! ### The schedule -/

section Schedule

/-- The `22` band edges in `paper/paper.tex`, in units of `10⁻⁴`. -/
@[expose] def edgeN : ℕ → ℕ
  | 0 => 1180 | 1 => 1430 | 2 => 1680 | 3 => 1930 | 4 => 2172 | 5 => 2328 | 6 => 2431
  | 7 => 2500 | 8 => 2551 | 9 => 2587 | 10 => 2620 | 11 => 2648 | 12 => 2689 | 13 => 2747
  | 14 => 2833 | 15 => 2957 | 16 => 3136 | 17 => 3396 | 18 => 3774 | 19 => 4274 | 20 => 4774
  | _ => 5250

/-- The band edge exponent `γ_s`. -/
@[expose] noncomputable def ed (s : ℕ) : ℝ := (edgeN s : ℝ) / 10000

/-- `1/2 - m_s`, where `m_s` is the heavy-set exponent of band `s`. -/
@[expose] noncomputable def muB (s : ℕ) : ℝ := if s < 7 then 427 / 1000 else 295 / 1000

theorem edgeN_mono : Monotone edgeN := by
  refine monotone_nat_of_le_succ fun s => ?_
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | s
  all_goals simp [edgeN]

theorem ed_mono : Monotone ed := fun s t h => by
  unfold ed
  have : (edgeN s : ℝ) ≤ edgeN t := by exact_mod_cast edgeN_mono h
  linarith

theorem ed_ge (s : ℕ) : 1180 / 10000 ≤ ed s := by
  have := ed_mono (Nat.zero_le s)
  simpa [ed, edgeN] using this

theorem muB_ge (s : ℕ) : 295 / 1000 ≤ muB s := by
  unfold muB; split_ifs <;> norm_num

theorem muB_le (s : ℕ) : muB s ≤ 427 / 1000 := by
  unfold muB; split_ifs <;> norm_num

end Schedule

/-! ### Per-band numeric bounds -/

section BandNumeric

/-- Numeric bound for the Regime A coefficient. -/
theorem numA_gen {L Cγ c2 e e' μ : ℝ} (hL : 30392 / 100 ≤ L) (_hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) (hμ : 0 ≤ μ) {c2h : ℝ} (hc2h : 0 < c2h) (hc2 : c2h ≤ c2)
    (k1 : ℕ) (f1 r1 sl S : ℝ) (k2 : ℕ) (f2 r2 Ah : ℝ)
    (hα1 : 1 / 2 ≤ (1 / 6 + e / 2 - e') * (30392 / 100)) (hf1 : 0 ≤ f1)
    (hq1 : (1 / 6 + e / 2 - e') * (30392 / 100) = k1 + f1) (hsl0 : 0 ≤ sl)
    (hsl : 30392 / 100 ≤ sl ^ 2) (hr1 : sl ≤ r1 * ((27182818283 / 10 ^ 10 : ℝ) ^ k1 * taylor7 f1))
    (hα2 : 1 ≤ (1 / 6 + e - e') * (30392 / 100)) (hf2 : 0 ≤ f2)
    (hq2 : (1 / 6 + e - e') * (30392 / 100) = k2 + f2)
    (hr2 : 30392 / 100 ≤ r2 * ((27182818283 / 10 ^ 10 : ℝ) ^ k2 * taylor7 f2))
    (hS0 : 0 ≤ S) (hS : 17952 / 10000 * μ ≤ S ^ 2)
    (hfin : 2 * (574 / 1000) / c2h * (S * r1 + 17952 / 10000 * μ * r2) ≤ Ah) :
    (2 * (574 / 1000) / c2) * (√(Cγ * μ) * (√L * Real.exp (-((1 / 6 + e / 2 - e') * L))) +
      Cγ * μ * (L * Real.exp (-((1 / 6 + e - e') * L)))) ≤ Ah := by
  have h1 := decH_le k1 f1 sl hL hα1 hf1 hq1 hsl0 hsl hr1
  have h2 := dec1_le k2 f2 hL hα2 hf2 hq2 hr2
  have hc2pos : 0 < c2 := lt_of_lt_of_le hc2h hc2
  have hsq : √(Cγ * μ) ≤ S := by
    rw [Real.sqrt_le_left hS0]
    exact (mul_le_mul_of_nonneg_right hCγ hμ).trans hS
  have hx1 : 0 ≤ √L * Real.exp (-((1 / 6 + e / 2 - e') * L)) := by positivity
  have hx2 : 0 ≤ L * Real.exp (-((1 / 6 + e - e') * L)) := by
    have : 0 ≤ L := by linarith
    positivity
  have hcoef : 2 * (574 / 1000) / c2 ≤ 2 * (574 / 1000) / c2h :=
    div_le_div_of_nonneg_left (by norm_num) hc2h hc2
  have hin : √(Cγ * μ) * (√L * Real.exp (-((1 / 6 + e / 2 - e') * L))) +
      Cγ * μ * (L * Real.exp (-((1 / 6 + e - e') * L))) ≤ S * r1 + 17952 / 10000 * μ * r2 := by
    have r1n : 0 ≤ r1 := hx1.trans h1
    gcongr
  refine le_trans ?_ hfin
  calc _ ≤ 2 * (574 / 1000) / c2 * (S * r1 + 17952 / 10000 * μ * r2) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by
        have : 0 ≤ r1 := hx1.trans h1
        have : 0 ≤ r2 := hx2.trans h2
        positivity)

/-- Numeric bound for the Regime B coefficients. -/
theorem numB_gen {L Cγ c2 e e' μ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) (hμ : 0 ≤ μ) {c2h : ℝ} (hc2h : 0 < c2h) (hc2 : c2h ≤ c2)
    (k3 : ℕ) (f3 r3 : ℝ) (k2 : ℕ) (f2 r2 Bh Dh : ℝ)
    (hα3 : 2 ≤ (2 * e - e' - 1 / 6) * (30392 / 100)) (hf3 : 0 ≤ f3)
    (hq3 : (2 * e - e' - 1 / 6) * (30392 / 100) = k3 + f3)
    (hr3 : (30392 / 100) ^ 2 ≤ r3 * ((27182818283 / 10 ^ 10 : ℝ) ^ k3 * taylor7 f3))
    (hα2 : 1 ≤ (1 / 6 + e - e') * (30392 / 100)) (hf2 : 0 ≤ f2)
    (hq2 : (1 / 6 + e - e') * (30392 / 100) = k2 + f2)
    (hr2 : 30392 / 100 ≤ r2 * ((27182818283 / 10 ^ 10 : ℝ) ^ k2 * taylor7 f2))
    (hfinB : 4 * (17952 / 10000) ^ 2 * μ ^ 2 * (574 / 1000) ^ 3 / c2h ^ 3 * r3 ≤ Bh)
    (hDh0 : 0 ≤ Dh) (hfinD : 2 * (17952 / 10000) * μ * (574 / 1000) / c2h * r2 ≤ Dh ^ 2) :
    (4 * Cγ ^ 2 * μ ^ 2 * (574 / 1000) ^ 3 / c2 ^ 3) *
        (L ^ 2 * Real.exp (-((2 * e - e' - 1 / 6) * L))) ≤ Bh ∧
      √((2 * Cγ * μ * (574 / 1000) / c2) * (L * Real.exp (-((1 / 6 + e - e') * L)))) ≤ Dh := by
  have h3 := dec2_le k3 f3 hL hα3 hf3 hq3 hr3
  have h2 := dec1_le k2 f2 hL hα2 hf2 hq2 hr2
  have hc2pos : 0 < c2 := lt_of_lt_of_le hc2h hc2
  have hx3 : 0 ≤ L ^ 2 * Real.exp (-((2 * e - e' - 1 / 6) * L)) := by positivity
  have hx2 : 0 ≤ L * Real.exp (-((1 / 6 + e - e') * L)) := by
    have : 0 ≤ L := by linarith
    positivity
  have r3n : 0 ≤ r3 := hx3.trans h3
  have r2n : 0 ≤ r2 := hx2.trans h2
  constructor
  · refine le_trans ?_ hfinB
    have hc3 : 1 / c2 ^ 3 ≤ 1 / c2h ^ 3 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hc2h.le hc2 3)
    have hCg2 : Cγ ^ 2 ≤ (17952 / 10000) ^ 2 := pow_le_pow_left₀ hCγ0 hCγ 2
    calc 4 * Cγ ^ 2 * μ ^ 2 * (574 / 1000) ^ 3 / c2 ^ 3 *
          (L ^ 2 * Real.exp (-((2 * e - e' - 1 / 6) * L)))
        = 4 * Cγ ^ 2 * μ ^ 2 * (574 / 1000) ^ 3 * (1 / c2 ^ 3) *
          (L ^ 2 * Real.exp (-((2 * e - e' - 1 / 6) * L))) := by ring
      _ ≤ 4 * (17952 / 10000) ^ 2 * μ ^ 2 * (574 / 1000) ^ 3 * (1 / c2h ^ 3) * r3 := by
          gcongr
      _ = _ := by ring
  · rw [Real.sqrt_le_left hDh0]
    refine le_trans ?_ hfinD
    have hc1 : 1 / c2 ≤ 1 / c2h := one_div_le_one_div_of_le hc2h hc2
    calc 2 * Cγ * μ * (574 / 1000) / c2 * (L * Real.exp (-((1 / 6 + e - e') * L)))
        = 2 * Cγ * μ * (574 / 1000) * (1 / c2) * (L * Real.exp (-((1 / 6 + e - e') * L))) := by
          ring
      _ ≤ 2 * (17952 / 10000) * μ * (574 / 1000) * (1 / c2h) * r2 := by gcongr
      _ = _ := by ring

/-- Good-Set constants for `(θ, δ) = (35, 3/200)`. -/
@[expose] noncomputable def kap2 : ℝ := 5894097 / 25000000
/-- The numerator of the inverse-order correction to the good-set bound at θ = 35. -/
@[expose] noncomputable def K2c : ℝ := 15857077 / 1000000
/-- Good-Set constants for `(θ, δ) = (10, 1/25)`. -/
@[expose] noncomputable def kap1 : ℝ := 522727 / 2500000
/-- The numerator of the inverse-order correction to the good-set bound at θ = 10. -/
@[expose] noncomputable def K1c : ℝ := 11478629 / 1000000

theorem c2_le (s : ℕ) {L : ℝ} (hL : 30392 / 100 ≤ L) :
    kap2 * (ed s - K2c / (30392 / 100)) ≤ kap2 * (ed s - K2c / L) := by
  have h : K2c / L ≤ K2c / (30392 / 100) :=
    div_le_div_of_nonneg_left (by norm_num [K2c]) (by norm_num) hL
  have : (0 : ℝ) ≤ kap2 := by norm_num [kap2]
  nlinarith

/-- Generated table `Atab`. -/
@[expose] noncomputable def Atab : ℕ → ℝ
  | 0 => (1385123 / 100000000000000 : ℝ)
  | 1 => (4482887 / 10000000000000 : ℝ)
  | 2 => (313961 / 20000000000 : ℝ)
  | 3 => (4521303 / 10000000000 : ℝ)
  | 4 => (111779 / 100000000 : ℝ)
  | 5 => (436653 / 200000000 : ℝ)
  | 6 => (70313 / 20000000 : ℝ)
  | 7 => (4656599 / 1000000000 : ℝ)
  | 8 => (6246053 / 1000000000 : ℝ)
  | 9 => (9681749 / 1000000000 : ℝ)
  | _ => (0 : ℝ)

/-- Generated table `Btab`. -/
@[expose] noncomputable def Btab : ℕ → ℝ
  | 10 => (99 / 1000000 : ℝ)
  | 11 => (6030841 / 100000000000 : ℝ)
  | 12 => (1373049 / 50000000000 : ℝ)
  | 13 => (63711 / 6250000000 : ℝ)
  | 14 => (2115311 / 1000000000000 : ℝ)
  | 15 => (2220999 / 10000000000000 : ℝ)
  | 16 => (913331 / 100000000000000 : ℝ)
  | 17 => (9179643 / 100000000000000000 : ℝ)
  | 18 => (13239 / 500000000000000000 : ℝ)
  | 19 => (4335319 / 1000000000000000000000000000 : ℝ)
  | 20 => (3611827 / 10000000000000000000000000000000000 : ℝ)
  | _ => (0 : ℝ)

/-- Generated table `Dtab`. -/
@[expose] noncomputable def Dtab : ℕ → ℝ
  | 10 => (93693 / 100000000000000 : ℝ)
  | 11 => (45361 / 40000000000000 : ℝ)
  | 12 => (1454347 / 1000000000000000 : ℝ)
  | 13 => (2196439 / 1000000000000000 : ℝ)
  | 14 => (3839447 / 1000000000000000 : ℝ)
  | 15 => (4313839 / 500000000000000 : ℝ)
  | 16 => (142569 / 5000000000000 : ℝ)
  | 17 => (1633849 / 10000000000000 : ℝ)
  | 18 => (1961353 / 2000000000000 : ℝ)
  | 19 => (4565011 / 5000000000000 : ℝ)
  | 20 => (2977757 / 5000000000000 : ℝ)
  | _ => (0 : ℝ)

theorem numA_0 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 0 - K2c / L))) * (√(Cγ * muB 0) *
      (√L * Real.exp (-((1 / 6 + ed 0 / 2 - ed (0 + 1)) * L))) +
      Cγ * muB 0 * (L * Real.exp (-((1 / 6 + ed 0 - ed (0 + 1)) * L)))) ≤ Atab 0 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 0 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 0 hL) 25 (1163 / 9375 : ℝ)
        (427733 / 2000000000000000 : ℝ) (1743331 / 100000 : ℝ) (8755287 / 10000000 : ℝ)
      43 (83 / 1500 : ℝ) (243291 / 4000000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numA_1 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 1 - K2c / L))) * (√(Cγ * muB 1) *
      (√L * Real.exp (-((1 / 6 + ed 1 / 2 - ed (1 + 1)) * L))) +
      Cγ * muB 1 * (L * Real.exp (-((1 / 6 + ed 1 - ed (1 + 1)) * L)))) ≤ Atab 1 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 1 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 1 hL) 21 (24379 / 75000 : ℝ)
        (9550527 / 1000000000000000 : ℝ) (1743331 / 100000 : ℝ) (8755287 / 10000000 : ℝ)
      43 (83 / 1500 : ℝ) (243291 / 4000000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numA_2 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 2 - K2c / L))) * (√(Cγ * muB 2) *
      (√L * Real.exp (-((1 / 6 + ed 2 / 2 - ed (2 + 1)) * L))) +
      Cγ * muB 2 * (L * Real.exp (-((1 / 6 + ed 2 - ed (2 + 1)) * L)))) ≤ Atab 2 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 2 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 2 hL) 17 (19727 / 37500 : ℝ)
        (1066233 / 2500000000000 : ℝ) (1743331 / 100000 : ℝ) (8755287 / 10000000 : ℝ)
      43 (83 / 1500 : ℝ) (243291 / 4000000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numA_3 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 3 - K2c / L))) * (√(Cγ * muB 3) *
      (√L * Real.exp (-((1 / 6 + ed 3 / 2 - ed (3 + 1)) * L))) +
      Cγ * muB 3 * (L * Real.exp (-((1 / 6 + ed 3 - ed (3 + 1)) * L)))) ≤ Atab 3 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 3 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 3 hL) 13 (363821 / 375000 : ℝ)
        (1493509 / 100000000000 : ℝ) (1743331 / 100000 : ℝ) (8755287 / 10000000 : ℝ)
      43 (55963 / 187500 : ℝ) (4769507 / 100000000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numA_4 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 4 - K2c / L))) * (√(Cγ * muB 4) *
      (√L * Real.exp (-((1 / 6 + ed 4 / 2 - ed (4 + 1)) * L))) +
      Cγ * muB 4 * (L * Real.exp (-((1 / 6 + ed 4 - ed (4 + 1)) * L)))) ≤ Atab 4 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 4 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 4 hL) 12 (169963 / 187500 : ℝ)
        (4326873 / 100000000000 : ℝ) (1743331 / 100000 : ℝ) (8755287 / 10000000 : ℝ)
      45 (85517 / 93750 : ℝ) (3494259 / 1000000000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numA_5 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 5 - K2c / L))) * (√(Cγ * muB 5) *
      (√L * Real.exp (-((1 / 6 + ed 5 / 2 - ed (5 + 1)) * L))) +
      Cγ * muB 5 * (L * Real.exp (-((1 / 6 + ed 5 - ed (5 + 1)) * L)))) ≤ Atab 5 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 5 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 5 hL) 12 (55001 / 375000 : ℝ)
        (1156269 / 12500000000 : ℝ) (1743331 / 100000 : ℝ) (8755287 / 10000000 : ℝ)
      47 (196109 / 375000 : ℝ) (109049 / 156250000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numA_6 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 6 - K2c / L))) * (√(Cγ * muB 6) *
      (√L * Real.exp (-((1 / 6 + ed 6 / 2 - ed (6 + 1)) * L))) +
      Cγ * muB 6 * (L * Real.exp (-((1 / 6 + ed 6 - ed (6 + 1)) * L)))) ≤ Atab 6 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 6 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 6 hL) 11 (461107 / 750000 : ℝ)
        (314893 / 2000000000 : ℝ) (1743331 / 100000 : ℝ) (8755287 / 10000000 : ℝ)
      48 (208607 / 375000 : ℝ) (1241661 / 5000000000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numA_7 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 7 - K2c / L))) * (√(Cγ * muB 7) *
      (√L * Real.exp (-((1 / 6 + ed 7 / 2 - ed (7 + 1)) * L))) +
      Cγ * muB 7 * (L * Real.exp (-((1 / 6 + ed 7 - ed (7 + 1)) * L)))) ≤ Atab 7 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 7 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 7 hL) 11 (42503 / 375000 : ℝ)
        (1299833 / 5000000000 : ℝ) (1743331 / 100000 : ℝ) (7277253 / 10000000 : ℝ)
      49 (38753 / 375000 : ℝ) (1436977 / 10000000000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numA_8 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 8 - K2c / L))) * (√(Cγ * muB 8) *
      (√L * Real.exp (-((1 / 6 + ed 8 / 2 - ed (8 + 1)) * L))) +
      Cγ * muB 8 * (L * Real.exp (-((1 / 6 + ed 8 - ed (8 + 1)) * L)))) ≤ Atab 8 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 8 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 8 hL) 10 (595669 / 750000 : ℝ)
        (894229 / 2500000000 : ℝ) (1743331 / 100000 : ℝ) (7277253 / 10000000 : ℝ)
      49 (52427 / 93750 : ℝ) (569303 / 6250000000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numA_9 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed 9 - K2c / L))) * (√(Cγ * muB 9) *
      (√L * Real.exp (-((1 / 6 + ed 9 / 2 - ed (9 + 1)) * L))) +
      Cγ * muB 9 * (L * Real.exp (-((1 / 6 + ed 9 - ed (9 + 1)) * L)))) ≤ Atab 9 := by
  exact numA_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 9 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 9 hL) 10 (253759 / 750000 : ℝ)
        (5642791 / 10000000000 : ℝ) (1743331 / 100000 : ℝ) (7277253 / 10000000 : ℝ)
      49 (243899 / 375000 : ℝ) (4157539 / 50000000000000000000000000 : ℝ) _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num) (by norm_num) (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7]) (by norm_num) (by norm_num [muB])
      (by norm_num [Atab, muB, ed, edgeN, kap2, K2c])

theorem numB_10 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 10 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 10 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 10 - ed (10 + 1) - 1 / 6) * L))) ≤ Btab 10 ∧
      √((2 * Cγ * muB 10 * (574 / 1000) / (kap2 * (ed 10 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 10 - ed (10 + 1)) * L)))) ≤ Dtab 10 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 10 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 10 hL) 28 (5753 / 46875 : ℝ)
        (5649009 / 100000000000000 : ℝ)
      49 (75221 / 93750 : ℝ) (1785713 / 25000000000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_11 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 11 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 11 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 11 - ed (11 + 1) - 1 / 6) * L))) ≤ Btab 11 ∧
      √((2 * Cγ * muB 11 * (574 / 1000) / (kap2 * (ed 11 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 11 - ed (11 + 1)) * L)))) ≤ Dtab 11 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 11 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 11 hL) 28 (216979 / 375000 : ℝ)
        (3580851 / 100000000000000 : ℝ)
      49 (152723 / 375000 : ℝ) (530187 / 5000000000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_12 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 12 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 12 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 12 - ed (12 + 1) - 1 / 6) * L))) ≤ Btab 12 ∧
      √((2 * Cγ * muB 12 * (574 / 1000) / (kap2 * (ed 12 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 12 - ed (12 + 1)) * L)))) ≤ Dtab 12 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 12 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 12 hL) 29 (115507 / 375000 : ℝ)
        (863333 / 50000000000000 : ℝ)
      48 (166987 / 187500 : ℝ) (355529 / 2000000000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_13 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 13 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 13 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 13 - ed (13 + 1) - 1 / 6) * L))) ≤ Btab 13 ∧
      √((2 * Cγ * muB 13 * (574 / 1000) / (kap2 * (ed 13 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 13 - ed (13 + 1)) * L)))) ≤ Dtab 13 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 13 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 13 hL) 30 (82417 / 375000 : ℝ)
        (3469013 / 500000000000000 : ℝ)
      48 (7429 / 187500 : ℝ) (130097 / 312500000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_14 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 14 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 14 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 14 - ed (14 + 1) - 1 / 6) * L))) ≤ Btab 14 ∧
      √((2 * Cγ * muB 14 * (574 / 1000) / (kap2 * (ed 14 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 14 - ed (14 + 1)) * L)))) ≤ Dtab 14 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 14 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 14 hL) 31 (254473 / 375000 : ℝ)
        (1613171 / 1000000000000000 : ℝ)
      46 (82943 / 93750 : ℝ) (41289 / 31250000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_15 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 15 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 15 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 15 - ed (15 + 1) - 1 / 6) * L))) ≤ Btab 15 ∧
      √((2 * Cγ * muB 15 * (574 / 1000) / (kap2 * (ed 15 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 15 - ed (15 + 1)) * L)))) ≤ Dtab 15 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 15 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 15 hL) 33 (145433 / 187500 : ℝ)
        (990637 / 5000000000000000 : ℝ)
      45 (79937 / 375000 : ℝ) (1405923 / 200000000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_16 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 16 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 16 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 16 - ed (16 + 1) - 1 / 6) * L))) ≤ Btab 16 ∧
      √((2 * Cγ * muB 16 * (574 / 1000) / (kap2 * (ed 16 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 16 - ed (16 + 1)) * L)))) ≤ Dtab 16 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 16 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 16 hL) 36 (70693 / 93750 : ℝ)
        (1007941 / 100000000000000000 : ℝ)
      42 (14089 / 18750 : ℝ) (824247 / 10000000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_17 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 17 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 17 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 17 - ed (17 + 1) - 1 / 6) * L))) ≤ Btab 17 ∧
      √((2 * Cγ * muB 17 * (574 / 1000) / (kap2 * (ed 17 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 17 - ed (17 + 1)) * L)))) ≤ Dtab 17 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 17 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 17 hL) 41 (13073 / 187500 : ℝ)
        (336593 / 2500000000000000000 : ℝ)
      39 (30967 / 187500 : ℝ) (2975419 / 1000000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_18 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 18 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 18 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 18 - ed (18 + 1) - 1 / 6) * L))) ≤ Btab 18 ∧
      √((2 * Cγ * muB 18 * (574 / 1000) / (kap2 * (ed 18 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 18 - ed (18 + 1)) * L)))) ≤ Dtab 18 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 18 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 18 hL) 48 (159389 / 187500 : ℝ)
        (5626037 / 100000000000000000000000 : ℝ)
      35 (343 / 750 : ℝ) (121293 / 1000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_19 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 19 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 19 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 19 - ed (19 + 1) - 1 / 6) * L))) ≤ Btab 19 ∧
      √((2 * Cγ * muB 19 * (574 / 1000) / (kap2 * (ed 19 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 19 - ed (19 + 1)) * L)))) ≤ Dtab 19 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 19 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 19 hL) 64 (8639 / 187500 : ℝ)
        (1414693 / 100000000000000000000000000000 : ℝ)
      35 (343 / 750 : ℝ) (121293 / 1000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numB_20 {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB 20 ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed 20 - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed 20 - ed (20 + 1) - 1 / 6) * L))) ≤ Btab 20 ∧
      √((2 * Cγ * muB 20 * (574 / 1000) / (kap2 * (ed 20 - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed 20 - ed (20 + 1)) * L)))) ≤ Dtab 20 := by
  exact numB_gen hL hCγ0 hCγ (by norm_num [muB]) (c2h := kap2 * (ed 20 - K2c / (30392 / 100)))
      (by norm_num [ed, edgeN, kap2, K2c]) (c2_le 20 hL) 79 (182153 / 187500 : ℝ)
        (214417 / 125000000000000000000000000000000000 : ℝ)
      36 (17507 / 93750 : ℝ) (5848677 / 100000000000000000000 : ℝ) _ _ (by norm_num [ed,
        edgeN]) (by norm_num) (by norm_num [ed, edgeN])
      (by norm_num [taylor7]) (by norm_num [ed, edgeN]) (by norm_num)
      (by norm_num [ed, edgeN]) (by norm_num [taylor7])
      (by norm_num [Btab, muB, ed, edgeN, kap2, K2c]) (by norm_num [Dtab])
      (by norm_num [Dtab, muB, ed, edgeN, kap2, K2c])

theorem numA_all (s : Fin 21) (hs : (s : ℕ) < 10) {L Cγ : ℝ} (hL : 30392 / 100 ≤ L)
    (hCγ0 : 0 ≤ Cγ) (hCγ : Cγ ≤ 17952 / 10000) :
    (2 * (574 / 1000) / (kap2 * (ed s - K2c / L))) * (√(Cγ * muB s) *
      (√L * Real.exp (-((1 / 6 + ed s / 2 - ed (s + 1)) * L))) +
      Cγ * muB s * (L * Real.exp (-((1 / 6 + ed s - ed (s + 1)) * L)))) ≤ Atab s := by
  fin_cases s
  · exact numA_0 hL hCγ0 hCγ
  · exact numA_1 hL hCγ0 hCγ
  · exact numA_2 hL hCγ0 hCγ
  · exact numA_3 hL hCγ0 hCγ
  · exact numA_4 hL hCγ0 hCγ
  · exact numA_5 hL hCγ0 hCγ
  · exact numA_6 hL hCγ0 hCγ
  · exact numA_7 hL hCγ0 hCγ
  · exact numA_8 hL hCγ0 hCγ
  · exact numA_9 hL hCγ0 hCγ
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs

theorem numB_all (s : Fin 21) (hs : 10 ≤ (s : ℕ)) {L Cγ : ℝ} (hL : 30392 / 100 ≤ L)
    (hCγ0 : 0 ≤ Cγ) (hCγ : Cγ ≤ 17952 / 10000) :
    (4 * Cγ ^ 2 * muB s ^ 2 * (574 / 1000) ^ 3 / (kap2 * (ed s - K2c / L)) ^ 3) *
        (L ^ 2 * Real.exp (-((2 * ed s - ed (s + 1) - 1 / 6) * L))) ≤ Btab s ∧
      √((2 * Cγ * muB s * (574 / 1000) / (kap2 * (ed s - K2c / L))) *
        (L * Real.exp (-((1 / 6 + ed s - ed (s + 1)) * L)))) ≤ Dtab s := by
  fin_cases s
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · exact numB_10 hL hCγ0 hCγ
  · exact numB_11 hL hCγ0 hCγ
  · exact numB_12 hL hCγ0 hCγ
  · exact numB_13 hL hCγ0 hCγ
  · exact numB_14 hL hCγ0 hCγ
  · exact numB_15 hL hCγ0 hCγ
  · exact numB_16 hL hCγ0 hCγ
  · exact numB_17 hL hCγ0 hCγ
  · exact numB_18 hL hCγ0 hCγ
  · exact numB_19 hL hCγ0 hCγ
  · exact numB_20 hL hCγ0 hCγ

end BandNumeric

/-! ### Per-band scalar bounds -/

section BandScalar

theorem regA_bound {U T ρ : ℝ} (hT : 0 ≤ T) (hρ0 : 0 < ρ) :
    √(√ρ) ^ 2 * (U * T) + 2 * (U * (ρ * T)) + (√(√ρ))⁻¹ ^ 2 * ((ρ * T) * min U (ρ * T)) ≤
      2 * U * T * (√ρ + ρ) := by
  have hs : 0 < √ρ := Real.sqrt_pos.2 hρ0
  have h1 : √(√ρ) ^ 2 = √ρ := Real.sq_sqrt hs.le
  have h2 : (√(√ρ))⁻¹ ^ 2 = (√ρ)⁻¹ := by rw [inv_pow, h1]
  rw [h1, h2]
  have h3 : (ρ * T) * min U (ρ * T) ≤ (ρ * T) * U :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have h4 : (√ρ)⁻¹ * ((ρ * T) * U) = √ρ * (U * T) := by
    have : (√ρ)⁻¹ * ((ρ * T) * U) = (ρ / √ρ) * (U * T) := by ring
    rw [this, Real.div_sqrt]
  have h5 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hs.le)
  nlinarith

theorem regB_bound {U T ρ : ℝ} (hU : 0 < U) (hT : 0 < T) (hρ0 : 0 < ρ) :
    √(ρ * √(T / U)) ^ 2 * (U * T) + 2 * (U * (ρ * T)) +
      (√(ρ * √(T / U)))⁻¹ ^ 2 * ((ρ * T) * min U (ρ * T)) ≤
      2 * ρ * (T * √(T * U)) + 2 * U * ρ * T := by
  set sq := √(T / U) with hsq
  set r := √(T * U) with hr
  have hsq0 : 0 < sq := Real.sqrt_pos.2 (div_pos hT hU)
  have hr0 : 0 < r := Real.sqrt_pos.2 (mul_pos hT hU)
  have hUs : U * sq = r := by
    rw [hsq, hr, Real.sqrt_div hT.le, Real.sqrt_mul hT.le]
    have : U * (√T / √U) = √T * (U / √U) := by ring
    rw [this, Real.div_sqrt]
  have hsr : sq * r = T := by
    rw [hsq, hr, ← Real.sqrt_mul (div_nonneg hT.le hU.le)]
    rw [show T / U * (T * U) = T ^ 2 by field_simp]
    exact Real.sqrt_sq hT.le
  have hρs : 0 < ρ * sq := mul_pos hρ0 hsq0
  have h1 : √(ρ * sq) ^ 2 = ρ * sq := Real.sq_sqrt hρs.le
  have h2 : (√(ρ * sq))⁻¹ ^ 2 = (ρ * sq)⁻¹ := by rw [inv_pow, h1]
  rw [h1, h2]
  have h3 : (ρ * T) * min U (ρ * T) ≤ (ρ * T) * (ρ * T) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have h4 : (ρ * sq)⁻¹ * ((ρ * T) * (ρ * T)) = ρ * (T * r) := by
    rw [← hsr]; field_simp
  have h5 : ρ * sq * (U * T) = ρ * (T * r) := by rw [← hUs]; ring
  have h6 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hρs.le)
  nlinarith

theorem diagA_bound {T ρ : ℝ} (hT : 0 ≤ T) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (√(√ρ))⁻¹ * (ρ * T) ≤ √ρ * T := by
  set z := √(√ρ) with hz
  have hs : 0 < √ρ := Real.sqrt_pos.2 hρ0
  have hz0 : 0 < z := Real.sqrt_pos.2 hs
  have hz2 : z ^ 2 = √ρ := Real.sq_sqrt hs.le
  have hρz : ρ = z ^ 4 := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz2, Real.sq_sqrt hρ0.le]
  have hz1 : z ≤ 1 := by
    by_contra h
    have h' : 1 < z := not_le.1 h
    have : 1 < z ^ 4 := one_lt_pow₀ h' (by norm_num)
    linarith
  rw [← hz2, hρz]
  have : z⁻¹ * (z ^ 4 * T) = z ^ 3 * T := by field_simp
  rw [this]
  have : z ^ 3 ≤ z ^ 2 := by nlinarith [pow_pos hz0 2]
  exact mul_le_mul_of_nonneg_right this hT

theorem diagB_bound {U T ρ : ℝ} (hU : 0 < U) (hT : 0 < T) (hρ0 : 0 < ρ) :
    (√(ρ * √(T / U)))⁻¹ * (ρ * T) = √(ρ * (T * √(T * U))) := by
  set sq := √(T / U) with hsq
  set r := √(T * U) with hr
  have hsq0 : 0 < sq := Real.sqrt_pos.2 (div_pos hT hU)
  have hr0 : 0 < r := Real.sqrt_pos.2 (mul_pos hT hU)
  have hsr : sq * r = T := by
    rw [hsq, hr, ← Real.sqrt_mul (div_nonneg hT.le hU.le)]
    rw [show T / U * (T * U) = T ^ 2 by field_simp]
    exact Real.sqrt_sq hT.le
  have hρs : 0 < ρ * sq := mul_pos hρ0 hsq0
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hss := Real.sq_sqrt hρs.le
  rw [← hsr]
  field_simp
  rw [hss]

theorem exp_mul3 (x y z : ℝ) : Real.exp x * Real.exp y * Real.exp z = Real.exp (x + y + z) := by
  rw [Real.exp_add, Real.exp_add]

/-- **Regime A per-band Frobenius bound.** -/
theorem band_frob_A {L P CP Cγ T Λ e e' μ c2 lam ρ ε U : ℝ} (hL : 0 < L) (hP : 0 < P)
    (hPX : P ≤ CP * Real.exp (L / 2) * L) (hCP : 0 < CP) (hCγ : 0 < Cγ) (hT : 0 ≤ T)
    (hΛpos : 0 < Λ) (hΛ : Λ ≤ μ * L + Real.log (CP * Real.exp (L / 2) * L / P))
    (hμL : 1 ≤ μ * L) (hc2 : 0 < c2) (hlam : 0 < lam)
    (hρ : ρ = Cγ * Λ * Real.exp (-(e * L))) (hε : ε = √(√ρ)) (hUdef : U = Real.exp (e' * L)) :
    √(ε ^ 2 * (U * T) + 2 * (U * (ρ * T)) + ε⁻¹ ^ 2 * ((ρ * T) * min U (ρ * T))) ≤
      lam * Real.exp (L / 3) * (c2 * T * L / P) +
        Real.exp (L / 3) * ((2 * CP / c2) * (√(Cγ * μ) *
          (√L * Real.exp (-((1 / 6 + e / 2 - e') * L))) +
          Cγ * μ * (L * Real.exp (-((1 / 6 + e - e') * L)))) / (4 * lam)) := by
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hU0 : 0 < U := by rw [hUdef]; exact Real.exp_pos _
  have hμ0 : 0 < μ := by
    by_contra h; have := not_lt.1 h; nlinarith
  set X := CP * Real.exp (L / 2) with hX
  have hX0 : 0 < X := by positivity
  set E := Real.exp (-(e * L)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set ρb := Cγ * (μ * L) * E with hρb
  have hρb0 : 0 < ρb := by positivity
  have h1 := regA_bound (U := U) hT hρ0
  rw [← hε] at h1
  -- the monotonicity trick
  have hPL1 : P / L * ρ ≤ X * ρb := by
    have h := pl_trick_one hP hPX hΛ hμL
    rw [hρ, hρb]
    have : P / L * (Cγ * Λ * E) = (P * Λ) * (Cγ * E / L) := by field_simp
    rw [this]
    have : X * (Cγ * (μ * L) * E) = (X * L * (μ * L)) * (Cγ * E / L) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hPL2 : P / L * √ρ ≤ X * √ρb := by
    have h := pl_trick_two hP hPX hΛ hμL
    have hsq : (P / L * √ρ) ^ 2 ≤ (X * √ρb) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hρ0.le, Real.sq_sqrt hρb0.le, hρ, hρb]
      have : (P / L) ^ 2 * (Cγ * Λ * E) = (P ^ 2 * Λ) * (Cγ * E / L ^ 2) := by field_simp
      rw [this]
      have : X ^ 2 * (Cγ * (μ * L) * E) = ((X * L) ^ 2 * (μ * L)) * (Cγ * E / L ^ 2) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hsq
  set w := c2 * T * L / P with hw
  have hw0 : 0 ≤ w := by positivity
  have hTw : T = w / c2 * (P / L) := by rw [hw]; field_simp
  set C := 2 * U * X * (√ρb + ρb) / c2 with hC
  have hF : 2 * U * T * (√ρ + ρ) ≤ C * w := by
    rw [hTw, hC]
    have : 2 * U * (w / c2 * (P / L)) * (√ρ + ρ) = 2 * U * (w / c2) * (P / L * √ρ + P / L * ρ) := by
      ring
    rw [this]
    have : 2 * U * X * (√ρb + ρb) / c2 * w = 2 * U * (w / c2) * (X * √ρb + X * ρb) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (add_le_add hPL2 hPL1) (by positivity)
  have hE13 : 0 < Real.exp (L / 3) := Real.exp_pos _
  have h2 := sqrt_mul_le_lin (c := C) (w := w) (by positivity) hw0 (mul_pos hlam hE13)
  have h3 : √(ε ^ 2 * (U * T) + 2 * (U * (ρ * T)) + ε⁻¹ ^ 2 * ((ρ * T) * min U (ρ * T))) ≤
      √(C * w) := Real.sqrt_le_sqrt (h1.trans hF)
  refine h3.trans (h2.trans (le_of_eq ?_))
  -- the exponential algebra
  have hsρb : √ρb = √(Cγ * μ) * √L * Real.exp (-(e * L) / 2) := by
    rw [hρb, show Cγ * (μ * L) * E = (Cγ * μ) * L * E by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), hE, Real.exp_half]
  have he1 : U * Real.exp (L / 2) * Real.exp (-(e * L) / 2) =
      Real.exp (-((1 / 6 + e / 2 - e') * L)) * (Real.exp (L / 3) * Real.exp (L / 3)) := by
    rw [hUdef, exp_mul3, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he2 : U * Real.exp (L / 2) * E =
      Real.exp (-((1 / 6 + e - e') * L)) * (Real.exp (L / 3) * Real.exp (L / 3)) := by
    rw [hUdef, hE, exp_mul3, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hCeq : C = (2 * CP / c2) * (√(Cγ * μ) * (√L * Real.exp (-((1 / 6 + e / 2 - e') * L))) +
      Cγ * μ * (L * Real.exp (-((1 / 6 + e - e') * L)))) * (Real.exp (L / 3) *
        Real.exp (L / 3)) := by
    rw [hC, hsρb, hρb, hX]
    linear_combination (2 * CP / c2 * √(Cγ * μ) * √L) * he1 + (2 * CP / c2 * Cγ * μ * L) * he2
  rw [hCeq]
  field_simp

theorem sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, mul_nonneg (Real.sqrt_nonneg x)
    (Real.sqrt_nonneg y)]

/-- **Regime B per-band Frobenius bound.** -/
theorem band_frob_B {L P CP Cγ T Λ e e' μ c2 lam ρ ε U : ℝ} (hL : 0 < L) (hP : 0 < P)
    (hPX : P ≤ CP * Real.exp (L / 2) * L) (hCP : 0 < CP) (hCγ : 0 < Cγ) (hT : 0 ≤ T)
    (hΛpos : 0 < Λ) (hΛ : Λ ≤ μ * L + Real.log (CP * Real.exp (L / 2) * L / P))
    (hμL : 1 ≤ μ * L) (hc2 : 0 < c2) (hlam : 0 < lam)
    (hρ : ρ = Cγ * Λ * Real.exp (-(e * L)))
    (hε : ε = if T = 0 then 1 / 2 else √(ρ * √(T / U))) (hUdef : U = Real.exp (e' * L))
    (hw1 : c2 * T * L / P ≤ 1) :
    √(ε ^ 2 * (U * T) + 2 * (U * (ρ * T)) + ε⁻¹ ^ 2 * ((ρ * T) * min U (ρ * T))) ≤
      lam * Real.exp (L / 3) * (c2 * T * L / P) +
        Real.exp (L / 3) * (27 * ((4 * Cγ ^ 2 * μ ^ 2 * CP ^ 3 / c2 ^ 3) *
          (L ^ 2 * Real.exp (-((2 * e - e' - 1 / 6) * L)))) / (256 * lam ^ 3) +
          √((2 * Cγ * μ * CP / c2) * (L * Real.exp (-((1 / 6 + e - e') * L))))) := by
  have hE13 : 0 < Real.exp (L / 3) := Real.exp_pos _
  have hRHS0 : 0 ≤ lam * Real.exp (L / 3) * (c2 * T * L / P) +
        Real.exp (L / 3) * (27 * ((4 * Cγ ^ 2 * μ ^ 2 * CP ^ 3 / c2 ^ 3) *
          (L ^ 2 * Real.exp (-((2 * e - e' - 1 / 6) * L)))) / (256 * lam ^ 3) +
          √((2 * Cγ * μ * CP / c2) * (L * Real.exp (-((1 / 6 + e - e') * L))))) := by
    positivity
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · subst hT0
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero]
    have : (0 : ℝ) * min U 0 = 0 := zero_mul _
    simpa [this] using hRHS0
  have hTne : T ≠ 0 := hTpos.ne'
  simp only [hTne, ↓reduceIte] at hε
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hU0 : 0 < U := by rw [hUdef]; exact Real.exp_pos _
  have hμ0 : 0 < μ := by
    by_contra h; have := not_lt.1 h; nlinarith
  set X := CP * Real.exp (L / 2) with hX
  have hX0 : 0 < X := by positivity
  set E := Real.exp (-(e * L)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set ρb := Cγ * (μ * L) * E with hρb
  have hρb0 : 0 < ρb := by positivity
  have h1 := regB_bound hU0 hTpos hρ0
  rw [← hε] at h1
  -- the monotonicity trick
  have hPL1 : P / L * ρ ≤ X * ρb := by
    have h := pl_trick_one hP hPX hΛ hμL
    rw [hρ, hρb]
    have : P / L * (Cγ * Λ * E) = (P * Λ) * (Cγ * E / L) := by field_simp
    rw [this]
    have : X * (Cγ * (μ * L) * E) = (X * L * (μ * L)) * (Cγ * E / L) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hPL3 : P / L * √(P / L) * ρ ≤ X * √X * ρb := by
    have h := pl_trick_three_halves hP hPX hΛ hμL
    have hsL : 0 < √L := Real.sqrt_pos.2 hL
    rw [hρ, hρb, Real.sqrt_div hP.le]
    have : P / L * (√P / √L) * (Cγ * Λ * E) = (P * √P * Λ) * (Cγ * E / (L * √L)) := by
      field_simp
    rw [this]
    have : X * √X * (Cγ * (μ * L) * E) = (X * L * √(X * L) * (μ * L)) * (Cγ * E / (L * √L)) := by
      rw [Real.sqrt_mul hX0.le]
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  set w := c2 * T * L / P with hw
  have hw0 : 0 ≤ w := by positivity
  have hTw : T = w / c2 * (P / L) := by rw [hw]; field_simp
  set Bc := 2 * ρb * √U * (X * √X) / (c2 * √c2) with hBc
  have hsT : T * √(T * U) = √U * ((w / c2 * √(w / c2)) * (P / L * √(P / L))) := by
    rw [Real.sqrt_mul hTpos.le, hTw, Real.sqrt_mul (by positivity)]
    ring
  have hFB : 2 * ρ * (T * √(T * U)) ≤ Bc * (w * √w) := by
    have hsc : 0 < √c2 := Real.sqrt_pos.2 hc2
    have hsw : √(w / c2) = √w / √c2 := Real.sqrt_div hw0 _
    rw [hsT, hBc, hsw]
    have : 2 * ρ * (√U * (w / c2 * (√w / √c2) * (P / L * √(P / L)))) =
        (2 * √U * (w * √w) / (c2 * √c2)) * (P / L * √(P / L) * ρ) := by
      field_simp
    rw [this]
    have : 2 * ρb * √U * (X * √X) / (c2 * √c2) * (w * √w) =
        (2 * √U * (w * √w) / (c2 * √c2)) * (X * √X * ρb) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hPL3 (by positivity)
  have hFD : 2 * U * ρ * T ≤ 2 * U * ρb * X / c2 := by
    rw [hTw]
    have : 2 * U * ρ * (w / c2 * (P / L)) = (2 * U * w / c2) * (P / L * ρ) := by ring
    rw [this]
    calc (2 * U * w / c2) * (P / L * ρ) ≤ (2 * U * w / c2) * (X * ρb) :=
          mul_le_mul_of_nonneg_left hPL1 (by positivity)
      _ ≤ (2 * U * 1 / c2) * (X * ρb) := by gcongr
      _ = 2 * U * ρb * X / c2 := by ring
  have h2 : √(ε ^ 2 * (U * T) + 2 * (U * (ρ * T)) + ε⁻¹ ^ 2 * ((ρ * T) * min U (ρ * T))) ≤
      √(Bc * (w * √w)) + √(2 * U * ρb * X / c2) := by
    refine (Real.sqrt_le_sqrt (h1.trans (add_le_add hFB hFD))).trans ?_
    exact sqrt_add_le' (by positivity) (by positivity)
  have h3 := sqrt_three_halves_le_lin (B := Bc) (w := w) (by positivity) hw0 (mul_pos hlam hE13)
  refine h2.trans ((add_le_add h3 le_rfl).trans (le_of_eq ?_))
  -- the exponential algebra
  have heB : E ^ 2 * U * Real.exp (L / 2) ^ 3 =
      Real.exp (-((2 * e - e' - 1 / 6) * L)) * (Real.exp (L / 3) ^ 4) := by
    rw [hE, hUdef, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, exp_mul3,
      ← Real.exp_add]
    congr 1; push_cast; ring
  have heD : U * Real.exp (L / 2) * E =
      Real.exp (-((1 / 6 + e - e') * L)) * (Real.exp (L / 3) * Real.exp (L / 3)) := by
    rw [hUdef, hE, exp_mul3, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hBc2 : Bc ^ 2 = (4 * Cγ ^ 2 * μ ^ 2 * CP ^ 3 / c2 ^ 3) *
      (L ^ 2 * Real.exp (-((2 * e - e' - 1 / 6) * L))) * Real.exp (L / 3) ^ 4 := by
    have hsU := Real.sq_sqrt hU0.le
    have hsX := Real.sq_sqrt hX0.le
    have hsc := Real.sq_sqrt hc2.le
    have e1 : (2 * ρb * √U * (X * √X)) ^ 2 = 4 * ρb ^ 2 * U * X ^ 3 := by
      calc (2 * ρb * √U * (X * √X)) ^ 2 = 4 * ρb ^ 2 * (√U) ^ 2 * X ^ 2 * (√X) ^ 2 := by ring
        _ = 4 * ρb ^ 2 * U * X ^ 3 := by rw [hsU, hsX]; ring
    have e2 : (c2 * √c2) ^ 2 = c2 ^ 3 := by
      calc (c2 * √c2) ^ 2 = c2 ^ 2 * (√c2) ^ 2 := by ring
        _ = c2 ^ 3 := by rw [hsc]; ring
    calc Bc ^ 2 = 4 * ρb ^ 2 * U * X ^ 3 / c2 ^ 3 := by rw [hBc, div_pow, e1, e2]
      _ = (4 * Cγ ^ 2 * μ ^ 2 * CP ^ 3 / c2 ^ 3) * L ^ 2 *
          (E ^ 2 * U * Real.exp (L / 2) ^ 3) := by rw [hρb, hX]; ring
      _ = _ := by rw [heB]; ring
  have hD : 2 * U * ρb * X / c2 = ((2 * Cγ * μ * CP / c2) * (L * Real.exp (-((1 / 6 + e - e') *
    L)))) *
      (Real.exp (L / 3) * Real.exp (L / 3)) := by
    rw [hρb, hX]
    linear_combination (2 * Cγ * μ * CP * L / c2) * heD
  rw [hD, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hE13.le, hBc2]
  field_simp
  ring

end BandScalar

/-! ### The total Frobenius bound of the light parts -/

section FrobTotal

/-- The total of the per-band constants. -/
@[expose] noncomputable def Ksum : ℝ :=
  ∑ s : Fin 21, (if (s : ℕ) < 10 then Atab s / (4 * (11 / 100)) else
    27 * Btab s / (256 * (11 / 100) ^ 3) + Dtab s)

theorem c2_pos (s : ℕ) {L : ℝ} (hL : 30392 / 100 ≤ L) : 0 < kap2 * (ed s - K2c / L) := by
  refine lt_of_lt_of_le ?_ (c2_le s hL)
  have := ed_ge s
  have h : 0 < ed s - K2c / (30392 / 100) := by norm_num [K2c] at this ⊢; linarith
  exact mul_pos (by norm_num [kap2]) h

theorem frob_bands {L P Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hP : 0 < P)
    (hPX : P ≤ 574 / 1000 * Real.exp (L / 2) * L) (hCγ1 : 0 < Cγ) (hCγ : Cγ ≤ 17952 / 10000)
    (T : ℕ → ℝ) (hT : ∀ s, 0 ≤ T s) (Λ ρ ε : Fin 21 → ℝ) (hΛpos : ∀ s, 0 < Λ s)
    (hΛ : ∀ s : Fin 21, Λ s ≤ muB s * L + Real.log (574 / 1000 * Real.exp (L / 2) * L / P))
    (hρ : ∀ s : Fin 21, ρ s = Cγ * Λ s * Real.exp (-(ed s * L)))
    (hε : ∀ s : Fin 21, ε s = if (s : ℕ) < 10 then √(√(ρ s)) else
      if T s = 0 then 1 / 2 else √(ρ s * √(T s / Real.exp (ed (s + 1) * L))))
    (hGS2 : ∑ s : Fin 21, kap2 * (ed s * L - K2c) * T s ≤ P) :
    ∑ s : Fin 21, √(ε s ^ 2 * (Real.exp (ed (s + 1) * L) * T s) +
        2 * (Real.exp (ed (s + 1) * L) * (ρ s * T s)) +
        (ε s)⁻¹ ^ 2 * ((ρ s * T s) * min (Real.exp (ed (s + 1) * L)) (ρ s * T s))) ≤
      Real.exp (L / 3) * (11 / 100 + Ksum) := by
  have hL0 : 0 < L := by linarith
  have hE13 : 0 < Real.exp (L / 3) := Real.exp_pos _
  have hμL : ∀ s : ℕ, 1 ≤ muB s * L := fun s => by
    have := muB_ge s; nlinarith
  have hterm : ∀ s : Fin 21, 0 ≤ kap2 * (ed s * L - K2c) * T s := fun s => by
    have h := c2_pos s hL
    have : kap2 * (ed s * L - K2c) = kap2 * (ed s - K2c / L) * L := by field_simp
    rw [this]
    exact mul_nonneg (mul_nonneg h.le hL0.le) (hT s)
  have hw : ∀ s : Fin 21, kap2 * (ed s - K2c / L) * T s * L / P =
      kap2 * (ed s * L - K2c) * T s / P := fun s => by
    field_simp
  have hw1 : ∀ s : Fin 21, kap2 * (ed s - K2c / L) * T s * L / P ≤ 1 := by
    intro s
    rw [hw, div_le_one hP]
    exact (Finset.single_le_sum (fun t _ => hterm t) (Finset.mem_univ s)).trans hGS2
  have hper : ∀ s : Fin 21, √(ε s ^ 2 * (Real.exp (ed (s + 1) * L) * T s) +
        2 * (Real.exp (ed (s + 1) * L) * (ρ s * T s)) +
        (ε s)⁻¹ ^ 2 * ((ρ s * T s) * min (Real.exp (ed (s + 1) * L)) (ρ s * T s))) ≤
      11 / 100 * Real.exp (L / 3) * (kap2 * (ed s - K2c / L) * T s * L / P) +
        Real.exp (L / 3) * (if (s : ℕ) < 10 then Atab s / (4 * (11 / 100)) else
          27 * Btab s / (256 * (11 / 100) ^ 3) + Dtab s) := by
    intro s
    by_cases hs : (s : ℕ) < 10
    · have hεs : ε s = √(√(ρ s)) := by rw [hε s]; simp [hs]
      have h := band_frob_A (CP := 574 / 1000) (e := ed s) (e' := ed (s + 1)) (μ := muB s)
        (c2 := kap2 * (ed s - K2c / L)) (lam := 11 / 100) hL0 hP hPX (by norm_num) hCγ1 (hT s)
        (hΛpos s) (hΛ s) (hμL s) (c2_pos s hL) (by norm_num) (hρ s) hεs rfl
      have hn := numA_all s hs hL hCγ1.le hCγ
      simp only [hs, ↓reduceIte]
      refine h.trans ?_
      gcongr
    · have hεs : ε s = if T s = 0 then 1 / 2 else
          √(ρ s * √(T s / Real.exp (ed (s + 1) * L))) := by rw [hε s]; simp [hs]
      have h := band_frob_B (CP := 574 / 1000) (e := ed s) (e' := ed (s + 1)) (μ := muB s)
        (c2 := kap2 * (ed s - K2c / L)) (lam := 11 / 100) hL0 hP hPX (by norm_num) hCγ1 (hT s)
        (hΛpos s) (hΛ s) (hμL s) (c2_pos s hL) (by norm_num) (hρ s) hεs rfl (hw1 s)
      obtain ⟨hB, hD⟩ := numB_all s (by omega) hL hCγ1.le hCγ
      simp only [hs, ↓reduceIte]
      refine h.trans ?_
      gcongr
  have hsumw : ∑ s : Fin 21, kap2 * (ed s - K2c / L) * T s * L / P ≤ 1 := by
    simp_rw [hw]
    rw [← Finset.sum_div, div_le_one hP]
    exact hGS2
  calc _ ≤ ∑ s : Fin 21, (11 / 100 * Real.exp (L / 3) * (kap2 * (ed s - K2c / L) * T s * L / P) +
        Real.exp (L / 3) * (if (s : ℕ) < 10 then Atab s / (4 * (11 / 100)) else
          27 * Btab s / (256 * (11 / 100) ^ 3) + Dtab s)) := Finset.sum_le_sum fun s _ => hper s
    _ = 11 / 100 * Real.exp (L / 3) * ∑ s : Fin 21, kap2 * (ed s - K2c / L) * T s * L / P +
        Real.exp (L / 3) * Ksum := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Ksum]
    _ ≤ 11 / 100 * Real.exp (L / 3) * 1 + Real.exp (L / 3) * Ksum := by gcongr
    _ = Real.exp (L / 3) * (11 / 100 + Ksum) := by ring

end FrobTotal

/-! ### The two Good-Set instances -/

section GoodSetInst

variable {n : ℕ}

theorem exp_ge_pow (k : ℕ) {x : ℝ} (hx : (k : ℝ) ≤ x) :
    (27182818283 / 10 ^ 10 : ℝ) ^ k ≤ Real.exp x := by
  have h := exp_ge_taylor (q := x) k (f := x - k) (by linarith) (by ring)
  have ht : 1 ≤ taylor7 (x - k) := by
    unfold taylor7
    have : 0 ≤ x - k := by linarith
    have : 0 ≤ (x - k) ^ 2 / 2 + (x - k) ^ 3 / 6 + (x - k) ^ 4 / 24 + (x - k) ^ 5 / 120 +
      (x - k) ^ 6 / 720 + (x - k) ^ 7 / 5040 := by positivity
    linarith
  calc (27182818283 / 10 ^ 10 : ℝ) ^ k = (27182818283 / 10 ^ 10 : ℝ) ^ k * 1 := by ring
    _ ≤ (27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 (x - k) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := h

theorem log_le_of_exp_ge {x : ℝ} (k : ℕ) (f : ℝ) (hx : 0 < x) (hf : 0 ≤ f)
    (h : x ≤ (27182818283 / 10 ^ 10 : ℝ) ^ k * taylor7 f) : Real.log x ≤ k + f := by
  rw [Real.log_le_iff_le_exp hx]
  exact h.trans (exp_ge_taylor k hf rfl)

theorem neg_log_one_sub_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) : -Real.log (1 - η) ≤ 2 * η := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 - η) (by linarith)
  have : 1 - (1 - η)⁻¹ ≥ -(2 * η) := by
    rw [ge_iff_le, neg_le, neg_sub, sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

/-- The Good-Set instance `(θ, δ) = (35, 3/200)` above `a₀ = e^{cL}`, `c ≥ 0.118`. -/
theorem gs35 {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    {L c : ℝ} (hL : 30392 / 100 ≤ L) (hc : 118 / 1000 ≤ c) :
    ∑ j, kap2 * (Real.log (hA.isHermitian.eigenvalues j) - K2c) *
        QualAssembly.cut (Real.exp (c * L)) (hA.isHermitian.eigenvalues j) ≤
      Real.log A.permanent.re := by
  have hE : (27182818283 / 10 ^ 10 : ℝ) ^ 35 ≤ Real.exp (c * L) :=
    exp_ge_pow 35 (by push_cast; nlinarith)
  have hE0 : 0 < Real.exp (c * L) := Real.exp_pos _
  have hη : 36 / Real.exp (c * L) ≤ 1 / 10 ^ 13 := by
    rw [div_le_iff₀ hE0]
    have : (36 : ℝ) ≤ 1 / 10 ^ 13 * (27182818283 / 10 ^ 10 : ℝ) ^ 35 := by norm_num
    linarith
  have hη0 : 0 ≤ 36 / Real.exp (c * L) := by positivity
  refine gs_weighted hA hdiag (θ := 35) (δ := 3 / 200) (t := 97 / 197) (K := 169750)
    (κ := 3395 / 14400) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num [kap2]) ?_ ?_
  · have : (1 + 35 + 169750 / (97 / 197) ^ 2 : ℝ) < (27182818283 / 10 ^ 10 : ℝ) ^ 35 := by
      norm_num
    linarith
  · have : (1 + 35 : ℝ) / Real.exp (c * L) = 36 / Real.exp (c * L) := by norm_num
    rw [this]; linarith
  · have : (1 + 35 : ℝ) / Real.exp (c * L) = 36 / Real.exp (c * L) := by norm_num
    rw [this]
    have : (5894097 / 25000000 : ℝ) ≤ 3395 / 14400 * (1 - 1 / 10 ^ 13) := by norm_num
    unfold kap2
    nlinarith
  · have : (1 + 35 : ℝ) / Real.exp (c * L) = 36 / Real.exp (c * L) := by norm_num
    rw [this]
    have h1 : Real.log (169750 / (97 / 197) ^ 2) ≤ (13 : ℕ) + 4590676 / 10000000 :=
      log_le_of_exp_ge 13 _ (by norm_num) (by norm_num) (by norm_num [taylor7])
    have h2 : Real.log (197 / 100) ≤ (0 : ℕ) + 678034153 / 1000000000 :=
      log_le_of_exp_ge 0 _ (by norm_num) (by norm_num) (by norm_num [taylor7])
    have h2' : Real.log (1 - 97 / 197) = -Real.log (197 / 100) := by
      rw [show (1 - 97 / 197 : ℝ) = (197 / 100)⁻¹ by norm_num, Real.log_inv]
    have h3 := neg_log_one_sub_le hη0 (by linarith)
    rw [h2', show (1 / 2 - 3 / 200 : ℝ) = 97 / 200 by norm_num]
    unfold K2c
    push_cast at h1 h2
    linarith

/-- The Good-Set instance `(θ, δ) = (10, 1/25)` above `a₀ = e^{cL}`, `c ≥ 0.059`. -/
theorem gs10 {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    {L c : ℝ} (hL : 30392 / 100 ≤ L) (hc : 59 / 1000 ≤ c) :
    ∑ j, kap1 * (Real.log (hA.isHermitian.eigenvalues j) - K1c) *
        QualAssembly.cut (Real.exp (c * L)) (hA.isHermitian.eigenvalues j) ≤
      Real.log A.permanent.re := by
  have hE : (27182818283 / 10 ^ 10 : ℝ) ^ 17 ≤ Real.exp (c * L) :=
    exp_ge_pow 17 (by push_cast; nlinarith)
  have hE0 : 0 < Real.exp (c * L) := Real.exp_pos _
  have hη : 11 / Real.exp (c * L) ≤ 1 / 2000000 := by
    rw [div_le_iff₀ hE0]
    have : (11 : ℝ) ≤ 1 / 2000000 * (27182818283 / 10 ^ 10 : ℝ) ^ 17 := by norm_num
    linarith
  have hη0 : 0 ≤ 11 / Real.exp (c * L) := by positivity
  have hE8 : (8620 : ℝ) < Real.exp (c * L) := by
    have : (8620 : ℝ) < (27182818283 / 10 ^ 10 : ℝ) ^ 17 := by norm_num
    linarith
  refine gs_weighted hA hdiag (θ := 10) (δ := 1 / 25) (t := 23 / 48) (K := 63250 / 32)
    (κ := 23 / 110) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num [kap1]) ?_ ?_
  · have : (1 + 10 + 63250 / 32 / (23 / 48) ^ 2 : ℝ) < 8620 := by norm_num
    linarith
  · have : (1 + 10 : ℝ) / Real.exp (c * L) = 11 / Real.exp (c * L) := by norm_num
    rw [this]; linarith
  · have : (1 + 10 : ℝ) / Real.exp (c * L) = 11 / Real.exp (c * L) := by norm_num
    rw [this]
    have : (522727 / 2500000 : ℝ) ≤ 23 / 110 * (1 - 1 / 2000000) := by norm_num
    unfold kap1
    nlinarith
  · have : (1 + 10 : ℝ) / Real.exp (c * L) = 11 / Real.exp (c * L) := by norm_num
    rw [this]
    have h1 : Real.log (63250 / 32 / (23 / 48) ^ 2) ≤ (9 : ℕ) + 6052811 / 100000000 :=
      log_le_of_exp_ge 9 _ (by norm_num) (by norm_num) (by norm_num [taylor7])
    have h2 : Real.log (48 / 25) ≤ (0 : ℕ) + 652325647 / 1000000000 :=
      log_le_of_exp_ge 0 _ (by norm_num) (by norm_num) (by norm_num [taylor7])
    have h2' : Real.log (1 - 23 / 48) = -Real.log (48 / 25) := by
      rw [show (1 - 23 / 48 : ℝ) = (48 / 25)⁻¹ by norm_num, Real.log_inv]
    have h3 := neg_log_one_sub_le hη0 (by linarith)
    rw [h2', show (1 / 2 - 1 / 25 : ℝ) = 23 / 50 by norm_num]
    unfold K1c
    push_cast at h1 h2
    linarith

end GoodSetInst

/-! ### Global numeric facts -/

section GlobalNumeric

/-- The `√` of the bulk Frobenius constant. -/
@[expose] noncomputable def sbulk : ℝ := 6982951 / 1000000000

theorem num_step1 {L : ℝ} (hL : 30392 / 100 ≤ L) :
    1 / 2 ≤ 201 / 1000 * Real.exp (L / 3) ∧ 75 / Real.exp (L / 2) ≤ 47 / 2000 ∧
      75 * (201 / 1000 * Real.exp (L / 3)) ≤ 47 / 4000 * Real.exp (L / 2) := by
  have hE3 : (27182818283 / 10 ^ 10 : ℝ) ^ 101 ≤ Real.exp (L / 3) :=
    exp_ge_pow 101 (by push_cast; linarith)
  have hE6 : (27182818283 / 10 ^ 10 : ℝ) ^ 50 ≤ Real.exp (L / 6) :=
    exp_ge_pow 50 (by push_cast; linarith)
  have hsplit : Real.exp (L / 2) = Real.exp (L / 3) * Real.exp (L / 6) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : (10 : ℝ) ^ 40 ≤ (27182818283 / 10 ^ 10 : ℝ) ^ 101 := by norm_num
  have h2 : (10 : ℝ) ^ 20 ≤ (27182818283 / 10 ^ 10 : ℝ) ^ 50 := by norm_num
  have hE3' : (10 : ℝ) ^ 40 ≤ Real.exp (L / 3) := h1.trans hE3
  have hE6' : (10 : ℝ) ^ 20 ≤ Real.exp (L / 6) := h2.trans hE6
  have hE2 : (10 : ℝ) ^ 60 ≤ Real.exp (L / 2) := by
    rw [hsplit]
    calc (10 : ℝ) ^ 60 = 10 ^ 40 * 10 ^ 20 := by norm_num
      _ ≤ _ := mul_le_mul hE3' hE6' (by positivity) (by positivity)
  refine ⟨by linarith, ?_, ?_⟩
  · rw [div_le_iff₀ (Real.exp_pos _)]; linarith
  · rw [hsplit]
    have : 75 * (201 / 1000) ≤ 47 / 4000 * Real.exp (L / 6) := by linarith
    have hpos := Real.exp_pos (L / 3)
    nlinarith

theorem num_Plo {L : ℝ} (hL : 30392 / 100 ≤ L) :
    Real.exp 4 ≤ 47 / 4000 * (201 / 1000 * Real.exp (L / 3)) ∧
      L ≤ 47 / 4000 * (201 / 1000 * Real.exp (L / 3)) := by
  have hL0 : 0 ≤ L := by linarith
  have hx : 0 ≤ L / 3 := by linarith
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have hcube : (L / 3) ^ 3 / 6 ≤ Real.exp (L / 3) := by
    have : 0 ≤ 1 + L / 3 + (L / 3) ^ 2 / 2 := by positivity
    linarith
  have hLL : L ≤ 47 / 4000 * (201 / 1000 * ((L / 3) ^ 3 / 6)) := by
    have : (68700 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith
  have he4 : Real.exp 4 ≤ L := by
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    have h1 := exp_one_le
    calc Real.exp 1 ^ 4 ≤ (27182818286 / 10 ^ 10 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
      _ ≤ L := by norm_num; linarith
  have hmono : 47 / 4000 * (201 / 1000 * ((L / 3) ^ 3 / 6)) ≤
      47 / 4000 * (201 / 1000 * Real.exp (L / 3)) := by gcongr
  exact ⟨he4.trans (hLL.trans hmono), hLL.trans hmono⟩

theorem num_CPL {L : ℝ} (hL : 30392 / 100 ≤ L) : Real.exp 4 ≤ 574 / 1000 * L := by
  have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 4 ≤ (27182818286 / 10 ^ 10 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le 4
    _ ≤ 574 / 1000 * L := by norm_num; linarith

theorem num_Mn {L m : ℝ} (hL : 30392 / 100 ≤ L) (hm : m ≤ 205 / 1000) :
    574 / 1000 * Real.exp (L / 2) * L * Real.exp (m * L) + 1 < Real.exp L := by
  have hL0 : 0 ≤ L := by linarith
  have hx : 0 ≤ (295 / 1000) * L := by positivity
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have hq : 574 / 1000 * L * 2 ≤ Real.exp ((295 / 1000) * L) := by nlinarith
  have hsplit : Real.exp L = Real.exp ((705 / 1000) * L) * Real.exp ((295 / 1000) * L) := by
    rw [← Real.exp_add]; ring_nf
  have hm' : Real.exp (L / 2) * Real.exp (m * L) ≤ Real.exp ((705 / 1000) * L) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have h1 : (2 : ℝ) < Real.exp ((705 / 1000) * L) := by
    have := Real.add_one_le_exp ((705 / 1000) * L); linarith
  have hpos := Real.exp_pos ((705 / 1000) * L)
  calc 574 / 1000 * Real.exp (L / 2) * L * Real.exp (m * L) + 1
      = 574 / 1000 * L * (Real.exp (L / 2) * Real.exp (m * L)) + 1 := by ring
    _ ≤ 574 / 1000 * L * Real.exp ((705 / 1000) * L) + 1 := by gcongr
    _ < Real.exp ((705 / 1000) * L) * Real.exp ((295 / 1000) * L) := by nlinarith
    _ = Real.exp L := hsplit.symm

theorem num_rhoA {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (_hCγ0 : 0 ≤ Cγ) (hCγ : Cγ ≤ 17952 / 10000) :
    Cγ * L * Real.exp (-(ed 0 * L)) < 1 := by
  have h := dec1_le (α := ed 0) (r := 1 / 10 ^ 12) 35 (5391 / 6250) hL
    (by norm_num [ed, edgeN]) (by norm_num) (by norm_num [ed, edgeN]) (by norm_num [taylor7])
  have : Cγ * (L * Real.exp (-(ed 0 * L))) ≤ 17952 / 10000 * (1 / 10 ^ 12) :=
    mul_le_mul hCγ h (by positivity) (by norm_num)
  calc Cγ * L * Real.exp (-(ed 0 * L)) = Cγ * (L * Real.exp (-(ed 0 * L))) := by ring
    _ ≤ _ := this
    _ < 1 := by norm_num

theorem frac2_le {L : ℝ} (hL : 30392 / 100 ≤ L) :
    L / (kap2 * (ed 0 * L - K2c)) ≤ 3221833 / 50000 := by
  have hk2 : 0 < kap2 * (ed 0 * L - K2c) := by
    have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
    rw [h0]; norm_num [kap2, K2c]; linarith
  rw [div_le_iff₀ hk2]
  have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
  rw [h0]; norm_num [kap2, K2c]; linarith

theorem frac1_le {L : ℝ} (hL : 30392 / 100 ≤ L) :
    L / (kap1 * (ed 0 / 2 * L - K1c)) ≤ 2252611 / 10000 := by
  have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
  have hk1 : 0 < kap1 * (ed 0 / 2 * L - K1c) := by
    rw [h0]; norm_num [kap1, K1c]; linarith
  rw [div_le_iff₀ hk1, h0]; norm_num [kap1, K1c]; linarith

theorem num_epsB {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 ≤ Cγ) (hCγ : Cγ ≤ 17952 / 10000) :
    (Cγ * L) ^ 2 * (574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c))) *
      Real.exp (-(786 / 1000 * L)) < 1 := by
  have hk2 : 0 < kap2 * (ed 0 * L - K2c) := by
    have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
    rw [h0]; norm_num [kap2, K2c]; linarith
  have hfrac := frac2_le hL
  have hdec := dec2_le (α := 286 / 1000) (r := 1644973 / 10 ^ 39) 86 (5757 / 6250) hL
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [taylor7])
  have he : Real.exp (L / 2) * Real.exp (-(786 / 1000 * L)) = Real.exp (-(286 / 1000 * L)) := by
    rw [← Real.exp_add]; ring_nf
  have hL0 : 0 ≤ L := by linarith
  calc (Cγ * L) ^ 2 * (574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c))) *
        Real.exp (-(786 / 1000 * L))
      = Cγ ^ 2 * (574 / 1000) * (L / (kap2 * (ed 0 * L - K2c))) *
        (L ^ 2 * (Real.exp (L / 2) * Real.exp (-(786 / 1000 * L)))) := by ring
    _ = Cγ ^ 2 * (574 / 1000) * (L / (kap2 * (ed 0 * L - K2c))) *
        (L ^ 2 * Real.exp (-(286 / 1000 * L))) := by rw [he]
    _ ≤ (17952 / 10000) ^ 2 * (574 / 1000) * (3221833 / 50000) * (1644973 / 10 ^ 39) := by
        have h1 : Cγ ^ 2 ≤ (17952 / 10000) ^ 2 := pow_le_pow_left₀ hCγ0 hCγ 2
        have h2 : 0 ≤ L / (kap2 * (ed 0 * L - K2c)) := by positivity
        have h3 : 0 ≤ L ^ 2 * Real.exp (-(286 / 1000 * L)) := by positivity
        gcongr
    _ < 1 := by norm_num

theorem num_k {L : ℝ} (hL : 30392 / 100 ≤ L) :
    1000 * ((1019 / 250) * Real.exp (L / 2)) *
        (574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c)) / Real.exp (ed 0 * L)) +
      1000 ≤ Real.exp L := by
  have hk2 : 0 < kap2 * (ed 0 * L - K2c) := by
    have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
    rw [h0]; norm_num [kap2, K2c]; linarith
  have hfrac := frac2_le hL
  have hE := expneg_le (α := ed 0) (r := 2661277 / 10 ^ 22) 35 (5391 / 6250) hL
    (by norm_num [ed, edgeN]) (by norm_num) (by norm_num [ed, edgeN]) (by norm_num [taylor7])
  have hEL : (2000 : ℝ) ≤ Real.exp L :=
    (by norm_num : (2000 : ℝ) ≤ (27182818283 / 10 ^ 10 : ℝ) ^ 10).trans
      (exp_ge_pow 10 (by push_cast; linarith))
  have he : Real.exp (L / 2) * Real.exp (L / 2) / Real.exp (ed 0 * L) =
      Real.exp (-(ed 0 * L)) * Real.exp L := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hL0 : 0 ≤ L := by linarith
  calc 1000 * ((1019 / 250) * Real.exp (L / 2)) *
        (574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c)) / Real.exp (ed 0 * L)) +
        1000
      = 1000 * (1019 / 250) * (574 / 1000) * (L / (kap2 * (ed 0 * L - K2c))) *
        (Real.exp (L / 2) * Real.exp (L / 2) / Real.exp (ed 0 * L)) + 1000 := by ring
    _ = 1000 * (1019 / 250) * (574 / 1000) * (L / (kap2 * (ed 0 * L - K2c))) *
        (Real.exp (-(ed 0 * L)) * Real.exp L) + 1000 := by rw [he]
    _ ≤ 1000 * (1019 / 250) * (574 / 1000) * (3221833 / 50000) *
        (2661277 / 10 ^ 22 * Real.exp L) + 1000 := by
        have h2 : 0 ≤ L / (kap2 * (ed 0 * L - K2c)) := by positivity
        gcongr
    _ ≤ Real.exp L := by nlinarith

theorem num_u {L : ℝ} (hL : 30392 / 100 ≤ L) :
    6 < (ed 0 - 22 / 1000) * L ∧ 6 < (ed 7 - 22 / 1000) * L := by
  have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
  have h7 : ed 7 = 2500 / 10000 := by norm_num [ed, edgeN]
  rw [h0, h7]
  constructor <;> nlinarith

theorem num_bulk {L : ℝ} (hL : 30392 / 100 ≤ L) :
    574 / 1000 * Real.exp (L / 2) * L *
      ((1 + (8 - 1) ^ 2) / (19 / 500 : ℝ) +
        2 * Real.exp (ed 0 / 2 * L) * (12 / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) +
        Real.exp (ed 0 * L) / (kap1 * (ed 0 / 2 * L - K1c)) +
        1 / (Real.exp (ed 0 * L) * (kap2 * (ed 0 * L - K2c)))) ≤
      (Real.exp (L / 3) * sbulk) ^ 2 := by
  have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
  have hL0 : 0 ≤ L := by linarith
  have hk2 : 0 < kap2 * (ed 0 * L - K2c) := by
    rw [h0]; norm_num [kap2, K2c]; linarith
  have hk1 : 0 < kap1 * (ed 0 / 2 * L - K1c) := by
    rw [h0]; norm_num [kap1, K1c]; linarith
  have hlog : 8 / 1037 ≤ Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 1 + (8 / 1029 : ℝ) * (2 - 1)) (by norm_num)
    norm_num at this ⊢; linarith
  have hlogpos : 0 < Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) := by linarith
  have hcdy : 12 / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) ≤ 12 * 1037 / 8 := by
    rw [div_le_iff₀ hlogpos]; nlinarith
  have r1 := dec1_le (α := 1 / 6) (r := 3049979 / 10 ^ 26) 50 (49 / 75) hL (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [taylor7])
  have r2 := dec1_le (α := 1 / 6 - ed 0 / 2) (r := 1869619 / 10 ^ 18) 32 (27077 / 37500) hL
    (by rw [h0]; norm_num) (by norm_num) (by rw [h0]; norm_num) (by norm_num [taylor7])
  have r3 := expneg_le (α := 1 / 6 - ed 0) (r := 58921 / 156250000000) 14 (14827 / 18750) hL
    (by rw [h0]; norm_num) (by norm_num) (by rw [h0]; norm_num) (by norm_num [taylor7])
  have r4 := expneg_le (α := 1 / 6 + ed 0) (r := 1335351 / (5 * 10 ^ 43)) 86 (9673 / 18750) hL
    (by rw [h0]; norm_num) (by norm_num) (by rw [h0]; norm_num) (by norm_num [taylor7])
  have hf1 := frac1_le hL
  have hf2 := frac2_le hL
  have e2 : Real.exp (L / 3) ^ 2 = Real.exp (2 * L / 3) := by
    rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have i1 : Real.exp (L / 2) = Real.exp (-(1 / 6 * L)) * Real.exp (2 * L / 3) := by
    rw [← Real.exp_add]; ring_nf
  have i2 : Real.exp (L / 2) * Real.exp (ed 0 / 2 * L) =
      Real.exp (-((1 / 6 - ed 0 / 2) * L)) * Real.exp (2 * L / 3) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have i3 : Real.exp (L / 2) * Real.exp (ed 0 * L) =
      Real.exp (-((1 / 6 - ed 0) * L)) * Real.exp (2 * L / 3) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have i4 : Real.exp (L / 2) / Real.exp (ed 0 * L) =
      Real.exp (-((1 / 6 + ed 0) * L)) * Real.exp (2 * L / 3) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hE0 : 0 < Real.exp (2 * L / 3) := Real.exp_pos _
  rw [mul_pow, e2]
  calc 574 / 1000 * Real.exp (L / 2) * L *
        ((1 + (8 - 1) ^ 2) / (19 / 500 : ℝ) +
          2 * Real.exp (ed 0 / 2 * L) * (12 / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) +
          Real.exp (ed 0 * L) / (kap1 * (ed 0 / 2 * L - K1c)) +
          1 / (Real.exp (ed 0 * L) * (kap2 * (ed 0 * L - K2c))))
      = 574 / 1000 * (((1 + (8 - 1) ^ 2) / (19 / 500 : ℝ)) * (L * Real.exp (L / 2)) +
          2 * (12 / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) *
            (L * (Real.exp (L / 2) * Real.exp (ed 0 / 2 * L))) +
          (L / (kap1 * (ed 0 / 2 * L - K1c))) * (Real.exp (L / 2) * Real.exp (ed 0 * L)) +
          (L / (kap2 * (ed 0 * L - K2c))) * (Real.exp (L / 2) / Real.exp (ed 0 * L))) := by
        field_simp
    _ = 574 / 1000 * (((1 + (8 - 1) ^ 2) / (19 / 500 : ℝ)) * (L * Real.exp (-(1 / 6 * L))) +
          2 * (12 / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) *
            (L * Real.exp (-((1 / 6 - ed 0 / 2) * L))) +
          (L / (kap1 * (ed 0 / 2 * L - K1c))) * Real.exp (-((1 / 6 - ed 0) * L)) +
          (L / (kap2 * (ed 0 * L - K2c))) * Real.exp (-((1 / 6 + ed 0) * L))) *
          Real.exp (2 * L / 3) := by
        rw [i2, i3, i4, i1]; ring
    _ ≤ 574 / 1000 * (((1 + (8 - 1) ^ 2) / (19 / 500 : ℝ)) * (3049979 / 10 ^ 26) +
          2 * (12 * 1037 / 8) * (1869619 / 10 ^ 18) +
          (2252611 / 10000) * (58921 / 156250000000) +
          (3221833 / 50000) * (1335351 / (5 * 10 ^ 43))) * Real.exp (2 * L / 3) := by
        have a1 : 0 ≤ L / (kap1 * (ed 0 / 2 * L - K1c)) := by positivity
        have a2 : 0 ≤ L / (kap2 * (ed 0 * L - K2c)) := by positivity
        have a3 : 0 ≤ L * Real.exp (-((1 / 6 - ed 0 / 2) * L)) := by positivity
        gcongr
    _ ≤ Real.exp (2 * L / 3) * sbulk ^ 2 := by
        rw [mul_comm (Real.exp (2 * L / 3))]
        refine mul_le_mul_of_nonneg_right ?_ hE0.le
        norm_num [sbulk]

theorem num_Fhat : sbulk + 11 / 100 + Ksum ≤ 201 / 1000 * (999 / 1000 : ℝ) ^ ((1 : ℝ) / 3) := by
  have hK : Ksum ≤ 269643446193945502930536227519329 / 3407360000000000000000000000000000 := by
    simp only [Ksum, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    norm_num [Atab, Btab, Dtab]
  have hc : (9996 / 10000 : ℝ) ≤ (999 / 1000 : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : ((9996 / 10000 : ℝ) ^ (3 : ℕ)) ≤ 999 / 1000 := by norm_num
    have h2 : ((9996 / 10000 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (999 / 1000 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2 ⊢
    exact h2
  have : sbulk + 11 / 100 + Ksum ≤ 201 / 1000 * (9996 / 10000) := by
    unfold sbulk; linarith
  linarith

theorem num_kap_pos {L : ℝ} (hL : 30392 / 100 ≤ L) :
    0 < kap2 * (ed 0 * L - K2c) ∧ 0 < kap1 * (ed 0 / 2 * L - K1c) ∧
      0 < kap1 * (ed 0 * L - K1c) := by
  have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
  rw [h0]
  refine ⟨mul_pos (by norm_num [kap2]) ?_, mul_pos (by norm_num [kap1]) ?_,
    mul_pos (by norm_num [kap1]) ?_⟩ <;> norm_num [K2c, K1c] <;> linarith

end GlobalNumeric

/-! ### The diagonal excess -/

section DiagTotal

theorem edge_B (s : Fin 21) (hs : 10 ≤ (s : ℕ)) : 129 / 1000 ≤ ed s - ed (s + 1) / 2 := by
  fin_cases s <;> simp at hs <;> norm_num [ed, edgeN]

theorem diag_sum_bound {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 < Cγ) (T : ℕ → ℝ)
    (hT : ∀ s, 0 ≤ T s) (Λ ρ ε : Fin 21 → ℝ) (hΛpos : ∀ s, 0 < Λ s) (hΛL : ∀ s, Λ s ≤ L)
    (hρ : ∀ s : Fin 21, ρ s = Cγ * Λ s * Real.exp (-(ed s * L)))
    (hε : ∀ s : Fin 21, ε s = if (s : ℕ) < 10 then √(√(ρ s)) else
      if T s = 0 then 1 / 2 else √(ρ s * √(T s / Real.exp (ed (s + 1) * L))))
    (hρ1 : ∀ s : Fin 21, (s : ℕ) < 10 → ρ s ≤ 1) :
    ∑ s : Fin 21, ((ε s)⁻¹ - 1) * (ρ s * T s) ≤
      √(Cγ * L * Real.exp (-(ed 0 * L))) * ∑ s : Fin 21, T s +
        √(Cγ * L * Real.exp (-(129 / 1000 * L))) * (∑ s : Fin 21, T s + 21) := by
  have hL0 : 0 < L := by linarith
  set κA := Cγ * L * Real.exp (-(ed 0 * L)) with hκA
  set κB := Cγ * L * Real.exp (-(129 / 1000 * L)) with hκB
  have hρ0 : ∀ s, 0 < ρ s := fun s => by rw [hρ s]; have := hΛpos s; positivity
  have hρle : ∀ s : Fin 21, ρ s ≤ Cγ * L * Real.exp (-(ed s * L)) := fun s => by
    rw [hρ s]
    have := hΛL s
    have : 0 ≤ Cγ * Real.exp (-(ed s * L)) := by positivity
    nlinarith
  have hper : ∀ s : Fin 21, ((ε s)⁻¹ - 1) * (ρ s * T s) ≤ √κA * T s + √κB * (T s + 1) := by
    intro s
    have hA0 : 0 ≤ √κA * T s := mul_nonneg (Real.sqrt_nonneg _) (hT s)
    have hB0 : 0 ≤ √κB * (T s + 1) := mul_nonneg (Real.sqrt_nonneg _) (by linarith [hT s])
    by_cases hs : (s : ℕ) < 10
    · have hεs : ε s = √(√(ρ s)) := by rw [hε s]; simp [hs]
      have hεpos : 0 < ε s := by rw [hεs]; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (hρ0 s))
      have h1 : ((ε s)⁻¹ - 1) * (ρ s * T s) ≤ (ε s)⁻¹ * (ρ s * T s) := by
        have : 0 ≤ ρ s * T s := mul_nonneg (hρ0 s).le (hT s)
        nlinarith
      have h2 := diagA_bound (hT s) (hρ0 s) (hρ1 s hs)
      rw [← hεs] at h2
      have h3 : √(ρ s) ≤ √κA := Real.sqrt_le_sqrt ((hρle s).trans (by
        have : ed 0 * L ≤ ed s * L := mul_le_mul_of_nonneg_right (ed_mono (Nat.zero_le _)) hL0.le
        have := Real.exp_le_exp.2 (neg_le_neg this)
        have : 0 ≤ Cγ * L := by positivity
        nlinarith))
      have h4 : √(ρ s) * T s ≤ √κA * T s := mul_le_mul_of_nonneg_right h3 (hT s)
      linarith
    · by_cases hT0 : T s = 0
      · have : ((ε s)⁻¹ - 1) * (ρ s * T s) = 0 := by rw [hT0, mul_zero, mul_zero]
        rw [this]
        linarith
      · have hTpos : 0 < T s := lt_of_le_of_ne (hT s) (Ne.symm hT0)
        have hεs : ε s = √(ρ s * √(T s / Real.exp (ed (s + 1) * L))) := by
          rw [hε s]; simp [hs, hT0]
        have hU0 : 0 < Real.exp (ed (s + 1) * L) := Real.exp_pos _
        have hεpos : 0 < ε s := by
          rw [hεs]
          exact Real.sqrt_pos.2 (mul_pos (hρ0 s) (Real.sqrt_pos.2 (div_pos hTpos hU0)))
        have h1 : ((ε s)⁻¹ - 1) * (ρ s * T s) ≤ (ε s)⁻¹ * (ρ s * T s) := by
          have : 0 ≤ ρ s * T s := mul_nonneg (hρ0 s).le (hT s)
          nlinarith
        have h2 := diagB_bound hU0 hTpos (hρ0 s)
        rw [← hεs] at h2
        -- `ρ T √(TU) ≤ κB (T √T)`
        have hsU : √(Real.exp (ed (s + 1) * L)) = Real.exp (ed (s + 1) * L / 2) := by
          rw [← Real.exp_half]
        have hκs : ρ s * √(Real.exp (ed (s + 1) * L)) ≤ κB := by
          rw [hsU]
          have he := edge_B s (by omega)
          calc ρ s * Real.exp (ed (s + 1) * L / 2)
              ≤ Cγ * L * Real.exp (-(ed s * L)) * Real.exp (ed (s + 1) * L / 2) :=
                mul_le_mul_of_nonneg_right (hρle s) (Real.exp_pos _).le
            _ = Cγ * L * Real.exp (-((ed s - ed (s + 1) / 2) * L)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ κB := by
                rw [hκB]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
                nlinarith
        have hTT : T s * √(T s) ≤ (T s + 1) ^ 2 := by
          rcases le_total (T s) 1 with h | h
          · have : √(T s) ≤ 1 := Real.sqrt_le_one.mpr h
            nlinarith [Real.sqrt_nonneg (T s), hT s]
          · have : √(T s) ≤ T s := by
              rw [Real.sqrt_le_left (hT s)]; nlinarith
            nlinarith [Real.sqrt_nonneg (T s), hT s]
        have h3 : ρ s * (T s * √(T s * Real.exp (ed (s + 1) * L))) ≤ κB * (T s + 1) ^ 2 := by
          rw [Real.sqrt_mul (hT s)]
          calc ρ s * (T s * (√(T s) * √(Real.exp (ed (s + 1) * L))))
              = (ρ s * √(Real.exp (ed (s + 1) * L))) * (T s * √(T s)) := by ring
            _ ≤ κB * (T s + 1) ^ 2 := mul_le_mul hκs hTT (by positivity) (by positivity)
        have h4 : √(ρ s * (T s * √(T s * Real.exp (ed (s + 1) * L)))) ≤ √κB * (T s + 1) := by
          calc _ ≤ √(κB * (T s + 1) ^ 2) := Real.sqrt_le_sqrt h3
            _ = √κB * (T s + 1) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith [hT s])]
        linarith
  calc ∑ s : Fin 21, ((ε s)⁻¹ - 1) * (ρ s * T s)
      ≤ ∑ s : Fin 21, (√κA * T s + √κB * (T s + 1)) := Finset.sum_le_sum fun s _ => hper s
    _ = √κA * ∑ s : Fin 21, T s + √κB * (∑ s : Fin 21, T s + 21) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
        simp

end DiagTotal

/-! ### The final ratio -/

section Ratio

/-- The square-root sum bound of one group. -/
@[expose] noncomputable def phiG (P u T K Mg E1 : ℝ) : ℝ :=
  √(P / u * T) + √(E1 * K) * (√(u / P) * Real.exp (u / 2) +
    √(P / 2) * (2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
      2 * Real.exp (1 / 4) * √(2 * (Mg + 1) / P)))

theorem cs_two {p q x y α β : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hα : 0 < α) (hβ : 0 < β) :
    √(p * x) + √(q * y) ≤ √((p / α + q / β) * (α * x + β * y)) := by
  set u := √(p / α) with hu
  set v := √(q / β) with hv
  set s := √(α * x) with hs
  set t := √(β * y) with ht
  have h1 : √(p * x) = u * s := by
    rw [hu, hs, ← Real.sqrt_mul (div_nonneg hp hα.le)]; congr 1; field_simp
  have h2 : √(q * y) = v * t := by
    rw [hv, ht, ← Real.sqrt_mul (div_nonneg hq hβ.le)]; congr 1; field_simp
  have hu2 : u ^ 2 = p / α := Real.sq_sqrt (div_nonneg hp hα.le)
  have hv2 : v ^ 2 = q / β := Real.sq_sqrt (div_nonneg hq hβ.le)
  have hs2 : s ^ 2 = α * x := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = β * y := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  rw [h1, h2, Real.le_sqrt (by positivity) (by positivity)]
  have : (p / α + q / β) * (α * x + β * y) = (u ^ 2 + v ^ 2) * (s ^ 2 + t ^ 2) := by
    rw [hu2, hv2, hs2, ht2]
  rw [this]
  nlinarith [sq_nonneg (u * t - v * s)]

theorem tail_abs {P Plo E1 K q a T u M J em : ℝ} (hPlo : 0 < Plo) (hP : Plo ≤ P)
    (hE1 : 0 ≤ E1) (hq : 0 < q) (ha : 0 < a) (_hT0 : 0 ≤ T) (hqT : q * T ≤ P) (_hK0 : 0 ≤ K)
    (hK : K ≤ T / a) (hu : 0 < u) (hM0 : 0 ≤ M) (hM : M ≤ J * (P * em + 1)) (hJ : 0 ≤ J)
    (hem : 0 ≤ em) :
    √(E1 * K) * (√(u / P) * Real.exp (u / 2) +
      √(P / 2) * (2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
        2 * Real.exp (1 / 4) * √(2 * (M + 1) / P))) ≤
      P * (√(E1 / (q * a)) * (√u * Real.exp (u / 2) / Plo +
        2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2) + 91 / 10 +
        2 * Real.exp (1 / 4) * (√(J * em) + √((J + 1) / Plo)))) := by
  have hP0 : 0 < P := lt_of_lt_of_le hPlo hP
  set Z := √(E1 / (q * a)) with hZ
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hEK : √(E1 * K) ≤ √P * Z := by
    rw [hZ, ← Real.sqrt_mul hP0.le]
    apply Real.sqrt_le_sqrt
    have hT : T ≤ P / q := by rw [le_div_iff₀ hq]; linarith
    calc E1 * K ≤ E1 * (T / a) := mul_le_mul_of_nonneg_left hK hE1
      _ ≤ E1 * (P / q / a) := by gcongr
      _ = P * (E1 / (q * a)) := by field_simp
  set Y1 := 2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) with hY1
  have hY10 : 0 ≤ Y1 := by positivity
  have hsq1 : √P * √(u / P) = √u := by
    rw [← Real.sqrt_mul hP0.le]; congr 1; field_simp
  have hs2pos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2ge : (1 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq2 : √P * √(P / 2) = P / √2 := by
    rw [← Real.sqrt_mul hP0.le, show P * (P / 2) = P ^ 2 / 2 by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hP0.le]
  have hsq3 : √P * √(P / 2) * √(2 * (M + 1) / P) = √(P * (M + 1)) := by
    rw [← Real.sqrt_mul hP0.le, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have hPM : √(P * (M + 1)) ≤ P * (√(J * em) + √((J + 1) / Plo)) := by
    have h1 : P * (M + 1) ≤ P ^ 2 * (J * em + (J + 1) / Plo) := by
      have hP1 : 1 ≤ P / Plo := (one_le_div hPlo).2 hP
      have h3 : P ^ 2 * ((J + 1) / Plo) = P * ((J + 1) * (P / Plo)) := by ring
      have h4 : (J + 1) * 1 ≤ (J + 1) * (P / Plo) := mul_le_mul_of_nonneg_left hP1 (by linarith)
      have h5 : P * (M + 1) ≤ P * (J * P * em + (J + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hP0.le; nlinarith
      nlinarith
    calc √(P * (M + 1)) ≤ √(P ^ 2 * (J * em + (J + 1) / Plo)) := Real.sqrt_le_sqrt h1
      _ = P * √(J * em + (J + 1) / Plo) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP0.le]
      _ ≤ P * (√(J * em) + √((J + 1) / Plo)) := by
          gcongr; exact sqrt_add_le' (by positivity) (by positivity)
  have hu1 : √u * Real.exp (u / 2) ≤ P * (√u * Real.exp (u / 2) / Plo) := by
    rw [mul_div_assoc', le_div_iff₀ hPlo]
    have : 0 ≤ √u * Real.exp (u / 2) := by positivity
    nlinarith
  have hY1' : P / √2 * Y1 ≤ P * Y1 := by
    apply mul_le_mul_of_nonneg_right _ hY10
    rw [div_le_iff₀ hs2pos]; nlinarith
  calc √(E1 * K) * (√(u / P) * Real.exp (u / 2) +
        √(P / 2) * (Y1 + 2 * Real.exp (1 / 4) * √(2 * (M + 1) / P)))
      ≤ √P * Z * (√(u / P) * Real.exp (u / 2) +
        √(P / 2) * (Y1 + 2 * Real.exp (1 / 4) * √(2 * (M + 1) / P))) :=
        mul_le_mul_of_nonneg_right hEK (by positivity)
    _ = Z * ((√P * √(u / P)) * Real.exp (u / 2) + (√P * √(P / 2)) * Y1 +
        2 * Real.exp (1 / 4) * (√P * √(P / 2) * √(2 * (M + 1) / P))) := by ring
    _ = Z * (√u * Real.exp (u / 2) + P / √2 * Y1 + 2 * Real.exp (1 / 4) * √(P * (M + 1))) := by
        rw [hsq3, hsq1, hsq2]
    _ ≤ Z * (P * (√u * Real.exp (u / 2) / Plo) + P * Y1 +
        2 * Real.exp (1 / 4) * (P * (√(J * em) + √((J + 1) / Plo)))) := by
        gcongr
    _ = P * (Z * (√u * Real.exp (u / 2) / Plo + Y1 +
        2 * Real.exp (1 / 4) * (√(J * em) + √((J + 1) / Plo)))) := by ring
    _ = P * (Z * (√u * Real.exp (u / 2) / Plo +
        2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2) + 91 / 10 +
        2 * Real.exp (1 / 4) * (√(J * em) + √((J + 1) / Plo)))) := by rw [hY1]; ring

theorem rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- Generic numeric bound for the tail of one group. -/
theorem W_bound {L E1 β β' m J q u q0 : ℝ} (hL : 30392 / 100 ≤ L) (_hE1 : 0 ≤ E1)
    (hE1u : E1 ≤ 27182818286 / 10 ^ 10 * (17952 / 10000)) (hβ' : 0 < β') (hJ : 0 ≤ J)
    (hu : u = β' * L) (hq0pos : 0 < q0) (hq0 : q0 ≤ q)
    {sig r1 sb r2 u0 su0 r3 r4 sJ r5 sJc Wh : ℝ} (hsig0 : 0 ≤ sig)
    (hsig : 27182818286 / 10 ^ 10 * (17952 / 10000) / q0 ≤ sig ^ 2)
    (hr1 : √L * Real.exp (-(((β - β') / 2 + 1 / 3) * L)) ≤ r1) (hsb0 : 0 ≤ sb) (hsb : β' ≤ sb ^ 2)
    (hr2 : Real.exp (-(((β - β') / 2) * L)) ≤ r2) (hu0pos : 0 < u0) (hu0 : u0 ≤ β' * L / 2)
    (hsu00 : 0 < su0) (hsu0 : su0 ^ 2 ≤ u0)
    (hr3 : Real.exp (-((β / 2) * L)) ≤ r3)
    (hr4 : Real.exp (-(((β - m) / 2) * L)) ≤ r4) (hsJ0 : 0 ≤ sJ) (hsJ : J ≤ sJ ^ 2)
    (hr5 : Real.exp (-((β / 2 + 1 / 6) * L)) ≤ r5) (hsJc0 : 0 ≤ sJc)
    (hsJc : (J + 1) / (47 / 4000 * (201 / 1000)) ≤ sJc ^ 2)
    (hfin : sig * (sb * r1 / (47 / 4000 * (201 / 1000)) + 2 * r2 / (u0 * su0) + 91 / 10 * r3 +
      2 * (12841 / 10000) * sJ * r4 + 2 * (12841 / 10000) * sJc * r5) ≤ Wh) :
    √(E1 / (q * Real.exp (β * L))) * (√u * Real.exp (u / 2) /
        (47 / 4000 * (201 / 1000 * Real.exp (L / 3))) +
      2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2) + 91 / 10 +
      2 * Real.exp (1 / 4) * (√(J * Real.exp (m * L)) +
        √((J + 1) / (47 / 4000 * (201 / 1000 * Real.exp (L / 3)))))) ≤ Wh := by
  have hL0 : 0 < L := by linarith
  have hq : 0 < q := lt_of_lt_of_le hq0pos hq0
  set clo : ℝ := 47 / 4000 * (201 / 1000) with hclo
  have hclo0 : 0 < clo := by norm_num [hclo]
  have hPlo : 47 / 4000 * (201 / 1000 * Real.exp (L / 3)) = clo * Real.exp (L / 3) := by
    rw [hclo]; ring
  rw [hPlo]
  -- the prefactor
  have hZ : √(E1 / (q * Real.exp (β * L))) ≤ sig * Real.exp (-((β / 2) * L)) := by
    have h1 : √(E1 / (q * Real.exp (β * L))) = √(E1 / q) * Real.exp (-((β / 2) * L)) := by
      rw [div_mul_eq_div_div, Real.sqrt_div' _ (Real.exp_pos _).le, ← Real.exp_half,
        div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.sqrt_le_left hsig0]
    calc E1 / q ≤ 27182818286 / 10 ^ 10 * (17952 / 10000) / q0 :=
          div_le_div₀ (by norm_num) hE1u hq0pos hq0
      _ ≤ sig ^ 2 := hsig
  -- the five terms
  have hE : ∀ x : ℝ, Real.exp (-((β / 2) * L)) * Real.exp x = Real.exp (x - β / 2 * L) := by
    intro x; rw [← Real.exp_add]; ring_nf
  have t1 : Real.exp (-((β / 2) * L)) * (√u * Real.exp (u / 2) / (clo * Real.exp (L / 3))) ≤
      sb * r1 / clo := by
    rw [hu, Real.sqrt_mul hβ'.le]
    have he : Real.exp (-((β / 2) * L)) * Real.exp (β' * L / 2) / Real.exp (L / 3) =
        Real.exp (-(((β - β') / 2 + 1 / 3) * L)) := by
      rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
    have hs : √β' ≤ sb := by rw [Real.sqrt_le_left hsb0]; exact hsb
    calc Real.exp (-((β / 2) * L)) * (√β' * √L * Real.exp (β' * L / 2) /
          (clo * Real.exp (L / 3)))
        = √β' * (√L * (Real.exp (-((β / 2) * L)) * Real.exp (β' * L / 2) /
          Real.exp (L / 3))) / clo := by field_simp
      _ = √β' * (√L * Real.exp (-(((β - β') / 2 + 1 / 3) * L))) / clo := by rw [he]
      _ ≤ sb * r1 / clo := by gcongr
  have t2 : Real.exp (-((β / 2) * L)) * (2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2)) ≤
      2 * r2 / (u0 * su0) := by
    have hu2 : 0 < u / 2 := by rw [hu]; positivity
    rw [rpow_three_halves _ hu2.le]
    have he : Real.exp (-((β / 2) * L)) * Real.exp (u / 2) =
        Real.exp (-(((β - β') / 2) * L)) := by
      rw [hu, ← Real.exp_add]; ring_nf
    have hsu : su0 ≤ √(u / 2) := by
      rw [Real.le_sqrt hsu00.le hu2.le]; rw [hu]; linarith
    have hu0' : u0 ≤ u / 2 := by rw [hu]; linarith
    calc Real.exp (-((β / 2) * L)) * (2 * Real.exp (u / 2) / (u / 2 * √(u / 2)))
        = 2 * (Real.exp (-((β / 2) * L)) * Real.exp (u / 2)) / (u / 2 * √(u / 2)) := by ring
      _ = 2 * Real.exp (-(((β - β') / 2) * L)) / (u / 2 * √(u / 2)) := by rw [he]
      _ ≤ 2 * r2 / (u0 * su0) := by
          have hr20 : 0 ≤ r2 := (Real.exp_pos _).le.trans hr2
          exact div_le_div₀ (by positivity) (by linarith) (mul_pos hu0pos hsu00)
            (mul_le_mul hu0' hsu hsu00.le (by linarith))
  have t3 : Real.exp (-((β / 2) * L)) * (91 / 10) ≤ 91 / 10 * r3 := by linarith
  have t4 : Real.exp (-((β / 2) * L)) * (2 * Real.exp (1 / 4) * √(J * Real.exp (m * L))) ≤
      2 * (12841 / 10000) * sJ * r4 := by
    have hsJ' : √J ≤ sJ := by rw [Real.sqrt_le_left hsJ0]; exact hsJ
    have he : Real.exp (-((β / 2) * L)) * Real.exp (m * L / 2) =
        Real.exp (-(((β - m) / 2) * L)) := by
      rw [← Real.exp_add]; ring_nf
    rw [Real.sqrt_mul hJ, ← Real.exp_half]
    calc Real.exp (-((β / 2) * L)) * (2 * Real.exp (1 / 4) * (√J * Real.exp (m * L / 2)))
        = 2 * Real.exp (1 / 4) * √J * (Real.exp (-((β / 2) * L)) * Real.exp (m * L / 2)) := by
          ring
      _ = 2 * Real.exp (1 / 4) * √J * Real.exp (-(((β - m) / 2) * L)) := by rw [he]
      _ ≤ 2 * (12841 / 10000) * sJ * r4 := by
          have := exp_quarter_le
          gcongr
  have t5 : Real.exp (-((β / 2) * L)) * (2 * Real.exp (1 / 4) *
      √((J + 1) / (clo * Real.exp (L / 3)))) ≤ 2 * (12841 / 10000) * sJc * r5 := by
    have hsJc' : √((J + 1) / clo) ≤ sJc := by rw [Real.sqrt_le_left hsJc0]; exact hsJc
    have h1 : √((J + 1) / (clo * Real.exp (L / 3))) =
        √((J + 1) / clo) * Real.exp (-(L / 6)) := by
      rw [div_mul_eq_div_div, Real.sqrt_div' _ (Real.exp_pos _).le, ← Real.exp_half,
        div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    have he : Real.exp (-((β / 2) * L)) * Real.exp (-(L / 6)) =
        Real.exp (-((β / 2 + 1 / 6) * L)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1]
    calc Real.exp (-((β / 2) * L)) * (2 * Real.exp (1 / 4) *
          (√((J + 1) / clo) * Real.exp (-(L / 6))))
        = 2 * Real.exp (1 / 4) * √((J + 1) / clo) *
          (Real.exp (-((β / 2) * L)) * Real.exp (-(L / 6))) := by ring
      _ = 2 * Real.exp (1 / 4) * √((J + 1) / clo) * Real.exp (-((β / 2 + 1 / 6) * L)) := by
          rw [he]
      _ ≤ 2 * (12841 / 10000) * sJc * r5 := by
          have := exp_quarter_le
          gcongr
  have hB0 : 0 ≤ √u * Real.exp (u / 2) / (clo * Real.exp (L / 3)) +
      2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2) + 91 / 10 +
      2 * Real.exp (1 / 4) * (√(J * Real.exp (m * L)) +
        √((J + 1) / (clo * Real.exp (L / 3)))) := by
    have : 0 ≤ u / 2 := by rw [hu]; positivity
    positivity
  refine le_trans (mul_le_mul_of_nonneg_right hZ hB0) (le_trans ?_ hfin)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hsig0
  have : Real.exp (-((β / 2) * L)) * (√u * Real.exp (u / 2) / (clo * Real.exp (L / 3)) +
      2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2) + 91 / 10 +
      2 * Real.exp (1 / 4) * (√(J * Real.exp (m * L)) +
        √((J + 1) / (clo * Real.exp (L / 3))))) =
      Real.exp (-((β / 2) * L)) * (√u * Real.exp (u / 2) / (clo * Real.exp (L / 3))) +
      Real.exp (-((β / 2) * L)) * (2 * Real.exp (u / 2) / (u / 2) ^ ((3 : ℝ) / 2)) +
      Real.exp (-((β / 2) * L)) * (91 / 10) +
      Real.exp (-((β / 2) * L)) * (2 * Real.exp (1 / 4) * √(J * Real.exp (m * L))) +
      Real.exp (-((β / 2) * L)) * (2 * Real.exp (1 / 4) *
        √((J + 1) / (clo * Real.exp (L / 3)))) := by ring
  rw [this]
  linarith

theorem rf_q {L : ℝ} (hL : 30392 / 100 ≤ L) :
    12746139099837 / 2500000000000 ≤ kap1 * (ed 0 * L - K1c) ∧
    33716608158717 / 2500000000000 ≤ kap1 * (ed 7 * L - K1c) ∧
    kap1 * (ed 0 * L - K1c) ≤ kap1 * (ed 7 * L - K1c) ∧
    (96 / 1000) * (30392 / 100) ≤ (ed 0 - 22 / 1000) * L ∧
    (228 / 1000) * (30392 / 100) ≤ (ed 7 - 22 / 1000) * L := by
  have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
  have h7 : ed 7 = 2500 / 10000 := by norm_num [ed, edgeN]
  rw [h0, h7]
  norm_num [kap1, K1c]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem rf_main {L P Tlo Thi : ℝ} (hL : 30392 / 100 ≤ L) (hP0 : 0 < P) (hTlo : 0 ≤ Tlo)
    (hThi : 0 ≤ Thi)
    (hGS1 : kap1 * (ed 0 * L - K1c) * Tlo + kap1 * (ed 7 * L - K1c) * Thi ≤ P) :
    √(P / ((ed 0 - 22 / 1000) * L) * Tlo) + √(P / ((ed 7 - 22 / 1000) * L) * Thi) ≤
      P * (441377 / 5000000) := by
  obtain ⟨hq10, hq20, -, hulo0, huhi0⟩ := rf_q hL
  set q1 := kap1 * (ed 0 * L - K1c)
  set q2 := kap1 * (ed 7 * L - K1c)
  set ulo := (ed 0 - 22 / 1000) * L
  set uhi := (ed 7 - 22 / 1000) * L
  have hq1pos : 0 < q1 := lt_of_lt_of_le (by norm_num) hq10
  have hq2pos : 0 < q2 := lt_of_lt_of_le (by norm_num) hq20
  have hulop : 0 < ulo := lt_of_lt_of_le (by norm_num) hulo0
  have huhip : 0 < uhi := lt_of_lt_of_le (by norm_num) huhi0
  refine (cs_two (div_nonneg hP0.le hulop.le) (div_nonneg hP0.le huhip.le) hTlo hThi hq1pos
    hq2pos).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  have hinv : 1 / (ulo * q1) + 1 / (uhi * q2) ≤ (441377 / 5000000) ^ 2 := by
    have a1 : (96 / 1000) * (30392 / 100) * (12746139099837 / 2500000000000) ≤ ulo * q1 :=
      mul_le_mul hulo0 hq10 (by norm_num) hulop.le
    have a2 : (228 / 1000) * (30392 / 100) * (33716608158717 / 2500000000000) ≤ uhi * q2 :=
      mul_le_mul huhi0 hq20 (by norm_num) huhip.le
    have b1 := one_div_le_one_div_of_le (by norm_num) a1
    have b2 := one_div_le_one_div_of_le (by norm_num) a2
    have : 1 / ((96 / 1000) * (30392 / 100) * (12746139099837 / 2500000000000) : ℝ) +
        1 / ((228 / 1000) * (30392 / 100) * (33716608158717 / 2500000000000)) ≤
        (441377 / 5000000) ^ 2 := by norm_num
    linarith
  calc (P / ulo / q1 + P / uhi / q2) * (q1 * Tlo + q2 * Thi)
      ≤ (P / ulo / q1 + P / uhi / q2) * P :=
        mul_le_mul_of_nonneg_left hGS1 (by positivity)
    _ = P ^ 2 * (1 / (ulo * q1) + 1 / (uhi * q2)) := by field_simp
    _ ≤ P ^ 2 * (441377 / 5000000) ^ 2 := by gcongr
    _ = (P * (441377 / 5000000)) ^ 2 := by ring

theorem rf_E1 : Real.exp (1 + Real.eulerMascheroniConstant) ≤
    27182818286 / 10 ^ 10 * (17952 / 10000) := by
  rw [Real.exp_add]
  exact mul_le_mul exp_one_le exp_euler_le (Real.exp_pos _).le (by norm_num)

theorem rf_Wlo {L q : ℝ} (hL : 30392 / 100 ≤ L)
    (hq : 12746139099837 / 2500000000000 ≤ q) :
    √(Real.exp (1 + Real.eulerMascheroniConstant) / (q * Real.exp (ed 0 * L))) *
      (√((ed 0 - 22 / 1000) * L) * Real.exp ((ed 0 - 22 / 1000) * L / 2) /
        (47 / 4000 * (201 / 1000 * Real.exp (L / 3))) +
      2 * Real.exp ((ed 0 - 22 / 1000) * L / 2) / ((ed 0 - 22 / 1000) * L / 2) ^ ((3 : ℝ) / 2) +
      91 / 10 + 2 * Real.exp (1 / 4) * (√(7 * Real.exp ((1 / 2 - 427 / 1000) * L)) +
        √((7 + 1) / (47 / 4000 * (201 / 1000 * Real.exp (L / 3)))))) ≤ 2091781 / 250000000 := by
  have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
  exact W_bound (β := ed 0) (β' := ed 0 - 22 / 1000) (m := 1 / 2 - 427 / 1000) (J := 7)
    (q := q) (u := (ed 0 - 22 / 1000) * L) (q0 := 12746139099837 / 2500000000000)
    (sig := 9783277 / 10000000)
    (sb := 3098387 / 10000000) (u0 := 45588 / 3125) (su0 := 38194449 / 10000000)
    (sJ := 330719 / 125000) (sJc := 1455017 / 25000) (Wh := 2091781 / 250000000)
    hL (Real.exp_pos _).le rf_E1 (by rw [h0]; norm_num) (by norm_num) rfl (by norm_num) hq
    (by norm_num) (by norm_num)
    (decH_le (r := 6202341 / 10 ^ 51) 104 (24367 / 37500) (1743331 / 100000) hL
      (by rw [h0]; norm_num) (by norm_num) (by rw [h0]; norm_num) (by norm_num) (by norm_num)
      (by norm_num [taylor7]))
    (by norm_num) (by rw [h0]; norm_num)
    (expneg_le (r := 3532661 / 100000000) 3 (4289 / 12500) hL (by rw [h0]; norm_num)
      (by norm_num) (by rw [h0]; norm_num) (by norm_num [taylor7]))
    (by norm_num) (by rw [h0]; linarith) (by norm_num) (by norm_num)
    (expneg_le (r := 1631351 / 100000000000000) 17 (11641 / 12500) hL (by rw [h0]; norm_num)
      (by norm_num) (by rw [h0]; norm_num) (by norm_num [taylor7]))
    (expneg_le (r := 268009 / 250000000) 6 (4191 / 5000) hL (by rw [h0]; norm_num)
      (by norm_num) (by rw [h0]; norm_num) (by norm_num [taylor7]))
    (by norm_num) (by norm_num)
    (expneg_le (r := 409281 / 250000000000000000000000000000000000) 68 (21923 / 37500) hL
      (by rw [h0]; norm_num) (by norm_num) (by rw [h0]; norm_num) (by norm_num [taylor7]))
    (by norm_num) (by norm_num) (by norm_num)

theorem rf_Whi {L q : ℝ} (hL : 30392 / 100 ≤ L)
    (hq : 33716608158717 / 2500000000000 ≤ q) :
    √(Real.exp (1 + Real.eulerMascheroniConstant) / (q * Real.exp (ed 7 * L))) *
      (√((ed 7 - 22 / 1000) * L) * Real.exp ((ed 7 - 22 / 1000) * L / 2) /
        (47 / 4000 * (201 / 1000 * Real.exp (L / 3))) +
      2 * Real.exp ((ed 7 - 22 / 1000) * L / 2) / ((ed 7 - 22 / 1000) * L / 2) ^ ((3 : ℝ) / 2) +
      91 / 10 + 2 * Real.exp (1 / 4) * (√(14 * Real.exp ((1 / 2 - 295 / 1000) * L)) +
        √((14 + 1) / (47 / 4000 * (201 / 1000 * Real.exp (L / 3)))))) ≤ 1601251 / 250000000 := by
  have h7 : ed 7 = 2500 / 10000 := by norm_num [ed, edgeN]
  exact W_bound (β := ed 7) (β' := ed 7 - 22 / 1000) (m := 1 / 2 - 295 / 1000) (J := 14)
    (q := q) (u := (ed 7 - 22 / 1000) * L) (q0 := 33716608158717 / 2500000000000)
    (sig := 6015223 / 10000000)
    (sb := 954987 / 2000000) (u0 := 216543 / 6250) (su0 := 73577 / 12500)
    (sJ := 1870829 / 500000) (sJc := 498091 / 6250) (Wh := 1601251 / 250000000)
    hL (Real.exp_pos _).le rf_E1 (by rw [h7]; norm_num) (by norm_num) rfl (by norm_num) hq
    (by norm_num) (by norm_num)
    (decH_le (r := 6202341 / 10 ^ 51) 104 (24367 / 37500) (1743331 / 100000) hL
      (by rw [h7]; norm_num) (by norm_num) (by rw [h7]; norm_num) (by norm_num) (by norm_num)
      (by norm_num [taylor7]))
    (by norm_num) (by rw [h7]; norm_num)
    (expneg_le (r := 3532661 / 100000000) 3 (4289 / 12500) hL (by rw [h7]; norm_num)
      (by norm_num) (by rw [h7]; norm_num) (by norm_num [taylor7]))
    (by norm_num) (by rw [h7]; linarith) (by norm_num) (by norm_num)
    (expneg_le (r := 792679 / 25000000000000000000000) 37 (99 / 100) hL (by rw [h7]; norm_num)
      (by norm_num) (by rw [h7]; norm_num) (by norm_num [taylor7]))
    (expneg_le (r := 268009 / 250000000) 6 (4191 / 5000) hL (by rw [h7]; norm_num)
      (by norm_num) (by rw [h7]; norm_num) (by norm_num [taylor7]))
    (by norm_num) (by norm_num)
    (expneg_le (r := 3181927 / 1000000000000000000000000000000000000000000000) 88 (193 / 300) hL
      (by rw [h7]; norm_num) (by norm_num) (by rw [h7]; norm_num) (by norm_num [taylor7]))
    (by norm_num) (by norm_num) (by norm_num)

theorem rf_D {L P Cγ T D : ℝ} (hL : 30392 / 100 ≤ L) (hP1 : 1 ≤ P) (_hCγ0 : 0 ≤ Cγ)
    (hCγ : Cγ ≤ 17952 / 10000) (hT0 : 0 ≤ T) (hT : T ≤ P / (12746139099837 / 2500000000000))
    (hD : D ≤ √(Cγ * L * Real.exp (-(ed 0 * L))) * T +
      √(Cγ * L * Real.exp (-(129 / 1000 * L))) * (T + 21)) :
    D ≤ P * (318559 / 200000000000) := by
  have h0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
  have hdA := dec1_le (α := ed 0) (r := 8088153 / 10 ^ 20) 35 (5391 / 6250) hL
    (by rw [h0]; norm_num) (by norm_num) (by rw [h0]; norm_num) (by norm_num [taylor7])
  have hdB := dec1_le (α := 129 / 1000) (r := 2857257 / 10 ^ 21) 39 (2571 / 12500) hL
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [taylor7])
  have hs1 : √(Cγ * L * Real.exp (-(ed 0 * L))) ≤ 3810493 / 10 ^ 13 := by
    rw [Real.sqrt_le_left (by norm_num)]
    calc Cγ * L * Real.exp (-(ed 0 * L)) = Cγ * (L * Real.exp (-(ed 0 * L))) := by ring
      _ ≤ 17952 / 10000 * (8088153 / 10 ^ 20) :=
          mul_le_mul hCγ hdA (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  have hs2 : √(Cγ * L * Real.exp (-(129 / 1000 * L))) ≤ 7161947 / 10 ^ 14 := by
    rw [Real.sqrt_le_left (by norm_num)]
    calc Cγ * L * Real.exp (-(129 / 1000 * L)) = Cγ * (L * Real.exp (-(129 / 1000 * L))) := by
          ring
      _ ≤ 17952 / 10000 * (2857257 / 10 ^ 21) :=
          mul_le_mul hCγ hdB (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  calc D ≤ √(Cγ * L * Real.exp (-(ed 0 * L))) * T +
        √(Cγ * L * Real.exp (-(129 / 1000 * L))) * (T + 21) := hD
    _ ≤ 3810493 / 10 ^ 13 * (P / (12746139099837 / 2500000000000)) +
        7161947 / 10 ^ 14 * (P / (12746139099837 / 2500000000000) + 21 * P) := by
        gcongr
        linarith
    _ ≤ P * (318559 / 200000000000) := by linarith

theorem rf_Fd {L P Fd : ℝ} (hL : 30392 / 100 ≤ L)
    (hPlo : 47 / 4000 * (201 / 1000 * Real.exp (L / 3)) ≤ P)
    (hFd : Fd ≤ 75 / √(999 / 1000 * Real.exp L) * (Real.exp (L / 3) * (201 / 1000)) ^ 2) :
    Fd ≤ P * (1 / 10 ^ 15) := by
  set y := Real.exp (L / 6) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hyb : (27182818283 / 10 ^ 10 : ℝ) ^ 50 ≤ y := exp_ge_pow 50 (by push_cast; linarith)
  have e3 : Real.exp (L / 3) = y ^ 2 := by rw [hy, ← Real.exp_natCast_mul]; push_cast; ring_nf
  have e1 : Real.exp L = y ^ 6 := by rw [hy, ← Real.exp_natCast_mul]; push_cast; ring_nf
  have hsq : √(999 / 1000 * Real.exp L) = √(999 / 1000) * y ^ 3 := by
    rw [e1, Real.sqrt_mul (by norm_num), show y ^ 6 = (y ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hs999 : (999 / 1000 : ℝ) ≤ √(999 / 1000) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hPlo' : 47 / 4000 * (201 / 1000 * Real.exp (L / 3)) = 47 / 4000 * (201 / 1000) * y ^ 2 := by
    rw [e3]; ring
  calc Fd ≤ 75 / √(999 / 1000 * Real.exp L) * (Real.exp (L / 3) * (201 / 1000)) ^ 2 := hFd
    _ = 75 * (201 / 1000) ^ 2 * y / √(999 / 1000) := by
        rw [hsq, e3]; field_simp
    _ ≤ 75 * (201 / 1000) ^ 2 * y / (999 / 1000) := by gcongr
    _ ≤ 47 / 4000 * (201 / 1000 * Real.exp (L / 3)) * (1 / 10 ^ 15) := by
        rw [hPlo', div_le_iff₀ (by norm_num)]
        have : (75 * (201 / 1000) ^ 2 : ℝ) ≤ 47 / 4000 * (201 / 1000) * (1 / 10 ^ 15) *
            (999 / 1000) * (27182818283 / 10 ^ 10 : ℝ) ^ 50 := by norm_num
        nlinarith
    _ ≤ P * (1 / 10 ^ 15) := by gcongr

theorem ratio_final {L P Cγ Tlo Thi Klo Khi Mlo Mhi D Fd : ℝ} (hL : 30392 / 100 ≤ L)
    (hPlo : 47 / 4000 * (201 / 1000 * Real.exp (L / 3)) ≤ P)
    (_hPX : P ≤ 574 / 1000 * Real.exp (L / 2) * L)
    (hCγ1 : 1 ≤ Cγ) (hCγ : Cγ ≤ 17952 / 10000) (_hCγdef : Cγ =
      Real.exp Real.eulerMascheroniConstant)
    (hTlo : 0 ≤ Tlo) (hThi : 0 ≤ Thi)
    (hGS1 : kap1 * (ed 0 * L - K1c) * Tlo + kap1 * (ed 7 * L - K1c) * Thi ≤ P)
    (hKlo0 : 0 ≤ Klo) (hKlo : Klo ≤ Tlo / Real.exp (ed 0 * L))
    (hKhi0 : 0 ≤ Khi) (hKhi : Khi ≤ Thi / Real.exp (ed 7 * L))
    (hMlo0 : 0 ≤ Mlo) (hMlo : Mlo ≤ 7 * (P * Real.exp ((1 / 2 - 427 / 1000) * L) + 1))
    (hMhi0 : 0 ≤ Mhi) (hMhi : Mhi ≤ 14 * (P * Real.exp ((1 / 2 - 295 / 1000) * L) + 1))
    (hD : D ≤ √(Cγ * L * Real.exp (-(ed 0 * L))) * (Tlo + Thi) +
      √(Cγ * L * Real.exp (-(129 / 1000 * L))) * (Tlo + Thi + 21))
    (hFd : Fd ≤ 75 / √(999 / 1000 * Real.exp L) * (Real.exp (L / 3) * (201 / 1000)) ^ 2) :
    3 * (Tlo + Thi) + 2 * (√3 *
      (phiG P ((ed 0 - 22 / 1000) * L) Tlo Klo Mlo (Real.exp (1 + Real.eulerMascheroniConstant)) +
        phiG P ((ed 7 - 22 / 1000) * L) Thi Khi Mhi
          (Real.exp (1 + Real.eulerMascheroniConstant)))) + D + Fd < P := by
  have hPlo0 : 0 < 47 / 4000 * (201 / 1000 * Real.exp (L / 3)) := by positivity
  have hP0 : 0 < P := lt_of_lt_of_le hPlo0 hPlo
  have hP1 : 1 ≤ P := by
    have := (num_Plo hL).2
    linarith
  have hCγ0 : 0 ≤ Cγ := by linarith
  obtain ⟨hq10, hq20, hq12, hulo0, huhi0⟩ := rf_q hL
  have hq1pos : 0 < kap1 * (ed 0 * L - K1c) := lt_of_lt_of_le (by norm_num) hq10
  have hq2pos : 0 < kap1 * (ed 7 * L - K1c) := lt_of_lt_of_le (by norm_num) hq20
  have hTlo' : kap1 * (ed 0 * L - K1c) * Tlo ≤ P := by
    have := mul_nonneg hq2pos.le hThi; linarith
  have hThi' : kap1 * (ed 7 * L - K1c) * Thi ≤ P := by
    have := mul_nonneg hq1pos.le hTlo; linarith
  have hTt : Tlo + Thi ≤ P / (12746139099837 / 2500000000000) := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_right hq10 hTlo
    have h2 := mul_le_mul_of_nonneg_right (hq10.trans hq12) hThi
    linarith
  have hTr : 3 * (Tlo + Thi) ≤ P * (1176827 / 2000000) := by
    have h3 : 3 * (P / (12746139099837 / 2500000000000)) ≤ P * (1176827 / 2000000) := by
      rw [show 3 * (P / (12746139099837 / 2500000000000)) =
        P * (3 / (12746139099837 / 2500000000000)) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hP0.le
    linarith
  have hm := rf_main hL hP0 hTlo hThi hGS1
  have hulop : 0 < (ed 0 - 22 / 1000) * L := lt_of_lt_of_le (by norm_num) hulo0
  have huhip : 0 < (ed 7 - 22 / 1000) * L := lt_of_lt_of_le (by norm_num) huhi0
  have htlo := tail_abs (E1 := Real.exp (1 + Real.eulerMascheroniConstant)) (J := 7)
    (em := Real.exp ((1 / 2 - 427 / 1000) * L)) hPlo0 hPlo (Real.exp_pos _).le hq1pos
    (Real.exp_pos (ed 0 * L)) hTlo hTlo' hKlo0 hKlo hulop hMlo0 hMlo (by norm_num)
    (Real.exp_pos _).le
  have hthi := tail_abs (E1 := Real.exp (1 + Real.eulerMascheroniConstant)) (J := 14)
    (em := Real.exp ((1 / 2 - 295 / 1000) * L)) hPlo0 hPlo (Real.exp_pos _).le hq2pos
    (Real.exp_pos (ed 7 * L)) hThi hThi' hKhi0 hKhi huhip hMhi0 hMhi (by norm_num)
    (Real.exp_pos _).le
  have hWlo := mul_le_mul_of_nonneg_left (rf_Wlo hL hq10) hP0.le
  have hWhi := mul_le_mul_of_nonneg_left (rf_Whi hL hq20) hP0.le
  have hDr := rf_D hL hP1 hCγ0 hCγ (T := Tlo + Thi) (by linarith) hTt (by
    simpa [add_assoc] using hD)
  have hFr := rf_Fd hL hPlo hFd
  have hφ : phiG P ((ed 0 - 22 / 1000) * L) Tlo Klo Mlo
        (Real.exp (1 + Real.eulerMascheroniConstant)) +
      phiG P ((ed 7 - 22 / 1000) * L) Thi Khi Mhi
        (Real.exp (1 + Real.eulerMascheroniConstant)) ≤
      P * (441377 / 5000000 + 2091781 / 250000000 + 1601251 / 250000000) := by
    unfold phiG
    linarith only [htlo, hthi, hWlo, hWhi, hm]
  have hs3 : √3 ≤ 17320509 / 10000000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 := mul_le_mul_of_nonneg_left hφ (Real.sqrt_nonneg 3)
  have h2 : √3 * (P * (441377 / 5000000 + 2091781 / 250000000 + 1601251 / 250000000)) ≤
      17320509 / 10000000 * (P * (441377 / 5000000 + 2091781 / 250000000 + 1601251 / 250000000)) :=
    mul_le_mul_of_nonneg_right hs3 (by positivity)
  have hfinal : P * (1176827 / 2000000 + 2 * (17320509 / 10000000) *
      (441377 / 5000000 + 2091781 / 250000000 + 1601251 / 250000000) +
      318559 / 200000000000 + 1 / 10 ^ 15) < P * 1 :=
    mul_lt_mul_of_pos_left (by norm_num) hP0
  linarith only [hTr, h1, h2, hDr, hFr, hfinal]

end Ratio




/-! ### Pieces of the core argument -/

section CorePieces

open QualAssembly

variable {n : ℕ}

/-- The split parameter `ε_s` of band `s`. -/
@[expose] noncomputable def epsF (L : ℝ) (T : ℕ → ℝ) (ρ : Fin 21 → ℝ) (s : Fin 21) : ℝ :=
  if (s : ℕ) < 10 then √(√(ρ s)) else
    if T s = 0 then 1 / 2 else √(ρ s * √(T s / Real.exp (ed (s + 1) * L)))

theorem eps_facts {L Cγ : ℝ} (hL : 30392 / 100 ≤ L) (hCγ0 : 0 < Cγ) (hCγ : Cγ ≤ 17952 / 10000)
    (T : ℕ → ℝ) (hT0 : ∀ s, 0 ≤ T s) (ρ : Fin 21 → ℝ) (hρ0 : ∀ s, 0 < ρ s)
    (hρlt : ∀ s, ρ s < 1) (hρle : ∀ s : Fin 21, ρ s ≤ Cγ * L * Real.exp (-(ed s * L)))
    (hTs : ∀ s : Fin 21, T s ≤ 574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c)))
    (hk2 : 0 < kap2 * (ed 0 * L - K2c))
    (s : Fin 21) : 0 < epsF L T ρ s ∧ epsF L T ρ s < 1 := by
  have hL0 : 0 < L := by linarith
  unfold epsF
  by_cases hs : (s : ℕ) < 10
  · simp only [hs, ↓reduceIte]
    refine ⟨Real.sqrt_pos.2 (Real.sqrt_pos.2 (hρ0 s)), ?_⟩
    rw [Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos, one_pow]
    exact hρlt s
  · simp only [hs, ↓reduceIte]
    by_cases hTz : T s = 0
    · simp only [hTz, ↓reduceIte]; norm_num
    · simp only [hTz, ↓reduceIte]
      have hTpos : 0 < T s := lt_of_le_of_ne (hT0 s) (Ne.symm hTz)
      have hU0 : 0 < Real.exp (ed (s + 1) * L) := Real.exp_pos _
      have hx0 : 0 < ρ s * √(T s / Real.exp (ed (s + 1) * L)) :=
        mul_pos (hρ0 s) (Real.sqrt_pos.2 (div_pos hTpos hU0))
      refine ⟨Real.sqrt_pos.2 hx0, ?_⟩
      rw [Real.sqrt_lt' one_pos, one_pow]
      have hsq : (ρ s * √(T s / Real.exp (ed (s + 1) * L))) ^ 2 =
          ρ s ^ 2 * (T s * Real.exp (-(ed (s + 1) * L))) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hTpos.le hU0.le), Real.exp_neg, div_eq_mul_inv]
      have hes : 786 / 1000 ≤ 2 * ed s + ed (s + 1) := by
        have h1 : ed 10 ≤ ed s := ed_mono (by omega)
        have h2 : ed 10 ≤ ed (s + 1) := ed_mono (by omega)
        have : ed 10 = 2620 / 10000 := by norm_num [ed, edgeN]
        linarith
      have hρs : ρ s ^ 2 ≤ (Cγ * L) ^ 2 * Real.exp (-(ed s * L)) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (hρ0 s).le (hρle s) 2
      have hexp : Real.exp (-(ed s * L)) ^ 2 * Real.exp (-(ed (s + 1) * L)) ≤
          Real.exp (-(786 / 1000 * L)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith
      have hlt1 := num_epsB hL hCγ0.le hCγ
      have hmain : (ρ s * √(T s / Real.exp (ed (s + 1) * L))) ^ 2 ≤ (Cγ * L) ^ 2 *
          (574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c))) *
          Real.exp (-(786 / 1000 * L)) := by
        rw [hsq]
        calc ρ s ^ 2 * (T s * Real.exp (-(ed (s + 1) * L)))
            ≤ ((Cγ * L) ^ 2 * Real.exp (-(ed s * L)) ^ 2) *
              ((574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c))) *
                Real.exp (-(ed (s + 1) * L))) :=
              mul_le_mul hρs (mul_le_mul_of_nonneg_right (hTs s) (Real.exp_pos _).le)
                (mul_nonneg (hT0 s) (Real.exp_pos _).le) (by positivity)
          _ = (Cγ * L) ^ 2 * (574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c))) *
              (Real.exp (-(ed s * L)) ^ 2 * Real.exp (-(ed (s + 1) * L))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
      have h0 : 0 ≤ ρ s * √(T s / Real.exp (ed (s + 1) * L)) := hx0.le
      nlinarith

theorem bulk_final {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    {L : ℝ} (hL : 30392 / 100 ≤ L)
    (hPX : Real.log A.permanent.re ≤ 574 / 1000 * Real.exp (L / 2) * L)
    (hk2 : 0 < kap2 * (ed 0 * L - K2c)) (hk1b : 0 < kap1 * (ed 0 / 2 * L - K1c))
    (hTtot : kap2 * (ed 0 * L - K2c) *
      ∑ j, cut (Real.exp (ed 0 * L)) (hA.isHermitian.eigenvalues j) ≤ Real.log A.permanent.re) :
    ∑ j, (hA.isHermitian.eigenvalues j - cut (Real.exp (ed 0 * L)) (hA.isHermitian.eigenvalues j) -
      1) ^ 2 ≤ (Real.exp (L / 3) * sbulk) ^ 2 := by
  set ev := hA.isHermitian.eigenvalues with hevdef
  set P := Real.log A.permanent.re with hPdef
  have hev0 : ∀ j, 0 ≤ ev j := fun j => hA.eigenvalues_nonneg j
  have hL0 : 0 < L := by linarith
  have hkap1 : (0 : ℝ) ≤ kap1 := by norm_num [kap1]
  set ah := Real.exp (ed 0 / 2 * L) with hah_def
  set a0 := Real.exp (ed 0 * L) with ha0_def
  have ha0 : 0 < a0 := Real.exp_pos _
  have he0 : ed 0 = 1180 / 10000 := by norm_num [ed, edgeN]
  have h8 : 8 ≤ ah := by
    have : (8 : ℝ) ≤ (27182818283 / 10 ^ 10 : ℝ) ^ 3 := by norm_num
    refine this.trans (exp_ge_pow 3 ?_)
    rw [he0]; push_cast; linarith
  have hah : ah ≤ a0 := Real.exp_le_exp.2 (by rw [he0]; linarith)
  have hb := bulk_eig_bound hA hdiag h8 hah
  have hGSb : kap1 * (ed 0 / 2 * L - K1c) * ∑ j, cut ah (ev j) ≤ P := by
    refine le_trans ?_ (gs10 hA hdiag hL (c := ed 0 / 2) (by rw [he0]; norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hx : ah < ev j
    · have hc : cut ah (ev j) = ev j := by simp [cut, hx]
      rw [hc]
      have hlog : ed 0 / 2 * L ≤ Real.log (ev j) := by
        rw [Real.le_log_iff_exp_le (lt_trans (Real.exp_pos _) hx)]; exact hx.le
      have : kap1 * (ed 0 / 2 * L - K1c) ≤ kap1 * (Real.log (ev j) - K1c) :=
        mul_le_mul_of_nonneg_left (by linarith) hkap1
      exact mul_le_mul_of_nonneg_right this (hev0 j)
    · rw [cut_eq_zero (not_lt.1 hx)]; simp
  have hdiff : ∑ j, (cut ah (ev j) - cut a0 (ev j)) ≤ ∑ j, cut ah (ev j) :=
    Finset.sum_le_sum fun j _ => by linarith [cut_nonneg (t := a0) (hev0 j)]
  have hcah : ∑ j, cut ah (ev j) ≤ P / (kap1 * (ed 0 / 2 * L - K1c)) := by
    rw [le_div_iff₀ hk1b]; linarith
  have hca0 : (∑ j, cut a0 (ev j)) / a0 ≤ P / (a0 * (kap2 * (ed 0 * L - K2c))) := by
    rw [div_le_div_iff₀ ha0 (by positivity)]
    have : (∑ j, cut a0 (ev j)) * (kap2 * (ed 0 * L - K2c)) ≤ P := by linarith
    nlinarith
  have hlog0 : 0 < Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) := Real.log_pos (by norm_num)
  have hP0 : 0 ≤ P := by
    have := one_le_permanent_of_corr hA hdiag
    exact Real.log_nonneg this
  calc ∑ j, (ev j - cut a0 (ev j) - 1) ^ 2
      ≤ (1 + (8 - 1) ^ 2) / (19 / 500 : ℝ) * P +
        2 * ah * (12 * P / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) +
        a0 * ∑ j, (cut ah (ev j) - cut a0 (ev j)) + (∑ j, cut a0 (ev j)) / a0 := hb
    _ ≤ (1 + (8 - 1) ^ 2) / (19 / 500 : ℝ) * P +
        2 * ah * (12 * P / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) +
        a0 * (P / (kap1 * (ed 0 / 2 * L - K1c))) + P / (a0 * (kap2 * (ed 0 * L - K2c))) := by
        gcongr
        exact hdiff.trans hcah
    _ = P * ((1 + (8 - 1) ^ 2) / (19 / 500 : ℝ) +
        2 * ah * (12 / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) +
        a0 / (kap1 * (ed 0 / 2 * L - K1c)) + 1 / (a0 * (kap2 * (ed 0 * L - K2c)))) := by
        field_simp
    _ ≤ 574 / 1000 * Real.exp (L / 2) * L * ((1 + (8 - 1) ^ 2) / (19 / 500 : ℝ) +
        2 * ah * (12 / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) +
        a0 / (kap1 * (ed 0 / 2 * L - K1c)) + 1 / (a0 * (kap2 * (ed 0 * L - K2c)))) := by
        refine mul_le_mul_of_nonneg_right hPX ?_
        positivity
    _ ≤ _ := num_bulk hL

theorem k_final {k r : ℕ} {L Ttot : ℝ} (hL : 30392 / 100 ≤ L) (hexpL : Real.exp L = n)
    (hkR : (k : ℝ) ≤ Ttot / Real.exp (ed 0 * L))
    (hTtotX : Ttot ≤ 574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c)))
    (hrow : (r : ℝ) ≤ 1019 / 250 * Real.exp (L / 2)) : k * r ≤ n / 1000 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hk3 : Ttot / Real.exp (ed 0 * L) ≤
      574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c)) / Real.exp (ed 0 * L) :=
    div_le_div_of_nonneg_right hTtotX (Real.exp_pos _).le
  have hnum := num_k hL
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have : (k : ℝ) * r * 1000 ≤ (n : ℝ) := by
    rw [← hexpL]
    calc (k : ℝ) * r * 1000 = 1000 * (r : ℝ) * k := by ring
      _ ≤ 1000 * (1019 / 250 * Real.exp (L / 2)) *
          (574 / 1000 * Real.exp (L / 2) * L / (kap2 * (ed 0 * L - K2c)) /
            Real.exp (ed 0 * L)) := by
          gcongr
          exact hkR.trans hk3
      _ ≤ _ := by linarith
  exact_mod_cast this

theorem u_le_L (g : ℕ) {L : ℝ} (hL : 0 ≤ L) : (ed g - 22 / 1000) * L ≤ L := by
  have h1 : edgeN g ≤ 5250 := by
    unfold edgeN; split <;> norm_num
  have h2 : (edgeN g : ℝ) ≤ 5250 := by exact_mod_cast h1
  have h3 : ed g - 22 / 1000 ≤ 1 := by unfold ed; linarith
  nlinarith

/-- The low group of bands `1–7`. -/
@[expose] def Glo : Finset (Fin 21) := Finset.univ.filter fun s => (s : ℕ) < 7
/-- The high group of bands `8–21`. -/
@[expose] def Ghi : Finset (Fin 21) := Finset.univ.filter fun s => ¬ (s : ℕ) < 7

theorem group_facts {L P : ℝ} (hL : 30392 / 100 ≤ L) (T : ℕ → ℝ) (hT0 : ∀ s, 0 ≤ T s)
    (M : Fin 21 → ℕ)
    (hMle : ∀ s : Fin 21, (M s : ℝ) ≤ P * Real.exp ((1 / 2 - muB s) * L) + 1)
    (hGS1 : ∑ s : Fin 21, kap1 * (ed s * L - K1c) * T s ≤ P) :
    kap1 * (ed 0 * L - K1c) * ∑ s ∈ Glo, T s + kap1 * (ed 7 * L - K1c) * ∑ s ∈ Ghi, T s ≤ P ∧
    ∑ s ∈ Glo, T s / Real.exp (ed s * L) ≤ (∑ s ∈ Glo, T s) / Real.exp (ed 0 * L) ∧
    ∑ s ∈ Ghi, T s / Real.exp (ed s * L) ≤ (∑ s ∈ Ghi, T s) / Real.exp (ed 7 * L) ∧
    ∑ s ∈ Glo, (M s : ℝ) ≤ 7 * (P * Real.exp ((1 / 2 - 427 / 1000) * L) + 1) ∧
    ∑ s ∈ Ghi, (M s : ℝ) ≤ 14 * (P * Real.exp ((1 / 2 - 295 / 1000) * L) + 1) := by
  have hL0 : 0 < L := by linarith
  have hkap1 : (0 : ℝ) ≤ kap1 := by norm_num [kap1]
  have hlo : ∀ s ∈ Glo, (s : ℕ) < 7 := fun s hs => (Finset.mem_filter.1 hs).2
  have hhi : ∀ s ∈ Ghi, 7 ≤ (s : ℕ) := fun s hs => by
    have := (Finset.mem_filter.1 hs).2; omega
  have hsplit : ∑ s : Fin 21, kap1 * (ed s * L - K1c) * T s =
      ∑ s ∈ Glo, kap1 * (ed s * L - K1c) * T s + ∑ s ∈ Ghi, kap1 * (ed s * L - K1c) * T s :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (hsplit ▸ hGS1)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun s hs => ?_) (Finset.sum_le_sum fun s hs => ?_)
    · have : ed 0 * L ≤ ed s * L := mul_le_mul_of_nonneg_right (ed_mono (Nat.zero_le _)) hL0.le
      have h2 : kap1 * (ed 0 * L - K1c) ≤ kap1 * (ed s * L - K1c) :=
        mul_le_mul_of_nonneg_left (by linarith) hkap1
      exact mul_le_mul_of_nonneg_right h2 (hT0 s)
    · have : ed 7 * L ≤ ed s * L := mul_le_mul_of_nonneg_right (ed_mono (hhi s hs)) hL0.le
      have h2 : kap1 * (ed 7 * L - K1c) ≤ kap1 * (ed s * L - K1c) :=
        mul_le_mul_of_nonneg_left (by linarith) hkap1
      exact mul_le_mul_of_nonneg_right h2 (hT0 s)
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun s _ => div_le_div_of_nonneg_left (hT0 s) (Real.exp_pos _)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (ed_mono (Nat.zero_le _)) hL0.le))
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun s hs => div_le_div_of_nonneg_left (hT0 s) (Real.exp_pos _)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (ed_mono (hhi s hs)) hL0.le))
  · have hc : Glo.card = 7 := by decide
    calc ∑ s ∈ Glo, (M s : ℝ) ≤ ∑ _s ∈ Glo, (P * Real.exp ((1 / 2 - 427 / 1000) * L) + 1) := by
          refine Finset.sum_le_sum fun s hs => (hMle s).trans (le_of_eq ?_)
          simp [muB, hlo s hs]
      _ = 7 * (P * Real.exp ((1 / 2 - 427 / 1000) * L) + 1) := by
          rw [Finset.sum_const, hc]; simp; ring
  · have hc : Ghi.card = 14 := by decide
    calc ∑ s ∈ Ghi, (M s : ℝ) ≤ ∑ _s ∈ Ghi, (P * Real.exp ((1 / 2 - 295 / 1000) * L) + 1) := by
          refine Finset.sum_le_sum fun s hs => (hMle s).trans (le_of_eq ?_)
          have : ¬ (s : ℕ) < 7 := by have := hhi s hs; omega
          simp [muB, this]
      _ = 14 * (P * Real.exp ((1 / 2 - 295 / 1000) * L) + 1) := by
          rw [Finset.sum_const, hc]; simp; ring

theorem sqrt_final {A U : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (hU' : Uᴴ * U = 1) {a : ℕ → ℝ} (ha0 : 0 < a 0) (hmono : Monotone a)
    {ev : Fin n → ℝ} (hev0 : ∀ j, 0 ≤ ev j) (hAspec : A = specMat U ev)
    (H : Fin 21 → Finset (Fin n)) (ε : Fin 21 → ℝ) (hε0 : ∀ s, 0 < ε s) (hε1 : ∀ s, ε s < 1)
    (M : Fin 21 → ℕ) (hHM : ∀ s, (H s).card ≤ M s) (hn : 0 < n)
    (hP : 0 < Real.log A.permanent.re) {ulo uhi : ℝ} (hulo : 6 < ulo)
    (huloP : ulo ≤ Real.log A.permanent.re) (huhi : 6 < uhi)
    (huhiP : uhi ≤ Real.log A.permanent.re) :
    ∑ i, √(3 * (qtotMat U a ev H ε Finset.univ i i).re) ≤
      √3 * (phiG (Real.log A.permanent.re) ulo (∑ s ∈ Glo, bandT a ev s)
          (∑ s ∈ Glo, bandT a ev s / a s) (∑ s ∈ Glo, (M s : ℝ))
          (Real.exp (1 + Real.eulerMascheroniConstant)) +
        phiG (Real.log A.permanent.re) uhi (∑ s ∈ Ghi, bandT a ev s)
          (∑ s ∈ Ghi, bandT a ev s / a s) (∑ s ∈ Ghi, (M s : ℝ))
          (Real.exp (1 + Real.eulerMascheroniConstant))) := by
  classical
  have hQb := fun (s : ℕ) => bandMat_psd U ha0.le hmono hev0 s
  have hq0 : ∀ (G : Finset (Fin 21)) i, 0 ≤ (qtotMat U a ev H ε G i i).re := by
    intro G i
    rw [qtot_diag_re U ha0.le hmono hev0]
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs
    · exact mul_nonneg (by linarith [hε1 s]) (diag_re_nonneg (hQb s) i)
    · exact le_rfl
  have hsplit : ∀ i, (qtotMat U a ev H ε Finset.univ i i).re =
      (qtotMat U a ev H ε Glo i i).re + (qtotMat U a ev H ε Ghi i i).re := by
    intro i
    simp only [qtotMat, Matrix.sum_apply, Complex.re_sum]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlo := band_sqrt hA hdiag hU' ha0 hmono hev0 hAspec H ε hε0 hε1 M hHM hn hP Glo hulo huloP
  have hhi := band_sqrt hA hdiag hU' ha0 hmono hev0 hAspec H ε hε0 hε1 M hHM hn hP Ghi huhi huhiP
  calc ∑ i, √(3 * (qtotMat U a ev H ε Finset.univ i i).re)
      = √3 * ∑ i, √((qtotMat U a ev H ε Finset.univ i i).re) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Real.sqrt_mul (by norm_num) _
    _ ≤ √3 * ∑ i, (√((qtotMat U a ev H ε Glo i i).re) + √((qtotMat U a ev H ε Ghi i i).re)) := by
        gcongr with i
        rw [hsplit]
        exact sqrt_add_le' (hq0 _ i) (hq0 _ i)
    _ = √3 * (∑ i, √((qtotMat U a ev H ε Glo i i).re) +
          ∑ i, √((qtotMat U a ev H ε Ghi i i).re)) := by rw [Finset.sum_add_distrib]
    _ ≤ _ := by
        gcongr
        · exact hlo
        · exact hhi

end CorePieces


/-! ### The core contradiction -/

section Core

open QualAssembly

variable {n : ℕ}

/-- Step 1: the Frobenius window `P ≥ (47/4000)(0.201) n^{1/3}`. -/
theorem step1_P (hn : 10 ^ 132 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i : Fin n, A i i = 1) (p : Nat.Partition n)
    (hcol : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ √(n : ℝ))
    (hrowW : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * √(n : ℝ))
    (hlt : A.permanent.re < (normImmanant p A).re) :
    47 / 4000 * (201 / 1000 * Real.exp (Real.log n / 3)) ≤ Real.log A.permanent.re := by
  have hn20 : 10 ^ 20 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hL : (30392 / 100 : ℝ) ≤ Real.log n := log_ge_of_ge hn
  have hsqrtn : √(n : ℝ) = Real.exp (Real.log n / 2) := by rw [Real.exp_half, Real.exp_log hnR]
  have hcbrt : (n : ℝ) ^ ((1 : ℝ) / 3) = Real.exp (Real.log n / 3) := by
    rw [Real.rpow_def_of_pos hnR]; ring_nf
  have hper1 : 1 ≤ A.permanent.re := one_le_permanent_of_corr hA hdiag
  have hexpP : Real.exp (Real.log A.permanent.re) = A.permanent.re := Real.exp_log (by linarith)
  obtain ⟨n1, n2, n3⟩ := num_step1 hL
  have hF0 : 0 ≤ frobNorm (A - 1) := Real.sqrt_nonneg _
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  refine step1_real (s := √(n : ℝ)) (cd := 75) hF0 hs n1 (by rw [hsqrtn]; exact n2)
    (by rw [hsqrtn]; exact n3) (log_permanent_ge_frobNorm hA hdiag) fun hFB => ?_
  have h := derangement_bound_0431 hn20 (N := n) (by nlinarith) le_rfl p hrowW hcol (A - 1)
    (fun i => by simp [hdiag i]) (by rw [hcbrt]; exact hFB)
  rw [add_sub_cancel] at h
  rw [← Real.exp_lt_exp, hexpP]
  exact lt_of_lt_of_le hlt h

private theorem layer_cake_band_data {L P Cγ : ℝ}
    (hL : (30392 / 100 : ℝ) ≤ L) (hexpL : Real.exp L = n) (hP1 : 1 ≤ P)
    (hPX : P ≤ 574 / 1000 * Real.exp (L / 2) * L) (hlogP : 4 ≤ Real.log P)
    (hCγ0 : 0 < Cγ) (hCγ : Cγ ≤ 17952 / 10000) :
    let M : Fin 21 → ℕ := fun s => ⌈P * Real.exp ((1 / 2 - muB s) * L)⌉₊
    let Λ : Fin 21 → ℝ := fun s => Real.log ((n : ℝ) / M s) + 3 + P / M s
    let ρ : Fin 21 → ℝ := fun s => Cγ * Λ s * Real.exp (-(ed s * L))
    (∀ s, (M s : ℝ) ≤ P * Real.exp ((1 / 2 - muB s) * L) + 1) ∧
    (∀ s, P ≤ M s) ∧ (∀ s, 1 ≤ M s) ∧ (∀ s, M s < n) ∧
    (∀ s, 0 < Λ s) ∧
    (∀ s, Λ s ≤ muB s * L + Real.log (574 / 1000 * Real.exp (L / 2) * L / P)) ∧
    (∀ s, Λ s ≤ L) ∧ (∀ s, 0 < ρ s) ∧
    (∀ s, ρ s ≤ Cγ * L * Real.exp (-(ed s * L))) ∧ (∀ s, ρ s < 1) := by
  intro M Λ ρ
  have hnR : (0 : ℝ) < n := hexpL ▸ Real.exp_pos _
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < L := by linarith
  have hLdef : L = Real.log n := by rw [← hexpL, Real.log_exp]
  -- heavy-set sizes
  have hMx : ∀ s : Fin 21, 0 ≤ (1 / 2 - muB s) * L := fun s =>
    mul_nonneg (by linarith [muB_le s]) hL0.le
  have hMge : ∀ s : Fin 21, P * Real.exp ((1 / 2 - muB s) * L) ≤ M s := fun s => Nat.le_ceil _
  have hMle : ∀ s : Fin 21, (M s : ℝ) ≤ P * Real.exp ((1 / 2 - muB s) * L) + 1 := fun s =>
    (Nat.ceil_lt_add_one (by positivity)).le
  have hPM : ∀ s : Fin 21, P ≤ M s := fun s =>
    le_trans (le_mul_of_one_le_right hP0.le (Real.one_le_exp (hMx s))) (hMge s)
  have hM1 : ∀ s : Fin 21, 1 ≤ M s := fun s => by
    have : (1 : ℝ) ≤ M s := le_trans hP1 (hPM s)
    exact_mod_cast this
  have hMn : ∀ s : Fin 21, M s < n := fun s => by
    have h2 := num_Mn hL (m := 1 / 2 - muB s) (by linarith [muB_ge s])
    have h3 : P * Real.exp ((1 / 2 - muB s) * L) ≤
        574 / 1000 * Real.exp (L / 2) * L * Real.exp ((1 / 2 - muB s) * L) :=
      mul_le_mul_of_nonneg_right hPX (Real.exp_pos _).le
    have : (M s : ℝ) < n := by rw [← hexpL]; linarith [hMle s]
    exact_mod_cast this
  -- the layer-cake factors
  have hΛfacts : ∀ s : Fin 21, 0 < Λ s ∧ Λ s ≤ L - Real.log P - (1 / 2 - muB s) * L + 4 := by
    intro s
    have hMpos : (0 : ℝ) < M s := lt_of_lt_of_le hP0 (hPM s)
    have hMnR : (M s : ℝ) ≤ n := by exact_mod_cast (hMn s).le
    have hPMr : P / M s ≤ 1 := (div_le_one hMpos).2 (hPM s)
    have hPM0 : 0 ≤ P / M s := div_nonneg hP0.le hMpos.le
    constructor
    · have : 0 ≤ Real.log ((n : ℝ) / M s) :=
        Real.log_nonneg ((one_le_div hMpos).2 hMnR)
      change 0 < Real.log ((n : ℝ) / M s) + 3 + P / M s
      linarith
    · change Real.log ((n : ℝ) / M s) + 3 + P / M s ≤ L - Real.log P - (1 / 2 - muB s) * L + 4
      rw [Real.log_div hnR.ne' hMpos.ne']
      have h1 : Real.log (P * Real.exp ((1 / 2 - muB s) * L)) ≤ Real.log (M s) :=
        Real.log_le_log (by positivity) (hMge s)
      rw [Real.log_mul hP0.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
  have hΛpos : ∀ s, 0 < Λ s := fun s => (hΛfacts s).1
  have hΛtrick : ∀ s : Fin 21,
      Λ s ≤ muB s * L + Real.log (574 / 1000 * Real.exp (L / 2) * L / P) := by
    intro s
    have h := (hΛfacts s).2
    have hl : Real.log (574 / 1000 * Real.exp (L / 2) * L / P) =
        Real.log (574 / 1000 * L) + L / 2 - Real.log P := by
      rw [Real.log_div (by positivity) hP0.ne',
        show 574 / 1000 * Real.exp (L / 2) * L = (574 / 1000 * L) * Real.exp (L / 2) by ring,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have h4 : 4 ≤ Real.log (574 / 1000 * L) := by
      rw [Real.le_log_iff_exp_le (by positivity)]; exact num_CPL hL
    rw [hl]; linarith
  have hΛL : ∀ s, Λ s ≤ L := fun s => by
    have := (hΛfacts s).2
    have := hMx s
    linarith
  -- the factors `ρ_s`
  have hρ0 : ∀ s, 0 < ρ s := fun s => by
    change 0 < Cγ * Λ s * Real.exp (-(ed s * L)); have := hΛpos s; positivity
  have hρle : ∀ s : Fin 21, ρ s ≤ Cγ * L * Real.exp (-(ed s * L)) := fun s => by
    change Cγ * Λ s * Real.exp (-(ed s * L)) ≤ Cγ * L * Real.exp (-(ed s * L))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛL s) hCγ0.le)
      (Real.exp_pos _).le
  have hρlt : ∀ s : Fin 21, ρ s < 1 := fun s => by
    refine lt_of_le_of_lt ((hρle s).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by positivity))) (num_rhoA hL hCγ0.le hCγ)
    have : ed 0 * L ≤ ed s * L := mul_le_mul_of_nonneg_right (ed_mono (Nat.zero_le _)) hL0.le
    linarith
  exact ⟨hMle, hPM, hM1, hMn, hΛpos, hΛtrick, hΛL, hρ0, hρle, hρlt⟩

theorem core (hn : 10 ^ 132 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i : Fin n, A i i = 1) (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n)
    (hrow : ∀ i < (YoungDiagram.ofPartition p).colLen 0,
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i)
    (hWh : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤
      (1019 / 250 : ℝ) * ((YoungDiagram.ofPartition p).colLen 0 : ℝ))
    (hSpike : ∀ (Q : Matrix (Fin n) (Fin n) ℂ), Q.PosSemidef →
      Q.rank * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 1000 →
      (normImmanant p (1 + Q)).re ≤ Real.exp ((3 : ℝ) * Q.trace.re))
    (hlt : A.permanent.re < (normImmanant p A).re) : False := by
  classical
  -- sizes
  have hn20 : 10 ^ 20 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hL : (30392 / 100 : ℝ) ≤ Real.log n := log_ge_of_ge hn
  have hcol : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]; exact_mod_cast hh
  have hrowW : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * √(n : ℝ) :=
    hWh.trans (mul_le_mul_of_nonneg_left hcol (by norm_num))
  have hPlo0 := step1_P hn hA hdiag p hcol hrowW hlt
  have hcap : Real.log A.permanent.re < 574 / 1000 * √(n : ℝ) * Real.log n :=
    permanent_cap_0431 hn A hA hdiag p hh hrow hWh hlt
  have hevb := eigenvalue_le_pow_0431 hn hA hdiag hcap
  set L := Real.log n with hLdef
  have hL0 : 0 < L := by linarith
  have hexpL : Real.exp L = n := Real.exp_log hnR
  have hsqrtn : √(n : ℝ) = Real.exp (L / 2) := by rw [Real.exp_half, hexpL]
  have hcbrt : (n : ℝ) ^ ((1 : ℝ) / 3) = Real.exp (L / 3) := by
    rw [Real.rpow_def_of_pos hnR, ← hLdef]; ring_nf
  set P := Real.log A.permanent.re with hPdef
  have hper1 : 1 ≤ A.permanent.re := one_le_permanent_of_corr hA hdiag
  have hexpP : Real.exp P = A.permanent.re := Real.exp_log (by linarith)
  have key : ∀ X, (normImmanant p A).re ≤ Real.exp X → P < X := fun X hX => by
    rw [← Real.exp_lt_exp, hexpP]; exact lt_of_lt_of_le hlt hX
  have hPX : P ≤ 574 / 1000 * Real.exp (L / 2) * L := by rw [← hsqrtn]; exact hcap.le
  have hPlo : 47 / 4000 * (201 / 1000 * Real.exp (L / 3)) ≤ P := hPlo0
  obtain ⟨hPe4, hPL⟩ := num_Plo hL
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPlo
  have hlogP : 4 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]; exact hPe4.trans hPlo
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    linarith
  -- the spectral decomposition
  set ev := hA.isHermitian.eigenvalues with hevdef
  set U : Matrix (Fin n) (Fin n) ℂ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hUdef
  have hU : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
  have hU' : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at h
  have hAspec : A = specMat U ev := by
    rw [specMat_eq]
    conv_lhs => rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [Matrix.star_eq_conjTranspose]
    rfl
  have hev0 : ∀ j, 0 ≤ ev j := fun j => hA.eigenvalues_nonneg j
  -- thresholds
  set a : ℕ → ℝ := fun s => Real.exp (ed s * L) with ha
  have ha0 : 0 < a 0 := Real.exp_pos _
  have hmono : Monotone a := fun s t hst =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (ed_mono hst) hL0.le)
  have hop : ∀ j, ev j ≤ a 21 := by
    intro j
    have h := hevb j
    rw [Real.rpow_def_of_pos hnR] at h
    refine h.trans (le_of_eq ?_)
    simp only [ha, ed, edgeN]
    congr 1
    ring
  -- Euler's constant
  set Cγ := Real.exp Real.eulerMascheroniConstant with hCγdef
  have hCγ1 : 1 ≤ Cγ :=
    Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hCγ : Cγ ≤ 17952 / 10000 := exp_euler_le
  have hCγ0 : 0 < Cγ := by linarith
  -- band traces and the Good-Set constraints
  set T : ℕ → ℝ := fun s => bandT a ev s with hTdef
  have hT0 : ∀ s, 0 ≤ T s := fun s => bandT_nonneg ha0.le hmono hev0 s
  have hGS2 : ∑ s : Fin 21, kap2 * (ed s * L - K2c) * T s ≤ P := by
    refine le_trans ?_ (gs35 hA hdiag hL (c := ed 0) (by norm_num [ed, edgeN]))
    exact band_weighted_sum ha0 hmono hev0 hop (by norm_num [kap2]) _ fun s => by
      simp [ha, Real.log_exp]
  have hGS1 : ∑ s : Fin 21, kap1 * (ed s * L - K1c) * T s ≤ P := by
    refine le_trans ?_ (gs10 hA hdiag hL (c := ed 0) (by norm_num [ed, edgeN]))
    exact band_weighted_sum ha0 hmono hev0 hop (by norm_num [kap1]) _ fun s => by
      simp [ha, Real.log_exp]
  obtain ⟨hk2, hk1b, hk1⟩ := num_kap_pos hL
  have hkap2 : (0 : ℝ) ≤ kap2 := by norm_num [kap2]
  have hTtot_le : kap2 * (ed 0 * L - K2c) * ∑ s : Fin 21, T s ≤ P := by
    refine le_trans ?_ hGS2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (hT0 s)
    have : ed 0 * L ≤ ed s * L := mul_le_mul_of_nonneg_right (ed_mono (Nat.zero_le _)) hL0.le
    exact mul_le_mul_of_nonneg_left (by linarith) hkap2
  have hTtotX : ∑ s : Fin 21, T s ≤ 574 / 1000 * Real.exp (L / 2) * L /
      (kap2 * (ed 0 * L - K2c)) := by
    rw [le_div_iff₀ hk2]; linarith
  have hTs : ∀ s : Fin 21, T s ≤ 574 / 1000 * Real.exp (L / 2) * L /
      (kap2 * (ed 0 * L - K2c)) := fun s =>
    le_trans (Finset.single_le_sum (f := fun t : Fin 21 => T t) (fun t _ => hT0 t)
      (Finset.mem_univ s)) hTtotX
  set M : Fin 21 → ℕ := fun s => ⌈P * Real.exp ((1 / 2 - muB s) * L)⌉₊ with hMdef
  set Λ : Fin 21 → ℝ := fun s => Real.log ((n : ℝ) / M s) + 3 + P / M s with hΛdef
  set ρ : Fin 21 → ℝ := fun s => Cγ * Λ s * Real.exp (-(ed s * L)) with hρdef
  obtain ⟨hMle, hPM, hM1, hMn, hΛpos, hΛtrick, hΛL, hρ0, hρle, hρlt⟩ :=
    layer_cake_band_data hL hexpL hP1 hPX hlogP hCγ0 hCγ
  have hρ1 : ∀ s : Fin 21, ρ s ≤ 1 := fun s => (hρlt s).le
  -- heavy sets
  have hheavy : ∀ s : Fin 21, ∃ H : Finset (Fin n), H.card ≤ M s ∧
      ∑ i ∈ Hᶜ, (bandMat U a ev s i i).re ≤ ρ s * T s := fun s =>
    exists_band_heavy hA hdiag ha0 hmono hev0 hAspec hP0 s (hM1 s) (hPM s) (hMn s) (by
      have : ρ s * a s = Cγ * Λ s := by
        change Cγ * Λ s * Real.exp (-(ed s * L)) * Real.exp (ed s * L) = Cγ * Λ s
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [this])
  choose H hHM hTL using hheavy
  -- the split
  have hε01 := fun s => eps_facts hL hCγ0 hCγ T hT0 ρ hρ0 hρlt hρle hTs hk2 s
  obtain ⟨hPtot, hdom, hFrob, hDiag, hTr⟩ := band_frame hdiag hU hU' ha0 hmono hev0 hAspec hop H
    (epsF L T ρ) (fun s => (hε01 s).1) (fun s => (hε01 s).2) ρ hTL
  obtain ⟨q, hq⟩ := qtot_gram U ha0.le hmono hev0 H (epsF L T ρ) (fun s => (hε01 s).2)
    Finset.univ
  -- the Frobenius norm
  have hfb := frob_bands hL hP0 hPX hCγ0 hCγ T hT0 Λ ρ (epsF L T ρ) hΛpos hΛtrick
    (fun s => rfl) (fun s => rfl) hGS2
  have hsumT : ∑ s : Fin 21, T s = ∑ j, cut (a 0) (ev j) := by
    simp only [hTdef, bandT]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_bandW, cut_eq_zero (hop j), sub_zero]
  have hbulk := bulk_final hA hdiag hL hPX hk2 hk1b (by rw [← hsumT]; exact hTtot_le)
  have hsb : √(∑ j, (ev j - cut (a 0) (ev j) - 1) ^ 2) ≤ Real.exp (L / 3) * sbulk := by
    rw [Real.sqrt_le_left (by unfold sbulk; positivity)]; exact hbulk
  have hFh := num_Fhat
  have hc1 : (999 / 1000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hBnd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ Real.exp (L / 3) * sbulk →
      y ≤ Real.exp (L / 3) * (11 / 100 + Ksum) →
      √((x + y) ^ 2) ≤ 201 / 1000 * ((999 / 1000 : ℝ) * n) ^ ((1 : ℝ) / 3) ∧
      75 / √((999 / 1000 : ℝ) * n) * (x + y) ^ 2 ≤
        75 / √(999 / 1000 * Real.exp L) * (Real.exp (L / 3) * (201 / 1000)) ^ 2 := by
    intro x y hx hy hxb hyb
    have hE : 0 < Real.exp (L / 3) := Real.exp_pos _
    have hxy : x + y ≤ Real.exp (L / 3) * (201 / 1000 * (999 / 1000 : ℝ) ^ ((1 : ℝ) / 3)) := by
      have := mul_le_mul_of_nonneg_left hFh hE.le
      linarith
    constructor
    · rw [Real.sqrt_sq (by positivity), Real.mul_rpow (by norm_num) hnR.le, hcbrt]
      linarith
    · rw [hexpL]
      have hxy' : x + y ≤ Real.exp (L / 3) * (201 / 1000) := by
        refine hxy.trans (mul_le_mul_of_nonneg_left ?_ hE.le)
        linarith
      gcongr
  -- the rank of the spike
  have hkR : (Fintype.card {x : Fin 21 × Fin n // x.1 ∈ Finset.univ ∧
      bandW a (ev x.2) x.1 ≠ 0} : ℝ) ≤ (∑ s : Fin 21, T s) / Real.exp (ed 0 * L) := by
    refine (card_band_support_le ha0 hmono hev0 (Finset.univ : Finset (Fin 21))).trans ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun s _ =>
      div_le_div_of_nonneg_left (hT0 s) ha0 (hmono (Nat.zero_le _))
  have hrow' : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ 1019 / 250 * Real.exp (L / 2) := by
    rw [← hsqrtn]; exact hrowW
  have hk := k_final hL hexpL hkR hTtotX hrow'
  -- the decoupling
  obtain ⟨hB1, hB2⟩ := hBnd _ _ (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun s _ => Real.sqrt_nonneg _) hsb hfb
  have hdec := decouple_final hn20 hA p hcol hrowW hSpike hPtot hdom q hq hk (sq_nonneg _) hFrob
    hB1
  have hlt2 := key _ hdec
  -- the square-root sums
  have huP : ∀ g : ℕ, (ed g - 22 / 1000) * L ≤ P := fun g =>
    (u_le_L g hL0.le).trans (hPL.trans hPlo)
  obtain ⟨hu1, hu2⟩ := num_u hL
  have hsq := sqrt_final hA hdiag hU' ha0 hmono hev0 hAspec H (epsF L T ρ)
    (fun s => (hε01 s).1) (fun s => (hε01 s).2) M hHM hnpos hP0 hu1 (huP 0) hu2 (huP 7)
  -- the diagonal excess
  have hD := hDiag.trans (diag_sum_bound hL hCγ0 T hT0 Λ ρ (epsF L T ρ) hΛpos hΛL
    (fun s => rfl) (fun s => rfl) (fun s _ => hρ1 s))
  -- the groups
  obtain ⟨g1, g2, g3, g4, g5⟩ := group_facts hL T hT0 M hMle hGS1
  have hsplitT : ∑ s : Fin 21, T s = ∑ s ∈ Glo, T s + ∑ s ∈ Ghi, T s :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hD' : ∑ i, max ((ptotMat U a ev H (epsF L T ρ) i i).re - 1) 0 ≤
      √(Cγ * L * Real.exp (-(ed 0 * L))) * (∑ s ∈ Glo, T s + ∑ s ∈ Ghi, T s) +
      √(Cγ * L * Real.exp (-(129 / 1000 * L))) * (∑ s ∈ Glo, T s + ∑ s ∈ Ghi, T s + 21) := by
    rw [← hsplitT]; exact hD
  have hfin := ratio_final (Tlo := ∑ s ∈ Glo, T s) (Thi := ∑ s ∈ Ghi, T s)
    (Klo := ∑ s ∈ Glo, T s / Real.exp (ed s * L)) (Khi := ∑ s ∈ Ghi, T s / Real.exp (ed s * L))
    (Mlo := ∑ s ∈ Glo, (M s : ℝ)) (Mhi := ∑ s ∈ Ghi, (M s : ℝ)) hL hPlo hPX hCγ1 hCγ rfl
    (Finset.sum_nonneg fun s _ => hT0 s) (Finset.sum_nonneg fun s _ => hT0 s) g1
    (Finset.sum_nonneg fun s _ => div_nonneg (hT0 s) (Real.exp_pos _).le) g2
    (Finset.sum_nonneg fun s _ => div_nonneg (hT0 s) (Real.exp_pos _).le) g3
    (Finset.sum_nonneg fun s _ => Nat.cast_nonneg _) g4
    (Finset.sum_nonneg fun s _ => Nat.cast_nonneg _) g5 hD' hB2
  have hTr' : ∑ i, (qtotMat U a ev H (epsF L T ρ) Finset.univ i i).re ≤
      ∑ s ∈ Glo, T s + ∑ s ∈ Ghi, T s := by
    rw [← hsplitT]; exact hTr
  have hsq' : ∑ i, √(3 * (qtotMat U a ev H (epsF L T ρ) Finset.univ i i).re) ≤
      √3 * (phiG P ((ed 0 - 22 / 1000) * L) (∑ s ∈ Glo, T s)
          (∑ s ∈ Glo, T s / Real.exp (ed s * L)) (∑ s ∈ Glo, (M s : ℝ))
          (Real.exp (1 + Real.eulerMascheroniConstant)) +
        phiG P ((ed 7 - 22 / 1000) * L) (∑ s ∈ Ghi, T s)
          (∑ s ∈ Ghi, T s / Real.exp (ed s * L)) (∑ s ∈ Ghi, (M s : ℝ))
          (Real.exp (1 + Real.eulerMascheroniConstant))) := hsq
  linarith only [hlt2, hTr', hsq', hfin]

end Core

end Cert0431

/-! ### The main theorem -/

/-- **The certified engine at `N₀ = 10^132`**: for every
`n ≥ 10^132`, every `n × n` PSD correlation matrix `A`, and every bounded-box partition `p ⊢ n`
(height `h` with `h² ≤ n`, all of the first `h` rows of length at least `h`, width at most
`(1019/250) h`), given the sharp spike bound `I_p(1 + Q) ≤ exp(3 tr Q)` for PSD `Q` with
`rank Q · p₁ ≤ n/1000`, the immanant is dominated by the permanent: `I_p(A) ≤ per A`. -/
theorem no_boundedBox_violation_10_132 {n : ℕ} (hn : 10 ^ 132 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i : Fin n, A i i = 1)
    (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n)
    (hrow : ∀ i < (YoungDiagram.ofPartition p).colLen 0,
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i)
    (hWh : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤
      (1019 / 250 : ℝ) * ((YoungDiagram.ofPartition p).colLen 0 : ℝ))
    (hSpike : ∀ (Q : Matrix (Fin n) (Fin n) ℂ), Q.PosSemidef →
      Q.rank * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 1000 →
      (normImmanant p (1 + Q)).re ≤ Real.exp ((3 : ℝ) * Q.trace.re)) :
    (normImmanant p A).re ≤ A.permanent.re := by
  by_contra hlt
  exact Cert0431.core hn hA hdiag p hh hrow hWh hSpike (not_le.1 hlt)

end Lieb
