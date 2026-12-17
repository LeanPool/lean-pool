/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdPrecision

/-! # Finite precision schedule for actual fixed-parameter Gaussian oracles
At target precision p, using working precision and support cutoff b=2p eventually
suffices on the true unbounded law. No oracle for table entries or known Gaussian mass. -/

@[expose] public section

namespace C200.Coding.Resource
open Filter Polynomial C200.Entropy.Pulse
open scoped Topology
private theorem poly_decay (P : ℝ[X]) :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * P.eval (n : ℝ)) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [eval_add, mul_add, zero_add] using hp.add hq
  | monomial k
    a =>
    have h :=
      tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num)
    simpa [eval_monomial, mul_assoc, mul_left_comm, mul_comm] using h.const_mul a
/-- If arbitrary-width parameter intervals enclose the fixed u and T>0, using just
precision 2p and the sites from -2p to +2p produces a common-deficit upper bound
at most 2^-p for every sufficiently large p, with total support 4p+1 and
dyadic denominator 2^(2p). The threshold may depend on the fixed parameters. -/
theorem two_precision_schedule {u T : ℝ} (tp : 0 < T) (B : ℕ → Box)
    (valid : ∀ b, (B b).Valid u T ((1 / 2 : ℚ) ^ b)) :
    ∀ᶠ p : ℕ in atTop,
      let b := 2 * p
      0 < (B b).cold ∧
        2 * |u| ≤ b ∧ 8 * T ≤ b ∧ missing (nativeCell (B b) b b) (2 ^ b) ≤ (1 / 2 : ℚ) ^ p :=
  by
  obtain ⟨t, ht0, hT⟩ := exists_rat_btwn tp
  obtain ⟨z, hz0, hz⟩ :=
    exists_rat_btwn (gaussian_partition_pos (by positivity : 0 < 1 / (2 * T)) u)
  obtain ⟨U, hU⟩ := exists_nat_gt (|u| + 1)
  let uq : ℚ := U
  have tt : 0 < t := by exact_mod_cast ht0
  have zz : 0 < z := by exact_mod_cast hz0
  let pow2 := fun n : ℕ => (1 / 2 : ℝ) ^ n
  have decay : Tendsto pow2 atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun p : ℕ => 2 * p) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have ct : ∀ᶠ p : ℕ in atTop, t ≤ (B (2 * p)).cold :=
    by
    filter_upwards [(decay.comp h2).eventually_le_const (sub_pos.mpr hT)] with p hp
    let b := 2 * p
    have V := valid b
    have diff : (((B b).hot : ℝ) - (B b).cold) ≤ pow2 b := by
      simpa only [pow2, Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
        Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr V.dT
    have := V.upper; change pow2 b ≤ T - t at hp
    exact_mod_cast (show (t : ℝ) ≤ (B b).cold by linarith)
  have boxes (b : ℕ) : |(B b).low| ≤ uq ∧ |(B b).high| ≤ uq :=
    by
    have v := valid b
    have small : (1 / 2 : ℚ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have dif := v.dx.trans small
    have dr : ((B b).high : ℝ) - (B b).low ≤ 1 := by exact_mod_cast dif
    have lo := v.lo; have hi := v.hi
    have x : |((B b).low : ℝ)| ≤ (U : ℝ) :=
      abs_le.mpr ⟨by linarith [neg_le_abs u], by linarith [le_abs_self u]⟩
    have y : |((B b).high : ℝ)| ≤ (U : ℝ) :=
      abs_le.mpr ⟨by linarith [neg_le_abs u], by linarith [le_abs_self u]⟩
    exact ⟨by exact_mod_cast x, by exact_mod_cast y⟩
  let V : ℝ[X] := 2 * (X : ℝ[X]) + C (uq : ℝ)
  let W : ℝ[X] := 2 + C (1 / (t : ℝ)) * V + C (1 / (2 * (t : ℝ) * t)) * V ^ 2
  let P : ℝ[X] := (2 + (4 * X + 1) * W) * C (1 / (z : ℝ)) + (4 * X + 1)
  have lim := (poly_decay P).eventually_lt_const zero_lt_one
  have grows : Tendsto (fun p : ℕ => ((2 * p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h2
  filter_upwards [ct, lim, grows.eventually_ge_atTop (2 * |u|),
    grows.eventually_ge_atTop (8 * T)] with p tmp hp cu ct'
  let b := 2 * p
  have b1 := boxes b
  have ht' : 0 < (B b).cold := tt.trans_le tmp
  refine ⟨ht', cu, ct', ?_⟩
  have bound := native_missing b (valid b) tt tmp b1.1 b1.2 zz hz.le cu ct'
  refine bound.trans ?_
  let coef := ((2 + (2 * b + 1 : ℕ) * widthPoly b uq t) / z + (2 * b + 1 : ℕ) : ℚ)
  have peq : (coef : ℝ) = P.eval (p : ℝ) :=
    by
    dsimp [P, W, V, coef, widthPoly, b]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one]
    push_cast
    ring
  have hlim : ((1 / 2 : ℚ) ^ p) * coef ≤ 1 :=
    by
    apply (Rat.cast_le (K := ℝ)).mp
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, peq]
    exact hp.le
  change (1 / 2 : ℚ) ^ (2 * p) * coef ≤ (1 / 2 : ℚ) ^ p
  rw [two_mul, pow_add, mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hlim
end C200.Coding.Resource
