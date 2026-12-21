/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.StripFrequencies

/-!
# Detecting a strip by its phases

The additive discrepancy consists of the scalar incidence error and
the approximation error against the bounded lift. Horizontal integer
multiples contribute exactly one.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α ι κ : Type*} [Fintype α] {B : ℕ} {L : Finset ℕ}
  {h : ℕ → ℝ} {k : ℕ → α → ℤ} {W ℓ : α → ℝ} {a R K Y Δ τ b : ℝ}

/-- A point in a thin strip of the displacement and the lifted torus point.
The coordinate bound holds for the lift used in the incidence. -/
def InStrip (a : ℝ) (ℓ W : α → ℝ) (K τ b Δ : ℝ) : Prop :=
  ∃ v : α → ℝ, (∀ t, |v t| ≤ K) ∧ (∀ t, ∃ m : ℤ, v t + W t * Δ = (m : ℝ)) ∧
    |b + a * Δ - ∑ t, ℓ t * v t| ≤ τ

theorem osc_integer (n : ℤ) : osc (2 * Real.pi) n = 1 := by
  rw [osc, ← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

theorem osc_near_integer {x : ℝ} {n : ℤ} (hx : |x - n| ≤ 1 / 16) :
    1 / 2 ≤ (osc (2 * Real.pi) x).re := by
  have he : osc (2 * Real.pi) x = osc (2 * Real.pi) (x - n) := by
    rw [osc_sub, osc_integer, map_one, mul_one]
  have hu : ‖osc (2 * Real.pi) (x - n) - 1‖ ≤ 1 / 2 := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (x - n) * (2 * Real.pi))).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans (by linarith [Real.pi_lt_four])
  have hr := (Complex.abs_re_le_norm _).trans hu
  rw [sub_re, one_re, abs_le] at hr
  rw [he]
  linarith [hr.1]

theorem Approximations.vector_error (A : Approximations L h k ℓ B R)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B)
    {i : ℕ} (hi : i ∈ L) {v : α → ℝ} (hv : ∀ t, |v t| ≤ K) :
    |∑ t, (h i * ℓ t - (k i t : ℝ)) * v t| ≤ 1 / 32 := by
  have hK₀ : 0 < K := by linarith
  have hB₀ : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  rw [← mul_le_mul_iff_of_pos_left hB₀]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hB₀.le).trans ?_
  rw [mul_sum]
  refine le_trans (b := ∑ _ : α, K) (sum_le_sum fun t _ => ?_) ?_
  · rw [abs_mul, ← mul_assoc]
    exact (mul_le_of_le_one_left (abs_nonneg _) (A.close i hi t)).trans (hv t)
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith

theorem Approximations.phase (A : Approximations L h k ℓ B R)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B)
    (hτ : R * τ ≤ 1 / 32) {i : ℕ} (hi : i ∈ L) (he : InStrip a ℓ W K τ b Δ) :
    1 / 2 ≤ (osc (2 * Real.pi) (h i * b + stripSlope a W h k i * Δ)).re := by
  obtain ⟨v, hv, hm, herr⟩ := he
  choose m hm using hm
  refine osc_near_integer (n := ∑ t, k i t * m t) ?_
  have hid :
      h i * b + stripSlope a W h k i * Δ - ((∑ t, k i t * m t : ℤ) : ℝ) =
      h i * (b + a * Δ - ∑ t, ℓ t * v t) + ∑ t, (h i * ℓ t - (k i t : ℝ)) * v t := by
    simp only [stripSlope, Int.cast_sum, Int.cast_mul, ← hm, mul_add, add_mul, sum_mul,
      mul_sub, sub_mul, mul_sum, sum_add_distrib, sum_sub_distrib, mul_assoc]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hur := mul_le_mul (A.height _ hi) herr (abs_nonneg _) ((abs_nonneg _).trans (A.height _ hi))
  linarith [hur.trans hτ, A.vector_error hK hB hi hv]

/-- Unit phase contributed by the intercept of the strip. -/
def stripMark (h : ℕ → ℝ) (b : ι → ℝ) (i : ℕ) (s : ι) : ℂ :=
  osc (2 * Real.pi) (h i * b s)

theorem stripMark_phase (Y a : ℝ) (W : α → ℝ) (h : ℕ → ℝ) (k : ℕ → α → ℤ)
    (x : ι → ℝ) (y : κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (i : ℕ)
    (e : (ι × ℕ) × (κ × ℕ)) :
    markPhase x y (stripTime Y a W h k) (stripMark h b) (stripMark h c) i e.1 e.2 =
      osc (2 * Real.pi)
        (h i * (b e.1.1 - c e.2.1) + stripSlope a W h k i * displacement Y x y e) := by
  have hu : ∀ z, osc (stripTime Y a W h k i) z =
      osc (2 * Real.pi) (-(Y * stripSlope a W h k i) * z) := by
    intro z
    unfold stripTime osc
    congr 1
    push_cast
    ring
  rw [markPhase, stripMark, stripMark, hu, hu, ← osc_add, ← osc_add, ← osc_sub]
  congr 1
  unfold displacement
  ring

end Chowla.PrimeTwist.Spectrum
