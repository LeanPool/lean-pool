/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeQuadraticGridEnergy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Small pathwise oscillations against realized squared increments -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal MeasureTheory Topology

namespace C201.Levy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → ℝ} {v : ℝ}

/-- Any uniformly bounded nonnegative weight tending to zero almost surely
can be removed from the squared-increment error, on the original probability
and uniformly over deterministic grids with the fixed terminal time. -/
theorem weighted_squareSum_tendsto (hU : Martingale U F P)
    (hQ : Martingale (fun r ω => (U r ω) ^ 2 - v * (r : ℝ)) F P) (h0 : U 0 =ᵐ[P] 0)
    (hv : 0 ≤ v) (t : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ) (tm : ∀ n, Monotone (t n)) {T : ℝ≥0}
    (ht : ∀ n, t n (N n) = T) (g : ℕ → Ω → ℝ) (gm : ∀ n, Measurable (g n))
    (gb : ∀ n ω, g n ω ∈ Set.Icc (0 : ℝ) 1) (gl : ∀ᵐ ω ∂P, Tendsto (g · ω) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, g n ω * squareSum (t n) U (N n) ω ∂P) atTop (𝓝 0) := by
  let A (ω : Ω) := (U T ω) ^ 2
  let J (n : ℕ) := leftSum (t n) U (N n)
  let Q (n : ℕ) := squareSum (t n) U (N n)
  have h2 (r : ℝ≥0) :=
    AppendixB.Path.native_martingale_memLp_two_of_square_compensator (B := fun r _ =>
      v * (r : ℝ)) hU hQ (fun _ => integrable_const _) r
  have AI : Integrable A P := (h2 T).integrable_sq
  have jE (n : ℕ) : MemLp (J n) 2 P ∧ (∫ ω, (J n ω) ^ 2 ∂P) ≤ (v * (T : ℝ)) ^ 2 := by
    simpa only [ht] using leftSum_energy hU hQ h0 hv (t n) (tm n) (N n)
  have qi (n : ℕ) : Integrable (Q n) P :=
    integrable_finsetSum _ fun k _ => ((h2 (t n (k + 1))).sub (h2 (t n k))).integrable_sq
  have q0 n ω : 0 ≤ Q n ω := sum_nonneg fun _ _ => sq_nonneg _
  have gc (n : ℕ) : ∀ᵐ ω ∂P, ‖g n ω‖ ≤ 1 :=
    ae_of_all P fun ω => by
      rw [Real.norm_of_nonneg (gb n ω).1]
      exact (gb n ω).2
  have gi (n : ℕ) : MemLp (g n) 2 P := MemLp.of_bound (gm n).aestronglyMeasurable 1 (gc n)
  have cross (n : ℕ) :
    (∫ ω, g n ω * |J n ω| ∂P) ≤ Real.sqrt (∫ ω, (g n ω) ^ 2 ∂P) * (v * (T : ℝ)) := by
    have H :=
      integral_mul_norm_le_Lp_mul_Lq (μ := P) Real.HolderConjugate.two_two (f := g n) (g :=
        J n) (by simpa using gi n) (by simpa using (jE n).1)
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (gb n _).1] at H
    exact
      H.trans
        (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt (jE n).2).trans_eq (Real.sqrt_sq (mul_nonneg hv T.coe_nonneg)))
          (Real.sqrt_nonneg _))
  have testLimit {b : Ω → ℝ} (bm : Integrable b P) (b0 : ∀ ω, 0 ≤ b ω) :
    Tendsto (fun n => ∫ ω, g n ω * b ω ∂P) atTop (𝓝 0) := by
    have L :=
      tendsto_integral_of_dominated_convergence (μ := P) (F := fun n ω => g n ω * b ω) (f :=
        fun _ => (0 : ℝ)) b (fun n => (gm n).aestronglyMeasurable.mul bm.aestronglyMeasurable)
        bm
        (fun n =>
          ae_of_all P fun ω => by
            rw [norm_mul, Real.norm_of_nonneg (gb n ω).1, Real.norm_of_nonneg (b0 ω)]
            exact mul_le_of_le_one_left (b0 ω) (gb n ω).2)
        (by filter_upwards [gl] with ω h; simpa using h.mul_const (b ω))
    simpa only [integral_zero] using L
  have squareLimit : Tendsto (fun n => ∫ ω, (g n ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have L :=
      tendsto_integral_of_dominated_convergence (μ := P) (F := fun n ω => (g n ω) ^ 2) (f :=
        fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
        (fun n => ((gm n).pow_const 2).aestronglyMeasurable) (integrable_const _)
        (fun n =>
          ae_of_all P fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have he := pow_le_pow_left₀ (gb n ω).1 (gb n ω).2 2
            simpa only [one_pow] using he)
        (by filter_upwards [gl] with ω h; simpa using h.pow 2)
    simpa only [integral_zero] using L
  have upper (n : ℕ) :
    (∫ ω, g n ω * Q n ω ∂P) ≤
      (∫ ω, g n ω * A ω ∂P) + 2 * (Real.sqrt (∫ ω, (g n ω) ^ 2 ∂P) * (v * (T : ℝ))) := by
    have giA := AI.bdd_mul (gm n).aestronglyMeasurable (gc n)
    have giQ := (qi n).bdd_mul (gm n).aestronglyMeasurable (gc n)
    have giJ : Integrable (fun ω => g n ω * |J n ω|) P := (gi n).integrable_mul (jE n).1.norm
    calc
      _ ≤ ∫ ω, g n ω * A ω + 2 * (g n ω * |J n ω|) ∂P :=
        integral_mono giQ (giA.add (giJ.const_mul 2)) fun ω => by
          have h : Q n ω ≤ A ω + 2 * |J n ω| := by
            dsimp only [Q]
            rw [squareSum_eq, ht]
            dsimp only [A, J]
            linarith only [sq_nonneg (U (t n 0) ω), neg_abs_le (leftSum (t n) U (N n) ω)]
          linarith only [mul_le_mul_of_nonneg_left h (gb n ω).1]
      _ = (∫ ω, g n ω * A ω ∂P) + 2 * (∫ ω, g n ω * |J n ω| ∂P) := by
        rw [integral_add giA (giJ.const_mul 2), integral_const_mul]
      _ ≤ _ := by linarith only [cross n]
  refine
    squeeze_zero (fun n => integral_nonneg fun ω => mul_nonneg (gb n ω).1 (q0 n ω)) upper ?_
  simpa only [Real.sqrt_zero, zero_mul, mul_zero, add_zero] using
    (testLimit AI (fun ω => sq_nonneg _)).add
      (((squareLimit.sqrt).mul_const (v * (T : ℝ))).const_mul 2)

end C201.Levy
