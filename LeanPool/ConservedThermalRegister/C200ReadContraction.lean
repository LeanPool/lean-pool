/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200KernelPatch

/-! # Read Contraction -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace C200.Physical.Jump
variable {X I : Type*}

/-- Weighted rows with a general independent clock. -/
theorem bind_eavg (p : PMF I) (F : I → PMF X) (h : X → ℝ≥0∞) :
    eavg (p.bind F) h = eavg p (fun i => eavg (F i) h) :=
  by
  unfold eavg
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]; apply tsum_congr; intro i; apply tsum_congr; intro x; ring

/-- Conditional Jensen for the physical read residual: bounded per-tick errors
are averaged in squared norm, with no total-variation or pointwise mixing premise. -/
theorem mixture_defect (p : PMF I) (F : I → X → PMF X) (q h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1)
    (b : I → ℝ≥0∞)
    (g : ∀ i, eavg q (fun x => rowDefect q (fun x y => F i x y) h x ^ 2) ≤ b i) :
    eavg q (fun x => rowDefect q (fun x => (p.bind (fun i => F i x) : X → ℝ≥0∞)) h x ^ 2) ≤
      eavg p b :=
  by
  let a (i : I) := rowDefect q (fun x y => F i x y) h
  have one (i : I) (x : X) : a i x ≤ 1 :=
    tsub_le_self.trans (eavg_le_one _ _ (F i x).tsum_coe hb)
  have bd (x : X) :
    rowDefect q (fun x => (p.bind (fun i => F i x) : X → ℝ≥0∞)) h x ≤
      eavg p (fun i => a i x) :=
    by
    apply tsub_le_iff_right.mpr
    rw [bind_eavg]
    calc
      _ ≤ eavg p (fun i => eavg q h + a i x) :=
        tsum_le_tsum fun i =>
          mul_le_mul_right
            (by
              simpa [a, rowDefect, add_comm] using
                (show eavg (F i x) h ≤ (eavg (F i x) h - eavg q h) + eavg q h from
                  le_tsub_add))
            _
      _ = _ := by simp [eavg, mul_add, tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, add_comm]
  calc
    _ ≤ eavg q (fun x => eavg p (fun i => a i x ^ 2)) :=
      tsum_le_tsum fun x =>
        mul_le_mul_right
          ((pow_le_pow_left' (bd x) 2).trans (eavg_square _ _ p.tsum_coe (fun i => one i x)))
          _
    _ = eavg p (fun i => eavg q (fun x => a i x ^ 2)) :=
      by
      unfold eavg; simp only [← ENNReal.tsum_mul_left]; rw [tsum_comm]
      apply tsum_congr; intro i; apply tsum_congr; intro x; ring
    _ ≤ _ := tsum_le_tsum fun i => mul_le_mul_right (g i) _

/-- The exact probability-generating function of the untruncated physical
Poisson clock, including rates or moments equal to zero. -/
theorem poisson_geometric (a c : ℝ≥0) :
    eavg (poissonMeasure a).toPMF (fun n => (c : ℝ≥0∞) ^ n) = ee ((a : ℝ) * ((c : ℝ) - 1)) :=
  by
  have hs :=
    (NormedSpace.expSeries_div_hasSum_exp ((a : ℝ) * (c : ℝ))).mul_left (Real.exp (-(a : ℝ)))
  rw [← Real.exp_eq_exp_ℝ] at hs
  have heq :
    Real.exp (-(a : ℝ)) * Real.exp ((a : ℝ) * (c : ℝ)) = Real.exp ((a : ℝ) * ((c : ℝ) - 1)) :=
    by rw [← Real.exp_add]; congr 1; ring
  rw [heq] at hs
  unfold eavg ee
  rw [← hs.tsum_eq]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  apply tsum_congr; intro n
  rw [Measure.toPMF_apply, poissonMeasure_singleton]
  simp only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow c.coe_nonneg]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [mul_pow]; ring

/-- Any uniformized jump chain with geometric squared-test contraction
immediately meets the continuous-time ordered-read residual with the correct
exponential clock rate. There is no finite Poisson cutoff. -/
theorem heat_geometric_defect (K : X → PMF X) (q h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1)
    (rate t c : ℝ≥0)
    (g :
      ∀ n,
        eavg q (fun x => rowDefect q (fun x y => steps K n x y) h x ^ 2) ≤ (c : ℝ≥0∞) ^ n) :
    eavg q (fun x => rowDefect q (fun x y => heat K rate t x y) h x ^ 2) ≤
      ee (((rate * t : ℝ≥0) : ℝ) * ((c : ℝ) - 1)) :=
  (mixture_defect (poissonMeasure (rate * t)).toPMF (steps K) q h hb _ g).trans_eq
    (poisson_geometric (rate * t) c)

end C200.Physical.Jump
