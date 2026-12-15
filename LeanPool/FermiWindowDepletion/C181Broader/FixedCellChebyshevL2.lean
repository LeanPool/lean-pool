/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Chebyshev L2 -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real Polynomial Polynomial.Chebyshev Finset

namespace C181Broader

private theorem fixedCell_cheb_weighted_eval {n : ℕ} (p : ℝ[X]) (hn : p.natDegree ≤ n) :
    ∀ x ∈ Icc (-1 : ℝ) 1,
      (p.eval x) ^ 2 ≤ (2 * (n + 1 : ℕ) / π) * ∫ y, (p.eval y) ^ 2 ∂measureT := by
  have pLT : p ∈ degreeLT ℝ (n + 1) :=
    mem_degreeLT.mpr (lt_of_le_of_lt (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hn))
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp),
    show Set.Iio (n + 1) = Finset.range (n + 1) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at pLT
  obtain ⟨c, rfl⟩ := pLT
  let s := range (n + 1)
  let Tj (i : ℕ) (t : ℝ) := (T ℝ i).eval t
  let W (t : ℝ) := ∑ i ∈ s, c i * Tj i t
  have heval (t : ℝ) :
      (∑ i ∈ range (n + 1), c i • chebyshevTSequence ℝ i : ℝ[X]).eval t = W t := by
    simp [W, s, Tj, chebyshevTSequence, eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
  simp_rw [heval]
  have integrablePair (i j : ℕ) :
      Integrable (fun t => (c i * c j) * (Tj i t * Tj j t)) measureT := by
    apply integrable_measureT
    exact (continuous_const.mul ((T ℝ (i : ℤ)).continuous.mul
      (T ℝ (j : ℤ)).continuous)).continuousOn
  have E :
      (∫ t, (W t) ^ 2 ∂measureT) =
        ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * ∫ t, Tj i t * Tj j t ∂measureT := by
    have unfoldW (t : ℝ) :
        (W t)^2 = ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * (Tj i t * Tj j t) := by
      simp only [W, pow_two, Finset.sum_mul, Finset.mul_sum]
      congr 1 with i
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simp_rw [unfoldW]
    rw [integral_finsetSum s (fun i hi => integrable_finsetSum s (fun j hj => integrablePair i j))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum s (fun j hj => integrablePair i j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul]
  have off {i j : ℕ} (h : i ≠ j) : ∫ t, Tj i t * Tj j t ∂measureT = 0 :=
    integral_eval_T_real_mul_eval_T_real_measureT_of_ne h
  have diag (i : ℕ) : π / 2 ≤ ∫ t, Tj i t * Tj i t ∂measureT := by
    by_cases hi : i = 0
    · subst i
      rw [show (∫ t, Tj 0 t * Tj 0 t ∂measureT) = π from
        integral_eval_T_real_mul_self_measureT_zero]
      linarith [Real.pi_pos]
    · rw [show (∫ t, Tj i t * Tj i t ∂measureT) = π / 2 from
      integral_T_real_mul_self_measureT_of_ne_zero hi]
  have Enorm : (π / 2) * ∑ i ∈ s, (c i)^2 ≤ ∫ t, (W t)^2 ∂measureT := by
    rw [E, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp only [pow_two, mul_comm (π / 2)]
      exact mul_le_mul_of_nonneg_left (diag i) (mul_self_nonneg _)
    · intro j hj hji
      rw [off (Ne.symm hji), mul_zero]
    · exact fun h => (h hi).elim
  have coeffNonneg : 0 ≤ ∑ i ∈ s, (c i)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  intro x hx
  have cheb (i : ℕ) : (Tj i x)^2 ≤ 1 := by
    have b : |Tj i x| ≤ 1 := by
      change |(T ℝ (i : ℤ)).eval x| ≤ 1
      rw [← Real.cos_arccos hx.1 hx.2, T_real_cos]
      exact Real.abs_cos_le_one _
    have b' := pow_le_pow_left₀ (abs_nonneg _) b 2
    simpa only [sq_abs, one_pow] using b'
  have hsum : (∑ i ∈ s, (Tj i x)^2) ≤ (n + 1 : ℕ) := by
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun i _ => cheb i)
      _ = _ := by simp [s]
  have bound : (W x)^2 ≤ (∑ i ∈ s, (c i)^2) * (n + 1 : ℕ) :=
    (sum_mul_sq_le_sq_mul_sq s c (fun i => Tj i x)).trans
      (mul_le_mul_of_nonneg_left hsum coeffNonneg)
  have divided : (∑ i ∈ s, (c i)^2) ≤ (∫ t, (W t)^2 ∂measureT) / (π / 2) := by
    apply (le_div_iff₀ (show 0 < π / 2 by positivity)).2
    rw [mul_comm]
    exact Enorm
  calc
    _ ≤ _ := bound
    _ ≤ ((∫ t, (W t)^2 ∂measureT) / (π / 2)) * (n + 1 : ℕ) :=
      mul_le_mul_of_nonneg_right divided (Nat.cast_nonneg _)
    _ = _ := by field_simp [Real.pi_ne_zero]

private theorem fixedCell_cos_change (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    (∫ t in a..b, g (cos t) * sin t) = ∫ x in cos b..cos a, g x := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=a) (b:=b) (g:=g)
    (fun t _ => Real.hasDerivAt_cos t) Real.continuous_sin.neg.continuousOn hg
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at h
  calc
    (∫ t in a..b, g (cos t) * sin t) = -(-(∫ t in a..b, g (cos t) * sin t)) :=
      (neg_neg _).symm
    _ = -(∫ x in cos a..cos b, g x) := congrArg Neg.neg h
    _ = _ := (intervalIntegral.integral_symm (f:=g) (cos a) (cos b)).symm

-- Use the ordinary default heartbeat budget.
/-- Unweighted interval L² estimate with a linear-in-degree evaluation norm.
This is the algebraic ingredient of the exact fixed-arc estimate, not a
derivative/Remez assumption or a spectral leakage estimate. -/
theorem fixedCell_polynomial_unweighted_l2_eval {n : ℕ} (p : ℝ[X])
    (hn : p.natDegree ≤ n) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    (p.eval x)^2 ≤ (16 * (n + 1 : ℕ)^2 / π) * ∫ t in (-1 : ℝ)..1, (p.eval t)^2 := by
  let N : ℝ := (n + 1 : ℕ)
  let D := 2 * N / π
  let r := π / (8 * N)
  let g : ℝ → ℝ := fun t => (p.eval t)^2
  let f : ℝ → ℝ := fun θ => g (cos θ)
  let I := ∫ t in (-1 : ℝ)..1, g t
  have N1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have N0 : 0 < N := zero_lt_one.trans_le N1
  have D0 : 0 < D := by dsimp [D]; positivity
  have r0 : 0 < r := by dsimp [r]; positivity
  have rBound : r ≤ π / 2 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < 8 * N)).2
    have h : π ≤ π * N := by simpa only [mul_one] using mul_le_mul_of_nonneg_left N1 Real.pi_pos.le
    nlinarith only [h, Real.pi_pos]
  have rMid : r ≤ π - r := by linarith
  have rEnd : π-r ≤ π := by linarith
  have gc : Continuous g := p.continuous.pow 2
  have fc : Continuous f := gc.comp Real.continuous_cos
  have weighted (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 1) :
      g v ≤ D * ∫ θ in 0..π, f θ := by
    simpa only [g, f, D, N, integral_measureT_eq_integral_cos] using
      fixedCell_cheb_weighted_eval p hn v hv
  obtain ⟨y, hy, Y⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) gc.continuousOn
  let S := g y
  have fS (θ : ℝ) : f θ ≤ S := Y (Real.cos_mem_Icc θ)
  have houter (a b : ℝ) (ab : a ≤ b) : (∫ t in a..b, f t) ≤ (b-a) * S := by
    have h := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) ab
      (fc.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) (fun z _ => fS z)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hsin (θ : ℝ) (hθ : θ ∈ Icc r (π-r)) : 2 / π * r ≤ sin θ := by
    have base := Real.mul_le_sin r0.le rBound
    by_cases hhalf : θ ≤ π / 2
    · exact base.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hθ.1)
    · have hb : r ≤ π-θ := by linarith only [hθ.2]
      have hc : π-θ ≤ π / 2 := by linarith only [not_le.mp hhalf]
      exact base.trans (by simpa only [Real.sin_pi_sub] using
        Real.sin_le_sin_of_le_of_le_pi_div_two (show -(π / 2) ≤ r by linarith) hc hb)
  have midScaled :
      (2 / π * r) * (∫ θ in r..(π-r), f θ) ≤
        ∫ θ in r..(π-r), g (cos θ) * sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on rMid
      ((continuous_const.mul fc).intervalIntegrable r (π-r))
      ((fc.mul Real.continuous_sin).intervalIntegrable r (π-r))
    intro θ hθ
    change (2 / π * r) * f θ ≤ f θ * sin θ
    rw [mul_comm (2 / π * r)]
    exact mul_le_mul_of_nonneg_left (hsin θ hθ) (sq_nonneg _)
  have midUpper : (∫ θ in r..(π-r), g (cos θ) * sin θ) ≤ I := by
    rw [fixedCell_cos_change g gc]
    apply intervalIntegral.integral_mono_interval (Real.neg_one_le_cos _)
      (Real.cos_le_cos_of_nonneg_of_le_pi r0.le rEnd rMid) (Real.cos_le_one _)
      (Filter.Eventually.of_forall fun t => sq_nonneg _) (gc.intervalIntegrable (-1) 1)
  have mid :
      (∫ θ in r..(π-r), f θ) ≤ π / (2 * r) * I := by
    have hco : 0 < 2 / π * r := by positivity
    calc
      _ ≤ I / (2 / π * r) := (le_div_iff₀ hco).2 (by rw [mul_comm]; exact midScaled.trans midUpper)
      _ = _ := by field_simp [Real.pi_ne_zero, r0.ne']
  have split :
      (∫ θ in 0..r, f θ) + (∫ θ in r..(π-r), f θ) + (∫ θ in (π-r)..π, f θ) =
        ∫ θ in 0..π, f θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (fc.intervalIntegrable 0 r)
      (fc.intervalIntegrable r (π-r)),
      intervalIntegral.integral_add_adjacent_intervals (fc.intervalIntegrable 0 (π-r))
      (fc.intervalIntegrable (π-r) π)]
  have hwhole : (∫ θ in 0..π, f θ) ≤ 2 * r * S + (π / (2 * r)) * I := by
    rw [← split]
    nlinarith only [houter 0 r r0.le, mid, houter (π-r) π rEnd]
  have htake : S ≤ D * (2 * r * S + (π / (2 * r)) * I) :=
    (weighted y hy).trans (mul_le_mul_of_nonneg_left hwhole D0.le)
  have hDr : D * (2 * r) = 1 / 2 := by
    dsimp [D, r]
    field_simp [Real.pi_ne_zero, N0.ne']
    ring
  have hcoeff : 2 * D * (π / (2 * r)) = 16 * N^2 / π := by
    dsimp [D, r]
    field_simp [Real.pi_ne_zero, N0.ne']
    ring
  have factored : D * (2 * r * S + (π / (2 * r)) * I) = S / 2 + (16 * N^2 / π) * I / 2 := by
    calc
      _ = (D * (2 * r)) * S + (2 * D * (π / (2 * r))) * I / 2 := by ring
      _ = _ := by rw [hDr, hcoeff]; ring
  rw [factored] at htake
  change g x ≤ (16 * N^2 / π) * I
  exact (Y hx).trans (by linarith only [htake])

end C181Broader
