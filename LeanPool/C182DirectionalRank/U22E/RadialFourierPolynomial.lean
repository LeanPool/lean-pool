/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22E.RadialFourierTaylor
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! The Taylor polynomial is constructed from the Fourier moments on the bounded band.
All statements use Lebesgue-Bochner integrals; the frequency measure can be restricted
to any band where the projected angular frequency is bounded almost everywhere. -/

@[expose] public section


noncomputable section

namespace U22E.ExteriorCollar

open MeasureTheory Set Complex
open scoped RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Integrating the Taylor kernel gives an actual polynomial, uniformly over one unit of
radial displacement. Its coefficients are the Fourier moments of the given amplitude. -/
theorem exists_fourier_taylor_polynomial (g : α → ℂ) (q : α → ℝ)
    (hg : Integrable g μ) (hq : Measurable q) {B : ℝ} (_hB : 0 ≤ B)
    (hb : ∀ᵐ ξ ∂μ, |q ξ| ≤ B) (n : ℕ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ t ∈ Icc (0:ℝ) 1,
      ‖(∫ ξ, Complex.exp (((t * q ξ : ℝ) : ℂ) * I) * g ξ ∂μ) - p.eval (t : ℂ)‖ ≤
        B^(n+1) / ((n+1).factorial : ℝ) * (∫ ξ, ‖g ξ‖ ∂μ) := by
  let u (ξ : α) : ℂ := (q ξ : ℂ) * I
  have hu : Measurable u := (Complex.measurable_ofReal.comp hq).mul measurable_const
  have hub : ∀ᵐ ξ ∂μ, ‖u ξ‖ ≤ B := by
    simpa [u, Complex.norm_real, Real.norm_eq_abs] using hb
  let m (k : ℕ) (ξ : α) := (u ξ ^ k / (k.factorial : ℂ)) * g ξ
  have hm (k : ℕ) : Integrable (m k) μ := by
    apply hg.bdd_mul (c := B^k / (k.factorial:ℝ))
    · exact ((hu.pow_const k).div_const _).aestronglyMeasurable
    · filter_upwards [hub] with ξ hξ
      rw [norm_div, norm_pow, Complex.norm_natCast]
      gcongr
  let p : Polynomial ℂ := ∑ k ∈ Finset.range (n+1),
    Polynomial.monomial k (∫ ξ, m k ξ ∂μ)
  refine ⟨p, Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk =>
    (Polynomial.natDegree_monomial_le _).trans (by simpa using Finset.mem_range.mp hk)), ?_⟩
  intro t ht
  let v (ξ : α) : ℂ := ((t * q ξ : ℝ) : ℂ) * I
  have hcast (ξ : α) : v ξ = (t : ℂ) * u ξ := by simp [v, u, mul_assoc]
  let S (ξ : α) : ℂ := ∑ k ∈ Finset.range (n+1), v ξ ^ k / (k.factorial : ℂ)
  have hpoly (ξ : α) : S ξ * g ξ =
      ∑ k ∈ Finset.range (n+1), m k ξ * (t : ℂ)^k := by
    rw [show S ξ = _ from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hcast, mul_pow]
    dsimp [m]
    ring
  have hSint : Integrable (fun ξ => S ξ * g ξ) μ := by
    simp_rw [hpoly]
    exact integrable_finsetSum _ fun k _ => (hm k).mul_const _
  have hp : p.eval (t:ℂ) = ∫ ξ, S ξ * g ξ ∂μ := by
    simp_rw [hpoly]
    rw [integral_finsetSum _ (fun k _ => (hm k).mul_const _)]
    simp [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, integral_mul_const]
  have hphase : Integrable (fun ξ => Complex.exp (v ξ) * g ξ) μ := by
    apply hg.bdd_mul (c := 1)
    · have hv : Measurable v := (Complex.measurable_ofReal.comp (measurable_const.mul
        hq)).mul measurable_const
      exact (Complex.continuous_exp.measurable.comp hv).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le
  change ‖(∫ ξ, Complex.exp (v ξ) * g ξ ∂μ) - p.eval (t:ℂ)‖ ≤ _
  rw [hp, ← integral_sub hphase hSint, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.norm.const_mul _)
  filter_upwards [hb] with ξ hξ
  rw [← sub_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_real_phase_sub_taylor (t*q ξ) n).trans ?_
  have hab : |t * q ξ| ≤ B := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hξ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  gcongr


end U22E.ExteriorCollar
