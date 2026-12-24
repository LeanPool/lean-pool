/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.PrimeKernel

/-!
# Detecting displacement and simultaneous phases on a finite grid

A short displacement interval contributes a Fejér kernel. An arbitrary
finite set of additional frequencies contributes a squared norm. The
coefficients of its exponential sum can depend on the marked vertices.
Expansion translates the earlier grid by every frequency difference.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ γ : Type*}

theorem osc_add_left (s t a : ℝ) : osc (s + t) a = osc s a * osc t a := by
  rw [osc, osc, osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Frequency obtained by adding the difference of two grid frequencies. -/
def diffTime (u : γ → ℝ) (k l : γ) (z : ℕ × ℕ) : ℝ := time z + u k - u l

/-- Product of one coefficient and the conjugate of the other at the same index. -/
def diffWeight (v : γ → ι → ℂ) (k l : γ) (i : ι) : ℂ := v k i * conj (v l i)

/-- Product of the two oscillatory marked terms with conjugation on the second. -/
def markPhase (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ)
    (w : γ → κ → ℂ) (k : γ) (r : ι × ℕ) (s : κ × ℕ) : ℂ :=
  (v k r.1 * osc (u k) (pairLog x r)) * conj (w k s.1 * osc (u k) (pairLog y s))

/-- Simultaneous detection of a displacement and several phase constraints. -/
def testKernel (m : ℕ) (L : Finset γ) (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) : ℝ :=
  fejer m (pairLog x r - pairLog y s - θ) *
    ‖∑ k ∈ L, markPhase x y u v w k r s‖ ^ 2

theorem testKernel_nonneg (m : ℕ) (L : Finset γ) (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) : 0 ≤ testKernel m L θ x y u v w r s :=
  mul_nonneg (fejer_nonneg _ _) (sq_nonneg _)

theorem testKernel_large {m : ℕ} {L : Finset γ} {θ : ℝ}
    {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
    {r : ι × ℕ} {s : κ × ℕ} (hd : (m : ℝ) * |pairLog x r - pairLog y s - θ| ≤ 64)
    (hφ : ∀ k ∈ L, 1 / 2 ≤ (markPhase x y u v w k r s).re) :
    (m : ℝ) ^ 2 * (L.card : ℝ) ^ 2 ≤ 16 * testKernel m L θ x y u v w r s := by
  have hsum := sum_le_sum hφ
  rw [sum_const, nsmul_eq_mul, ← Complex.re_sum] at hsum
  have hn := hsum.trans (Complex.re_le_norm _)
  have hsq : (L.card : ℝ) ^ 2 ≤ 4 * ‖∑ k ∈ L, markPhase x y u v w k r s‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hn 2]
  refine (mul_le_mul (fejer_large hd) hsq (sq_nonneg _)
    (mul_nonneg (by norm_num) (fejer_nonneg _ _))).trans ?_
  unfold testKernel
  exact le_of_eq (by ring)

theorem phase_pair_identity (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) (k l : γ) (z : ℕ × ℕ) :
    osc (time z) (pairLog x r - pairLog y s - θ) *
      (markPhase x y u v w k r s * conj (markPhase x y u v w l r s)) =
      conj (osc (time z) θ) *
        ((diffWeight v k l r.1 * osc (diffTime u k l z) (pairLog x r)) *
        conj (diffWeight w k l s.1 * osc (diffTime u k l z) (pairLog y s))) := by
  simp only [markPhase, diffWeight, diffTime, osc_sub, osc_sub_left, osc_add_left,
    map_mul, starRingEnd_self_apply]
  ring

/-- Frequency index and grid index together. -/
def tests (L : Finset γ) (m : ℕ) := (L ×ˢ L) ×ˢ grid m

theorem testKernel_expand (m : ℕ) (L : Finset γ) (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) :
    (testKernel m L θ x y u v w r s : ℂ) =
      ∑ t ∈ tests L m, conj (osc (time t.2) θ) *
        ((diffWeight v t.1.1 t.1.2 r.1 * osc (diffTime u t.1.1 t.1.2 t.2) (pairLog x r)) *
        conj (diffWeight w t.1.1 t.1.2 s.1 * osc (diffTime u t.1.1 t.1.2 t.2) (pairLog y s))) := by
  rw [testKernel, ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    sum_mul, mul_sum, tests, sum_product, sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← grid_sum_osc, sum_mul]
  exact sum_congr rfl fun z _ => phase_pair_identity θ x y u v w r s k l z

theorem series_prime_product {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (S : Finset ι) (x : ι → ℝ) (v : ι → ℂ) (t : ℝ) :
    series (S ×ˢ P) (fun r => v r.1) (pairLog x) t =
      series S v (Real.log ∘ x) t * primeSum P (1 : DirichletCharacter ℂ 1) t := by
  rw [series, series, sum_product, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← shifted_prime_series hP]
  simp [series, pairLog, mul_sum]

theorem testKernel_sum_le {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (m : ℕ) (L : Finset γ) (θ : ℝ) (S : Finset ι) (T : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ) :
    (∑ e ∈ (S ×ˢ P) ×ˢ (T ×ˢ P), testKernel m L θ x y u v w e.1 e.2) ≤
      ∑ k ∈ L, ∑ l ∈ L, ∑ z ∈ grid m,
        ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
        ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖ *
        ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u k l z)‖ ^ 2 := by
  let F := fun t : (γ × γ) × (ℕ × ℕ) =>
    ‖series S (diffWeight v t.1.1 t.1.2) (Real.log ∘ x) (diffTime u t.1.1 t.1.2 t.2)‖ *
    ‖series T (diffWeight w t.1.1 t.1.2) (Real.log ∘ y) (diffTime u t.1.1 t.1.2 t.2)‖ *
    ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u t.1.1 t.1.2 t.2)‖ ^ 2
  refine le_trans ?_ (le_of_eq (show ∑ t ∈ tests L m, F t = _ by
    rw [tests, sum_product, sum_product]))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  simp_rw [testKernel_expand]
  rw [sum_comm]
  refine norm_sum_le_of_le _ fun t _ => ?_
  rw [← mul_sum, norm_mul, norm_conj, norm_osc, one_mul, sum_product]
  let τ := diffTime u t.1.1 t.1.2 t.2
  let A := fun r : ι × ℕ => diffWeight v t.1.1 t.1.2 r.1 * osc τ (pairLog x r)
  let B := fun s : κ × ℕ => diffWeight w t.1.1 t.1.2 s.1 * osc τ (pairLog y s)
  change ‖∑ r ∈ S ×ˢ P, ∑ s ∈ T ×ˢ P, A r * conj (B s)‖ ≤ F t
  simp_rw [← mul_sum, ← map_sum]
  rw [← sum_mul]
  change ‖series (S ×ˢ P) (fun r => diffWeight v t.1.1 t.1.2 r.1) (pairLog x) τ *
    conj (series (T ×ˢ P) (fun s => diffWeight w t.1.1 t.1.2 s.1) (pairLog y) τ)‖ ≤ F t
  rw [series_prime_product hP, series_prime_product hP, norm_mul, norm_conj, norm_mul, norm_mul]
  unfold F τ
  exact le_of_eq (by ring)

end Chowla.PrimeTwist.Spectrum
