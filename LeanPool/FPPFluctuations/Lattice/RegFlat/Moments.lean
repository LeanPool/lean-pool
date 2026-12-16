/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Moments from exceptional sets at integer levels

A measurable nonnegative variable has all power moments when outside the
exceptional set at level `n` it is bounded by an affine function of `n`,
and the exceptional sets have exponentially decreasing probabilities.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace FPPLattice

theorem reg_ae_exists_notMem_of_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {E : ℕ → Set Ω} {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hE : ∀ n : ℕ, P (E n) ≤ ENNReal.ofReal (A * Real.exp (-δ * n))) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ω ∉ E n := by
  have hs : Summable fun n : ℕ => A * Real.exp (-δ * n) :=
    ((Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hδ)).mul_left A).congr
      (fun n => by rw [mul_comm (n : ℝ)])
  have hfin : (∑' n, P (E n)) ≠ ⊤ := by
    have heq := ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hA (Real.exp_nonneg _)) hs
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum hE).trans_eq heq.symm)
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  exact hω.exists

private theorem reg_summable_shifted_pow_mul_exp (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * Real.exp (-δ * n) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hδ)
  refine (h.mul_right (Real.exp δ)).congr fun n => ?_
  push_cast
  rw [mul_assoc, ← Real.exp_add, show -δ * ((n : ℝ) + 1) + δ = -δ * n by ring]

theorem reg_integrable_pow_of_exp_exception {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {E : ℕ → Set Ω} {X : Ω → ℝ} (hmX : Measurable X)
    (hnX : ∀ ω, 0 ≤ X ω) (hmE : ∀ n, MeasurableSet (E n))
    {A δ M L : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hE : ∀ n : ℕ, P (E n) ≤ ENNReal.ofReal (A * Real.exp (-δ * n)))
    (hbound : ∀ n : ℕ, ∀ ω, ω ∉ E n → X ω ≤ M + L * n) (k : ℕ) :
    Integrable (fun ω => X ω ^ k) P := by
  classical
  let c (n : ℕ) : ℝ := ((M + L) * ((n : ℝ) + 1)) ^ k
  let f (n : ℕ) : Ω → ℝ≥0∞ := (E n).indicator fun _ => ENNReal.ofReal (c n)
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have hpoint : ∀ᵐ ω ∂P, ENNReal.ofReal (X ω ^ k) ≤ ENNReal.ofReal (M ^ k) + ∑' n, f n ω := by
    filter_upwards [reg_ae_exists_notMem_of_exp_bound P hA hδ hE] with ω he
    let m := Nat.find he
    have hg : ω ∉ E m := Nat.find_spec he
    cases hm : m with
    | zero =>
      have hx := hbound 0 ω (hm ▸ hg)
      rw [Nat.cast_zero, mul_zero, add_zero] at hx
      exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hnX ω) hx k)).trans le_self_add
    | succ n =>
      have hbad : ω ∈ E n := by
        by_contra hb
        exact Nat.find_min he (show n < m by rw [hm]; exact Nat.lt_succ_self n) hb
      have hx := hbound m ω hg
      rw [hm, Nat.cast_succ] at hx
      have hx' : X ω ≤ (M + L) * ((n : ℝ) + 1) := by
        nlinarith only [hx, mul_nonneg hM (Nat.cast_nonneg (α := ℝ) n)]
      refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hnX ω) hx' k)).trans ?_
      calc
        ENNReal.ofReal (c n) = f n ω := (indicator_of_mem hbad (fun _ => ENNReal.ofReal (c n))).symm
        _ ≤ ∑' i, f i ω := le_tsum (f := fun i => f i ω) n
        _ ≤ _ := le_add_self
  let b (n : ℕ) := c n * (A * Real.exp (-δ * n))
  have hb (n : ℕ) : 0 ≤ b n := mul_nonneg (hc n) (mul_nonneg hA (Real.exp_nonneg _))
  have hs : Summable b := by
    refine ((reg_summable_shifted_pow_mul_exp k hδ).mul_left ((M + L) ^ k * A)).congr ?_
    intro n
    dsimp [b, c]
    rw [mul_pow]
    ring
  have hfin : (∫⁻ ω, (∑' n, f n ω) ∂P) ≤ ENNReal.ofReal (∑' n, b n) := by
    rw [lintegral_tsum (fun n => (measurable_const.indicator (hmE n)).aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg hb hs]
    refine tsum_le_tsum fun n => ?_
    rw [show (∫⁻ ω, f n ω ∂P) =
      ENNReal.ofReal (c n) * P (E n) from lintegral_indicator_const (hmE n) _,
      ENNReal.ofReal_mul (hc n)]
    exact mul_le_mul_right (hE n) _
  apply (lintegral_ofReal_ne_top_iff_integrable (hmX.pow_const k).aestronglyMeasurable
    (ae_of_all _ fun ω => pow_nonneg (hnX ω) k)).mp
  refine (lintegral_mono_ae hpoint |>.trans_lt ?_).ne
  rw [lintegral_add_left measurable_const, lintegral_const]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      hfin.trans_lt ENNReal.ofReal_lt_top⟩

end FPPLattice
