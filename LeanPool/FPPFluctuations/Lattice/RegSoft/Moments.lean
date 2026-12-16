/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegSoft.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.RegSoft.Coercive
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Exponential and second moments for soft strip estimates

An integer-level exponential tail controls a smaller exponential moment.
Several elementary second-moment estimates allow mean comparison on an
event whose complement has small probability.
-/

public section

open MeasureTheory CurvatureVariance Filter Set
open scoped NNReal ENNReal

namespace FPPLattice

theorem reg_soft_exp_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A δ B : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ {Y : Ω → EReal}, Measurable Y → (∀ ω, 0 ≤ Y ω) →
      (∀ n : ℕ, P {ω | ((B + (n : ℝ) : ℝ) : EReal) < Y ω} ≤
        ENNReal.ofReal (A * Real.exp (-δ * n))) →
      (∀ᵐ ω ∂P, Y ω < ⊤) ∧ Integrable (fun ω => Real.exp (c * (Y ω).toReal)) P ∧
        (∫ ω, Real.exp (c * (Y ω).toReal) ∂P) ≤ D := by
  let c := δ / 2
  have hc : 0 < c := half_pos hδ
  let d (n : ℕ) := Real.exp (c * (B + (n : ℝ) + 1))
  let w (n : ℕ) := d n * (A * Real.exp (-δ * n))
  let D := Real.exp (c * B) + ∑' n, w n
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w, d]; positivity
  have hD : 0 < D := add_pos_of_pos_of_nonneg (Real.exp_pos _) (tsum_nonneg hw)
  have hs : Summable w := by
    refine ((Real.summable_exp_nat_mul_iff.mpr (show c - δ < 0 by dsimp [c]; linarith)).mul_left
      (A * Real.exp (c * (B + 1)))).congr fun n => ?_
    dsimp [w, d]
    rw [mul_comm (n : ℝ)]
    calc
      _ = A * (Real.exp (c * (B + 1)) * Real.exp ((c - δ) * n)) := by ring
      _ = A * (Real.exp (c * (B + (n : ℝ) + 1)) * Real.exp (-δ * n)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ = _ := by ring
  refine ⟨c, D, hc, hD, ?_⟩
  intro Y hmY hnY ht
  let E (n : ℕ) := {ω | ((B + (n : ℝ) : ℝ) : EReal) < Y ω}
  have hmE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const hmY
  have hae := reg_ae_exists_notMem_of_exp_bound P hA.le hδ ht
  have hY : ∀ᵐ ω ∂P, Y ω < ⊤ := by
    filter_upwards [hae] with ω hω
    obtain ⟨n, hn⟩ := hω
    exact (le_of_not_gt hn).trans_lt (EReal.coe_lt_top _)
  let f (n : ℕ) := (E n).indicator (fun _ => ENNReal.ofReal (d n))
  have hpoint : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (c * (Y ω).toReal)) ≤
      ENNReal.ofReal (Real.exp (c * B)) + ∑' n, f n ω := by
    classical
    filter_upwards [hae] with ω hω
    let m := Nat.find hω
    have hg : ω ∉ E m := Nat.find_spec hω
    have hy : (Y ω).toReal ≤ B + (m : ℝ) :=
      EReal.toReal_le_toReal (le_of_not_gt hg)
        ((EReal.bot_lt_coe (0 : ℝ)).trans_le (hnY ω)).ne' (EReal.coe_ne_top _)
    cases hm : m with
    | zero =>
      rw [hm, Nat.cast_zero, add_zero] at hy
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hy hc.le))).trans le_self_add
    | succ n =>
      have hb : ω ∈ E n := by
        by_contra hb
        exact Nat.find_min hω (show n < m by rw [hm]; exact Nat.lt_succ_self n) hb
      rw [hm, Nat.cast_succ, ← add_assoc] at hy
      calc
        _ ≤ ENNReal.ofReal (d n) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hc.le))
        _ = f n ω := (indicator_of_mem hb (fun _ => ENNReal.ofReal (d n))).symm
        _ ≤ ∑' i, f i ω := le_tsum (f := fun i => f i ω) n
        _ ≤ _ := le_add_self
  have hf : (∫⁻ ω, (∑' n, f n ω) ∂P) ≤ ENNReal.ofReal (∑' n, w n) := by
    rw [lintegral_tsum (fun n => (measurable_const.indicator (hmE n)).aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg hw hs]
    refine tsum_le_tsum fun n => ?_
    rw [show (∫⁻ ω, f n ω ∂P) = ENNReal.ofReal (d n) * P (E n) from
      lintegral_indicator_const (hmE n) _, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right (ht n) _
  have hI : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * (Y ω).toReal)) ∂P) ≤ ENNReal.ofReal D := by
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add (Real.exp_pos _).le (tsum_nonneg hw)]
    exact add_le_add le_rfl hf
  have hnn := ae_of_all P (fun ω => (Real.exp_pos (c * (Y ω).toReal)).le)
  refine ⟨hY, (lintegral_ofReal_ne_top_iff_integrable
    ((hmY.ereal_toReal.const_mul c).exp.aestronglyMeasurable) hnn).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn (hmY.ereal_toReal.const_mul
    c).exp.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal hD.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hI

theorem reg_soft_sq_le_exp {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) :
    z ^ 2 ≤ (2 / c ^ 2) * Real.exp (c * z) := by
  have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le hz)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
  nlinarith only [he, mul_nonneg hc.le hz]

end FPPLattice

end
