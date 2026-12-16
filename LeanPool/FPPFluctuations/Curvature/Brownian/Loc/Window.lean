/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A simultaneous sublinear bound on a grid process from its finite-window tails. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

theorem loc_boundary_envelope {C c θ : ℝ} (hC : 0 < C) (hc : 0 < c) (hθ : 0 < θ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
      (B : Ω → ℤ → ℝ) (_hB : ∀ i, Measurable fun z => B z i)
      (W : ℝ) (_hW : 0 < W),
      (∀ w : ℝ, 1 ≤ w → ∀ v : ℝ, 1 ≤ v →
        ρ {z | ∃ i : ℤ, |(i : ℝ)| ≤ w * W ∧ v * Real.sqrt w < |B z i|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) →
      ∀ a : ℝ, 1 ≤ a → ∃ E : Set Ω, MeasurableSet E ∧
        ρ E ≤ ENNReal.ofReal (C' * Real.exp (-(c / 2 * a ^ ((1 / 4 : ℝ) * θ)))) ∧
        ∀ z, z ∉ E → ∀ i, |B z i| ≤ (a + |(i : ℝ)| / W + 1) ^ (3 / 4 : ℝ) := by
  let η := (1 / 4 : ℝ) * θ
  let g (u : ℝ) := Real.exp (-(c / 2 * u ^ η))
  have hg (u : ℝ) : 0 < g u := Real.exp_pos _
  have hη : 0 < η := by dsimp [η]; positivity
  have hint : IntegrableOn g (Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < (0 : ℝ)) hη
        (show 0 < c / 2 by positivity))
  have hanti : AntitoneOn g (Ici 0) := by
    intro x hx y _ hxy
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hxy hη.le) (by positivity)))
  have hs : Summable fun m : ℕ => g (m + 1) := by
    have hh := hanti.summable_of_integrableOn_Ioi_zero hint (fun x _ => (hg x).le)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hh
  let S := ∑' m : ℕ, g (m + 1)
  have hS : 0 < S := (hg _).trans_le (hs.le_tsum 0 fun m _ => (hg _).le)
  refine ⟨C * S, mul_pos hC hS, ?_⟩
  intro Ω _ ρ B hB W hW ht a ha
  let E (m : ℕ) := {z | ∃ i : ℤ, |(i : ℝ)| ≤ ((m : ℝ) + 1) * W ∧
    (a + ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) + 1) < |B z i|}
  have hE (m : ℕ) : MeasurableSet (E m) := by
    have he : E m = ⋃ i : ℤ, {z | |(i : ℝ)| ≤ ((m : ℝ) + 1) * W ∧
        (a + ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) + 1) < |B z i|} := by
      ext z
      simp only [E, mem_ofPred_eq, mem_iUnion]
    rw [he]
    refine MeasurableSet.iUnion fun i => ?_
    exact MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hB i)))
  refine ⟨⋃ m, E m, MeasurableSet.iUnion hE, ?_, ?_⟩
  · have ht' (m : ℕ) : ρ (E m) ≤ ENNReal.ofReal (C * g a * g (m + 1)) := by
      let w : ℝ := (m : ℝ) + 1
      have hw : 1 ≤ w := by dsimp [w]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hv : 1 ≤ (a + w) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      refine (ht w hw _ hv).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.rpow_mul (by positivity : 0 ≤ a + w)]
      change C * Real.exp (-(c * (a + w) ^ η)) ≤ C * g a * g w
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      have h₁ := Real.rpow_le_rpow (zero_le_one.trans ha) (show a ≤ a + w by linarith) hη.le
      have h₂ := Real.rpow_le_rpow (zero_le_one.trans hw) (show w ≤ a + w by linarith) hη.le
      nlinarith only [mul_le_mul_of_nonneg_left h₁ hc.le, mul_le_mul_of_nonneg_left h₂ hc.le]
    calc
      _ ≤ ∑' m, ρ (E m) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (C * g a) * ENNReal.ofReal (g (m + 1)) := by
        refine tsum_le_tsum fun m => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hC.le (hg _).le)]
        exact ht' m
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun m => (hg _).le) hs,
          ← ENNReal.ofReal_mul (mul_nonneg hC.le (hg _).le)]
        congr 1
        change C * g a * S = C * S * g a
        ring
  · intro z hz i
    let y := |(i : ℝ)| / W
    let m := ⌊y⌋₊
    let w : ℝ := (m : ℝ) + 1
    have hy : 0 ≤ y := div_nonneg (abs_nonneg _) hW.le
    have hyw : y ≤ w := (Nat.lt_floor_add_one y).le
    have hwy : w ≤ y + 1 := add_le_add_left (Nat.floor_le hy) 1
    have hz' : z ∉ E m := fun q => hz (mem_iUnion_of_mem m q)
    have hbound : |B z i| ≤ (a + w) ^ (1 / 4 : ℝ) * Real.sqrt w := by
      apply le_of_not_gt
      intro hi
      exact hz' ⟨i, (div_le_iff₀ hW).1 hyw, hi⟩
    have hw : 0 ≤ w := hy.trans hyw
    have hbase : 0 ≤ a + w := by linarith
    calc
      _ ≤ (a + w) ^ (1 / 4 : ℝ) * Real.sqrt w := hbound
      _ ≤ (a + w) ^ (1 / 4 : ℝ) * (a + w) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
          (Real.rpow_nonneg hbase _)
      _ = (a + w) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add (by linarith : 0 < a + w)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow hbase (by linarith) (by norm_num)

end FPPCurvature
