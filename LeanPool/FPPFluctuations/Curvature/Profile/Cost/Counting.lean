/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summing the cost tests over pairs of planar cells. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

/-- The parameter increment for the two coordinates of a lattice index. -/
noncomputable def profileCostLogWeight (i : ℤ × ℤ) : ℝ :=
  2 * Real.log (1 + |(i.1 : ℝ)|) + 2 * Real.log (1 + |(i.2 : ℝ)|)

theorem profileCostLogWeight_nonneg (i : ℤ × ℤ) : 0 ≤ profileCostLogWeight i := by
  unfold profileCostLogWeight
  exact add_nonneg
    (mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _))))
    (mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _))))

theorem profileCostLogWeight_le {i : ℤ × ℤ} {D : ℝ}
    (h₁ : 1 + |(i.1 : ℝ)| ≤ D) (h₂ : 1 + |(i.2 : ℝ)| ≤ D) :
    profileCostLogWeight i ≤ 4 * Real.log D := by
  have ha := Real.log_le_log (by positivity) h₁
  have hb := Real.log_le_log (by positivity) h₂
  unfold profileCostLogWeight
  linarith only [ha, hb]

private theorem profileCost_summable_exp_logWeight :
    Summable fun i : ℤ × ℤ => Real.exp (-profileCostLogWeight i) := by
  let f (k : ℤ) := 1 / (|(k : ℝ)| + 1) ^ (2 : ℝ)
  have hf : Summable f := by
    have H := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine H.congr fun k => ?_
      simp only [f, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
        abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity)]
    · refine H.congr fun k => ?_
      simp only [f, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α :=
        ℝ) k),
        abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity)]
  refine (hf.mul_of_nonneg hf (fun k => by dsimp [f]; positivity)
    (fun k => by dsimp [f]; positivity)).congr ?_
  intro i
  have hex (k : ℤ) : Real.exp (-(2 * Real.log (1 + |(k : ℝ)|))) = f k := by
    have h : 0 < 1 + |(k : ℝ)| := by positivity
    rw [show -(2 * Real.log (1 + |(k : ℝ)|)) = Real.log (1 + |(k : ℝ)|) * (-2) by ring,
      ← Real.rpow_def_of_pos h, Real.rpow_neg h.le]
    rw [add_comm 1]
    simp only [f, one_div]
  unfold profileCostLogWeight
  rw [neg_add, Real.exp_add, hex, hex]

/-- A logarithmic increment for each endpoint pays for the union over all ordered pairs. -/
theorem profileCost_measure_union_pairs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ (E : (ℤ × ℤ) → (ℤ × ℤ) → Set Ω) (A z : ℝ), 0 ≤ A →
      (∀ i j, P (E i j) ≤ ENNReal.ofReal
        (A * Real.exp (-(z + profileCostLogWeight i + profileCostLogWeight j)))) →
      P (⋃ i, ⋃ j, E i j) ≤ ENNReal.ofReal (B * A * Real.exp (-z)) := by
  let f (i : ℤ × ℤ) := Real.exp (-profileCostLogWeight i)
  have hf : Summable f := profileCost_summable_exp_logWeight
  let S := ∑' i : (ℤ × ℤ) × (ℤ × ℤ), f i.1 * f i.2
  have hS : 0 ≤ S := tsum_nonneg fun _ => by dsimp [f]; positivity
  refine ⟨S + 1, by linarith only [hS], ?_⟩
  intro E A z hA hE
  have hW (i j : ℤ × ℤ) : Real.exp (-(z + profileCostLogWeight i + profileCostLogWeight j)) =
      Real.exp (-z) * (f i * f j) := by
    simp only [neg_add, Real.exp_add, f, mul_assoc]
  have hprod : (⋃ i, ⋃ j, E i j) = ⋃ p : (ℤ × ℤ) × (ℤ × ℤ), E p.1 p.2 := by
    ext ω
    simp only [mem_iUnion, Prod.exists]
  rw [hprod]
  calc
    _ ≤ ∑' p : (ℤ × ℤ) × (ℤ × ℤ), P (E p.1 p.2) := measure_iUnion_le _
    _ ≤ ∑' p : (ℤ × ℤ) × (ℤ × ℤ), ENNReal.ofReal ((A * Real.exp (-z)) * (f p.1 * f p.2)) :=
      tsum_le_tsum fun p => by simpa only [hW, mul_assoc] using hE p.1 p.2
    _ = ENNReal.ofReal ((A * Real.exp (-z)) * S) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [f]; positivity)
        ((hf.mul_of_nonneg hf (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos
          _).le)).mul_left _),
        tsum_mul_left]
    _ ≤ ENNReal.ofReal ((S + 1) * A * Real.exp (-z)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        (A * Real.exp (-z)) * S ≤ (A * Real.exp (-z)) * (S + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
            (mul_nonneg hA (Real.exp_pos _).le)
        _ = (S + 1) * A * Real.exp (-z) := by ring

end FPPCurvature
