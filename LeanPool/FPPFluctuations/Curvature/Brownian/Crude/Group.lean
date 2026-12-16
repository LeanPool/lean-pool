/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Finite-group moments and expectations of vertically translated profiles. -/

public section

open MeasureTheory Filter
open scoped BigOperators

namespace FPPCurvature

open CurvatureVariance

theorem crude_groupValue_mean_eq {P : Measure (Config 1)} {L m : ℕ} {q : ℝ}
    (I : Finset ℤ) (f : ℤ → ℝ) (s : ℤ)
    (hmap : P.map (fun ω (y : ℤ) => (layeredProfile L m q ω (y - s)).toReal) =
      P.map (fun ω (y : ℤ) => (layeredProfile L m q ω y).toReal)) :
    ∫ ω, groupValue L m q I f s ω ∂P = ∫ ω, groupValue L m q I f 0 ω ∂P := by
  let G (s : ℤ) (ω : Config 1) (y : ℤ) := (layeredProfile L m q ω (y - s)).toReal
  have hG (s : ℤ) : Measurable (G s) :=
    measurable_pi_iff.mpr fun y => (measurable_layeredProfile L m q (y - s)).ereal_toReal
  have hmin : Measurable (groupMin I f) :=
    Measurable.iInf fun y : I => measurable_const.add (measurable_pi_apply (y : ℤ))
  change (∫ ω, groupMin I f (G s ω) ∂P) = ∫ ω, groupMin I f (G 0 ω) ∂P
  rw [← integral_map (hG s).aemeasurable hmin.aestronglyMeasurable,
    ← integral_map (hG 0).aemeasurable hmin.aestronglyMeasurable]
  congr 1
  simpa only [G, sub_zero] using hmap

theorem crude_integrable_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {p r : ℝ}
    (hp : 0 ≤ p) (hpr : p ≤ r) (hi : Integrable (fun ω => |X ω| ^ r) P) :
    Integrable (fun ω => |X ω| ^ p) P := by
  refine ((integrable_const 1).add hi).mono' ((continuous_abs.measurable.comp hX).pow_const
    p).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  change |X ω| ^ p ≤ 1 + |X ω| ^ r
  rcases le_or_gt 1 |X ω| with h | h
  · exact (Real.rpow_le_rpow_of_exponent_le h hpr).trans (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one (abs_nonneg _) h.le hp).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))

theorem crude_integrable_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {r : ℝ}
    (hr : 1 ≤ r) (hi : Integrable (fun ω => |X ω| ^ r) P) : Integrable X P := by
  apply (integrable_norm_iff hX.aestronglyMeasurable).mp
  simpa only [Real.norm_eq_abs, Real.rpow_one] using crude_integrable_rpow_le hX zero_le_one hr hi

theorem crude_integrable_groupValue_sq {P : Measure (Config 1)} [IsFiniteMeasure P]
    {L m : ℕ} {q : ℝ} {I : Finset ℤ} (hI : I.Nonempty) (f : ℤ → ℝ) (s : ℤ)
    (hi : ∀ y : ℤ, Integrable (fun ω => (layeredProfile L m q ω y).toReal ^ 2) P) :
    Integrable (fun ω => groupValue L m q I f s ω ^ 2) P := by
  let X (y : ℤ) (ω : Config 1) := (layeredProfile L m q ω (y - s)).toReal
  let S (ω : Config 1) := ∑ y ∈ I, 2 * (f y ^ 2 + X y ω ^ 2)
  have hS : Integrable S P := by
    exact integrable_finsetSum I fun y _ => ((integrable_const (f y ^ 2)).add (hi (y -
      s))).const_mul 2
  refine hS.mono' ((measurable_groupValue L m q I f s).pow_const (2 : ℕ)).aestronglyMeasurable ?_
  filter_upwards with ω
  obtain ⟨y, hy, he⟩ := exists_eq_groupMin hI f (fun y => X y ω)
  change groupValue L m q I f s ω = f y + X y ω at he
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), he]
  calc
    (f y + X y ω) ^ 2 ≤ 2 * (f y ^ 2 + X y ω ^ 2) := by
      nlinarith only [sq_nonneg (f y - X y ω)]
    _ ≤ S ω := Finset.single_le_sum (f := fun j => 2 * (f j ^ 2 + X j ω ^ 2))
      (fun j _ => by positivity) hy

theorem crude_integrable_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hiX : Integrable (fun ω => X ω ^ 2) P) (hiY : Integrable (fun ω => Y ω ^ 2) P) :
    Integrable (fun ω => (X ω - Y ω) ^ 2) P := by
  refine ((hiX.add hiY).const_mul 2).mono'
    ((hX.sub hY).pow_const (2 : ℕ)).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (X ω - Y ω) ^ 2 ≤ 2 * (X ω ^ 2 + Y ω ^ 2)
  nlinarith only [sq_nonneg (X ω + Y ω)]

theorem crude_abs_sub_rpow_le (x y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |x - y| ^ r ≤ 2 ^ r * (|x| ^ r + |y| ^ r) := by
  have hab : |x - y| ≤ 2 * max |x| |y| := by
    linarith only [abs_sub x y, le_max_left |x| |y|, le_max_right |x| |y|]
  calc
    _ ≤ (2 * max |x| |y|) ^ r := Real.rpow_le_rpow (abs_nonneg _) hab hr
    _ = 2 ^ r * max (|x| ^ r) (|y| ^ r) := by
      rw [Real.mul_rpow (by norm_num) (le_trans (abs_nonneg _) (le_max_left _ _)),
        Real.rpow_max (abs_nonneg _) (abs_nonneg _) hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_le
      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
      (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))) (by positivity)

theorem crude_integrable_sub_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {r : ℝ} (hr : 0 ≤ r)
    (hiX : Integrable (fun ω => |X ω| ^ r) P) (hiY : Integrable (fun ω => |Y ω| ^ r) P) :
    Integrable (fun ω => |X ω - Y ω| ^ r) P ∧
      (∫ ω, |X ω - Y ω| ^ r ∂P) ≤
        2 ^ r * ((∫ ω, |X ω| ^ r ∂P) + ∫ ω, |Y ω| ^ r ∂P) := by
  have hdom := (hiX.add hiY).const_mul (2 ^ r)
  have hle (ω : Ω) : |X ω - Y ω| ^ r ≤ 2 ^ r * (|X ω| ^ r + |Y ω| ^ r) :=
    crude_abs_sub_rpow_le _ _ hr
  have h : Integrable (fun ω => |X ω - Y ω| ^ r) P := by
    have hf := (continuous_abs.measurable.comp (hX.sub hY)).pow_const r
    refine hdom.mono' hf.aestronglyMeasurable ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle ω
  refine ⟨h, ?_⟩
  rw [← integral_add hiX hiY, ← integral_const_mul]
  exact integral_mono h hdom hle

end FPPCurvature
