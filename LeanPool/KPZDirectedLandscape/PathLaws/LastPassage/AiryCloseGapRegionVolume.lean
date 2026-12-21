/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Airy close gap region volume -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PathLaws

/-- The literal one-pair region from Dauvergne–Virág, Proposition 5.4. -/
def closePairRegion (a b δ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ |p.1 - p.2| ≤ δ}

/-- One close pair has volume at most the interval length times the allowed
vertical width (Dauvergne–Virág, Proposition 5.4). -/
theorem close_pair_region_volume_le_one {a b δ : ℝ}
    (_hab : a ≤ b) (hδ : 0 ≤ δ) :
    ((volume : Measure ℝ).prod volume) (closePairRegion a b δ) ≤
      ENNReal.ofReal (2 * δ * (b - a)) := by
  classical
  let S := closePairRegion a b δ
  have hS : MeasurableSet S := by
    dsimp [S, closePairRegion]
    exact measurableSet_Icc.preimage measurable_fst |>.inter
      (measurableSet_Icc.preimage measurable_snd |>.inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
          measurable_const))
  -- Expand the product measure as the integral of the vertical sections.
  rw [Measure.prod_apply hS]
  -- Each section vanishes outside the base interval and lies in a short interval.
  have hsection (x : ℝ) :
      (volume : Measure ℝ) {y : ℝ | (x, y) ∈ S} ≤
        ENNReal.ofReal (2 * δ) * (if x ∈ Icc a b then 1 else 0) := by
    by_cases hx : x ∈ Icc a b
    · have hsubset : {y : ℝ | (x, y) ∈ S} ⊆ Icc (x - δ) (x + δ) := by
        intro y hy
        have hy' := hy
        dsimp [S, closePairRegion] at hy'
        rcases hy' with ⟨_, _, hclose⟩
        constructor
        · have := (abs_le.mp hclose).2
          change x - δ ≤ y
          linarith
        · have := (abs_le.mp hclose).1
          change y ≤ x + δ
          linarith
      have hvol : (volume : Measure ℝ) {y : ℝ | (x, y) ∈ S} ≤
          (volume : Measure ℝ) (Icc (x - δ) (x + δ)) := measure_mono hsubset
      rw [Real.volume_Icc] at hvol
      have hwidth : (x + δ) - (x - δ) = 2 * δ := by ring
      rw [hwidth] at hvol
      simpa [hx] using hvol
    · have hzero : {y : ℝ | (x, y) ∈ S} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hy
        have hy' := hy
        dsimp [S, closePairRegion] at hy'
        exact hx hy'.1
      simp [hzero, hx]
  -- Integrate the indicator and section bounds over the base interval.
  have hbound : (∫⁻ x, volume {y : ℝ | (x, y) ∈ S} ∂(volume : Measure ℝ)) ≤
      ENNReal.ofReal (2 * δ * (b - a)) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 * δ) * (if x ∈ Icc a b then 1 else 0)
            ∂(volume : Measure ℝ) := lintegral_mono hsection
      _ = ENNReal.ofReal (2 * δ) * volume (Icc a b) := by
            have hcne : ENNReal.ofReal (2 * δ) ≠ ∞ := ENNReal.ofReal_ne_top
            rw [lintegral_const_mul' _ _ hcne]
            have hif : (fun x : ℝ => (if x ∈ Icc a b then (1 : ℝ≥0∞) else 0)) =
                (Icc a b).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) := by
              funext x
              by_cases hx : x ∈ Icc a b <;> simp [hx]
            rw [hif, lintegral_indicator_const measurableSet_Icc]
            simp
      _ = ENNReal.ofReal (2 * δ * (b - a)) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * δ)]
  exact hbound

/-- The independent-coordinate close-pair region has the product volume bound
in Dauvergne–Virág, Proposition 5.4. -/
theorem close_pair_region_volume_le (n : ℕ) {a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ).prod volume)
      {p : Fin n → ℝ × ℝ | ∀ i, (p i).1 ∈ Icc a b ∧ (p i).2 ∈ Icc a b ∧
        |(p i).1 - (p i).2| ≤ δ} ≤ ENNReal.ofReal ((2 * δ * (b - a)) ^ n) := by
  classical
  let S := closePairRegion a b δ
  -- The n-pair event is exactly the finite product of the one-pair region.
  have hset : {p : Fin n → ℝ × ℝ | ∀ i, (p i).1 ∈ Icc a b ∧
      (p i).2 ∈ Icc a b ∧ |(p i).1 - (p i).2| ≤ δ} = Set.pi Set.univ (fun _ => S) := by
    ext p
    simp [Set.mem_pi, S, closePairRegion]
  rw [hset, Measure.pi_pi]
  have hfactor : ((volume : Measure ℝ).prod volume) S ≤
      ENNReal.ofReal (2 * δ * (b - a)) :=
    close_pair_region_volume_le_one hab hδ
  have harea : 0 ≤ 2 * δ * (b - a) :=
    mul_nonneg (mul_nonneg (by norm_num) hδ) (sub_nonneg.mpr hab)
  calc
    -- Apply the same scalar estimate in every coordinate; Finset.prod also
    -- covers n = 0, where both products are the empty product 1.
    ∏ i : Fin n, ((volume : Measure ℝ).prod volume) S ≤
        ∏ _i : Fin n, ENNReal.ofReal (2 * δ * (b - a)) :=
      Finset.prod_le_prod (fun _ _ => hfactor)
    _ = ENNReal.ofReal ((2 * δ * (b - a)) ^ n) := by
      rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow harea]

end PathLaws
