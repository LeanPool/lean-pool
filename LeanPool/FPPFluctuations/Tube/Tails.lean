/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Profiles
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Exponential tails for bounded endpoint sets -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open IsotropicVariance.Paper.Proofs
open FPPFluctuations.Cells
open scoped ENNReal

namespace FPPFluctuations.Tube

universe u

private theorem tube_pair_dev_bound (X : Setting.{u} 1) {M D : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ ω x, X.ρ ω x ≤ M) (ω : X.Ω) {I J : Set (Pt 1)}
    (hD : ∀ x ∈ I, ∀ y ∈ J, dist x y ≤ D) (x : I) (y : J) :
    |X.passTime ω x y - dist (x : Pt 1) y| ≤ (M + 1) * D := by
  have hd := hD x x.property y y.property
  have hd0 := dist_nonneg (x := (x : Pt 1)) (y := (y : Pt 1))
  have h0 := Profiles.passTime_nonneg (X := X) ω x y
  have h1 := Profiles.passTime_le_mul_dist hρ hM ω x y
  have h2 := mul_le_mul_of_nonneg_left hd hM
  have h3 := mul_nonneg hM hd0
  rw [abs_le]
  constructor <;> nlinarith only [hd, hd0, h0, h1, h2, h3]

theorem tube_abs_passTime_sub_dist_le_cellDev (X : Setting.{u} 1) {M D : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ ω x, X.ρ ω x ≤ M) (ω : X.Ω) {I J : Set (Pt 1)}
    (hD : ∀ x ∈ I, ∀ y ∈ J, dist x y ≤ D) {x y : Pt 1} (hx : x ∈ I) (hy : y ∈ J) :
    |X.passTime ω x y - dist x y| ≤ cellDev X I J ω := by
  let f (v : I) (w : J) := |X.passTime ω v w - dist (v : Pt 1) w|
  have hbd (v : I) : BddAbove (range (f v)) :=
    ⟨_, by rintro _ ⟨w, rfl⟩; exact tube_pair_dev_bound X hM hρ ω hD v w⟩
  have hbd' : BddAbove (range fun v => ⨆ w, f v w) := by
    refine ⟨(M + 1) * D, ?_⟩
    rintro _ ⟨v, rfl⟩
    let : Nonempty J := ⟨⟨y, hy⟩⟩
    exact ciSup_le (tube_pair_dev_bound X hM hρ ω hD v)
  exact (le_ciSup (hbd ⟨x, hx⟩) ⟨y, hy⟩).trans (le_ciSup hbd' ⟨x, hx⟩)

theorem tube_aemeasurable_cellDev (X : Setting.{u} 1) {M D : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ ω x, X.ρ ω x ≤ M) {I J : Set (Pt 1)}
    (hD : ∀ x ∈ I, ∀ y ∈ J, dist x y ≤ D) :
    AEMeasurable (cellDev X I J) X.P := by
  apply Profiles.aemeasurable_iSup₂_of_continuous (Profiles.continuous_abs_passTime_sub_dist hρ · I
    J)
  · intro ω
    refine ⟨(M + 1) * D, ?_⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact tube_pair_dev_bound X hM hρ ω hD x y
  · intro x y
    exact Profiles.aemeasurable_abs_passTime_sub_dist X x y

theorem tube_measure_ge_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) {a C : ℝ} (ha : 0 < a) {t : ℝ}
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Y ω)) ∂P ≤ ENNReal.ofReal C) :
    P {ω | t ≤ Y ω} ≤ ENNReal.ofReal (C * Real.exp (-a * t)) := by
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (a * Y ω))) P :=
    (hY.const_mul a).exp.ennreal_ofReal
  have hpos := Real.exp_pos (a * t)
  calc
    _ ≤ P {ω | ENNReal.ofReal (Real.exp (a * t)) ≤ ENNReal.ofReal (Real.exp (a * Y ω))} :=
      measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hω ha.le))
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (a * Y ω)) ∂P) /
        ENNReal.ofReal (Real.exp (a * t)) :=
      meas_ge_le_lintegral_div hf (by simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using hpos)
        ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * Real.exp (-a * t)) := by
      rw [show -a * t = -(a * t) by ring, Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos
        hpos]
      exact ENNReal.div_le_div_right h _

end FPPFluctuations.Tube
