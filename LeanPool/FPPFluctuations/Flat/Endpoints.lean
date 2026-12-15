/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Flat.Defs
public import LeanPool.FPPFluctuations.Exp.Defs
public import LeanPool.FPPFluctuations.Cells.Defs
public import LeanPool.FPPFluctuations.Shift.Defs
public import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Cells.Main
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.SetTime
import Mathlib.Algebra.Order.Round

/-! # Terminal cells for Lemma `flat` -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Metric
open FPPFluctuations.Strip FPPFluctuations.Shift FPPFluctuations.Record
open FPPFluctuations.Cells FPPFluctuations.Exp FPPFluctuations.Tube
open scoped ENNReal

namespace FPPFluctuations.Flat

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

theorem flat_densityBounds (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (ω : X.Ω) : DensityBounds m M (X.ρ ω) :=
  ⟨hm, X.measurable_ρ.comp (measurable_const.prodMk measurable_id),
    fun x => (hX ω x).1, fun x => (hX ω x).2⟩

theorem flat_envelope_one_le (X : Setting.{u} 1) {n : ℝ} (hn : 1 ≤ n) : 1 ≤ envelope X n :=
  (Real.one_le_rpow hn (by norm_num [rhoExp])).trans (trialScale_envelope X hn).2.1

theorem flat_wScale_sq (X : Setting.{u} 1) {n : ℝ} (hn : 1 ≤ n) :
    wScale X n ^ 2 = n * envelope X n :=
  Real.sq_sqrt (mul_nonneg (by linarith) (zero_le_one.trans (flat_envelope_one_le X hn)))

theorem flat_eventually_envelope_le (X : Setting.{u} 1) {m M e : ℝ} (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (he : 0 < e) :
    ∀ᶠ n in atTop, envelope X n ≤ e * n := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_envelope_div X hnorm hm
    hX).eventually_lt_const he]
    with n hn h
  exact ((div_lt_iff₀ (zero_lt_one.trans_le hn)).mp h).le

theorem flat_rv_bounds (X : Setting.{u} 1) {m M n : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hn : 0 ≤ n) (a : ℝ) (ω : X.Ω) :
    m * n ≤ flatRV X M n a ω ∧ flatRV X M n a ω ≤ M * n := by
  simpa only [flatRV, flat, tube_lon_pt, sub_zero] using
    toTerminal_bounds (flat_densityBounds X hm hX ω) (pt_zero_mem_strip hn a)

theorem flat_le_stripDist (X : Setting.{u} 1) {m M n : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hn : 0 ≤ n) (a : ℝ) (ω : X.Ω)
    (y : Pt 1) (hy : Pt.lon y = n) : flatRV X M n a ω ≤ stripDist M (X.ρ ω) n (pt 0 a) y := by
  have hσ := flat_densityBounds X hm hX ω
  change toTerminal M (X.ρ ω) n (pt 0 a) ≤ _
  apply ciInf_le _ (⟨y, hy⟩ : terminal n)
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hz : (z : Pt 1) ∈ strip n := ⟨by rw [z.property]; exact hn, z.property.le⟩
  exact (mul_nonneg hm.le dist_nonneg).trans (mul_dist_le_stripDist hσ (pt_zero_mem_strip hn a) hz)

theorem flat_free_le_slabTime (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M)
    (sl : Slab 1) (hw : 0 < sl.width) (ω : X.Ω) {x y : Pt 1} (hx : x ∈ sl.set) (hy : y ∈ sl.set) :
    X.passTime ω x y ≤ X.slabTime M sl ω x y := by
  rw [← X.setTime_slab sl hw M ω]
  exact X.passTime_le_setTime hM (Infra.Slab.isClosed_slab_set sl) (Infra.Slab.convex_slab_set sl)
    ω hx hy

theorem flat_width_pos (X : Setting.{u} 1) {n : ℝ} (hn : 1 ≤ n) : 0 < wScale X n :=
  Real.sqrt_pos_of_pos (mul_pos (zero_lt_one.trans_le hn) (zero_lt_one.trans_le
    (flat_envelope_one_le X hn)))

theorem flat_exists_terminal_cell {n a W : ℝ} (hW : 0 < W) {y : Pt 1} (hy : Pt.lon y = n) :
    ∃ j : ℤ, y ∈ vseg n (a + (j : ℝ) * W) W := by
  let j := round ((trv y - a) / W)
  refine ⟨j, hy, ?_⟩
  have h := mul_le_mul_of_nonneg_right (abs_sub_round ((trv y - a) / W)) hW.le
  have he : |((trv y - a) / W - (j : ℝ)) * W| ≤ 1 / 2 * W := by
    rw [abs_mul, abs_of_pos hW]
    exact h
  rw [sub_mul, div_mul_cancel₀ _ hW.ne'] at he
  convert he using 2 <;> ring

theorem flat_terminal_curvature (X : Setting.{u} 1) {n a D : ℝ} (hn : 1 ≤ n) (hD : 0 < D)
    {j : ℤ} {y : Pt 1} (hy : y ∈ vseg n (a + (j : ℝ) * wScale X n) (wScale X n))
    (hd : dist (pt 0 a) y ≤ D * n) :
    n + (((j : ℝ) ^ 2 / 2 - 1 / 4) / (2 * D)) * envelope X n ≤ dist (pt 0 a) y := by
  let W := wScale X n
  have hW := flat_width_pos X hn
  have hQ := flat_wScale_sq X hn
  have hd' := tube_lon_add_le_dist (p := pt 0 a) (q := y)
    (by rw [tube_lon_pt, hy.1, sub_zero]; linarith) hd
  rw [tube_lon_pt, tube_trv_pt, hy.1, sub_zero] at hd'
  have ht := abs_sub (trv y - a) (trv y - (a + (j : ℝ) * W))
  rw [show trv y - a - (trv y - (a + (j : ℝ) * W)) = (j : ℝ) * W by ring,
    abs_mul, abs_of_pos hW] at ht
  have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg (j : ℝ)) hW.le)
    (ht.trans (add_le_add_right hy.2 _)) 2
  rw [mul_pow, sq_abs] at hsq
  have he : ((j : ℝ) ^ 2 / 2 - 1 / 4) * W ^ 2 ≤ (trv y - a) ^ 2 := by
    nlinarith only [hsq, sq_nonneg (|trv y - a| - W / 2), sq_abs (trv y - a)]
  calc
    _ = n + (((j : ℝ) ^ 2 / 2 - 1 / 4) * W ^ 2) / (2 * (D * n)) := by
      rw [show W ^ 2 = n * envelope X n from hQ]
      field_simp
    _ ≤ _ := (add_le_add_right (div_le_div_of_nonneg_right he (show 0 ≤ 2 * (D * n) by positivity))
      n).trans hd'

/-- The constants in the endpoint-cell estimate may depend on the deterministic slope bound. -/
theorem flat_terminal_cell_exp (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {B : ℝ} (hB : 0 < B) :
    ∃ C n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → 1 ≤ n → ∀ a : ℝ, ∀ j : ℤ,
      |(j : ℝ) * wScale X n| ≤ B * n →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (cellDev X (vseg 0 a (wScale X n))
        (vseg n (a + (j : ℝ) * wScale X n) (wScale X n)) ω / envelope X n)) ∂X.P) ≤ ENNReal.ofReal
          C := by
  obtain ⟨C, e, L, he, hc⟩ := cell_estimate_holds.{u} m M B 1 1 hB one_pos one_pos le_rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (flat_eventually_envelope_le X hnorm hm hX he)
  refine ⟨C, max N L, fun n hn hn₁ a j hj => ?_⟩
  have hn₀ : 0 < n := zero_lt_one.trans_le hn₁
  have hq : trialQ n (envelope X n) n = envelope X n := by rw [trialQ, div_self hn₀.ne',
    Real.one_rpow, one_mul]
  have hw : trialW n (envelope X n) n = wScale X n := by rw [trialW, hq, wScale]
  have h := hc X hnorm hm hX n (envelope X n) ((le_max_right _ _).trans hn)
    (trialScale_envelope X hn₁) (hN n ((le_max_left _ _).trans hn)) n (by rw [one_mul]) le_rfl
  rw [hw, hq] at h
  simpa only [zero_add, add_sub_cancel_left, one_mul] using h 0 a (a + (j : ℝ) * wScale X n)
    (wScale X n) (wScale X n) le_rfl le_rfl (by simpa only [add_sub_cancel_left] using hj)

end FPPFluctuations.Flat
