/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Flat.Endpoints
import LeanPool.FPPFluctuations.Flat.Upper
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.Direction.StripRoute
import LeanPool.FPPFluctuations.Cells.Rect
import LeanPool.FPPFluctuations.Tube.Probability
import LeanPool.FPPFluctuations.Tube.Tails
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.Tube.Detour
import LeanPool.FPPFluctuations.Tube.Scales
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.Translation
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Os.Basic

/-! # The rectangle, strip, and cost comparison estimates used for flat confinement -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Metric
open IsotropicVariance.Paper.Proofs
open FPPFluctuations.Strip FPPFluctuations.Shift FPPFluctuations.Record
open FPPFluctuations.Cells FPPFluctuations.Exp FPPFluctuations.Tube FPPFluctuations.Direction
open scoped ENNReal

namespace FPPFluctuations.Flat

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

theorem flat_vert_translate_pt (a t y : ℝ) :
    AffineIsometryEquiv.constVAdd ℝ (Pt 1) (pt 0 a) (pt t y) = pt t (a + y) := by
  change pt 0 a + pt t y = _
  rw [← tube_pt_eta (pt 0 a + pt t y)]
  congr 1
  simp only [Pt.lon_add, tube_lon_pt, zero_add]

theorem flat_competitor_tail (M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hM :
  X.IsUpperBound M) :
    ∃ k : ℝ, 0 < k ∧ ∀ n : ℝ, 3 ≤ n → IsRecord X n → ∀ a s : ℝ, 0 ≤ s →
      X.P {ω | s ≤ (stripDist M (X.ρ ω) n (pt 0 a) (pt n a) - n) / envelope X n} ≤
        ENNReal.ofReal (2 * Real.exp (-k * s)) := by
  obtain ⟨K, hK, hupper⟩ := flat_isOs_strip_competitor M X hnorm hM
  refine ⟨1 / K, by positivity, fun n hn hrec a s _ => ?_⟩
  have hQ : 0 < envelope X n := zero_lt_one.trans_le (flat_envelope_one_le X hrec.1)
  let V (ω : X.Ω) := stripDist M (X.ρ ω) n (pt 0 a) (pt n a) - n
  have hmp := X.measurePreserving_act _ (Gain.isProperRigidMotion_shiftBy (pt 0 a))
  have hv : V = fun ω => stripDist M (X.ρ (X.act (Gain.shiftBy (pt 0 a)) ω)) n 0 (n • e₁) - n := by
    have hzero : (0 : Pt 1) = pt 0 0 := (by simp [pt, Pt.mk] : pt 0 0 = (0 : Pt 1)).symm
    have he : n • (e₁ : Pt 1) = pt n 0 := by
      rw [← tube_pt_eta (n • (e₁ : Pt 1))]
      simp [trv]
    funext ω
    unfold V stripDist
    congr 1
    rw [Gain.e1Slab_passTime_translate (v := pt 0 a) rfl 0 n M (Gain.ρ_act_shiftBy X (pt 0 a) ω),
      hzero, he]
    rw [show (pt 0 0 : Pt 1) + pt 0 a = pt 0 a by rw [← hzero, zero_add],
      show pt n 0 + pt 0 a = pt n a by
        rw [add_comm]
        have h := flat_vert_translate_pt a n 0
        change pt 0 a + pt n 0 = pt n (a + 0) at h
        simpa only [add_zero] using h]
  have h := Infra.Os.isOs_comp_measurePreserving hmp (hupper n hn hrec)
  rw [← hv] at h
  have hlin : (∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / K) * V ω / envelope X n)) ∂X.P) ≤
      ENNReal.ofReal 2 := by
    have hh := h.2
    simp only [Real.rpow_one] at hh
    norm_num
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans hh
    rw [inv_mul_eq_div, div_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (mul_pos hK hQ).le
  exact tube_normalized_tail h.1 hQ hQ (by positivity) (by positivity) le_rfl le_rfl (by norm_num)
    hlin s

/-- Bounds for all the singleton-to-rectangle errors in the extended chord construction. -/
theorem flat_rectangle_tail (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {D : ℝ} (hD : 1 ≤ D) :
    ∃ k C N : ℝ, 0 < k ∧ 1 ≤ C ∧ ∀ n : ℝ, N ≤ n → 1 ≤ n →
      ∀ (p q : Pt 1) (J : Set (Pt 1)), n ≤ dist p q → dist p q ≤ D * n → IsRectBox J q →
      (∀ z ∈ J, ∀ z' ∈ J, dist z z' ≤ dist p q / 128) →
      (∀ z ∈ J, infDist z (line[ℝ, p, q] : Set (Pt 1)) ≤ wScale X n) →
      (∀ z ∈ J, dist p z ≤ D * n) → ∀ t : ℝ,
      X.P {ω | t ≤ cellDev X {p} J ω / envelope X n} ≤ ENNReal.ofReal (C * Real.exp (-k * t)) := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨lam, C, e, L, hlam, he, hrect⟩ := lintegral_exp_rectDev_of_trialScale.{u} m M 1 1 D
    one_pos one_pos hD
  obtain ⟨N, hN⟩ := eventually_atTop.mp (flat_eventually_envelope_le X hnorm hm hX he)
  refine ⟨lam / D, max C 1, max L N, div_pos hlam hD₀, le_max_right _ _, ?_⟩
  intro n hn h1 p q J hc hl hJ hdiam hline hpair t
  let Q := envelope X n
  let s := dist p q
  have hn₀ : 0 < n := zero_lt_one.trans_le h1
  have hQ := zero_lt_one.trans_le (flat_envelope_one_le X h1)
  obtain ⟨hql, hqu, hwu⟩ := tube_trial_scale_compare hn₀ hQ.le hn₀.le hc hl hD
  have hqn : trialQ n Q n = Q := by rw [trialQ, div_self hn₀.ne', Real.one_rpow, one_mul]
  rw [hqn] at hql hqu
  have hM : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure X.P
    exact hm.le.trans ((hX ω 0).1.trans (hX ω 0).2)
  have hcomp : (lam / D) * trialQ n Q s ≤ lam * Q := by
    calc
      _ ≤ (lam / D) * (D * Q) := mul_le_mul_of_nonneg_left hqu (by positivity)
      _ = _ := by field_simp
  refine tube_normalized_tail (tube_aemeasurable_cellDev X hM (fun ω x => (hX ω x).2)
    (fun z hz y hy => (mem_singleton_iff.mp hz).symm ▸ hpair y hy)) hQ (hQ.trans_le hql) hlam
    (div_pos hlam hD₀) hcomp (le_max_left _ _) (le_max_right _ _) ?_ t
  refine hrect X hnorm hm hX n Q ((le_max_left _ _).trans hn) (trialScale_envelope X h1)
    (hN n ((le_max_right _ _).trans hn)) s (by simpa only [one_mul] using hc) hl p q {p} J rfl
    (tube_singleton_isRectBox p) hJ ?_ hdiam ?_ ?_
  · intro z hz z' hz'
    rw [mem_singleton_iff.mp hz, mem_singleton_iff.mp hz', dist_self]
    positivity
  · intro z hz
    rw [mem_singleton_iff.mp hz, one_mul]
    exact tube_infDist_first_le.trans (by rw [dist_self]; exact Real.sqrt_nonneg _)
  · intro z hz
    have hw : wScale X n ≤ trialW n Q s := by
      simpa only [wScale, trialW, trialQ, div_self hn₀.ne', Real.one_rpow, one_mul, Q] using hwu
    simpa only [one_mul] using (hline z hz).trans hw

/-- Cutting a strip route gives a free two-piece cost bounded by the strip competitor plus two. -/
theorem flat_route_free_cost (X : Setting.{u} 1) {m M n a : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hn : 0 < n) (ω : X.Ω)
    {γ : RectifiableCurve (Pt 1)} (hγ : IsStripRoute M (X.ρ ω) n a 1 γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    X.passTime ω (pt 0 a) (γ.toFun t) + X.passTime ω (γ.toFun t) (γ.toFun 1) ≤
      stripDist M (X.ρ ω) n (pt 0 a) (pt n a) + 2 := by
  have hσ := flat_densityBounds X hm hX ω
  have hs : ∀ {y z}, y ∈ strip n → z ∈ strip n → X.passTime ω y z ≤ stripDist M (X.ρ ω) n y z := by
    intro y z hy hz
    rw [strip_eq_set] at hy hz
    exact flat_free_le_slabTime X (fun ω x => (hX ω x).2) (e1Slab 0 n) hn ω hy hz
  have h := direction_strip_ordered_defect hσ hn.le zero_le_one hγ ht ⟨ht.2, le_rfl⟩
  have h₁ := direction_strip_terminal_cost_le hσ hn.le zero_le_one hγ (w := pt n a) rfl
  have h₂ := hs (pt_zero_mem_strip hn.le a) (hγ.2.2.1 t ht)
  have h₃ := hs (hγ.2.2.1 t ht) (hγ.2.2.1 1 ⟨zero_le_one, le_rfl⟩)
  linarith only [h, h₁, h₂, h₃]

end FPPFluctuations.Flat
