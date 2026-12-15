/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntPinLogic.Clipping
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanPool.FPPFluctuations.Lattice.PowGain.Comparison
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Marginalization of the bounded, clipped copy comparison on a finite lag interval. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPLattice

private theorem pin_gain_clip_coe (H z : ℝ) :
    intClipCost H (z : EReal) = max (-H) (min H z) := by
  have hm : Monotone (fun v : ℝ => (v : EReal)) :=
    fun _ _ h => EReal.coe_le_coe_iff.mpr h
  unfold intClipCost
  rw [← hm.map_min, ← hm.map_max, EReal.toReal_coe]

private theorem pin_gain_clip_mono (H : ℝ) : Monotone (intClipCost H) := by
  intro x y hxy
  unfold intClipCost
  apply EReal.toReal_le_toReal (max_le_max le_rfl (min_le_min le_rfl hxy))
  · exact ne_of_gt ((EReal.coe_ne_bot _).bot_lt.trans_le (le_max_left _ _))
  · have h : max (↑(-H) : EReal) (min (↑H : EReal) y) ≤ ↑(max (-H) H) :=
      max_le ((EReal.coe_le_coe_iff).2 (le_max_left _ _))
        ((min_le_left _ _).trans ((EReal.coe_le_coe_iff).2 (le_max_right _ _)))
    exact ne_of_lt (h.trans_lt (lt_top_iff_ne_top.mpr (EReal.coe_ne_top _)))

private theorem pin_gain_max_min_add_le (H z l : ℝ) (hl : 0 ≤ l) :
    max (-H) (min H (z + l)) ≤ max (-H) (min H z) + l := by
  apply max_le
  · linarith only [le_max_left (-H) (min H z), hl]
  · rcases le_total H z with hz | hz
    · rw [min_eq_left hz]
      linarith only [min_le_left H (z + l), le_max_right (-H) H, hl]
    · rw [min_eq_right hz]
      linarith only [min_le_right H (z + l), le_max_right (-H) z]

private theorem pin_gain_clip_add_le {H l : ℝ} (hH : 0 ≤ H) (hl : 0 ≤ l)
    {x u : EReal} (h : x ≤ u + (l : EReal)) :
    intClipCost H x ≤ intClipCost H u + l := by
  induction u using EReal.rec with
  | bot =>
    rw [EReal.bot_add] at h
    rw [le_bot_iff.mp h]
    linarith only [hl]
  | coe u =>
    rw [← EReal.coe_add] at h
    refine (pin_gain_clip_mono H h).trans ?_
    rw [pin_gain_clip_coe, pin_gain_clip_coe]
    exact pin_gain_max_min_add_le H u l hl
  | top =>
    have ht : intClipCost H (⊤ : EReal) = H := by
      rw [intClipCost, min_eq_left le_top, max_eq_right (EReal.coe_le_coe_iff.mpr (by linarith)),
        EReal.toReal_coe]
    rw [ht]
    linarith only [(abs_le.mp (int_abs_clipCost_le hH x)).2, hl]

private theorem pin_gain_clip_save {H u l : ℝ} (hu₁ : -H + 2 ≤ u) (hu₂ : u ≤ H)
    (hl : 0 ≤ l) {x : EReal} (h : x + (2 : EReal) ≤ (u : EReal) + (l : EReal)) :
    intClipCost H x + 2 ≤ intClipCost H (u : EReal) + l := by
  have hx : x ≤ ((u + l - 2 : ℝ) : EReal) := by
    have hh := add_le_add_left h ((-2 : ℝ) : EReal)
    rw [add_assoc, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_add,
      show (2 : ℝ) + -2 = 0 by norm_num, EReal.coe_zero, add_zero, ← EReal.coe_add,
      ← EReal.coe_add, ← sub_eq_add_neg] at hh
    exact hh
  have hu : -H ≤ u := by linarith only [hu₁]
  have hlower : -H ≤ u + l - 2 := by linarith only [hl, hu₁]
  have hb := pin_gain_clip_mono H hx
  rw [pin_gain_clip_coe, max_eq_right (le_min (hu.trans hu₂) hlower)] at hb
  rw [pin_gain_clip_coe, min_eq_right hu₂, max_eq_right hu]
  linarith only [hb.trans (min_le_right H (u + l - 2))]

private theorem pin_gain_clip_lag_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ} (hH : 0 ≤ H)
    {x y : Ω → EReal} (hx : Measurable x) (hy : Measurable y) :
    let A := fun z : ℝ × Ω => intClipCost H (min (x z.2) (y z.2 + (z.1 : EReal)))
    let J := volume.restrict (Ioc (-H) H)
    Integrable A (J.prod P) ∧
      (∫ c, ∫ ω, A (c, ω) ∂P ∂J) = ∫ ω, intLagCost H (x ω) (y ω) ∂P := by
  dsimp only
  let J := volume.restrict (Ioc (-H) H)
  let A := fun z : ℝ × Ω => intClipCost H (min (x z.2) (y z.2 + (z.1 : EReal)))
  have hm : Measurable A := (pin_gain_clip_mono H).measurable.comp
    ((hx.comp measurable_snd).min ((hy.comp measurable_snd).add measurable_fst.coe_real_ereal))
  have hi : Integrable A (J.prod P) := (integrable_const H).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact int_abs_clipCost_le hH _)
  refine ⟨hi, ?_⟩
  rw [integral_integral_swap hi]
  simp only [intLagCost, intervalIntegral.integral_of_le (by linarith only [hH] : -H ≤ H)]

/-- Bound the clipped expectation using a lagwise measure-preserving fill and a
jointly measurable witness for an interior, two-unit saving. -/
theorem int_pin_gain_clip_comparison {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H p δ : ℝ} (hH : 0 ≤ H) (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (x u v : Ω → EReal) (hx : Measurable x) (hu : Measurable u) (hv : Measurable v)
    (L : ℝ × Ω → ℝ≥0∞) (hL : Measurable L)
    (hbudget : (∫⁻ c, ∫⁻ ω, L (c, ω) ∂P) ≤ ENNReal.ofReal δ)
    (S : Set (ℝ × Ω)) (hS : MeasurableSet S)
    (hmass : 1 / 2 ≤ ((volume.restrict (Ioc (-H) H)).prod P).real S)
    (hinterior : ∀ c ω, (c, ω) ∈ S →
      ∃ b : ℝ, -H + 2 ≤ b ∧ b ≤ H ∧ min (u ω) (v ω + (c : EReal)) = (b : EReal))
    (hcopy : ∀ᵐ c : ℝ ∂volume,
      ∃ fill : Ω × Ω → Ω, MeasurePreserving fill (P.prod P) P ∧
        ∀ᵐ ω ∂P,
          let U := min (u ω) (v ω + (c : EReal))
          let X := fun ξ => min (x (fill (ω, ξ))) (v (fill (ω, ξ)) + (c : EReal))
          (∀ ξ, X ξ ≤ U + (L (c, ω) : EReal)) ∧
          ((c, ω) ∈ S → ENNReal.ofReal p ≤ P {ξ | X ξ + 2 ≤ U + (L (c, ω) : EReal)})) :
    (∫ ω, intLagCost H (x ω) (v ω) ∂P) + (p - δ) ≤
      ∫ ω, intLagCost H (u ω) (v ω) ∂P := by
  let X := fun c ω => intClipCost H (min (x ω) (v ω + (c : EReal)))
  let U := fun c ω => intClipCost H (min (u ω) (v ω + (c : EReal)))
  obtain ⟨hiX, heX⟩ := pin_gain_clip_lag_integral (P := P) hH hx hv
  obtain ⟨hiU, heU⟩ := pin_gain_clip_lag_integral (P := P) hH hu hv
  have hLfin : ∀ᵐ c : ℝ ∂volume, (∫⁻ ω, L (c, ω) ∂P) < ⊤ :=
    ae_lt_top hL.lintegral_prod_right' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
  have hc : ∀ᵐ c : ℝ ∂volume,
      (∫ ω, X c ω ∂P) - (∫ ω, U c ω ∂P) ≤
        (∫ ω, (L (c, ω)).toReal ∂P) - 2 * p * P.real (Prod.mk c ⁻¹' S) := by
    filter_upwards [hcopy, hLfin] with c hcopyc hfin
    obtain ⟨fill, hfill, hpoint⟩ := hcopyc
    have hLc : Measurable (fun ω => L (c, ω)) := hL.comp measurable_prodMk_left
    have hLt : ∀ᵐ ω ∂P, L (c, ω) < ⊤ := ae_lt_top hLc hfin.ne
    have hmX : Measurable (X c) :=
      (pin_gain_clip_mono H).measurable.comp (hx.min (hv.add_const _))
    have hmU : Measurable (U c) :=
      (pin_gain_clip_mono H).measurable.comp (hu.min (hv.add_const _))
    have hb (z : EReal) : ‖intClipCost H z‖ ≤ H := by
      rw [Real.norm_eq_abs]
      exact int_abs_clipCost_le hH z
    refine pow_gain_lag_expectation_le (X c) (U c) hmX
      ((integrable_const H).mono' hmX.aestronglyMeasurable (ae_of_all _ fun ω => hb _))
      ((integrable_const H).mono' hmU.aestronglyMeasurable (ae_of_all _ fun ω => hb _))
      fill hfill _ hLc hfin.ne _ (measurable_prodMk_left hS) p hp ?_ ?_
    · filter_upwards [hpoint, hLt] with ω hw ht
      exact ae_of_all _ fun ξ => by
        rw [← EReal.coe_ennreal_toReal ht.ne, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact pin_gain_clip_add_le hH ENNReal.toReal_nonneg
          (by simpa only [EReal.coe_ennreal_toReal ht.ne] using hw.1 ξ)
    · filter_upwards [hpoint, hLt] with ω hw ht hs
      obtain ⟨b, hb₁, hb₂, hb₃⟩ := hinterior c ω hs
      refine (hw.2 hs).trans (measure_mono ?_)
      intro ξ hξ
      change _ + (2 : EReal) ≤ _ + (L (c, ω) : EReal) at hξ
      rw [hb₃, ← EReal.coe_ennreal_toReal ht.ne] at hξ
      change X c (fill (ω, ξ)) + 2 ≤ U c ω + (L (c, ω)).toReal
      dsimp only [U, X]
      rw [hb₃]
      exact pin_gain_clip_save hb₁ hb₂ ENNReal.toReal_nonneg hξ
  have hiX' := hiX.integral_prod_left
  have hiU' := hiU.integral_prod_left
  have h := pow_gain_integrate_lag_loss H _ (hiX'.sub hiU') hL hδ hp hbudget hS hmass hc
  change (∫ c in Ioc (-H) H, (∫ ω, X c ω ∂P) - (∫ ω, U c ω ∂P)) ≤ δ - p at h
  rw [integral_sub hiX' hiU', heX, heU] at h
  linarith only [h]

end FPPLattice
