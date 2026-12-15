/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Clipped lag integrals and a one-sided comparison in their first entry. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPLattice

/-- Clip an extended real cost to the prescribed real interval. -/
@[expose] noncomputable def intClipCost (H : ℝ) (z : EReal) : ℝ :=
  (max (↑(-H) : EReal) (min (↑H : EReal) z)).toReal

/-- The integral of the clipped minimum over the lag interval. -/
@[expose] noncomputable def intLagCost (H : ℝ) (x y : EReal) : ℝ :=
  ∫ c in (-H)..H, intClipCost H (min x (y + (c : EReal)))

private theorem int_clipCost_monotone (H : ℝ) : Monotone (intClipCost H) := by
  intro x y hxy
  apply EReal.toReal_le_toReal (max_le_max le_rfl (min_le_min le_rfl hxy))
  · exact ne_of_gt ((EReal.coe_ne_bot _).bot_lt.trans_le (le_max_left _ _))
  · have h : max (↑(-H) : EReal) (min (↑H : EReal) y) ≤ ↑(max (-H) H) :=
      max_le ((EReal.coe_le_coe_iff).2 (le_max_left _ _))
        ((min_le_left _ _).trans ((EReal.coe_le_coe_iff).2 (le_max_right _ _)))
    exact ne_of_lt (h.trans_lt (lt_top_iff_ne_top.mpr (EReal.coe_ne_top _)))

theorem int_abs_clipCost_le {H : ℝ} (hH : 0 ≤ H) (z : EReal) :
    |intClipCost H z| ≤ H := by
  have hh : -H ≤ H := by linarith
  have hlo : (↑(-H) : EReal) ≤ max (↑(-H) : EReal) (min (↑H : EReal) z) :=
    le_max_left _ _
  have hhi : max (↑(-H) : EReal) (min (↑H : EReal) z) ≤ ↑H :=
    max_le (EReal.coe_le_coe_iff.mpr hh) (min_le_left _ _)
  have hn : max (↑(-H) : EReal) (min (↑H : EReal) z) ≠ ⊥ :=
    ne_of_gt ((bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)).trans_le hlo)
  have ht : max (↑(-H) : EReal) (min (↑H : EReal) z) ≠ ⊤ :=
    ne_of_lt (hhi.trans_lt (lt_top_iff_ne_top.mpr (EReal.coe_ne_top _)))
  unfold intClipCost
  exact abs_le.mpr ⟨by simpa only [EReal.toReal_coe] using
    EReal.toReal_le_toReal hlo (EReal.coe_ne_bot _) ht,
    by simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hhi hn (EReal.coe_ne_top _)⟩

private theorem int_measurable_clipCost (H : ℝ) : Measurable (intClipCost H) :=
  (int_clipCost_monotone H).measurable

private theorem int_intervalIntegrable_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have hc : IntervalIntegrable (fun _ => C) volume a b := intervalIntegrable_const
  exact (intervalIntegrable_iff.mp hc).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x)

theorem int_abs_lagCost_le {H : ℝ} (hH : 0 ≤ H) (x y : EReal) :
    |intLagCost H x y| ≤ 2 * H ^ 2 := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -H) (b := H) (f := fun c => intClipCost H (min x (y + (c : EReal))))
    (fun c _ => by rw [Real.norm_eq_abs]; exact int_abs_clipCost_le hH _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ H - -H)] at hb
  unfold intLagCost
  nlinarith only [hb]

theorem int_measurable_lagCost_comp {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → EReal}
    (H : ℝ) (hH : 0 ≤ H) (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => intLagCost H (X ω) (Y ω) := by
  have hm : Measurable (fun z : Ω × ℝ =>
      intClipCost H (min (X z.1) (Y z.1 + (z.2 : EReal)))) :=
    (int_measurable_clipCost H).comp
      ((hX.comp measurable_fst).min ((hY.comp measurable_fst).add
        measurable_snd.coe_real_ereal))
  have hi := hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (-H) H))
  simpa only [intLagCost, intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
    using hi.measurable

theorem int_integrable_lagCost_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → EReal} {H : ℝ}
    (hH : 0 ≤ H) (hX : Measurable X) (hY : Measurable Y) :
    Integrable (fun ω => intLagCost H (X ω) (Y ω)) P :=
  (integrable_const (2 * H ^ 2)).mono'
    (int_measurable_lagCost_comp H hH hX hY).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact int_abs_lagCost_le hH _ _)

/-- The length of lags for which the first cost is at most the lagged second cost. -/
@[expose] noncomputable def intLagWeight (H d : ℝ) : ℝ :=
  H - max (-H) (min H d)

theorem int_lagWeight_bounds {H : ℝ} (hH : 0 ≤ H) (d : ℝ) :
    0 ≤ intLagWeight H d ∧ intLagWeight H d ≤ 2 * H := by
  have hlow : -H ≤ max (-H) (min H d) := le_max_left _ _
  have hupp : max (-H) (min H d) ≤ H := max_le (by linarith) (min_le_left _ _)
  unfold intLagWeight
  exact ⟨by linarith only [hupp], by linarith only [hlow]⟩

theorem int_lagWeight_antitone (H : ℝ) : Antitone (intLagWeight H) := by
  intro x y hxy
  exact sub_le_sub_left (max_le_max le_rfl (min_le_min le_rfl hxy)) _

/-- The first-entry switch gives an upper bound by the difference of the
clipped first costs times the lag length at the baseline first cost. -/
theorem int_lagCost_sub_le {H : ℝ} (hH : 0 ≤ H) (x' x y : ℝ) :
    intLagCost H (x' : EReal) (y : EReal) - intLagCost H (x : EReal) (y : EReal) ≤
      intLagWeight H (x - y) * (intClipCost H (x' : EReal) - intClipCost H (x : EReal)) := by
  let s := max (-H) (min H (x - y))
  let D := intClipCost H (x' : EReal) - intClipCost H (x : EReal)
  let f (z c : ℝ) := intClipCost H (min (z : EReal) ((y : EReal) + (c : EReal)))
  let d (c : ℝ) := f x' c - f x c
  have hs₁ : -H ≤ s := le_max_left _ _
  have hs₂ : s ≤ H := max_le (by linarith) (min_le_left _ _)
  have hf (z a b : ℝ) : IntervalIntegrable (f z) volume a b :=
    int_intervalIntegrable_bounded
      ((int_measurable_clipCost H).comp
        (measurable_const.min (measurable_const.add measurable_coe_real_ereal)))
      (fun _ => int_abs_clipCost_le hH _)
  have hd (a b : ℝ) : IntervalIntegrable d volume a b := (hf x' a b).sub (hf x a b)
  have hlo : (∫ c in (-H)..s, d c) ≤ 0 := by
    simpa only [intervalIntegral.integral_zero] using
      (intervalIntegral.integral_mono_on_of_le_Ioo hs₁ (hd _ _) intervalIntegrable_const
        (g := fun _ => (0 : ℝ)) fun c hc => by
          have hcx : c < x - y := by
            rcases lt_max_iff.mp hc.2 with h | h
            · exact (hc.1.not_gt h).elim
            · exact h.trans_le (min_le_right _ _)
          have hyx : ((y : EReal) + (c : EReal)) ≤ (x : EReal) := by
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith only [hcx]
          dsimp only [d, f]
          rw [min_eq_right hyx]
          exact sub_nonpos.mpr (int_clipCost_monotone H (min_le_right _ _)))
  have hhi : (∫ c in s..H, d c) ≤ (H - s) * D := by
    rw [← show (∫ _ in s..H, D) = (H - s) * D from intervalIntegral.integral_const D]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hs₂ (hd _ _) intervalIntegrable_const
    intro c hc
    have hxc : x - y < c :=
      (min_lt_iff.mp ((le_max_right _ _).trans_lt hc.1)).resolve_left (not_lt_of_ge hc.2.le)
    have hxy : (x : EReal) ≤ ((y : EReal) + (c : EReal)) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith only [hxc]
    dsimp only [d, f, D]
    rw [min_eq_left hxy]
    exact sub_le_sub_right (int_clipCost_monotone H (min_le_left _ _)) _
  change (∫ c in (-H)..H, f x' c) - (∫ c in (-H)..H, f x c) ≤ (H - s) * D
  rw [← intervalIntegral.integral_sub (hf x' _ _) (hf x _ _)]
  change (∫ c in (-H)..H, d c) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hd (-H) s) (hd s H)]
  linarith only [hlo, hhi]

end FPPLattice
