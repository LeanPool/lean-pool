/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Sublevel
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd

/-! # A complex sublevel bound on a single short interval -/

public section
namespace ExponentialGraph
open Set MeasureTheory

/-- On an interval of length at most `lam/(4L)`, a point with derivative modulus
at least `lam` forces one real component of the derivative to have constant
sign and modulus at least `lam/4` on the interval. -/
theorem volume_complex_sublevel_short {f f' f'' : ℝ → ℂ} {a b L lam η : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hdd : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hL : ∀ t ∈ Icc a b, ‖f'' t‖ ≤ L) (hL₀ : 0 < L)
    (hlam : 0 < lam) (hη : 0 ≤ η) (hlen : b - a ≤ lam / (4 * L)) :
    volume {t ∈ Icc a b | ‖f t‖ ≤ η ∧ lam ≤ ‖f' t‖} ≤ ENNReal.ofReal (8 * η / lam) := by
  let S := {t ∈ Icc a b | ‖f t‖ ≤ η ∧ lam ≤ ‖f' t‖}
  change volume S ≤ _
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀, _, hlarge⟩ := hne
    have hdiff (t : ℝ) (ht : t ∈ Icc a b) : ‖f' t - f' t₀‖ ≤ lam / 4 := by
      have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hdd x hx).hasDerivWithinAt) hL ht₀ ht
      rw [Real.norm_eq_abs] at hmv
      have habs : |t - t₀| ≤ b - a := abs_le.mpr ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2,
        ht₀.1]⟩
      have hlen' : L * (b - a) ≤ lam / 4 := by
        have hh := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp hlen
        linarith only [hh]
      exact hmv.trans ((mul_le_mul_of_nonneg_left habs hL₀.le).trans hlen')
    let aRe := (f' t₀).re
    let aIm := (f' t₀).im
    have hcomp : lam / 2 ≤ |aRe| ∨ lam / 2 ≤ |aIm| := by
      have hh := hlarge.trans (Complex.norm_le_abs_re_add_abs_im (f' t₀))
      change lam ≤ |aRe| + |aIm| at hh
      by_contra! h
      linarith only [hh, h.1, h.2]
    have hdiffRe (t : ℝ) (ht : t ∈ Icc a b) : |(f' t).re - aRe| ≤ lam / 4 := by
      rw [show (f' t).re - aRe = (f' t - f' t₀).re from (Complex.sub_re _ _).symm]
      exact (Complex.abs_re_le_norm _).trans (hdiff t ht)
    have hdiffIm (t : ℝ) (ht : t ∈ Icc a b) : |(f' t).im - aIm| ≤ lam / 4 := by
      rw [show (f' t).im - aIm = (f' t - f' t₀).im from (Complex.sub_im _ _).symm]
      exact (Complex.abs_im_le_norm _).trans (hdiff t ht)
    have hbound {g g' : ℝ → ℝ} (hdg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
        (hg : ∀ t, |g t| ≤ ‖f t‖) (hs : lam / 2 ≤ |g' t₀|)
        (hdif : ∀ t ∈ Icc a b, |g' t - g' t₀| ≤ lam / 4) :
        volume S ≤ ENNReal.ofReal (8 * η / lam) := by
      have hsub : S ⊆ {t ∈ Icc a b | |g t| ≤ η} := fun t ht ↦ ⟨ht.1, (hg t).trans ht.2.1⟩
      have hEq : 2 * η / (lam / 4) = 8 * η / lam := by ring
      rw [← hEq]
      apply (measure_mono hsub).trans
      rcases le_abs.mp hs with h | h
      · apply volume_real_sublevel_of_deriv_ge hdg _ (by positivity) hη
        intro t ht
        linarith only [h, (abs_le.mp (hdif t ht)).1]
      · apply volume_real_sublevel_of_deriv_le hdg _ (by positivity) hη
        intro t ht
        linarith only [h, (abs_le.mp (hdif t ht)).2]
    rcases hcomp with hRe | hIm
    · exact hbound (g := fun t ↦ (f t).re) (g' := fun t ↦ (f' t).re)
        (fun t ht ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht))
        (fun t ↦ Complex.abs_re_le_norm _) hRe hdiffRe
    · exact hbound (g := fun t ↦ (f t).im) (g' := fun t ↦ (f' t).im)
        (fun t ht ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht))
        (fun t ↦ Complex.abs_im_le_norm _) hIm hdiffIm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

end ExponentialGraph
