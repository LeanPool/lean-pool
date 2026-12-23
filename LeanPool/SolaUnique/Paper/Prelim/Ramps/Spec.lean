/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Ramps
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Ramps and even cut-offs: values and slopes

This file proves the two characterization theorems of
`eq:ramps`:

* `ramp_spec`: the ramp `B_{κ,ℓ}(s) = min{1, (s-κ)_+/ℓ}` vanishes for `s ≤ κ`, equals one for
  `κ + ℓ ≤ s`, and on the open strip `κ < s < κ + ℓ` agrees near `s` with the affine map
  `t ↦ (t - κ)/ℓ`, hence has derivative `1/ℓ` there.
* `evenCutoff_spec`: the cut-off `χ_{k,h}(s) = 1 - B_{k,h}(s) - B_{k,h}(-s)` is even, equals one
  on `[-k, k]`, vanishes for `|s| ≥ k + h`, and has slope `-1/h` on `k < s < k + h` and `1/h` on
  `k < -s < k + h`. On each strip the other ramp vanishes near the point, so the slope comes from
  `ramp_spec` (and the chain rule for `s ↦ -s` on the left strip).
-/

public section

namespace PLaplace.Paper

/-- `eq:ramps`: `B_{κ,ℓ}` vanishes on `(-∞, κ]`, equals one on `[κ+ℓ, ∞)`
and has slope `1/ℓ` in between. -/
theorem ramp_spec (κ ℓ : ℝ) (hℓ : 0 < ℓ) :
    (∀ s, s ≤ κ → ramp κ ℓ hℓ s = 0) ∧ (∀ s, κ + ℓ ≤ s → ramp κ ℓ hℓ s = 1) ∧
      ∀ s, κ < s → s < κ + ℓ → HasDerivAt (ramp κ ℓ hℓ) (1 / ℓ) s := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs₁ hs₂ => ?_⟩
  · unfold ramp
    rw [max_eq_right (by linarith), zero_div, min_eq_right zero_le_one]
  · unfold ramp
    rw [max_eq_left (by linarith)]
    exact min_eq_left ((le_div_iff₀ hℓ).2 (by linarith))
  · have hd : HasDerivAt (fun t : ℝ => (t - κ) / ℓ) (1 / ℓ) s :=
      HasDerivAt.div_const (HasDerivAt.sub_const κ (hasDerivAt_id' s)) ℓ
    refine HasDerivAt.congr_of_eventuallyEq hd ?_
    filter_upwards [Ioo_mem_nhds hs₁ hs₂] with t ht
    unfold ramp
    rw [max_eq_left (by linarith [ht.1])]
    exact min_eq_right ((div_le_one hℓ).2 (by linarith [ht.2]))

/-- `eq:ramps`: `χ_{k,h}` is even, equals one on `[-k, k]`, vanishes outside
`(-k-h, k+h)` and has slope `∓1/h` on `{k < ±s < k+h}`. -/
theorem evenCutoff_spec (k h : ℝ) (hk : 0 < k) (hh : 0 < h) :
    (∀ s, evenCutoff k h hk hh (-s) = evenCutoff k h hk hh s) ∧
      (∀ s, |s| ≤ k → evenCutoff k h hk hh s = 1) ∧
      (∀ s, k + h ≤ |s| → evenCutoff k h hk hh s = 0) ∧
      (∀ s, k < s → s < k + h → HasDerivAt (evenCutoff k h hk hh) (-(1 / h)) s) ∧
      ∀ s, k < -s → -s < k + h → HasDerivAt (evenCutoff k h hk hh) (1 / h) s := by
  obtain ⟨hR₀, hR₁, hRd⟩ := ramp_spec k h hh
  refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs₁ hs₂ => ?_,
    fun s hs₁ hs₂ => ?_⟩
  · simp only [evenCutoff, neg_neg]
    ring
  · obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
    simp only [evenCutoff]
    rw [hR₀ s hs₂, hR₀ (-s) (by linarith)]
    ring
  · simp only [evenCutoff]
    rcases le_abs.1 hs with hs' | hs'
    · rw [hR₁ s hs', hR₀ (-s) (by linarith)]
      ring
    · rw [hR₀ s (by linarith), hR₁ (-s) hs']
      ring
  · refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.const_sub 1 (hRd s hs₁ hs₂)) ?_
    filter_upwards [Ioi_mem_nhds (show -k < s by linarith)] with t ht
    simp only [evenCutoff]
    rw [hR₀ (-t) (by linarith [Set.mem_Ioi.1 ht])]
    ring
  · have hd : HasDerivAt (fun t : ℝ => 1 - ramp k h hh (-t)) (1 / h) s :=
      HasDerivAt.congr_deriv
        (HasDerivAt.const_sub 1 (HasDerivAt.comp (x := s) (h₂ := ramp k h hh)
          (h := fun t : ℝ => -t) (hRd (-s) hs₁ hs₂) (hasDerivAt_neg' s)))
        (by ring)
    refine HasDerivAt.congr_of_eventuallyEq hd ?_
    filter_upwards [Iio_mem_nhds (show s < k by linarith)] with t ht
    simp only [evenCutoff]
    rw [hR₀ t (le_of_lt (Set.mem_Iio.1 ht))]
    ring


/-- The even height cutoff takes values in the unit interval. -/
theorem evenCutoffN_bounds (N : ℝ) (hN : 0 < N) (s : ℝ) :
    0 ≤ evenCutoffN N hN s ∧ evenCutoffN N hN s ≤ 1 := by
  have hb (t : ℝ) : 0 ≤ ramp N N hN t ∧ ramp N N hN t ≤ 1 :=
    ⟨by unfold ramp; positivity, min_le_left _ _⟩
  have hl := (ramp_spec N N hN).1
  unfold evenCutoffN evenCutoff
  rcases le_total s 0 with hs | hs
  · rw [hl _ (hs.trans hN.le), sub_zero]
    exact ⟨sub_nonneg.mpr (hb _).2, sub_le_self _ (hb _).1⟩
  · rw [hl _ (by linarith : -s ≤ N), sub_zero]
    exact ⟨sub_nonneg.mpr (hb _).2, sub_le_self _ (hb _).1⟩
end PLaplace.Paper

end
