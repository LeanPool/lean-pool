/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import Mathlib.MeasureTheory.Integral.Average
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Paper.Prelim.Weak.Moments

/-!
# Weak-type gradient estimate (`lem:weak`)

The hypothesis (eq:weak-hyp) is stated for
every level `t > 0` with a gradient `H` of `T_t(w - c_w)` in `W^{1,p}(D)`, as in
`PLaplace.Paper.lem_weak.distribution`. The distribution constant depends only on `n, p, C_S`;
the moment constant is a function of `s` chosen before the data, so it depends only on
`n, p, s, C_S`. The moment clause includes that `|Dw|^s` is integrable on `D`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `lem:weak`: the weak-type bound
`|{|Dw| > α}| ≤ c e^{n/(n-1)} α^{-s*}` for all `α > 0`, and for every `1 ≤ s < s*` the moment
bound `(⨍_D |Dw|^s)^{1/s} ≤ c |D|^{-1/s*} e^{1/(p-1)}`. -/
theorem lem_weak (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (C_S : ℝ) (hC_S : 1 ≤ C_S) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ → ℝ, (∀ s : ℝ, 0 < c₂ s) ∧
      ∀ (D : TopologicalSpace.Opens (Fin n → ℝ)), Bornology.IsBounded (D : Set (Fin n → ℝ)) →
      ∀ (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolev D 1 le_rfl w G →
      ∀ (c_w e : ℝ), 0 ≤ e →
        (∀ (t : ℝ) (ht : 0 < t), ∃ H : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolev D p (by linarith) (fun x => trunc t ht (w x - c_w)) H ∧
          (∫ x in (D : Set (Fin n → ℝ)), len (H x) ^ p) ≤ t * e ∧
          eLpNorm (fun x => trunc t ht (w x - c_w))
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict (D : Set _)) ≤
            ENNReal.ofReal C_S *
              eLpNorm (fun x => len (H x)) (ENNReal.ofReal p) (volume.restrict (D : Set _))) →
        (∀ α : ℝ, 0 < α →
          volume.restrict (D : Set (Fin n → ℝ)) {x | α < len (G x)} ≤
            ENNReal.ofReal (c₁ * e ^ ((n : ℝ) / ((n : ℝ) - 1)) * α ^ (-sStar n p hp hpn))) ∧
        ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
          MemLp G (ENNReal.ofReal s) (volume.restrict (D : Set (Fin n → ℝ))) ∧
          (⨍ x in (D : Set (Fin n → ℝ)), len (G x) ^ s) ^ (1 / s) ≤
            c₂ s * (volume (D : Set (Fin n → ℝ))).toReal ^ (-(1 / sStar n p hp hpn)) *
              e ^ (1 / (p - 1)) := by
  obtain ⟨c₁, hc₁, hdistribution⟩ := lem_weak.distribution n p hp hpn C_S hC_S
  classical
  let moments := lem_weak.moments n p hp hpn C_S hC_S
  let c₂ (s : ℝ) : ℝ :=
    if h : 1 ≤ s ∧ s < sStar n p hp hpn then (moments s h.1 h.2).choose else 1
  refine ⟨c₁, hc₁, c₂, ?_, ?_⟩
  · intro s
    by_cases h : 1 ≤ s ∧ s < sStar n p hp hpn
    · simpa only [c₂, dite_eq_left h] using (moments s h.1 h.2).choose_spec.1
    · simp [c₂, h]
  · intro D hD w G hw c_w e he htrunc
    refine ⟨hdistribution D hD w G hw c_w e he htrunc, ?_⟩
    intro s hs hsr
    obtain ⟨h_integrable, h_average⟩ :=
      (moments s hs hsr).choose_spec.2 D hD w G hw c_w e he htrunc
    have h_len := (memLp_len hw.2.1).aestronglyMeasurable
    have h_lp_len : MemLp (fun x => len (G x)) (ENNReal.ofReal s)
        (volume.restrict (D : Set (Fin n → ℝ))) := by
      apply (integrable_norm_rpow_iff h_len (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hs)).ne'
        ENNReal.ofReal_ne_top).mp
      simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hs),
        Real.norm_of_nonneg (len_nonneg _)] using h_integrable.integrable
    refine ⟨h_lp_len.of_le hw.2.1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_), ?_⟩
    · rw [Real.norm_of_nonneg (len_nonneg _)]
      exact norm_le_len (G x)
    · simpa only [c₂, dite_eq_left (And.intro hs hsr), measureReal_def, neg_div] using h_average

end PLaplace.Paper

end
