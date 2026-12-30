/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.LppBounds

import LeanPool.KPZDirectedLandscape.Brownian.Tail.Sublinear

/-!
# Almost sure growth of the stationary horizon's last-passage values

For independent Brownian motions `B_j` (diffusion coefficient `2`) with strictly increasing
slopes `a_j`, almost surely `|B_j(x) - a_j x| ≤ C + ε |x|` for every `ε > 0` (sublinear
deviation, `ae_tendsto_sublinear`). Consequently every supremum in the last-passage recursion of
DZ (16) is genuine and `B[i → x] ≤ C + A |x|` (`lppGood_of_slopes`), as used in DZ §3.4.
-/

public section

open MeasureTheory Set Filter Topology

namespace KPZIdentification.DZ.Tilt

open KPZIdentification.DZ KPZDirectedLandscape.Brownian

/-- Sublinear deviation from the slope, quantitatively. -/
theorem sublinear_bound {f : C(ℝ, ℝ)} {m : ℝ}
    (h : Tendsto (fun t : ℝ => (f t - m * t) / |t|) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => (f t - m * t) / |t|) atBot (𝓝 0)) :
    ∀ ε > 0, ∃ C, ∀ x, |f x - m * x| ≤ C + ε * |x| := by
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (h.1.eventually (Metric.ball_mem_nhds 0 hε))
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (h.2.eventually (Metric.ball_mem_nhds 0 hε))
  set R := max 1 (max |T₁| |T₂|)
  have hc : Continuous fun x : ℝ => f x - m * x :=
    f.continuous.sub (continuous_const.mul continuous_id)
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C₀ 0, fun x => ?_⟩
  have hεx : 0 ≤ ε * |x| := by positivity
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRT₁ : |T₁| ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRT₂ : |T₂| ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_or_gt |x| R with hxR | hxR
  · have := hC₀ x (abs_le.mp hxR)
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left C₀ 0]
  · have hx0 : 0 < |x| := by linarith
    have hball : dist ((f x - m * x) / |x|) 0 < ε := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx] at hxR
        exact Metric.mem_ball.mp (hT₁ x (by linarith [le_abs_self T₁]))
      · rw [abs_of_neg hx] at hxR
        exact Metric.mem_ball.mp (hT₂ x (by linarith [neg_abs_le T₂]))
    rw [Real.dist_eq, sub_zero, abs_div, abs_abs, div_lt_iff₀ hx0] at hball
    linarith [le_max_right C₀ 0]

/-- Almost surely every input has sublinear deviation from its slope. -/
theorem ae_brownianFamily_slopes {k : ℕ} (a : Fin k → ℝ) :
    ∀ᵐ B ∂(brownianFamilyLaw a), ∀ j, ∀ ε > 0, ∃ C, ∀ x, |B j x - a j * x| ≤ C + ε * |x| := by
  rw [ae_all_iff]
  intro j
  have h := ae_tendsto_sublinear (is_two_sided_brownian_brownianLaw 2 (a j))
  have hmp := measurePreserving_eval (fun i => (brownianLaw 2 (a i) : Measure C(ℝ, ℝ))) j
  unfold brownianFamilyLaw
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with B hB
  exact sublinear_bound hB

/-- Inputs with sublinear deviation from strictly increasing slopes give genuine last-passage
suprema with linear growth. -/
theorem lppGood_of_slopes {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {B : Fin k → C(ℝ, ℝ)}
    (hB : ∀ j, ∀ ε > 0, ∃ C, ∀ x, |B j x - a j * x| ≤ C + ε * |x|) (i : Fin k) :
    LppBdd i (natExtend B) ∧ ∃ C A : ℝ, ∀ z, lppValue i (natExtend B) z ≤ C + A * |z| := by
  set a' : ℕ → ℝ := fun j => if h : j < k then a ⟨j, h⟩ else 0
  have hik := i.isLt
  obtain ⟨hb, hg⟩ := lppBdd_of_growth i (natExtend B) a'
    (fun i' j hij hj => by
      have hj' : j < k := by omega
      simp only [a', hj', hij.trans hj', ↓reduceDIte]
      exact ha (Fin.mk_lt_mk.mpr hij))
    (fun j hj ε hε => by
      have hj' : j < k := by omega
      simp only [natExtend, a', hj', ↓reduceDIte]
      exact hB ⟨j, hj'⟩ ε hε)
  obtain ⟨C, hC⟩ := hg 1 one_pos
  refine ⟨hb, C, |a' i| + 1, fun z => ?_⟩
  have h1 := hC z
  have h2 : a' i * z ≤ |a' i| * |z| := by rw [← abs_mul]; exact le_abs_self _
  linarith

end KPZIdentification.DZ.Tilt

end
