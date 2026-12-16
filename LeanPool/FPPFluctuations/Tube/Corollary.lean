/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Tube.Inputs
import LeanPool.FPPFluctuations.Tube.Main
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Tube.Path
import LeanPool.FPPFluctuations.Tube.Scales

/-! # Longitudinal and vertical confinement relative to the first face -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory
open FPPFluctuations.Strip FPPFluctuations.Cells FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.Tube

universe u

private theorem tube_vertical_le {s t₀ y₀ y₁ L₁ T : ℝ} (hs : 0 < s) (hy : |y₁ - y₀| ≤ s)
    {z : Pt 1} (hL : |Pt.lon z - t₀| ≤ L₁ * s)
    (hTube : infDist z (line[ℝ, pt t₀ y₀, pt (t₀ + s) y₁] : Set (Pt 1)) ≤ T) :
    |trv z - y₀| ≤ L₁ * |y₁ - y₀| + 2 * T := by
  let β := (y₁ - y₀) / s
  let f (z : Pt 1) := trv z - y₀ - β * (Pt.lon z - t₀)
  have hβ : |β| ≤ 1 := by
    dsimp [β]
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact hy
  let J : Set (Pt 1) := line[ℝ, pt t₀ y₀, pt (t₀ + s) y₁]
  have hJ : J.Nonempty := ⟨_, left_mem_affineSpan_pair ℝ (pt t₀ y₀) (pt (t₀ + s) y₁)⟩
  have hf : |f z| / 2 ≤ infDist z J := by
    refine (le_infDist hJ).mpr ?_
    intro p hp
    change p ∈ line[ℝ, pt t₀ y₀, pt (t₀ + s) y₁] at hp
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    rw [tube_lineMap_pt]
    set p := pt ((1 - t) * t₀ + t * (t₀ + s)) ((1 - t) * y₀ + t * y₁)
    have h₀ : f p = 0 := by
      simp only [f, p, β, tube_lon_pt, tube_trv_pt]
      field_simp
      ring
    have hz : f z = (trv z - trv p) - β * (Pt.lon z - Pt.lon p) := by
      dsimp [f] at h₀ ⊢
      linarith only [h₀, show β * (Pt.lon z - Pt.lon p) =
        β * (Pt.lon z - t₀) - β * (Pt.lon p - t₀) by ring]
    rw [hz, div_le_iff₀ (by norm_num)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_of_le_one_left (abs_nonneg (Pt.lon z - Pt.lon p)) hβ
    have ⟨h₁, h₂, _⟩ := tube_dist_bounds z p
    linarith only [this, h₁, h₂]
  have hproject : |β * (Pt.lon z - t₀)| ≤ L₁ * |y₁ - y₀| := by
    rw [abs_mul]
    calc
      _ ≤ |β| * (L₁ * s) := mul_le_mul_of_nonneg_left hL (abs_nonneg _)
      _ = _ := by
        dsimp [β]
        rw [abs_div, abs_of_pos hs]
        field_simp
  have h := abs_add_le (f z) (β * (Pt.lon z - t₀))
  dsimp [f] at h
  rw [sub_add_cancel] at h
  exact h.trans (by linarith only [hf.trans hTube, hproject])

/-- The probability, at a trial scale, of violating either coordinate bound
in the corollary (tube2), pinned draft lines 236–240. -/
theorem tube2_of_trialScale_of_cells (m M : ℝ)
    (hCell : cellEstimate.{u} m M) (hRect : rectangleEstimate.{u} m M) :
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 1 → ∃ C c₀ ε₀ L₀ D : ℝ, 0 < c₀ ∧ 0 < D ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, c₁ * L ≤ s → s ≤ L → ∀ t₀ y₀ y₁ H : ℝ, |y₁ - y₀| ≤ s → 1 ≤ H →
      X.P {ω | ∃ v ∈ vseg t₀ y₀ (trialW L A s), ∃ w ∈ vseg (t₀ + s) y₁ (trialW L A s),
        ∃ γ : RectifiableCurve (Pt 1), IsOneOptimal (X.ρ ω) Set.univ v w γ ∧
          ∃ t ∈ Set.Icc (0 : ℝ) 1, D * s < |Pt.lon (γ.toFun t) - t₀| ∨
            D * (|y₁ - y₀| + H * trialW L A s) < |trv (γ.toFun t) - y₀|} ≤
      ENNReal.ofReal (C * Real.exp (-c₀ * H ^ 2)) := by
  intro c₁ hc₁ hc₁'
  obtain ⟨C, c₀, ε, Lmin, hc₀, hε, hTube⟩ := tube_of_trialScale_of_cells m M hCell hRect c₁ hc₁ hc₁'
  by_cases hm : 0 < m
  swap
  · exact ⟨C, c₀, ε, Lmin, 1, hc₀, one_pos, hε, fun _ _ h => (hm h).elim⟩
  let D := 2 + (3 * max M 0 + 1) / m
  have hD : 2 ≤ D := by
    have h : 0 ≤ (3 * max M 0 + 1) / m := by positivity
    dsimp [D]
    linarith
  refine ⟨C, c₀, min ε (c₁ / 4096 ^ 2), max Lmin (1 / c₁), D, hc₀,
    (by norm_num : (0 : ℝ) < 2).trans_le hD, lt_min hε (by positivity), ?_⟩
  intro X hX _ hρ L A hL hT hA s hcs hsL t₀ y₀ y₁ H hy hH
  have hL₀ : 0 ≤ L := zero_le_one.trans hT.1
  have hA₁ := hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL₀)
  have hA₂ := hA.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL₀)
  have hs₁ : 1 ≤ s := ((div_le_iff₀ hc₁).mp ((le_max_right _ _).trans hL)).trans
    (by simpa only [mul_comm L c₁] using hcs)
  have hs := zero_lt_one.trans_le hs₁
  obtain ⟨_, hW, _, hWs⟩ := tube_trial_scales hT hs₁ hcs hsL hA₂
  have hM : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure X.P
    exact hm.le.trans ((hρ ω 0).1.trans (hρ ω 0).2)
  have hD' : 1 + (3 * M + 1) / m ≤ D := by dsimp [D]; rw [max_eq_left hM]; linarith
  refine (measure_mono ?_).trans (hTube X hX hm hρ L A ((le_max_left _ _).trans hL)
    hT hA₁ s hcs hsL t₀ y₀ y₁ H hy hH)
  rintro ω ⟨v, hv, w, hw, γ, hγ, t, ht, hbad⟩
  refine ⟨v, hv, w, hw, γ, hγ, t, ht, ?_⟩
  have hb := tube_curve_ball X hm hM hρ hs₁ (by linarith only [hWs, hs]) hy hD' hv hw hγ ht
  have hLon : |Pt.lon (γ.toFun t) - t₀| ≤ D * s := by
    simpa only [tube_lon_pt] using ((tube_dist_bounds (γ.toFun t) (pt t₀ y₀)).1.trans hb)
  by_contra! hgood
  have h₀ : 0 ≤ H * trialW L A s := by positivity
  have hVert := tube_vertical_le hs hy hLon hgood
  have hVert' : |trv (γ.toFun t) - y₀| ≤ D * (|y₁ - y₀| + H * trialW L A s) := by
    nlinarith only [hVert, mul_le_mul_of_nonneg_right hD h₀]
  exact hbad.elim (not_lt_of_ge hLon) (not_lt_of_ge hVert')

end FPPFluctuations.Tube
