/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanFutureInverse
import Mathlib.Tactic

/-! # Pitman two sided workload -/

@[expose] public section

open Set Filter

namespace PathLaws.DL

/-- The positive-tail hypothesis in BBO Lemma 5.5 bounds each future ray below. -/
theorem pitman_future_ray_bddBelow (f : C(ℝ, ℝ))
    (hpos : Tendsto f atTop atTop) (u : ℝ) : BddBelow (f '' Ici u) := by
  -- Compactness controls the initial interval and the positive tail controls the rest.
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hpos.eventually (eventually_ge_atTop (f u)))
  obtain ⟨b, hb⟩ := isCompact_Icc.bddBelow_image f.continuous.continuousOn
    (K := Icc u (max u R))
  refine ⟨min b (f u), ?_⟩
  rintro _ ⟨v, huv, rfl⟩
  by_cases hv : v ≤ max u R
  · exact (min_le_left _ _).trans (hb ⟨v, ⟨huv, hv⟩, rfl⟩)
  · exact (min_le_right _ _).trans (hR v (le_trans (le_max_right _ _) (le_of_not_ge hv)))

/-- BBO Lemma 5.5: the reflected output on a past ray has the displayed upper bound. -/
theorem pitman_reflected_past_le (f : C(ℝ, ℝ))
    (hpos : Tendsto f atTop atTop) (t u : ℝ) (hu : u ≤ t) :
    2 * sInf (f '' Ici u) - f u - 2 * sInf (f '' Ici 0) ≤
      sInf (f '' Ici t) - 2 * sInf (f '' Ici 0) := by
  -- Future infima increase as their rays shrink, and lie below the path.
  have hle : sInf (f '' Ici u) ≤ f u :=
    csInf_le (pitman_future_ray_bddBelow f hpos u) ⟨u, le_rfl, rfl⟩
  have hmono : sInf (f '' Ici u) ≤ sInf (f '' Ici t) := by
    apply le_csInf (show (f '' Ici t).Nonempty from ⟨f t, t, le_rfl, rfl⟩)
    rintro _ ⟨v, htv, rfl⟩
    exact csInf_le (pitman_future_ray_bddBelow f hpos u) ⟨v, hu.trans htv, rfl⟩
  linarith

/-- BBO Lemma 5.5: the reflected output image of a past ray is bounded above. -/
theorem pitman_reflected_past_bddAbove (f : C(ℝ, ℝ))
    (hpos : Tendsto f atTop atTop) (t : ℝ) :
    BddAbove ((fun u => 2 * sInf (f '' Ici u) - f u -
      2 * sInf (f '' Ici 0)) '' Iic t) := by
  -- Use the uniform bound obtained from monotonicity of the future infimum.
  refine ⟨sInf (f '' Ici t) - 2 * sInf (f '' Ici 0), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact pitman_reflected_past_le f hpos t u hu

/-- The two-sided workload reconstruction of Biane–Bougerol–O'Connell,
Lemma 5.5, with the past-supremum convention stated in the task. -/
theorem pitman_two_sided_workload (f : C(ℝ, ℝ))
    (hneg : Tendsto f atBot atBot) (hpos : Tendsto f atTop atTop) (t : ℝ) :
    sSup ((fun s => 2 * sInf (f '' Ici s) - f s - 2 * sInf (f '' Ici 0)) '' Iic t) -
      (2 * sInf (f '' Ici t) - f t - 2 * sInf (f '' Ici 0)) =
        f t - sInf (f '' Ici t) := by
  let m : ℝ → ℝ := fun u => sInf (f '' Ici u)
  have hbelow (u : ℝ) : BddBelow (f '' Ici u) := pitman_future_ray_bddBelow f hpos u
  have hnonempty (u : ℝ) : (f '' Ici u).Nonempty := ⟨f u, u, le_rfl, rfl⟩
  have hle (u v : ℝ) (huv : u ≤ v) : m u ≤ f v :=
    csInf_le (hbelow u) ⟨v, huv, rfl⟩
  have hmono (u v : ℝ) (huv : u ≤ v) : m u ≤ m v := by
    apply le_csInf (hnonempty v)
    rintro _ ⟨w, hvw, rfl⟩
    exact hle u w (huv.trans hvw)
  have hmt : m t ≤ f t := hle t t le_rfl
  -- The negative tail provides a point below the future infimum before t.
  obtain ⟨R, hR⟩ := eventually_atBot.1 (hneg.eventually (eventually_lt_atBot (m t)))
  let c := min R t
  have hct : c ≤ t := min_le_right _ _
  have hfc : f c < m t := hR c (min_le_left _ _)
  obtain ⟨x, hx, hxf⟩ := intermediate_value_Icc hct f.continuous.continuousOn
    (show m t ∈ Icc (f c) (f t) from ⟨le_of_lt hfc, hmt⟩)
  let hits : Set ℝ := Icc c t ∩ f ⁻¹' {m t}
  have hc : IsCompact hits := isCompact_Icc.inter_right (isClosed_singleton.preimage f.continuous)
  have hne : hits.Nonempty := ⟨x, hx, hxf⟩
  obtain ⟨s, hs, hsmax⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  have hsf : f s = m t := hs.2
  -- A drop after the last hit forces another hit by the intermediate value theorem.
  have hafter (v : ℝ) (hsv : s ≤ v) : m t ≤ f v := by
    by_cases htv : t ≤ v
    · exact hle t v htv
    · have hvt : v ≤ t := le_of_not_ge htv
      by_contra hbad
      have hfv : f v < m t := lt_of_not_ge hbad
      obtain ⟨y, hy, hyf⟩ := intermediate_value_Icc hvt f.continuous.continuousOn
        ⟨le_of_lt hfv, hmt⟩
      have hymem : y ∈ hits := ⟨⟨hs.1.1.trans (hsv.trans hy.1), hy.2⟩, hyf⟩
      have hys : y ≤ s := hsmax hymem
      have hvy : v < y := lt_of_le_of_ne hy.1 (by intro h; subst y; linarith)
      exact (not_lt_of_ge (hys.trans hsv)) hvy
  have hms : m s = m t := by
    apply le_antisymm (hmono s t hs.1.2)
    exact le_csInf (hnonempty s) (by rintro _ ⟨v, hsv, rfl⟩; exact hafter v hsv)
  -- Monotonicity bounds the past output, and the last hit attains the bound.
  have hupper (u : ℝ) (hu : u ≤ t) : 2 * m u - f u - 2 * m 0 ≤ m t - 2 * m 0 :=
    pitman_reflected_past_le f hpos t u hu
  have hbound : BddAbove ((fun u => 2 * m u - f u - 2 * m 0) '' Iic t) :=
    pitman_reflected_past_bddAbove f hpos t
  have hsup : sSup ((fun u => 2 * m u - f u - 2 * m 0) '' Iic t) = m t - 2 * m 0 := by
    apply le_antisymm
    · exact csSup_le ⟨_, ⟨t, le_rfl, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hupper u hu)
    · have hh := le_csSup hbound (show 2 * m s - f s - 2 * m 0 ∈
          (fun u => 2 * m u - f u - 2 * m 0) '' Iic t from ⟨s, hs.1.2, rfl⟩)
      rw [hms, hsf] at hh
      linarith
  change sSup ((fun u => 2 * m u - f u - 2 * m 0) '' Iic t) -
    (2 * m t - f t - 2 * m 0) = f t - m t
  rw [hsup]
  ring

end PathLaws.DL
