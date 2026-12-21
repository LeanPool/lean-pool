/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

/-! # Pitman future inverse -/

@[expose] public section

open Set
open scoped NNReal

namespace PathLaws.DL

/-- The rank-one future-infimum inversion in Biane–Bougerol–O'Connell,
    equation (5.5) and Lemma 5.3: the past supremum of the transformed path
    is the future infimum of the original path. -/
theorem pitman_future_sup_eq_inf (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hzero : f 0 = 0) (hnonneg : ∀ t, 0 ≤ f t) (t : ℝ≥0) :
    sSup ((fun u => 2 * sInf (f '' Ici u) - f u) '' Icc 0 t) =
      sInf (f '' Ici t) := by
  let m : ℝ≥0 → ℝ := fun u => sInf (f '' Ici u)
  have hbelow (u : ℝ≥0) : BddBelow (f '' Ici u) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact hnonneg v⟩
  have hnonempty (u : ℝ≥0) : (f '' Ici u).Nonempty := ⟨f u, u, le_rfl, rfl⟩
  have hle (u v : ℝ≥0) (huv : u ≤ v) : m u ≤ f v :=
    csInf_le (hbelow u) ⟨v, huv, rfl⟩
  have hmono (u v : ℝ≥0) (huv : u ≤ v) : m u ≤ m v := by
    apply le_csInf (hnonempty v)
    rintro _ ⟨w, hvw, rfl⟩
    exact hle u w (huv.trans hvw)
  have hmzero : 0 ≤ m t := le_csInf (hnonempty t) (by
    rintro _ ⟨v, _, rfl⟩
    exact hnonneg v)
  have hmt : m t ≤ f t := hle t t le_rfl
  -- The intermediate value theorem gives a hit of the future infimum before t.
  obtain ⟨x, hx, hxf⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ t from zero_le)
    hf.continuousOn (show m t ∈ Icc (f 0) (f t) from ⟨by simpa only [hzero] using hmzero, hmt⟩)
  let hits : Set ℝ≥0 := Icc 0 t ∩ f ⁻¹' {m t}
  have hc : IsCompact hits := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hne : hits.Nonempty := ⟨x, hx, hxf⟩
  obtain ⟨s, hs, hsmax⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  have hsf : f s = m t := hs.2
  -- After the last hit, a drop below the level would force another hit.
  have hafter (v : ℝ≥0) (hsv : s ≤ v) : m t ≤ f v := by
    by_cases htv : t ≤ v
    · exact hle t v htv
    · have hvt : v ≤ t := le_of_not_ge htv
      by_contra hbad
      have hfv : f v < m t := lt_of_not_ge hbad
      obtain ⟨y, hy, hyf⟩ := intermediate_value_Icc hvt hf.continuousOn
        ⟨le_of_lt hfv, hmt⟩
      have hymem : y ∈ hits := ⟨⟨zero_le, hy.2⟩, hyf⟩
      have hys : y ≤ s := hsmax hymem
      have hvy : v < y := lt_of_le_of_ne hy.1 (by intro h; subst y; linarith)
      exact (not_lt_of_ge (hys.trans hsv)) hvy
  have hms : m s = m t := by
    apply le_antisymm (hmono s t hs.1.2)
    exact le_csInf (hnonempty s) (by rintro _ ⟨v, hsv, rfl⟩; exact hafter v hsv)
  -- The transformed path is bounded above by the future infimum at t.
  have hupper (u : ℝ≥0) (hu : u ∈ Icc 0 t) : 2 * m u - f u ≤ m t := by
    have := hle u u le_rfl
    have := hmono u t hu.2
    linarith
  have hbound : BddAbove ((fun u => 2 * m u - f u) '' Icc 0 t) :=
    ⟨m t, by rintro _ ⟨u, hu, rfl⟩; exact hupper u hu⟩
  change sSup ((fun u => 2 * m u - f u) '' Icc 0 t) = m t
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hupper u hu)
  · have hh := le_csSup hbound (show 2 * m s - f s ∈
        (fun u => 2 * m u - f u) '' Icc 0 t from ⟨s, hs.1, rfl⟩)
    rw [hms, hsf] at hh
    linarith

/-- The scalar inverse in Biane–Bougerol–O'Connell, equation (5.5). -/
theorem pitman_future_inverse (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hzero : f 0 = 0) (hnonneg : ∀ t, 0 ≤ f t) (t : ℝ≥0) :
    -(2 * sInf (f '' Ici t) - f t) +
      2 * sSup ((fun u => 2 * sInf (f '' Ici u) - f u) '' Icc 0 t) = f t := by
  -- Substitute the supremum identity and cancel the infimum terms.
  rw [pitman_future_sup_eq_inf f hf hzero hnonneg t]
  ring

end PathLaws.DL
