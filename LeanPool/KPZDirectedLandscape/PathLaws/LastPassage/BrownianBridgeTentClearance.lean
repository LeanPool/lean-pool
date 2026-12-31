/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Tactic

/-! A deterministic tent clearance lemma for continuous bridge walls. -/

@[expose] public section

open Set

/-- A common triangular tent raises the endpoint chord above a continuous wall,
Corwin–Hammond, Corollary 2.10. -/
theorem bridge_tent_clears_wall {T : ℝ} (hT : 0 < T) (x y : ℝ)
    (wall : C(Icc (0 : ℝ) T, ℝ))
    (hx : wall ⟨0, le_rfl, hT.le⟩ < x)
    (hy : wall ⟨T, hT.le, le_rfl⟩ < y) :
    ∃ H ε : ℝ, 0 ≤ H ∧ 0 < ε ∧
      ∀ t : Icc (0 : ℝ) T,
        wall t + ε ≤ x + (t.val / T) * (y - x) + H * min t.val (T - t.val) := by
  let a : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let b : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  have hcoord : Continuous (fun t : Icc (0 : ℝ) T => t.val) := continuous_subtypeVal
  let chord : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t => x + (t.val / T) * (y - x), by
      exact continuous_const.add ((hcoord.div_const T).mul_const (y - x))⟩
  let gap : C(Icc (0 : ℝ) T, ℝ) := chord - wall
  let eps : ℝ := min (x - wall a) (y - wall b) / 4
  -- The chord has the prescribed endpoint values, so both endpoint gaps are positive.
  have hxa : wall a < x := hx
  have hyb : wall b < y := hy
  have hminpos : 0 < min (x - wall a) (y - wall b) :=
    lt_min (sub_pos.mpr hxa) (sub_pos.mpr hyb)
  have heps : 0 < eps := by dsimp [eps]; positivity
  have hchorda : chord a = x := by simp [chord, a]
  have hchordb : chord b = y := by simp [chord, b, hT.ne']
  have hleft : eps < gap a := by
    have hm := min_le_left (x - wall a) (y - wall b)
    change eps < chord a - wall a
    rw [hchorda]
    dsimp [eps]
    linarith
  have hright : eps < gap b := by
    have hm := min_le_right (x - wall a) (y - wall b)
    change eps < chord b - wall b
    rw [hchordb]
    dsimp [eps]
    linarith
  let bad : Set (Icc (0 : ℝ) T) := {t | gap t ≤ eps}
  have hbad_closed : IsClosed bad := isClosed_Iic.preimage gap.continuous
  have hbad_compact : IsCompact bad :=
    isCompact_univ.of_isClosed_subset hbad_closed (subset_univ bad)
  let tent : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t => min t.val (T - t.val), by
      exact hcoord.min (continuous_const.sub hcoord)⟩
  -- On the compact bad set the tent has a strictly positive minimum.
  by_cases hbad : bad.Nonempty
  · obtain ⟨t₀, ht₀, hmin⟩ :=
      hbad_compact.exists_isMinOn hbad tent.continuous.continuousOn
    have hne_a : t₀ ≠ a := by
      intro h
      subst t₀
      exact (not_le_of_gt hleft) ht₀
    have hne_b : t₀ ≠ b := by
      intro h
      subst t₀
      exact (not_le_of_gt hright) ht₀
    have htinterior : 0 < t₀.val ∧ t₀.val < T := by
      constructor
      · apply lt_of_le_of_ne t₀.property.1
        intro h
        apply hne_a
        apply Subtype.ext
        exact h.symm
      · apply lt_of_le_of_ne t₀.property.2
        intro h
        apply hne_b
        apply Subtype.ext
        exact h
    have hpositive : 0 < tent t₀ := by
      change 0 < min t₀.val (T - t₀.val)
      exact lt_min htinterior.1 (sub_pos.mpr htinterior.2)
    -- Bound the shortfall on the same compact set, then scale the tent.
    obtain ⟨u, hu, hmax⟩ := hbad_compact.exists_isMaxOn hbad
      ((continuous_const.sub gap.continuous).continuousOn)
    let H := max (eps - gap u) 0 / tent t₀
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hscale : H * tent t₀ = max (eps - gap u) 0 := by
      dsimp [H]
      exact div_mul_cancel₀ _ (ne_of_gt hpositive)
    refine ⟨H, eps, hH, heps, ?_⟩
    intro t
    have htent_nonneg : 0 ≤ tent t := by
      change 0 ≤ min t.val (T - t.val)
      exact le_min t.property.1 (sub_nonneg.mpr t.property.2)
    by_cases ht : t ∈ bad
    · have hshort : eps - gap t ≤ max (eps - gap u) 0 :=
        (hmax ht).trans (le_max_left _ _)
      have hscale_le : max (eps - gap u) 0 ≤ H * tent t := by
        rw [← hscale]
        exact mul_le_mul_of_nonneg_left (hmin ht) hH
      change wall t + eps ≤ chord t + H * tent t
      change eps - (chord t - wall t) ≤ max (eps - gap u) 0 at hshort
      linarith
    · have hgap : eps < gap t := lt_of_not_ge ht
      have hnonneg : 0 ≤ H * tent t := mul_nonneg hH htent_nonneg
      change wall t + eps ≤ chord t + H * tent t
      change eps < chord t - wall t at hgap
      linarith
  · -- If the bad set is empty, the chord already clears the wall.
    refine ⟨0, eps, le_rfl, heps, ?_⟩
    intro t
    have hgap : eps < gap t := lt_of_not_ge (fun ht => hbad ⟨t, ht⟩)
    change eps < chord t - wall t at hgap
    change wall t + eps ≤ chord t + 0 * tent t
    linarith
