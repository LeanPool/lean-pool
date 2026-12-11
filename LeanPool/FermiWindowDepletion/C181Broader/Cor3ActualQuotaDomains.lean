/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualCountReadback

/-! # Cor3 Actual Quota Domains -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology

namespace C181Broader

/-- The genuine canonical depletion action vanishes at or above its
actual mean. This is a statement about the dual, not a claim that the
above-mean exact count follows the same rate. -/
theorem cor3_actual_depletion_dual_zero_above_mean {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) {x : ℝ} (hx : 0 ≤ x)
    (hxν : volume.real A * volume.real F / (2 * Real.pi) ^ d ≤ x) :
    cor3ActualDepletionRate A F x = 0 := by
  obtain ⟨_, h, _, _, _, hh, _, _, _, h₀, _, _, _, hD, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA hF cA cF iA iF
  have hne : (((fun u => cor3ActualPressure A F u-u * x) '' Ici 0) : Set ℝ).Nonempty :=
    ⟨cor3ActualPressure A F 0-0 * x, 0, le_rfl, rfl⟩
  have hS : cor3ActualDepletionRate A F x = eq15NativeDepletionRate h x := (hD x hx).csSup_eq hne
  rw [hS, eq15NativeDepletionRate]
  calc
    (∫ t in Ioi (0 : ℝ), max (h t-x) 0) = ∫ _t in Ioi (0 : ℝ), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : h t ≤ h 0 := hh ht.le
      exact max_eq_right (sub_nonpos.mpr (ht'.trans (h₀.trans_le hxν)))
    _ = 0 := integral_zero _ _

/-- The exact common quota also lies strictly below the mean of the
central symmetral, so the original exact-count and lower-tail readbacks
apply to both sides with no equal-density premise. -/
theorem cor3_actual_symmetral_quota_in_both_domains {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty)
    (hn : ¬∃ t : PhysicalSpace d, -F = (fun x => x + t) '' F)
    {x : ℝ} (hx : 0 ≤ x) (hxν : x < volume.real A * volume.real F / (2 * Real.pi) ^ d) :
    x < volume.real A * volume.real (cor3NativeSymmetral F) / (2 * Real.pi)^d := by
  by_contra! hn'
  obtain ⟨_, _, _, _, _, _, hT, cT, iT⟩ := cor3_actual_reflect_and_symmetral_bodies F hF cF iF
  have hz := cor3_actual_depletion_dual_zero_above_mean hd A _ hA cA iA hT cT iT hx hn'
  have hp := cor3_actual_strict_common_quota hd A F hA cA iA hF cF iF hn hx hxν
  rw [hz] at hp
  obtain ⟨u, hu, _⟩ := cor3_actual_positive_depletion_field hd A F hA cA iA hF cF iF hx hxν
  obtain ⟨_, h, _, _, _, hh, _, hs, hR, h₀, _, _, _, hD, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA hF cA cF iA iF
  have hne : (((fun u => cor3ActualPressure A F u-u * x) '' Ici 0) : Set ℝ).Nonempty :=
    ⟨cor3ActualPressure A F u-u * x, u, hu.le, rfl⟩
  have hS : cor3ActualDepletionRate A F x = eq15NativeDepletionRate h x := (hD x hx).csSup_eq hne
  rw [hS] at hp
  exact (not_lt_of_ge (eq15_native_rate_positive_below_height h hh hx (h₀.symm ▸ hxν)
    (hR 0) hs).le) hp

end C181Broader
