/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualSymmetralPressure
import LeanPool.FermiWindowDepletion.C181Broader.Eq15NativeDepletionRateProperties

/-! # Cor3 Actual Common Quota -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology

namespace C181Broader

/-- Canonical original fixed-body depletion action, as in Eq. (16).
The field stays nonnegative; x is an absolute quota and is not rescaled
by the mean of either comparison body. -/
@[expose] def cor3ActualDepletionRate {d : ℕ} (A F : Set (PhysicalSpace d)) (x : ℝ) : ℝ :=
  sSup ((fun u => cor3ActualPressure A F u-u * x) '' Ici 0)

/-- The canonical original Eq. (16) depletion action is attained at a
strictly positive finite field throughout the subtypical regime, including
x=0. The true mean and profile endpoint are inherited from the original
Eq. (14), not a fixed spectral cutoff. -/
theorem cor3_actual_positive_depletion_field {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) {x : ℝ} (hx : 0 ≤ x)
    (hxν : x < volume.real A * volume.real F / (2 * Real.pi) ^ d) :
    ∃ u > 0, cor3ActualDepletionRate A F x = cor3ActualPressure A F u-u * x := by
  obtain ⟨_, h, C, _, _, hh, hB, hs, hR, h₀, _, hP, _, hD, hAt⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA hF cA cF iA iF
  have hne : (((fun u => cor3ActualPressure A F u-u * x) '' Ici 0) : Set ℝ).Nonempty :=
    ⟨cor3ActualPressure A F 0-0 * x, 0, le_rfl, rfl⟩
  have hS : cor3ActualDepletionRate A F x = eq15NativeDepletionRate h x :=
    (hD x hx).csSup_eq hne
  have hpos : 0 < eq15NativeDepletionRate h x := eq15_native_rate_positive_below_height h hh hx
    (h₀.symm ▸ hxν) (hR 0) hs
  have hP0 : cor3ActualPressure A F 0 = 0 :=
    ((hP 0 le_rfl).2).trans (eq16_native_pressure_regular h hh hs (fun t => (hB t).1)).2.1
  obtain ⟨u, hu, he⟩ := hAt x hx
  have hp : 0 < u := lt_of_le_of_ne hu.1 (by
    intro hn
    rw [← hn, hP0, zero_mul, sub_zero] at he
    exact hpos.ne' he)
  exact ⟨u, hp, hS.trans he⟩

/-- Frozen C181 Broad v0.7 Pass B2 Corollary 3, Eq. (24), including zero
quota. For fixed native aperture and non-centrally-symmetric momentum
body, the strictly better symmetral is evaluated at the same absolute
quota x. The actions use the original all-real-radius native pressure. -/
theorem cor3_actual_strict_common_quota {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty)
    (hn : ¬∃ t : PhysicalSpace d, -F = (fun x => x + t) '' F)
    {x : ℝ} (hx : 0 ≤ x) (hxν : x < volume.real A * volume.real F / (2 * Real.pi) ^ d) :
    cor3ActualDepletionRate A F x < cor3ActualDepletionRate A (cor3NativeSymmetral F) x := by
  obtain ⟨u, hu, hU⟩ := cor3_actual_positive_depletion_field hd A F hA cA iA hF cF iF hx hxν
  obtain ⟨_, _, _, _, _, _, hT, cT, iT⟩ := cor3_actual_reflect_and_symmetral_bodies F hF cF iF
  let T := cor3NativeSymmetral F
  obtain ⟨_, h, _, _, _, _, _, _, _, _, _, _, _, hD, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A T hA hT cA cT iA iT
  have hne : (((fun w => cor3ActualPressure A T w-w * x) '' Ici 0) : Set ℝ).Nonempty :=
    ⟨cor3ActualPressure A T u-u * x, u, hu.le, rfl⟩
  have hS : cor3ActualDepletionRate A T x = eq15NativeDepletionRate h x := (hD x hx).csSup_eq hne
  calc
    cor3ActualDepletionRate A F x = cor3ActualPressure A F u-u * x := hU
    _ < cor3ActualPressure A T u-u * x := sub_lt_sub_right
      (cor3_actual_strict_symmetral_pressure hd A F hA cA iA hF cF iF hn hu) _
    _ ≤ cor3ActualDepletionRate A T x := hS.symm ▸ (hD x hx).1 ⟨u, hu.le, rfl⟩

end C181Broader
