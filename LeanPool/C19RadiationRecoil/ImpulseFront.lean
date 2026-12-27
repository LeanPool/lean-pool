/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.RationalSlab

/-! # Exact early-window comparison on the original launch -/

@[expose] public section
namespace RadiationPressure.Impulse

open LeanDirac C19Core.CoarseGraining StressEnergy.Momentum
noncomputable section

/-- A local reading from two time layers at a plane and its two neighbors. -/
abbrev LineReading := VectorLayer ℤ → VectorLayer ℤ → ℤ → ℤ → ℤ → ℝ

/-- The interaction contribution subtracts the dark slab and the same pulse
evolved without matter. All three histories evolve both fields freely. -/
def planeReading (read : LineReading) (n : ℕ) (i : ℤ) : ℝ :=
  let sample := fun lit matter =>
    let pair := lineHistory lit matter 1 n
    read pair.1 pair.2 (i - 1) i (i + 1)
  sample true true - sample false true - sample true false

/-- Five contiguous observed planes about the slab, with a one-plane reading
halo on each side. The endpoints are chosen in advance of the comparison. -/
def frontReading (read : LineReading) (n : ℕ) : ℝ :=
  planeReading read n (-2) + planeReading read n (-1) + planeReading read n 0 +
    planeReading read n 1 + planeReading read n 2

/-- Positive change of the control-subtracted material reading over the first two updates. -/
def frontMatterGain : ℝ := frontReading matterReading 2 - frontReading matterReading 0

/-- Loss counted positively by subtracting the final transverse reading from the launch reading. -/
def frontLightLoss : ℝ := frontReading lightReading 0 - frontReading lightReading 2

/-- Axial momentum change of the longitudinal regulator channel over the same window. -/
def frontWakeGain : ℝ := frontReading wakeReading 2 - frontReading wakeReading 0

private theorem as_front (channel : RationalSlab.Channel) (n : ℕ) :
    (RationalSlab.front channel n : ℝ) = frontReading (RationalSlab.read channel) n := by
  simp only [RationalSlab.front, Rat.cast_add, RationalSlab.as_plane, frontReading, planeReading]

/-- The matter gains positive momentum during the first two updates. -/
theorem front_matter_bounds : 4 / 1000 < frontMatterGain ∧ frontMatterGain < 5 / 1000 := by
  have lower : (4 / 1000 : ℚ) < RationalSlab.front .matter 2 - RationalSlab.front .matter 0 := by
    decide +kernel
  have upper : RationalSlab.front .matter 2 - RationalSlab.front .matter 0 < (5 / 1000 : ℚ) := by
    decide +kernel
  have reading : frontMatterGain =
      (RationalSlab.front .matter 2 : ℝ) - RationalSlab.front .matter 0 := by
    rw [as_front .matter 2, as_front .matter 0]
    rfl
  rw [reading]
  constructor
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 lower
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 upper

/-- Transverse light loses more momentum than the observed matter gains. -/
theorem front_light_bounds : 10 / 1000 < frontLightLoss ∧ frontLightLoss < 11 / 1000 := by
  have lower : (10 / 1000 : ℚ) < RationalSlab.front .light 0 - RationalSlab.front .light 2 := by
    decide +kernel
  have upper : RationalSlab.front .light 0 - RationalSlab.front .light 2 < (11 / 1000 : ℚ) := by
    decide +kernel
  have reading : frontLightLoss =
      (RationalSlab.front .light 0 : ℝ) - RationalSlab.front .light 2 := by
    rw [as_front .light 0, as_front .light 2]
    rfl
  rw [reading]
  constructor
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 lower
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 upper

/-- The longitudinal regulator wake carries forward momentum in the same window. -/
theorem front_wake_bounds : 70 / 1000 < frontWakeGain ∧ frontWakeGain < 72 / 1000 := by
  have lower : (70 / 1000 : ℚ) < RationalSlab.front .wake 2 - RationalSlab.front .wake 0 := by
    decide +kernel
  have upper : RationalSlab.front .wake 2 - RationalSlab.front .wake 0 < (72 / 1000 : ℚ) := by
    decide +kernel
  have reading : frontWakeGain =
      (RationalSlab.front .wake 2 : ℝ) - RationalSlab.front .wake 0 := by
    rw [as_front .wake 2, as_front .wake 0]
    rfl
  rw [reading]
  constructor
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 lower
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 upper

/-- The two-channel impulse–gain equality fails on this early native window. -/
theorem front_impulse_mismatch : 0 < frontMatterGain ∧ frontMatterGain < frontLightLoss :=
  ⟨lt_trans (by norm_num) front_matter_bounds.1,
    lt_trans front_matter_bounds.2 (lt_trans (by norm_num) front_light_bounds.1)⟩

end
end RadiationPressure.Impulse
