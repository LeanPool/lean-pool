/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.ContinuousInterpolation
public import Mathlib.Topology.Order.Compact

/-! Tracking the clock along walks in a road field. -/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.WalkClockTrackingAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- Linear interpolation of the rescaled first coordinates of the walk vertices. -/
noncomputable def abscissa (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk) : ℝ → ℝ :=
  Roads.interpolateSequence (fun k : ℤ =>
    abCoord g ((1 / (n : ℝ)) • toPlane (w.2.2.getVert k.toNat)) 0)

theorem abscissa_continuous (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk) :
    Continuous (abscissa g n w) := Roads.continuous_interpolateSequence _

theorem abscissa_eq (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk) {y : ℝ} (hy : 0 ≤ y) :
    abscissa g n w y = abCoord g ((1 / (n : ℝ)) • w.pos y) 0 := by
  have hf : (⌊y⌋ : ℝ) = (⌊y⌋₊ : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hy)).symm
  have hk : (⌊y⌋ + 1).toNat = ⌊y⌋₊ + 1 := by
    have h := Int.floor_nonneg.mpr hy
    change (⌊y⌋ + 1).toNat = ⌊y⌋.toNat + 1
    omega
  simp only [abscissa, Roads.interpolateSequence, AnyWalk.pos, hk, hf,
    Int.floor_toNat, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abCoord,
    Matrix.cons_val_zero]
  ring

/-- Running supremum of `F` on the interval from zero to `y`. -/
noncomputable def running (F : ℝ → ℝ) (y : ℝ) : ℝ := sSup (F '' Icc 0 y)

theorem running_zero (F : ℝ → ℝ) : running F 0 = F 0 := by
  simp [running]

theorem running_continuousOn {F : ℝ → ℝ} (hF : Continuous F) {L : ℝ} :
    ContinuousOn (running F) (Icc 0 L) := by
  have hc : Continuous (fun y : ℝ => sSup ((fun z : ℝ => F (min y z)) '' Icc 0 L)) :=
    isCompact_Icc.continuous_sSup (hF.comp (continuous_fst.min continuous_snd))
  apply hc.continuousOn.congr
  intro y hy
  change sSup (F '' Icc 0 y) = sSup ((fun z => F (min y z)) '' Icc 0 L)
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1, hz.2.trans hy.2⟩, by simp only [min_eq_right hz.2]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨min y z, ⟨le_min hy.1 hz.1, min_le_left _ _⟩, rfl⟩

theorem running_bounds {F : ℝ → ℝ} (hF : Continuous F) {L B : ℝ}
    (hback : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → F x ≤ F y + B)
    {y : ℝ} (hy : y ∈ Icc 0 L) : F y ≤ running F y ∧ running F y ≤ F y + B := by
  have hb := (isCompact_Icc : IsCompact (Icc (0 : ℝ) y)).bddAbove_image hF.continuousOn
  change F y ≤ sSup (F '' Icc 0 y) ∧ sSup (F '' Icc 0 y) ≤ F y + B
  exact ⟨le_csSup hb (mem_image_of_mem _ ⟨hy.1, le_rfl⟩),
    csSup_le ⟨F 0, mem_image_of_mem _ ⟨le_rfl, hy.1⟩⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hback x y hx.1 hx.2 hy.2)⟩

theorem running_mono {F : ℝ → ℝ} (hF : Continuous F) {L : ℝ} :
    MonotoneOn (running F) (Icc 0 L) := by
  intro x hx y hy hxy
  change sSup (F '' Icc 0 x) ≤ sSup (F '' Icc 0 y)
  have hn : (F '' Icc 0 x).Nonempty := ⟨F 0, 0, ⟨le_rfl, hx.1⟩, rfl⟩
  apply csSup_le hn
  rintro _ ⟨z, hz, rfl⟩
  exact le_csSup (isCompact_Icc.bddAbove_image hF.continuousOn)
    (mem_image_of_mem _ ⟨hz.1, hz.2.trans hxy⟩)

end AhlbergHoffman.Strict.Improvement.WalkClockTrackingAux
