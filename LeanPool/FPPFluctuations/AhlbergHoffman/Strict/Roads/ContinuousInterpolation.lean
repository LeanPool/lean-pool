/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Interpolation
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Continuous affine interpolation of an integer sequence -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Roads

@[simp] theorem interpolateSequence_int (f : ℤ → ℝ) (k : ℤ) :
    interpolateSequence f k = f k := by
  simp only [interpolateSequence, Int.floor_intCast, sub_self, sub_zero, one_mul, zero_mul,
    add_zero]

theorem continuous_interpolateSequence (f : ℤ → ℝ) : Continuous (interpolateSequence f) := by
  have hc (k : ℤ) : ContinuousOn (interpolateSequence f) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
    apply (show Continuous (fun u : ℝ => (1 - (u - k)) * f k + (u - k) * f (k + 1)) by
      fun_prop).continuousOn.congr
    intro u hu
    exact interpolateSequence_on_interval f k hu
  apply continuous_iff_continuousAt.2
  intro x
  let k : ℤ := ⌊x⌋
  have hl : (k : ℝ) - 1 < x := by have hh := Int.floor_le x; dsimp only [k]; linarith only [hh]
  have hr : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hleft : ContinuousOn (interpolateSequence f) (Icc ((k : ℝ) - 1) k) := by
    simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using hc (k - 1)
  have hboth := hleft.union_of_isClosed (hc k) isClosed_Icc isClosed_Icc
  have he : Icc ((k : ℝ) - 1) k ∪ Icc (k : ℝ) ((k : ℝ) + 1) =
      Icc ((k : ℝ) - 1) ((k : ℝ) + 1) := by
    ext u
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith only [h1, h2]
    · rintro ⟨h1, h2⟩
      by_cases hu : u ≤ (k : ℝ)
      · exact Or.inl ⟨h1, hu⟩
      · exact Or.inr ⟨(le_of_not_ge hu), h2⟩
  rw [he] at hboth
  exact hboth.continuousAt (Icc_mem_nhds hl hr)

theorem interpolateSequence_bounds {f : ℤ → ℝ} (hf : Monotone f) (x : ℝ) :
    f ⌊x⌋ ≤ interpolateSequence f x ∧ interpolateSequence f x ≤ f (⌊x⌋ + 1) := by
  have ht := Int.floor_le x
  have ht' := Int.lt_floor_add_one x
  have hs := hf (show ⌊x⌋ ≤ ⌊x⌋ + 1 by omega)
  unfold interpolateSequence
  constructor <;> nlinarith only [ht, ht', hs]

theorem strictMono_interpolateSequence {f : ℤ → ℝ} (hf : StrictMono f) :
    StrictMono (interpolateSequence f) := by
  intro x y hxy
  have hfloor : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy.le
  by_cases he : ⌊x⌋ = ⌊y⌋
  · have hs := hf (show ⌊x⌋ < ⌊x⌋ + 1 by omega)
    unfold interpolateSequence
    rw [← he]
    nlinarith only [hs, hxy]
  · have hs := hf (show ⌊x⌋ < ⌊x⌋ + 1 by omega)
    have ht := Int.lt_floor_add_one x
    have hlt : interpolateSequence f x < f (⌊x⌋ + 1) := by
      unfold interpolateSequence
      nlinarith only [hs, ht]
    exact hlt.trans_le ((hf.monotone (show ⌊x⌋ + 1 ≤ ⌊y⌋ by omega)).trans
      (interpolateSequence_bounds hf.monotone y).1)

end AhlbergHoffman.Strict.Roads
