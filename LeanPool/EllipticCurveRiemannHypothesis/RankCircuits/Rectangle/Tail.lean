/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.HotPage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Notch
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.BarExact

/-! # Tail filtrations and their monotonicity -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX

namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Tail at order i -/
def tailY (s : Slot) (p : HPrime) (m : Mode) (i : ℕˢ) : (z.Y s p m).Sub :=
  (z.resY s (z.notch s i) p m).ker

@[legal] theorem legal_tailY : Legal z.tailY := by unfold tailY; legal

variable [HotPage z] {s : Slot} {p : HPrime} {m : Mode}
variable (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
include hs hp hm

theorem tailY_full {i} (h : s.m z.n ≤ i) : z.tailY s p m i = ⊥ := by
  rw [tailY, z.notch_full s h, z.resY_self hs hp hm]
  ext; simp

theorem tailY_anti {i j} (h : i ≤ j) : z.tailY s p m j ≤ z.tailY s p m i := by
  intro _ x hx
  rw [tailY, ← z.resY_comp hs (z.notch_le s j) hp hm (z.notch_mono s h),
    Hom.mem_ker, Hom.comp_apply, Hom.mem_ker.mp hx, Hom.apply_zero]

theorem fly_tailY {n A} (hn : z.Valid n) (h : z.Flies s p m n A) (i) :
    (z.fly s p m n A).image (z.tailY s p m i) ≤ z.tailY s p n i := by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rw [tailY, Hom.mem_ker, ← Hom.comp_apply, z.resY_fly hs (z.notch_le ..) hp hm hn h,
    Hom.comp_apply, Hom.mem_ker.mp hy, Hom.apply_zero]

end Plates
end OAI.NumberTheory.RankCircuits.Square
