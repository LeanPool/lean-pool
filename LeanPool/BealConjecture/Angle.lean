/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.Cone.Sector

/-! # Angle bounds for spectral estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open Cone

/-- The sectors about a bilinear gate. All slopes in `[-1,1]`. Left, right
and middle sectors have equal mass, and collisions taking left and right
directions to middle use almost equal shares. A backup slightly enlarged
middle sector contains the symmetric means strictly.
-/
structure Angle where
  /-- The angular parameter that determines how the sectors are split. -/
  η : ℝ
  pos : 0 < η
  small : η ≤ 1/10
  /-- The weight attached to the angle. -/
  ω : ℝ
  omega_eq : ω = η^2 / 100
  /-- The sector before the left and right restrictions. -/
  all : Sector
  /-- The left-hand sector of the cut. -/
  left : Sector
  /-- The right-hand sector of the cut. -/
  right : Sector
  /-- The middle sector of the cut. -/
  mid : Sector
  /-- The larger sector used in the angle comparison estimates. -/
  wide : Sector
  left_le : left ≤ all
  right_le : right ≤ all
  mid_le_wide : mid ≤ wide
  wide_le : wide ≤ all
  all_lo : -1 ≤ all.lo
  all_hi : all.hi ≤ 1
  left_lt_wide : left.hi < wide.lo
  wide_lt_right : wide.hi < right.lo
  mass_left : left.mass = ω
  mass_right : right.mass = ω
  mass_mid : mid.mass = ω
  mass_wide_le : wide.mass ≤ (1+η)*ω
  mean_lo : wide.lo < (left.lo + right.lo) / 2
  mean_hi : (left.hi + right.hi) / 2 < wide.hi
  radii_wide {x y z r₁ r₂ r : ℝ} (hx : x ∈ left) (hy : y ∈ right)
      (hz : z ∈ wide) (hr : 0 ≤ r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
      r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r)

namespace Angle
variable (g : Angle)

lemma omega_pos : 0 < g.ω := by
  rw [g.omega_eq]
  have := g.pos
  positivity

lemma mid_le : g.mid ≤ g.all := g.mid_le_wide.trans g.wide_le

lemma left_lt_mid : g.left.hi < g.mid.lo :=
  g.left_lt_wide.trans_le (Sector.le_iff.mp g.mid_le_wide).1

lemma mid_lt_right : g.mid.hi < g.right.lo :=
  lt_of_le_of_lt (Sector.le_iff.mp g.mid_le_wide).2 g.wide_lt_right

lemma left_lt_right : g.left.hi < g.right.lo :=
  (g.left_lt_mid.trans g.mid.lt).trans g.mid_lt_right

lemma radii {x y z r₁ r₂ r : ℝ} (hx : x ∈ g.left) (hy : y ∈ g.right) (hz : z ∈ g.mid)
    (hr : 0 ≤ r) (he : r₁ + r₂ = r) (hv : r₁ * x + r₂ * y = r * z) :
    r₁ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) ∧ r₂ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) :=
  g.radii_wide hx hy (g.mid_le_wide hz) hr he hv

attribute [simp] mass_left mass_right mass_mid

/-- Inputs numbered zero (`false`) and one (`true`). -/
def side (b : Bool) : Sector := cond b g.right g.left

@[simp] lemma side_false : g.side false = g.left := rfl
@[simp] lemma side_true : g.side true = g.right := rfl

lemma side_le (b) : g.side b ≤ g.all := by
  cases b
  · exact g.left_le
  · exact g.right_le

@[simp] lemma mass_side (b) : (g.side b).mass = g.ω := by cases b <;> simp

end Angle
end OAI.NumberTheory.Beal
