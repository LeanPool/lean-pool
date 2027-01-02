/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Population

/-! # Tags and stripes of hues -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

namespace Hue

open scoped Classical in
instance : Nonempty Hue := ⟨red⟩

open scoped Classical in
/-- The numerical tag of each hue, from `2` to `5`. -/
def tag : Hue → Tag
  | red => 2
  | blue => 3
  | mark => 4
  | fog => 5

open scoped Classical in
theorem inj : Function.Injective tag := by intro a b; cases a <;> cases b <;> decide

open scoped Classical in
theorem ne_zero (i) : tag i ≠ 0 := by cases i <;> decide
open scoped Classical in
theorem ne_one (i) : tag i ≠ 1 := by cases i <;> decide

open scoped Classical in
theorem cases_tag (j : Tag) : j = 0 ∨ j = 1 ∨ ∃ i, tag i = j := by
  revert j
  decide

open scoped Classical in
/-- The tags vector equal to `1` at the tag of `i` and `0` elsewhere. -/
def stripe (i : Hue) : Tags := fun j => if j = i.tag then 1 else 0

open scoped Classical in
@[simp] theorem stripe_self (i) : stripe i (tag i) = 1 := ite_eq_left rfl
open scoped Classical in
@[simp] theorem stripe_zero (i) : stripe i 0 = 0 := ite_eq_right (ne_zero i).symm

end Hue

namespace Layer

open scoped Classical in
/-- Hub tags including layer parity. -/
def paint (j : Layer p) : Tags :=
  fun i => if i = Hue.red.tag then (j.val % 2 : ℕ) else 0

open scoped Classical in
@[simp] theorem paint_zero (j : Layer p) : j.paint 0 = 0 :=
  ite_eq_right Hue.red.ne_zero.symm

open scoped Classical in
@[simp] theorem paint_one (j : Layer p) : j.paint 1 = 0 :=
  ite_eq_right Hue.red.ne_one.symm

open scoped Classical in
theorem paint_bound (j : Layer p) (i) : |j.paint i| ≤ p.e.d := by
  have : j.val % 2 ≤ 1 := by omega
  unfold paint; split
  · exact (show _ ≤ (1:ℝ) by rw [abs_of_nonneg (by positivity)]; exact_mod_cast this).trans
      (by grows)
  · simp

open scoped Classical in
theorem paint_next (j : Layer p) (h) : |(j.next h).paint Hue.red.tag - j.paint Hue.red.tag| = 1 :=
    by
  rw [paint,paint,ite_eq_left rfl,ite_eq_left rfl]
  have : (j.next h).val = j.val + 1 := rfl
  have z : ((j.next h).val % 2 : ℕ) = 0 ∧ j.val%2 = 1 ∨
      ((j.next h).val % 2 : ℕ) = 1 ∧ j.val%2 = 0 := by omega
  rcases z with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] <;> norm_num

end Layer

namespace Shape

variable (s : Shape p)

open scoped Classical in
/-- Stage tags including counts. -/
def paint : Tags := fun j =>
  if j=0 then 0 else if j=1 then 1 else s.n (Function.invFun Hue.tag j)

open scoped Classical in
@[simp] theorem paint_zero : s.paint 0 = 0 := ite_eq_left rfl

open scoped Classical in
@[simp] theorem paint_one : s.paint 1 = 1 := by simp [paint]

open scoped Classical in
@[simp] theorem paint_tag (i : Hue) : s.paint i.tag = s.n i := by
  rw [paint,ite_eq_right i.ne_zero,ite_eq_right i.ne_one,Function.leftInverse_invFun Hue.inj]

open scoped Classical in
theorem paint_bound (i) : |s.paint i| ≤ p.e.d := by
  unfold paint; split_ifs <;> grows

end Shape

open scoped Classical in
theorem Step.paint (f : Step p) : f.t.paint = f.s.paint + f.i.stripe := by
  funext j
  rw [Pi.add_apply]
  rcases Hue.cases_tag j with rfl|rfl|⟨k,rfl⟩
  · simp
  · simp [Hue.stripe,f.i.ne_one.symm]
  · rw [Shape.paint_tag,Shape.paint_tag]
    by_cases e : k = f.i
    · subst k
      have : f.t.n f.i = f.s.n f.i + 1 := f.r.dst_bit
      simp [this]
    rw [Hue.stripe,ite_eq_right (fun eq => e (Hue.inj eq)),add_zero]
    exact congrArg Nat.cast (f.s.push_off _ _ _ e)

end OAI.NumberTheory.EllipticRank.Geo
