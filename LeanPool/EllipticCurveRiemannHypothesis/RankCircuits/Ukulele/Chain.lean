/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Fields
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ukulele.Carry

/-! # The chain equivalence relation on matrices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Uke

open NSA
variable {k : NF} {I : NSA.Obj.{0}} [f : HFinite I]

open scoped Classical in
/-- Carry congruence for internal matrices. -/
@[internal] def Chain (D A B : k.mat I I) :=
  ∃ C : k.mat I I, NF.OK C ∧ A - B = D * C

namespace Chain
variable {D A B A' B' : k.mat I I}

open scoped Classical in
@[refl] theorem refl (D A : k.mat I I) : Chain D A A := by
  standardize with f; let := Fintype.ofFinite I; exact Carries.refl D A

open scoped Classical in
@[symm] theorem symm (h : Chain D A B) : Chain D B A := by
  standardize with f h; let := Fintype.ofFinite I; exact Carries.symm h

open scoped Classical in
theorem trans {C} (h : Chain D A B) (g : Chain D B C) : Chain D A C := by
  standardize with f h g; let := Fintype.ofFinite I; exact Carries.trans h g

open scoped Classical in
theorem add (h : Chain D A A') (g : Chain D B B') : Chain D (A+B) (A'+B') := by
  standardize with f h g; let := Fintype.ofFinite I; exact Carries.add h g

open scoped Classical in
theorem mul (h : Chain D A A') (g : Chain D B B') (c : A * D = D * A)
    (i : NF.OK A) (j : NF.OK B') : Chain D (A*B) (A'*B') := by
  standardize with f h g c i j; let := Fintype.ofFinite I; exact Carries.mul h g c i j

open scoped Classical in
theorem annihilate (h : Chain D A A') (c : A * D = D * A) (i : NF.OK A) (j : NF.OK D) :
    Chain D (A'*D) 0 := by
  standardize with f h c i j
  let := Fintype.ofFinite I
  have n := Carries.mul h (carries_zero D).symm c i j
  rw [mul_zero] at n
  exact n.symm

end Chain

open scoped Classical in
/-- Internal power. -/
@[internal] def reels (S : k.mat I I) (t : ℕˢ) : k.mat I I :=
  ★(letI := f; letI := Fintype.ofFinite I; S ^ t)

open scoped Classical in
/-- Internal radix power (the action requested to be a unit only for certain t). -/
@[internal] def units (k : NF) (r t : ℕˢ) : k.K :=
  ★((r : k.K) ^ t)

open scoped Classical in
theorem chain_pow (r : ℕˢ) {S : k.mat I I} (s : NF.OK S) (t : ℕˢ) :
    Chain (k.nn r • 1 - S) ((units k r t) • 1) (reels S t) := by
  standardize with f s; let := Fintype.ofFinite I; exact carry_pow r s t

end OAI.NumberTheory.RankCircuits.Square.Uke
