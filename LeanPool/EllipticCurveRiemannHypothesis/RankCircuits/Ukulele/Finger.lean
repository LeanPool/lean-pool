/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ukulele.Chain
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ukulele.Switch
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Foundation
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Clones

/-! # Digit lifts and finger matrices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Filing
open NSA Square Uke Igneous

open scoped Classical in
private theorem reels_ditto {k : NF} {I : Obj.{0}} (J : Obj.{0})
    [i : HFinite I] [j : HFinite J] (A : k.mat I I) (t : ℕˢ) :
    reels (k.ditto J A) t = k.ditto J (reels A t) := by
  have m := (k.clones_ditto J I).mul
  have u := (k.clones_ditto J I).one
  standardize with i j m u
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (J × I)
  let : DecidableEq (J × I) := fun _ _ => Classical.propDecidable _
  induction t with
  | zero => simpa only [pow_zero] using u.symm
  | succ t ih => rw [pow_succ,pow_succ,ih,m]

variable (z : Filing)

open scoped Classical in
/-- The matrix `B` on `Radix` extended diagonally to all of `z.lanes`. -/
@[internal] def digitLift (B : z.k.mat Radix Radix) : z.k.mat z.lanes z.lanes :=
  z.k.ditto _ (z.k.ditto _ (z.k.ditto _ B))

open scoped Classical in
theorem digitLift_clones : NF.Clones z.digitLift :=
  (z.k.clones_ditto ..).comp ((z.k.clones_ditto ..).comp (z.k.clones_ditto ..))

open scoped Classical in
/-- Shift forward. -/
@[internal] def higher (t : ℕˢ) : z.k.mat Radix Radix := ★(switch _ _ t)

open scoped Classical in
/-- Shift backward. -/
@[internal] def lower (t : ℕˢ) : z.k.mat Radix Radix := ★(Matrix.transpose (switch _ _ t))

open scoped Classical in
/-- Unit step lifted to lanes. -/
abbrev finger := z.digitLift (z.higher 1)

open scoped Classical in
theorem reels_finger (t : ℕˢ) :
    reels z.finger t = z.digitLift (z.higher t) := by
  rw [finger,digitLift,reels_ditto,reels_ditto,reels_ditto]
  have e : reels (z.higher 1) t = z.higher t := by standardize; exact @switch_pow _ _ _ (_) (_) _
  rw [e]; rfl

open scoped Classical in
theorem higher_ok (t : ℕˢ) :
    NF.OK (z.higher t) ∧ NF.ht (z.higher t) ≤ 0 := by standardize; exact switch_ok ..

open scoped Classical in
theorem lower_ok (t : ℕˢ) :
    NF.OK (z.lower t) ∧ NF.ht (z.lower t) ≤ 0 := by standardize; exact reverse_ok ..

open scoped Classical in
theorem reels_done : reels z.finger radixCopies = 0 := by
  rw [reels_finger,show z.higher radixCopies = 0 by standardize; exact switch_vanish ..,
    z.digitLift_clones.zero]

open scoped Classical in
theorem lift_ht {A} (a : NF.OK A ∧ NF.ht A ≤ 0) :
    NF.OK (z.digitLift A) ∧ NF.ht (z.digitLift A) ≤ 0 :=
  ⟨z.digitLift_clones.ok a.1,(z.digitLift_clones.ht _).trans a.2⟩

open scoped Classical in
theorem finger_ht : NF.OK z.finger ∧ NF.ht z.finger ≤ 0 :=
  z.lift_ht (z.higher_ok 1)

open scoped Classical in
theorem finger_reverse (t : ℕˢ) (i j : z.lanes) (h : ★[r := radixCopies](j.2.2.2.val + t < r)) :
    (z.digitLift (z.lower t) * z.digitLift (z.higher t)) i j =
    (1 : z.k.mat z.lanes z.lanes) i j := by
  rw [← z.digitLift_clones.mul, ←z.digitLift_clones.one]
  standardize with h
  simp only [Pas.bundle_apply]
  split_ifs <;> try rfl
  exact @switch_reverse _ _ _ (_) (_) _ _ _ h

end OAI.NumberTheory.RankCircuits.Filing
