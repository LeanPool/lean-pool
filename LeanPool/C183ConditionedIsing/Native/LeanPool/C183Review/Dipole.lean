/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.LeanPool.C183Review.OrbitTag
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal horizontal binary dipoles on the square torus. Absolute
field fibers are computed, not assumed or inferred from covariances. -/

@[expose] public section

noncomputable section
namespace C183Dipole

open Classical Finset in
/-- Boolean mark arrays on the periodic square of side length `L`. -/
abbrev Mark (L : ℕ) := ZMod L→ZMod L→Bool
open Classical Finset in
/-- A Boolean orientation choice for each row of the torus. -/
abbrev Code (L : ℕ) := ZMod L→Bool
variable {L : ℕ}

open Classical Finset in
open C183X in
/-- Keep the bit if the orientation is true and flip it otherwise. -/
def turn (s b : Bool) := if s then b else !b
open Classical Finset in
open C183X in
/-- The Boolean test for equality of two bits. -/
def agree (a b : Bool) := !(Bool.xor a b)
open Classical Finset in
open C183X in
/-- Apply the prescribed orientation independently to each row of the mark array. -/
def rowAction (s : Code L) (a : Mark L) (x y : ZMod L) := turn (s y) (a x y)
open Classical Finset in
open C183X in
/-- Read the mark in column zero of each row as its orientation. -/
def orientation (a : Mark L) (y : ZMod L) := a 0 y
open Classical Finset in
open C183X in
/-- The representative obtained by turning each row so that its mark in column zero is true. -/
def canon (a : Mark L) := rowAction (orientation a) a
open Classical Finset in
open C183X in
/-- The signed horizontal difference from the left neighbor scaled by `t`. -/
def physicalField (t : ℝ) (a : Mark L) (x y : ZMod L) :=
  t*(spin (a x y)-spin (a (x-1) y))
open Classical Finset in
open C183X in
/-- The magnitude of the physical dipole field at the specified site. -/
def absField (t : ℝ) (a : Mark L) (x y : ZMod L) := |physicalField t a x y|

open Classical Finset in
open C183X in
theorem spin_turn (s a : Bool) : spin (turn s a)=spin s*spin a := by
  cases s <;> cases a <;> norm_num [turn,spin]

open Classical Finset in
open C183X in
theorem spin_mag (a : Bool) : |spin a|=1 := by cases a <;> norm_num [spin]
open Classical Finset in
open C183X in
theorem spin_square (a : Bool) : spin a^2=1 := by cases a <;> norm_num [spin]

open Classical Finset in
open C183X in
theorem turn_twice (b a : Bool) : turn b (turn b a)=a := by cases b <;> cases a <;> rfl
open Classical Finset in
open C183X in
theorem turn_agree (a b : Bool) : turn (agree a b) a=b := by cases a <;> cases b <;> rfl
open Classical Finset in
open C183X in
theorem agree_local {a a' b b' : Bool} (e : Bool.xor a a' = Bool.xor b b') :
    agree a b=agree a' b' := by cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [agree]

open Classical Finset in
open C183X in
theorem field_action (t : ℝ) (a : Mark L) (s : Code L) (x y : ZMod L) :
    physicalField t (rowAction s a) x y=spin (s y)*physicalField t a x y := by
  simp only [physicalField,rowAction,spin_turn]
  ring

open Classical Finset in
open C183X in
theorem abs_action (t : ℝ) (a : Mark L) (s : Code L) :
    absField t (rowAction s a)=absField t a := by
  funext x y
  simp only [absField,field_action,abs_mul,spin_mag,one_mul]

open Classical Finset in
open C183X in
theorem magnitude_bit (t : ℝ) (t0 : 0 < t) (a b : Bool) :
    |t*(spin a-spin b)|=if Bool.xor a b then 2*t else 0 := by
  cases a <;> cases b <;> simp [spin,Bool.xor,abs_mul,abs_of_pos t0] <;> ring

open Classical Finset in
open C183X in
theorem cyclic_constant [NeZero L] {U : Type*} (f : ZMod L → U)
    (step : ∀ x, f x = f (x - 1)) (x : ZMod L) : f x=f 0 := by
  have aux (k : ℕ) : f (k:ZMod L)=f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [step (Nat.succ k:ZMod L),Nat.cast_succ,add_sub_cancel_right,ih]
  simpa only [ZMod.natCast_zmod_val] using aux x.val

open Classical Finset in
open C183X in
theorem magnitude_fiber [NeZero L] {t : ℝ} (t0 : 0 < t) {a b : Mark L}
    (same : absField t a = absField t b) : ∃ s : Code L,rowAction s a=b := by
  let q (x y : ZMod L) := agree (a x y) (b x y)
  have eq (x y : ZMod L) : Bool.xor (a x y) (a (x-1) y)=Bool.xor (b x y) (b (x-1) y) := by
    have z := congrFun (congrFun same x) y
    change |t*(spin (a x y)-spin (a (x-1) y))|=|t*(spin (b x y)-spin (b (x-1) y))| at z
    rw [magnitude_bit t t0,magnitude_bit t t0] at z
    cases c : Bool.xor (a x y) (a (x-1) y) <;>
      cases e : Bool.xor (b x y) (b (x-1) y) <;> simp [c,e] at z ⊢ <;> linarith
  refine ⟨q 0,?_⟩
  funext x y
  have C := cyclic_constant (fun k=>q k y) (fun k=>agree_local (eq k y)) x
  unfold rowAction
  rw [←C]
  exact turn_agree _ _

open Classical Finset in
open C183X in
theorem canonical_first (a : Mark L) (y : ZMod L) : canon a 0 y=true := by
  cases h : a 0 y <;> simp [canon,rowAction,orientation,turn,h]

open Classical Finset in
open C183X in
theorem recover_marks (a : Mark L) : rowAction (orientation a) (canon a)=a := by
  funext x y
  exact turn_twice _ _

open Classical Finset in
open C183X in
theorem act_on_canonical (a : Mark L) (s : Code L) :
    orientation (rowAction s (canon a))=s := by
  funext y
  change turn (s y) (canon a 0 y)=s y
  rw [canonical_first]
  cases s y <;> simp [turn]

open Classical Finset in
open C183X in
theorem canonical_magnitudes (t : ℝ) (a : Mark L) : absField t (canon a)=absField t a :=
  abs_action t _ _

open Classical Finset in
open C183X in
/-- The equivalence between row orientation codes and mark arrays with a fixed dipole magnitude
field. -/
def fiberEquiv [NeZero L] {t : ℝ} (t0 : 0 < t) (a : Mark L) :
    Code L ≃ {b : Mark L // absField t b=absField t a} where
  toFun s := ⟨rowAction s (canon a),(abs_action t _ _).trans (canonical_magnitudes t a)⟩
  invFun b := orientation b
  left_inv s := act_on_canonical a s
  right_inv b := by
    obtain ⟨s,h⟩ := magnitude_fiber t0 ((canonical_magnitudes t a).trans b.property.symm)
    apply Subtype.ext
    change rowAction (orientation b.val) (canon a)=b.val
    rw [←h,act_on_canonical]

open Classical Finset in
open C183X in
theorem rowAction_involution (s : Code L) : Function.Involutive (rowAction s) := by
  intro a
  funext x y
  exact turn_twice _ _

end C183Dipole
