/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Current.Mask

/-! # Random walks driven by draws and tosses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

/-- The type `Draw n Bit` of tosses, `n` coin bits. -/
abbrev Toss (n : ℕˢ) := Draw n Bit
/-- The type `Draw n J ×ᵢ Toss n` of routes, a draw together with a toss. -/
abbrev Route (n : ℕˢ) (J : NSA.Obj.{0}) := Draw n J ×ᵢ Toss n

variable {n : ℕˢ} {I J : NSA.Obj.{0}} [Nonempty J]
variable (g : Net I J)

open scoped Classical in
/-- The internal permutation of `I` multiplying, over the first `t` steps, `g (x i)` at each step
whose toss bit is true. -/
@[internal] def walk (t : ℕˢ) (x : Draw n J) (y : Toss n) : HPerm I :=
  ★(@Nat.rec (fun _ => Equiv.Perm I) 1 (fun i p =>
    if h : i < n then p * (if y ⟨i,h⟩ = false then 1 else g (x ⟨i,h⟩)) else p) t)

open scoped Classical in
omit [Nonempty J] in
@[simp] theorem walk_zero (x : Draw n J) (y) : walk g 0 x y = 1 := by standardize; rfl

open scoped Classical in
theorem walk_succ {t} (l : t < n) (x : Draw n J) (y : Toss n) :
    walk g (t+1) x y = walk g t x y * (if peek t y = std false then 1 else g (peek t x)) := by
  standardize with l
  rw [show t + ((1:ℕ):ℕ) = t.succ from rfl]
  simp only [dite_eq_left l]
  rfl

open scoped Classical in
omit [Nonempty J] in
theorem walk_wipe (t) (x : Draw n J) (y : Toss n) :
    walk g t x (wipe t y) = walk g t x y := by
  suffices ∀ u, t ≤ u → walk g t x (wipe u y) = walk g t x y from this _ le_rfl
  standardize
  intro u l
  induction t with
  | zero => rfl
  | succ t ih => simp only; rw [ih (by omega)]; simp [show t < u from l]

open scoped Classical in
theorem walk_mean [Testable (Toss n)] {t} (l : t < n) (x : Draw n J) (i : I)
    (f : I → G.R) (lf : Legal f := by legal) :
    ravg (fun y => f (walk g (t+1) x y i)) =
    (ravg (fun y => f (walk g t x y i)) +
      ravg (fun y => f (walk g t x y (g (peek t x) i)))) / 2 := by
  simp only [walk_succ g l]
  rw [refresh l (fun y b => f ((walk g t x y *
    (if b = std false then 1 else g (peek t x))) i)) (by simp [walk_wipe])]
  focus_sum; intro y
  have a : (std true : Bit) ≠ std false := by standardize; decide
  rw [ravg_bit _]
  simp [a]

open scoped Classical in
/-- Walk net. -/
def power [Testable (Route n J)] : Net I (Route n J) :=
  (show Legal (fun z : Route n J => walk g n (ifst z) (isnd z)) from by legal).internal.choose

open scoped Classical in
omit [Nonempty J] in
theorem power_eq [Testable (Route n J)] (z : Route n J) :
    power g z = walk g n (ifst z) (isnd z) :=
  congrFun (show Legal (fun z : Route n J => walk g n (ifst z) (isnd z)) from by legal
    ).internal.choose_spec.symm z

end OAI.NumberTheory.RankCircuits.XTR.Current
