/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Beam
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Skim

/-! # Indistinguishability of signals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

open scoped Classical in
/-- The relation that the tap of `x - y` is free under every trace. -/
def Mist {A : Type} [AddCommGroup A] (x y : E.Ω → A) : Prop :=
  ∀ (τ : E.Trace) (d : ℝ), τ.May (tap (x-y) d) 0

namespace Mist

variable {A : Type} [AddCommGroup A] {x y z v : E.Ω → A}

open scoped Classical in
lemma refl (x : E.Ω → A) : Mist x x :=
  fun _ _ => .le (Test.exact_le.mpr (by rw [sub_self]; exact fun _ _ _ => rfl))

open scoped Classical in
lemma symm (h : Mist x y) : Mist y x :=
  fun τ d => (h τ d).down (by
    rw [← neg_sub]
    exact Test.exact_le.mpr fun _ _ a => congrArg Neg.neg (a.eq le_rfl))

open scoped Classical in
lemma trans (h : Mist x y) (j : Mist y z) : Mist x z := by
  intro τ d
  have p := (h τ d).add (j τ d)
  rw [add_zero] at p
  exact p.down (by rw [show x-z = (x-y)+(y-z) by abel]; exact Test.tap_add Test.fst_le Test.snd_le)

open scoped Classical in
lemma add (h : Mist x y) (j : Mist z v) : Mist (x+z) (y+v) := by
  intro τ d
  have p := (h τ d).add (j τ d)
  rw [add_zero] at p
  exact p.down (by
    rw [show x+z-(y+v) = (x-y)+(z-v) by abel]; exact Test.tap_add Test.fst_le Test.snd_le)

open scoped Classical in
lemma sub (h : Mist x y) (j : Mist z v) : Mist (x-z) (y-v) := by
  intro τ d
  have p := (h τ d).add (j τ d)
  rw [add_zero] at p
  exact p.down (by
    rw [show x-z-(y-v) = (x-y)-(z-v) by abel]; exact Test.tap_sub Test.fst_le Test.snd_le)

open scoped Classical in
lemma may (h : Mist x y) (τ : E.Trace) (d) : τ.May (tap x d) (tap y d) :=
  ((h τ d).up Test.nonneg).keep.down (Test.tap_of_sub _ Test.snd_le Test.fst_le)

open scoped Classical in
lemma H (h : Mist x y) {τ : E.Trace} {G} (g : τ.Good G)
    (lx : τ.Live G x) (ly : τ.Live G y) : τ.H G x = τ.H G y :=
  le_antisymm
    (by simpa using g.H_compare lx ly ((h.may τ 1).up Test.snd_le))
    (by simpa using g.H_compare ly lx ((h.symm.may τ 1).up Test.snd_le))

open scoped Classical in
lemma tap (h : Mist x y) {τ : E.Trace} {d e : ℝ} {G}
    (p : τ.May (tap y d) G e) : τ.May (tap x d) G e := by simpa using (h.may τ d).trans p

end Mist

variable {α β γ : Shape P.g}

namespace Ready

open scoped Classical in
lemma typed_zip (R : D.Ready) {x y} (hx : D.machine.Typed α x) (hy : D.machine.Typed β y) :
    D.machine.Typed (α.prod β) (zip x y) := by
  let c : Bool → Shape P.g := fun b => cond b β α
  let z : ∀ b, E.Ω → (c b).Label
    | false => x
    | true => y
  exact R.works.typed_map (R.works.typed_pi (α := c) (x := z)
    (by
        rintro (_|_)
        · exact hx
        · exact hy))
    (β := α.prod β) ((LinearMap.proj false).prod (LinearMap.proj true))

open scoped Classical in
lemma T_map (R : D.Ready) (f) {x} (hx : D.machine.Typed α x) (a : α.Hom β) :
    Mist (D.machine.T f β (fun w r => a (x w r)))
      (fun w r => a (D.machine.T f α x w r)) :=
  fun τ d => R.works.linearity f hx a d τ

open scoped Classical in
lemma T_left (R : D.Ready) (f) {x} (h : D.machine.Typed (α.prod β) x) :
    Mist (D.machine.T f _ (left x)) (left (D.machine.T f _ x)) :=
  R.T_map f h (β := α) (LinearMap.fst ..)

open scoped Classical in
lemma T_right (R : D.Ready) (f) {x} (h : D.machine.Typed (α.prod β) x) :
    Mist (D.machine.T f _ (right x)) (right (D.machine.T f _ x)) :=
  R.T_map f h (β := β) (LinearMap.snd ..)

variable {x y : E.Ω → α.Label}

open scoped Classical in
lemma typed_add (R : D.Ready) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    D.machine.Typed α (x + y) :=
  R.works.typed_map (R.typed_zip hx hy) (β := α) (LinearMap.fst .. + LinearMap.snd ..)

open scoped Classical in
lemma typed_sub (R : D.Ready) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    D.machine.Typed α (x - y) :=
  R.works.typed_map (R.typed_zip hx hy) (β := α) (LinearMap.fst .. - LinearMap.snd ..)

open scoped Classical in
lemma T_add (R : D.Ready) (f) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    Mist (D.machine.T f α (x + y)) (D.machine.T f α x + D.machine.T f α y) := by
  have h := R.typed_zip hx hy
  let a : (α.prod α).Hom α := LinearMap.fst .. + LinearMap.snd ..
  have i := R.T_map f h a
  have eq (z : E.Ω → (α.prod α).Label) :
      (fun w r => a (z w r)) = left z + right z := rfl
  rw [eq,eq] at i
  exact i.trans (((R.T_left f h).add (R.T_right f h)).symm)

open scoped Classical in
lemma T_sub (R : D.Ready) (f) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    Mist (D.machine.T f α (x - y)) (D.machine.T f α x - D.machine.T f α y) := by
  have h := R.typed_zip hx hy
  let a : (α.prod α).Hom α := LinearMap.fst .. - LinearMap.snd ..
  have i := R.T_map f h a
  have eq (z : E.Ω → (α.prod α).Label) :
      (fun w r => a (z w r)) = left z - right z := rfl
  rw [eq,eq] at i
  exact i.trans (((R.T_left f h).sub (R.T_right f h)).symm)

end Ready
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
