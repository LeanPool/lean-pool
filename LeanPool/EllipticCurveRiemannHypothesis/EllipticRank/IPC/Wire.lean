/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Beam

/-! # Fuel seats and wire quantities -/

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

namespace Stage

variable {S T : D.Stage} {I K : Shape P.g}

open scoped Classical in
/-- A chosen seat of the fuel station whose root is new to the stage's trace. -/
def fuel (S : D.Stage) := (Seat.exists_fresh D.machine.fuel S.τ.roots).choose

open scoped Classical in
lemma fuel_fresh (S : D.Stage) : S.fuel.root ∉ S.τ.roots :=
  (Seat.exists_fresh _ _).choose_spec

open scoped Classical in
/-- The entropy of `y - T f I x` in the stage fuelled by `f`, given the burner. -/
def wireAt (S : D.Stage) (f : E.Seat D.machine.fuel)
    (x y : E.Ω → I.Label) :=
  (S.Fueled f).H (S.burner f) (y - D.machine.T f I x)

variable {x y x' y' : E.Ω → I.Label} {π : E.Perm}

open scoped Classical in
lemma Motion.wireAt (R : D.Ready) (t : S.Motion π)
    (foot : S.foot.pull π.act = S.foot)
    (ty : D.machine.Typed I x)
    (i : x ∘ π.act = x') (j : y ∘ π.act = y')
    (f : E.Seat D.machine.fuel) :
    S.wireAt f x y = S.wireAt (f.perm π) x' y' := by
  have h := (S.Fueled f).H_perm π (S.burner f) (y - D.machine.T f I x)
  unfold Fueled burner at h
  rw [perm_enlarge,t.τ,Perm.push_singleton,Test.add_pull,Test.exact_pull,foot] at h
  unfold Stage.wireAt
  rw [← i, ← j, R.works.symmetry _ _ _ _ ty]
  exact h.symm

open scoped Classical in
lemma Safe.wireAt (R : D.Ready) (g : S.Safe)
    (ty : D.machine.Typed I x) (lx : S.τ.Live S.foot x) (ly : S.τ.Live S.foot y)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ S.τ.roots) :
    S.wireAt S.fuel x y = S.wireAt f x y := by
  obtain ⟨σ,h,e⟩ := Perm.exists_map_avoiding S.τ.roots
    (fun _ : Unit => S.fuel.root) (fun _ => f.root)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => S.fuel_fresh) (fun _ => m) (fun _ => rfl)
  conv_rhs => rw [← S.fuel.perm_of_root σ f (h ())]
  exact (g.motion_congr .one e).wireAt R (g.good.based.fixed e) ty
    ((Live.on lx g.good.based).fixed e) ((Live.on ly g.good.based).fixed e) _

variable (b : Bundle P.W (K.prod I)) (i : Bundle P.W I)

open scoped Classical in
/-- The wire quantity of the two components of the signal of `d`, at the chosen fuel seat. -/
def channel (S : D.Stage) (d : D.Draw (b.prod i).slots) :=
  S.wireAt S.fuel (right (left (d.beam (b.prod i)))) (right (d.beam (b.prod i)))

open scoped Classical in
lemma Safe.channel (R : D.Ready) (g : S.Safe)
    {d : D.Draw (b.prod i).slots} (a : d.box ⊆ S.box)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ S.τ.roots) :
    channel b i S d =
      S.wireAt f (right (left (d.beam (b.prod i)))) (right (d.beam (b.prod i))) :=
  g.wireAt R (typed_right R (typed_left R (d.typed_beam _ R g a)))
    (live_right (live_left (d.live_beam _ a))) (live_right (d.live_beam _ a)) m

open scoped Classical in
lemma coherent_channel (R : D.Ready) :
    Coherent (D := D) (channel b i) where
  stable {S T} g o x a := by
    rw [g.channel b i R a (f := T.fuel) (fun m => T.fuel_fresh (o.roots m))]
    exact g.burn_opens R o T.fuel_fresh (burn_live R
      (typed_right R (typed_left R (x.typed_beam _ R g a)))
      (live_right (x.live_beam _ a)) (live_right (live_left (x.live_beam _ a))))
  equal {S} g x y a m π t := by
    have n : (S.fuel.perm π).root ∉ S.τ.roots := by
      rw [Seat.root_perm, ← t.toMotion.roots, Perm.mem_push]
      exact S.fuel_fresh
    rw [g.channel b i R m n]
    apply t.toMotion.wireAt R t.foot (typed_right R (typed_left R (x.typed_beam _ R g a)))
    · rw [← Draw.sends_beam _ t]; rfl
    · rw [← Draw.sends_beam _ t]; rfl

open scoped Classical in
/-- The wallet at this state. -/
def wallet (S : D.Stage) : P.Wallet where
  shelf := S.shelf
  ink := S.ink
  spent := D.spent S.τ
  q q := S.value (fun T => T.price q.v ⟨q.c,q.s,q.t⟩)
  wire a c := S.value (channel a c)

open scoped Classical in
lemma wallet_has (S : D.Stage) (l) : S.wallet.Has l ↔ Enough S.box l := .rfl

open scoped Classical in
/-- Stage realizing a state, with supplies as necessary. -/
structure Model (S T : D.Stage) : Prop where
  ready : D.Ready
  state : S.State
  opens : S.Opens T

open scoped Classical in
lemma Model.sound (g : S.Model T) : T.Sound := g.state.opens g.ready g.opens

open scoped Classical in
lemma Model.more (g : S.Model T) {U} (o : T.Opens U) : S.Model U :=
  ⟨g.ready,g.state,g.opens.trans o⟩

open scoped Classical in
lemma State.model (R : D.Ready) (g : S.State) : S.Model S := ⟨R,g,.refl⟩

open scoped Classical in
lemma State.draw (R : D.Ready) (g : S.State) {l} (h : S.wallet.Has l) :
    ∃ T, ∃ x : D.Draw l, S.Model T ∧ x.box ⊆ T.box := by
  obtain ⟨T,x,o,a⟩ := availability.mpr ((S.wallet_has _).mp h)
  exact ⟨T,x,⟨R,g,o⟩,a⟩

open scoped Classical in
lemma Model.cost (g : S.Model T) (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots)
    (a : x.box ⊆ T.box) :
    S.wallet.q.cost v A = T.τ.q (D.mode v) (T.watch v A x) :=
  g.state.value g.ready (coherent_price v A g.ready) g.opens a

open scoped Classical in
lemma Model.cold (g : S.Model T) (A : Cold P) (x : D.Draw A.slots) (a : x.box ⊆ T.box) :
    S.wallet.cold A = T.τ.p (T.block A x) := by
  rw [← watch_cold]
  exact g.cost none A x a

open scoped Classical in
lemma Model.wire (g : S.Model T) (d : D.Draw (b.prod i).slots) (a : d.box ⊆ T.box)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    S.wallet.wire b i =
      T.wireAt f (right (left (d.beam (b.prod i)))) (right (d.beam (b.prod i))) :=
  (g.state.value g.ready (coherent_channel b i g.ready) g.opens a).trans
    (g.sound.toSafe.channel b i g.ready a m)

open scoped Classical in
lemma Model.wire_two (g : S.Model T) (x : D.Draw b.slots) (y : D.Draw i.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    S.wallet.wire b i = T.wireAt f (right (x.beam b)) (y.beam i) := by
  rw [g.wire b i (Draw.duo b i x y d) (by rw [Draw.duo_box]; exact Finset.union_subset mx my) m,
      Draw.duo_beam]

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
