/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Expedition
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Bank
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.API

/-! # Tickets, boxes and properties of stages -/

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
/-- Typed label for one actual occurrence of a wallet slot. -/
structure Tag (D : Expedition E P) (s : P.W.Slot) where
  /-- The symbol signal on `E.Ω` carried by the tag. -/
  sig : E.Ω → P.W.Sym s
  /-- Raw seat location, if fresh. -/
  loc : E.Root
  /-- Extra serial number to distinguish occurrences even at identical signal. -/
  num : ℕ

open scoped Classical in
/-- Label, slot bundled. -/
structure Ticket (D : Expedition E P) where
  /-- The wallet slot of the ticket. -/
  slot : P.W.Slot
  /-- The tag of the expedition for the ticket's slot. -/
  tag : D.Tag slot

open scoped Classical in
/-- The ticket of a tag, pairing its slot with it. -/
def Tag.ticket {s} (x : D.Tag s) : D.Ticket := ⟨s,x⟩

open scoped Classical in
/-- The signal of a ticket's tag. -/
abbrev Ticket.sig (x : D.Ticket) := x.tag.sig
open scoped Classical in
/-- The location of a ticket's tag. -/
abbrev Ticket.loc (x : D.Ticket) := x.tag.loc

open scoped Classical in
/-- Box of physical tickets. -/
abbrev Box (D : Expedition E P) := Finset D.Ticket

open scoped Classical in
/-- The sum of the taps of the ticket signals in the box, with weight `d`. -/
def tray (a : D.Box) (d : ℝ := 0) : Exact E.Ω :=
  ∑ x ∈ a, tap x.sig d

open scoped Classical in
/-- The set of roots at which the tickets of the box are located. -/
def sites (a : D.Box) : Finset E.Root := a.image Ticket.loc

open scoped Classical in
/-- The condition that a slot is a non-native key. -/
def owned : P.W.Slot → Prop
  | .key t => ¬ t.Native
  | .aux _ => False

open scoped Classical in
/-- The typing condition on a tag: machine typing for key slots and none for auxiliary slots. -/
def typed : {s : P.W.Slot} → D.Tag s → Prop
  | .key k, x => D.machine.Typed k.shape x.sig
  | .aux _, _ => True

open scoped Classical in
/-- The tag bought at seat `x` for the catalog slot `s`, with serial number `0`. -/
def buy (D : Expedition E P) (s : P.C.Slot) (x : E.Seat (D.raw s)) :
    D.Tag (P.supply.slot s) where
  sig w := P.supply.alphabet s (D.issue s x w)
  loc := x.root
  num := 0

open scoped Classical in
/-- The condition that a ticket arises from buying at some seat. -/
def Ticket.Fresh (x : D.Ticket) : Prop :=
  ∃ s z, x = (D.buy s z).ticket

open scoped Classical in
/-- Fresh tickets of the box at distinct locations that avoid the roots `r`. -/
structure Supply (r : Finset E.Root) (a : D.Box) : Prop where
  fresh : ∀ x ∈ a, x.Fresh
  inj : Set.InjOn Ticket.loc (a : Set D.Ticket)
  dis : Disjoint r (sites a)

open scoped Classical in
/-- A wallet state, or such state expanded with fresh supplies. -/
structure Stage (D : Expedition E P) where
  /-- The trace of the wallet state. -/
  τ : E.Trace
  /-- The box of the wallet state. -/
  box : D.Box
  /-- The real `ink` value of the wallet state. -/
  ink : ℝ

namespace Stage

variable (S : D.Stage)

open scoped Classical in
/-- The tap of `D.y` plus the tray of the stage box with `a` removed. -/
def base (a : D.Box) : Exact E.Ω := tap D.y.sym + tray (S.box \ a)

open scoped Classical in
/-- The tap of `D.y` plus the tray of the stage's box. -/
def foot : Exact E.Ω := tap D.y.sym + tray S.box

open scoped Classical in
/-- The stage enlarged by the box `a`: trace, box and ink are all extended. -/
def plus (a : D.Box) : D.Stage :=
  ⟨S.τ.enlarge (sites a), S.box ∪ a, S.ink + a.card⟩

open scoped Classical in
/-- Expansion with any supply. -/
def Opens (T : D.Stage) : Prop :=
  ∃ a, Supply S.τ.roots a ∧ T = S.plus a

open scoped Classical in
/-- The number of tickets in the box lying on the port `t`. -/
def shelf (t : P.Port) : ℕ := (S.box.filter fun x => x.slot = .key t).card

open scoped Classical in
/-- Basic validity. -/
structure Safe : Prop where
  good : S.τ.Good S.foot
  y : D.y ∈ S.τ.roots
  typed : ∀ x ∈ S.box, typed x.tag
  sites : sites S.box ⊆ S.τ.roots

open scoped Classical in
/-- Symmetry in equal-slot tickets. -/
def Symmetric : Prop :=
  ∀ s (x y : D.Tag s), x.ticket ∈ S.box → y.ticket ∈ S.box →
    ∃ π : E.Perm, π.root D.y = D.y ∧ S.τ.perm π = S.τ ∧
      x.sig ∘ π.act = y.sig ∧ y.sig ∘ π.act = x.sig ∧
      ∀ z ∈ S.box, z ≠ x.ticket → z ≠ y.ticket → z.sig ∘ π.act = z.sig

open scoped Classical in
/-- The base of the single ticket `x` plus the tap of its signal with weight `t`. -/
def slide (x : D.Ticket) (t : ℝ) : Exact E.Ω := S.base {x} + tap x.sig t

open scoped Classical in
/-- The condition that the probability of the slid test is bounded linearly in `t` for `|t| ≤ 1`. -/
def Linear (x : D.Ticket) : Prop :=
  ∀ t, |t| ≤ 1 → S.τ.p (S.slide x t) ≤ t * wrate x.slot + werr x.slot

open scoped Classical in
/-- The stage's trace enlarged by the root of the seat `f`. -/
def Fueled (f : E.Seat D.machine.fuel) := S.τ.enlarge {f.root}

open scoped Classical in
/-- The entropy condition that `y`, passed through the machine, accounts for `x` up to the port's
rate and error. -/
def Absorbs {t : P.Port} (x y : D.Tag (.key t)) : Prop :=
  ∀ (f : E.Seat D.machine.fuel), f.root ∉ S.τ.roots →
    (S.Fueled f).H (S.foot + tap f.sym)
      (x.sig - D.machine.T f t.shape y.sig) ≤ t.stamp.rate + t.stamp.err

open scoped Classical in
/-- Guarantees on a state, or its expansion. -/
structure Sound : Prop extends S.Safe where
  symm : S.Symmetric
  linear : ∀ x ∈ S.box, S.Linear x
  absorb {t : P.Port} (h : t.stamp.hero = false) {x y : D.Tag (.key t)}
    (hx : x.ticket ∈ S.box) (hy : y.ticket ∈ S.box) (ne : x.ticket ≠ y.ticket) :
    S.Absorbs x y
  ink : 0 ≤ S.ink
  earned (v) : 0 ≤ S.τ.earned v
  leak : S.τ.p (tap D.y.sym (-1) + tray S.box) ≤ -D.y.e + S.ink * D.leak

open scoped Classical in
/-- The condition that every ticket in the box has an owned slot. -/
def Stored : Prop := ∀ x ∈ S.box, owned x.slot

open scoped Classical in
/-- A sound stage all of whose tickets are owned. -/
structure State : Prop extends S.Sound where
  stored : S.Stored

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
