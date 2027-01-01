/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Concert
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Flash
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Glaze.Scene
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.DrivePerm

/-! # Spans, raw decks and pinned arrays -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square Igneous NSA Growth HX

/-- Pairs of a facade and an actor. -/
abbrev Igneous.Span (E : EC.Env) := Facade E ×ᵢ Actor E

namespace Archive

variable (z : Archive)

/-- Screens include a spare scratch coordinate. -/
@[internal] def scrKey {I : NSA.Obj.{0}} (tag : Span z.E ⟶ᵢ I) : z.main.coords ⟶ᵢ I ×ᵢ Scratch :=
  ★(fun i => (tag (i.2, i.1.2.1.1), i.1.2.2.1.2.2))

/-- The projection of a span to its actor component. -/
@[internal] def actorTag (E : EC.Env) : Span E ⟶ᵢ Actor E := ★(Prod.snd)

/-- The vertex object of the main grid at `hiSlot`. -/
abbrev rawDeck := z.main.X hiSlot

/-- A flag supported before all accuracy losses. -/
def Gobo {I : NSA.Obj.{0}} (tag : Span z.E ⟶ᵢ I) (x : z.Z.Pt) : Prop :=
  ∃ X : z.rawDeck.Flag,
    z.Z.Projects X x ∧ X.Fits gS ∧
    ∀ a (M : z.realGrid), z.Focused M →
      (∀ i j, z.scrKey tag i ≠ z.scrKey tag j → M i j = 0) →
      (z.projector M).image (X.cut a) ≤ X.cut a

section
variable {z}

/-- Pinned under an arbitrary family of endomorphisms. -/
def Pins (pins : z.rawDeck.End → Prop) (u : z.rawDeck.Sub) : Prop :=
  ∀ f, pins f → f.image u ≤ u

/-- A legal family of sub-objects of the raw deck, each of which is pinned. -/
structure PinArray (pins : z.rawDeck.End → Prop) (u : Span z.E → z.rawDeck.Sub) : Prop where
  legal : Legal u
  pinned (i) : Pins pins (u i)

end

/-- Paving data. The laws in `PaverOK` require also a specified ukulele. -/
class Paver where
  /-- The predicate selecting the endomorphisms of the raw deck that count as pins. -/
  pins : z.rawDeck.End → Prop
  /-- The predicate selecting the subobjects of the raw deck that are pure cuts. -/
  PureCut : z.rawDeck.Sub → Prop
  /-- The legal operation producing a subobject from a pin array over spans. -/
  pave (u : Span z.E → z.rawDeck.Sub) : PinArray pins u → z.rawDeck.Sub
  pave_legal : Legal pave

attribute [legal] Paver.pave_legal
export Paver (pins PureCut pave pave_legal)

variable [z.Paver]

/-- The property of being pinned by `z.pins`. -/
abbrev Pinned := Pins z.pins
/-- Legal pinned arrays for `z.pins`. -/
abbrev Pavable := PinArray z.pins

/-- Raw identities. -/
class PaverOK [z.Ukulele] : Prop where
  pinned {u} : z.PureCut u → z.Pinned u
  pure_top : z.PureCut ⊤
  pure_bot : z.PureCut ⊥
  pave_const (x) (h) : z.pave (fun _ => x) h = x
  pave_dim (u hu) :
    (z.pave u hu).dim = ravg fun i => (u i).dim
  pave_leak (u v hu hv) :
    (z.pave u hu).leak (z.pave v hv) = ravg fun i => (u i).leak (v i)
  perm {u v hu hv} (p : HPerm (Actor z.E))
      (e : ∀ a i, v (ipair a (p i)) = u (ipair a i)) :
    (z.pilotZ (awaken z.E (z.k.pm p))).image (z.pave u hu) = z.pave v hv
  drive {u hu} {I : NSA.Obj.{0}} (tag : Actor z.E ⟶ᵢ I)
      (e : ∀ i j, tag (isnd i) = tag (isnd j) → u i = u j)
      {A : ActorMat z.E} (a : NF.Audition A)
      (supp : ∀ i j, A i j ≠ 0 → tag i = tag j) :
    (z.pilotZ (awaken z.E A)).image (z.pave u hu) = z.pave u hu
  project {u hu} {I : NSA.Obj.{0}} (tag : Span z.E ⟶ᵢ I)
      (e : ∀ i j, tag i = tag j → u i = u j)
      {M : z.realGrid} (m : z.Focused M)
      (supp : ∀ i j, z.scrKey tag i ≠ z.scrKey tag j → M i j = 0) :
    (z.projector M).image (z.pave u hu) ≤ z.pave u hu

/-- Tests a predicate on flashes of pavings from actor-indexed
arrays of pure cuts. -/
def RawBaking (P : z.Z.Pt → Prop) : Prop :=
  ∀ (u) (hu : z.Pavable u), (∀ i, z.PureCut (u i)) →
    (∀ i j, isnd i = isnd j → u i = u j) →
      P (z.Z.flashFlag (z.pave u hu))

/-- Transferred album. -/
structure CutRecord (c : XTR.Concert) where
  /-- The book of the concert on the raw deck, all of whose flag cuts are pure. -/
  book : c.Book z.rawDeck
  pure (v l t) : z.PureCut ((book.flag v l).cut t)

end Archive

end OAI.NumberTheory.RankCircuits
