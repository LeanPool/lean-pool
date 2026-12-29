/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Ink
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.GhostSpace
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Reader
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.House
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Spectrum

namespace Scenery
variable (s : Scenery)

abbrev Page :=
  {U : Set s.wf.M // IsCell U ∧ PosBand U} × ℕ

def label (p : s.Page) : WLabel s.scene :=
  ⟨s.wf,p.1.val,p.1.property.1,p.1.property.2,p.2⟩

theorem space : FQ.Space 5 s.wf.M :=
  FQ.Space.inj (Wind.mom _) (.arrow .countable .real) (Wind.mom _).injective

def spines : FQ.Spines s.ink :=
  fun _ =>
    { Key := s.Page
      lab := s.label
      covers := by
        rintro ⟨f,U,c,p,k⟩ e
        change f = s.wf at e
        subst f
        exact ⟨⟨⟨U,c,p⟩,k⟩,rfl⟩
      space := .prod (.subtype (.set s.space)) .countable
      val := fun _ => FQ.Space.ainf _ }

end Scenery

theorem booking (gate : Gate.Audience)
    (p : Program) (house : Nonempty p.theater.House) :
    ∃ s : Production, s.toProgram = p ∧ s.Inked := by
  obtain ⟨h⟩ := house
  obtain ⟨x⟩ := gate p.script h
  let P := x.x.palette x.meets
  have key : Countable P.C.Key := countable_key _
  have aux : FQ.Space 6 P.C.Aux := by
    change FQ.Space 6 Empty
    exact .countable
  obtain ⟨r⟩ := FQ.Reader.exists_reader aux p.spines x.contract
  exact ⟨⟨p,x,p.ink,r⟩,rfl,fun _ _ => id⟩

end OAI.NumberTheory.EllipticRank.Casting
