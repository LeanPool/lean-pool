/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Scenery
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.BroadGate
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Frame

/-! # Productions, scripts and frames -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate

/-- A finite menu (later, of masks) and a parameter for the dyadic Inventory roll. -/
structure Program extends Scenery where
  /-- The finite type indexing the menu of items. -/
  U : Type
  [finiteItem : Finite U]
  /-- The item of the theater of the scenery assigned to each menu index. -/
  item : U → toScenery.theater.Item
  /-- The natural number parameter `bits` of the program, used for the dyadic roll. -/
  bits : ℕ

attribute [instance] Program.finiteItem

namespace Program
variable (s : Program)

/-- The dyadic roll `Inv.Roll.dyadic s.bits` with `s.bits` bits. -/
abbrev roll := Inv.Roll.dyadic s.bits

/-- The script on the theater of `s` with item data `s.item`, roll `s.roll`, line `s.stage.Line s.U
s.roll`, and empty auxiliary data. -/
@[implicit_reducible] def script : Script where
  toTheater := s.theater
  U := s.U
  item := s.item
  roll := s.roll
  J := s.stage.Line s.U s.roll
  demand := Gate.Stage.Line.demand
  side _ := {
    Aux := Empty
    alphabet a := a.elim
    finite a := a.elim
    inh a := a.elim
    packet a := a.elim
    rate_le a := a.elim
    cost_le a := a.elim
  }

theorem broad : s.script.Broad := fun l => ⟨l,rfl⟩

end Program

theorem countable_key (t : Script) : Countable t.Key := by
  let p : Option t.U ⊕ t.stock.Table ⊕ t.J ⊕ t.Stub → t.Key
    | .inl u => .mark (.mask u)
    | .inr (.inl g) => .mark (.gate g)
    | .inr (.inr (.inl j)) => .win j
    | .inr (.inr (.inr a)) => .nil a
  have : Function.Surjective p := by
    rintro ((u | g) | j | a)
    · exact ⟨.inl u,rfl⟩
    · exact ⟨.inr (.inl g),rfl⟩
    · exact ⟨.inr (.inr (.inl j)),rfl⟩
    · exact ⟨.inr (.inr (.inr a)),rfl⟩
  have : Finite t.Stub := inferInstanceAs (Finite t.toStage.SmallCode)
  exact Function.Surjective.countable ‹Function.Surjective p›

/-- A program with Gate Show and an FQ reader on its palette. -/
structure Production extends Program where
  /-- The show for the script of the underlying program. -/
  cast : Show toProgram.script
  /-- The `FQ` book over the clock of the program's theater. -/
  book : FQ.Book toProgram.theater.clock
  /-- The `FQ` reader of the palette and extra data of `cast`, relative to `book`. -/
  reader : FQ.Reader (cast.x.palette cast.meets) (cast.x.extra cast.meets) book

namespace Production
variable (s : Production)

/-- The shard `s.cast.r` of the cast. -/
abbrev shard := s.cast.r

/-- The frame built from the cast palette and extra data, labelled by the primes `s.primes`, with
depth `2 * s.bar`. -/
@[implicit_reducible] def frame : FQ.Frame where
  toPalette := s.cast.x.palette s.cast.meets
  extra := s.cast.x.extra s.cast.meets
  key_small := countable_key _
  book := s.book
  reader := s.reader
  depth := 2 * s.bar
  depth_nn := mul_nonneg (by norm_num) s.depth_fit.1
  depth_le := s.depth_fit.2
  Label := Nat.Primes
  labels := s.primes
  group := s.group
  grouped _ := s.group_mass
  disjoint _ _ := s.group_disjoint

/-- The predicate on keys of the frame given by `s.script.Eligible`. -/
abbrev eligible : s.frame.C.Key → Prop := s.script.Eligible

theorem rich : s.frame.Rich s.frame.extra s.eligible :=
  s.cast.x.rich s.broad s.cast.meets

end Production
end OAI.NumberTheory.EllipticRank.Casting
