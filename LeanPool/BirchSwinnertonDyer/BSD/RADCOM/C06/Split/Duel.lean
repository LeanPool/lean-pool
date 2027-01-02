/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.IntegralDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Retention
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Contest

/-! # Duels between two shores over an anchor label -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet MeasureTheory TopologicalSpace

variable {W : Coh} {G : Type} [MeasurableSpace G]

/-- The initial data of the game: an anchor object `A` and a `G`-valued label `Z` on its square. -/
structure Root (W : Coh) (G : Type) [MeasurableSpace G] where
  /-- The anchor object. -/
  A : W.C.Ob
  /-- The `G`-valued label on the square of the anchor. -/
  Z : Label (gen A * gen A).End G

/-- A shore over `o`: an object `B` with a label `U` linking the anchor to `B`. -/
structure Shore (o : Root W G) where
  /-- The object of the shore. -/
  B : W.C.Ob
  /-- The label on the pair of the anchor and the shore object. -/
  U : Label (gen o.A * gen B).End G

/-- A duel: a left and a right shore together with a label `V` between their objects. -/
structure Duel (o : Root W G) where
  /-- The left shore. -/
  l : Shore o
  /-- The right shore. -/
  r : Shore o
  /-- The label between the objects of the two shores. -/
  V : Label (gen l.B * gen r.B).End G

variable {o : Root W G}

/-- The duel whose two shores are both the anchor, with all labels equal to `o.Z`. -/
def Root.initial (o : Root W G) : Duel o :=
  ⟨⟨o.A, o.Z⟩, ⟨o.A, o.Z⟩, o.Z⟩

/-- Invariant cut on an anchor. -/
structure Shore.Inv (s : Shore o) (x : W.G.Cut) : Prop where
  reg : W.Reg s.B x
  stable : s.U.Stable ((gen o.A).full * x)

variable [Group G]

/-- The anchor is neutral of positive rank and `Z` is an integral cocycle on it. -/
structure Root.Valid (o : Root W G) : Prop where
  neutral : W.Neutral o.A
  pos : 0 < W.r o.A
  integral : o.Z.IntegralOn (o.A * o.A)
  cocycle : o.Z.IsCocycle

/-- A shore over a valid root on a bundle, whose label is integral and satisfies the triangle
identity with `o.Z`. -/
structure Shore.Valid (s : Shore o) : Prop where
  root : o.Valid
  bundle : W.Bundle s.B
  integral : s.U.IntegralOn (o.A * s.B)
  triangle : o.Z.Triangle s.U s.U

/-- A duel with valid shores whose label `V` is integral and satisfies the triangle identity with
the shore labels. -/
structure Duel.Valid (d : Duel o) : Prop where
  left : d.l.Valid
  right : d.r.Valid
  integral : d.V.IntegralOn (d.l.B * d.r.B)
  triangle : d.l.U.Triangle d.V d.r.U

lemma Root.Valid.initial (h : o.Valid) : o.initial.Valid :=
  have m : o.initial.l.Valid := ⟨h, h.neutral.bundle, h.integral, h.cocycle⟩
  ⟨m, m, h.integral, h.cocycle⟩

/-- The contest on duels, with slope laws of the two shore objects and the law of `V` as measure. -/
def Root.game (o : Root W G) : Contest G (Duel o) where
  Valid := Duel.Valid
  left d := W.slope d.l.B
  right d := W.slope d.r.B
  law d := ⟨d.V.law, inferInstance⟩
  part d E := cellLaw (d.l.B * d.r.B) ⊥ (d.V.cut E)

/-- A valid duel with both slopes `1` whose probability measure has maximal energy. -/
structure Duel.Base [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G] (d : Duel o) : Prop
    extends d.Valid where
  slopeL : W.slope d.l.B = 1
  slopeR : W.slope d.r.B = 1
  max : o.game.MaxLaw (o.game.prob d)

/-- The label `o.Z` splits through some integral label `U` on the anchor. -/
def Root.Solved (o : Root W G) : Prop :=
  ∃ U : Label (gen o.A).End G, U.IntegralOn o.A ∧ o.Z.Splits U

/-- The shore obtained by adjoining an extra tensor factor `P` to the shore object. -/
def Shore.pad (s : Shore o) (P : W.C.Ob) : Shore o :=
  ⟨P * s.B, (s.U.insertFactor (gen P)).rehost _⟩

/-- The duel with its left shore padded by `P`. -/
def Duel.padLeft (d : Duel o) (P : W.C.Ob) : Duel o :=
  ⟨d.l.pad P, d.r, (d.V.tensorLeft (gen P)).rehost _⟩

/-- The duel with its right shore padded by `Q`. -/
def Duel.padRight (d : Duel o) (Q : W.C.Ob) : Duel o :=
  ⟨d.l, d.r.pad Q, (d.V.insertFactor (gen Q)).rehost _⟩

/-- Expand both shores, first right then left. -/
def Duel.pad (d : Duel o) (P Q : W.C.Ob) : Duel o :=
  (d.padRight Q).padLeft P

end OAI.NumberTheory.BSD.RADCOM.Split
