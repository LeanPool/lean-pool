/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Prod

/-! # Bands of zones and their subquotient objects -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open Obj

variable {G : Scale} {K : Sig G} {C : HX G K} {A B : K.Wire}

/-- A pair of zones `d ≤ n` of `C` at wire `A`, the denominator and numerator of a subquotient. -/
structure Band (C : HX G K) (A : K.Wire) where
  /-- The numerator zone of the subquotient at wire `A`. -/
  n : C.Zone A
  /-- The denominator zone of the subquotient, contained in `n`. -/
  d : C.Zone A
  le : d ≤ n

namespace Band

/-- The subquotient object of `C` with numerator `X.n` and denominator `X.d`. -/
abbrev obj (X : Band C A) : C.Obj := ⟨A,X.n,X.d,X.le⟩

-- Legal via endpoints
instance : Law (Band C A) (C.zoneSpace.prod C.zoneSpace) :=
  Law.pull (fun X => (X.n,X.d))

instance : AllLegal (Band C A) := ⟨fun X => (show Legal (X.n,X.d) from by legal)⟩

@[legal] theorem legal_mk : Legal (@mk G K C) := by
  legal_intro I a ha n hn d hd e he
  exact ⟨hn,hd⟩

@[legal] theorem legal_n : Legal (@n G K C) := by
  legal_intro I a ha X hX
  exact hX.1

@[legal] theorem legal_d : Legal (@d G K C) := by
  legal_intro I a ha X hX
  exact hX.2

@[legal] theorem legal_obj : Legal (@obj G K C) := by unfold obj; legal

variable {X : Band C A} {U : C.Zone A}

/-- The zone `U` lies between the denominator and numerator of the band `X`. -/
def Has (X : Band C A) (U : C.Zone A) := X.d ≤ U ∧ U ≤ X.n

/-- The sub-object of `X.obj` cut out by a zone `U` lying between the endpoints of `X`. -/
abbrev box (h : X.Has U) : X.obj.Sub := ⟨U,h.1,h.2⟩

theorem zone_hull (h : X.Has U) : (X.obj.hull U).zone = U := by
  change (U ⊓ X.n) ⊔ X.d = U
  rw [inf_eq_left.mpr h.2,sup_eq_left.mpr h.1]

theorem prod_mono {Z : C.Zone A} {V W : C.Zone B} (k : U ≤ Z) (w : V ≤ W) :
    U.prod V ≤ Z.prod W := by
  intro s p h; obtain ⟨a,b⟩ := Zone.mem_prod.mp h; exact Zone.mem_prod.mpr ⟨k a,w b⟩

/-- The product of two bands, taking products of both endpoint zones. -/
abbrev product (X : Band C A) (Y : Band C B) : Band C (Knobs.prod A B) :=
  ⟨X.n.prod Y.n,X.d.prod Y.d,prod_mono X.le Y.le⟩

/-- The band from the denominator of `X` up to the zone of the sub-object `U`. -/
abbrev sub (X : Band C A) (U : X.obj.Sub) : Band C A := ⟨U.zone,X.d,U.lo⟩
/-- The band from the zone of the sub-object `U` up to the numerator of `X`. -/
abbrev quo (X : Band C A) (U : X.obj.Sub) : Band C A := ⟨X.n,U.zone,U.hi⟩

@[legal] theorem legal_sub : Legal (@sub G K C) := by unfold sub; legal
@[legal] theorem legal_quo : Legal (@quo G K C) := by unfold quo; legal

end Band

end OAI.NumberTheory.EllipticRank.Low
