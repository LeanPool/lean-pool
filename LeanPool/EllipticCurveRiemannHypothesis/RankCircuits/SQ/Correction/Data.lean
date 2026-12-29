/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.HPRows

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.DimPi
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.WC
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.Val
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale}

open scoped Classical in
/-- Data to make a correction transform on a WC.
Remote primes must be paying; samples are taken uniformly. -/
structure Correction (t : Roof G) where
  remote : HFinset hPrimes
  subset : remote ⊆ t.pays
  samples : NSA.Obj.{0}
  [finite : HFinite samples]
  [nonempty : Nonempty samples]
  [test : Testable samples]
  [hist : Testable (HP.Hist G samples)]
  c : G.R
  nn : 0 ≤ c
  le_one : c ≤ 1

open scoped Classical in
abbrev spaceOf (α : Sort*) {S : Space} [Law α S] : Space := S

namespace Correction

open scoped Classical in
attribute [instance] finite nonempty test hist

variable {t : Roof G} (q : Correction t)

open scoped Classical in
/-- New roof: rebates spent on the remote primes. -/
abbrev roof : Roof G where
  h := t.h
  r := t.r
  gaps := t.gaps
  bar := t.bar
  bar_bounds := t.bar_bounds
  primes := t.primes
  pays := t.pays \ q.remote
  only hp := t.only (HFinset.mem_sdiff.mp hp).1

open scoped Classical in
instance : t.r.Light q.remote := Scale.light_of_subset q.subset
open scoped Classical in
instance : G.Light q.remote := Scale.light_of_subset q.subset

open scoped Classical in
@[internal, implicit_reducible] def Idx : NSA.Obj.{0} := ISub (HFinset.pred q.remote)

open scoped Classical in
instance : t.r.Small q.Idx := Scale.light_small _ _
open scoped Classical in
instance : G.Small q.Idx := Scale.light_small _ _
open scoped Classical in
instance : HFinite q.Idx := G.small_hFinite _

open scoped Classical in
@[internal] def prime (i : q.Idx) : HPrime := ival i

open scoped Classical in
theorem in_remote (i : q.Idx) : q.prime i ∈ q.remote :=
  HFinset.mem_pred.mp (ival_mem i)

open scoped Classical in
theorem pays (i : q.Idx) : q.prime i ∈ t.pays := q.subset (q.in_remote i)

open scoped Classical in
theorem mem (i : q.Idx) : q.prime i ∈ t.primes := t.only (q.pays i)

open scoped Classical in
/-- Port: a family of hot spaces on the remote primes. -/
structure Port (q : Correction t) {κH : HX.Sig G} (H : HX G κH) where
  atPrime : q.Idx → H.Obj
  legal₀ : Legal atPrime
  mod_at : ∀ i, t.r.Mod (atPrime i).dim

variable {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {q}

namespace Port

open scoped Classical in
instance : Law (q.Port H) (spaceOf (q.Idx → H.Obj)) := Law.pull atPrime
open scoped Classical in
instance : AllLegal (q.Port H) := ⟨fun P => P.legal₀⟩

open scoped Classical in
@[legal] theorem legal_atPrime : Legal (@atPrime G t q _ H) :=
  legal_fun fun _ _ h => h

open scoped Classical in
@[legal] theorem legal_mk : Legal (@mk G t q _ H) := by
  legal_intro I x hx e he m hm
  exact hx

variable {W : Curve C H t}
variable (P : q.Port H)

open scoped Classical in
abbrev total : H.Obj := Πₕ i, P.atPrime i

open scoped Classical in
theorem mod_total : t.r.Mod P.total.dim := by
  unfold total; rw [dim_pi P.atPrime]
  vfocus_sum
  exact P.mod_at

open scoped Classical in
/-- A family of observations. -/
abbrev Sensor (X' : HPrime → H.Obj) := ∀ i, X' (q.prime i) ⟶ₕ P.atPrime i

variable {X : C.Obj} {X' : HPrime → H.Obj}

open scoped Classical in
def peek (a : W.Bundle X X') (n : P.Sensor X') (U : X.Sub) (i : q.Idx) :=
  (n i).image (a.red (q.prime i) U)

open scoped Classical in
/-- Image of a cold cut in the aggregate port space. -/
def read (a : W.Bundle X X') (n : P.Sensor X') (U : X.Sub) : P.total.Sub :=
  Sub.pi (P.peek a n U)

open scoped Classical in
@[legal] theorem legal_peek : Legal (@peek G t q _ C _ H W) := by unfold peek; legal
open scoped Classical in
@[legal] theorem legal_read : Legal (@read G t q _ C _ H W) := by unfold read; legal

end Port

variable {W : Curve C H t}

open scoped Classical in
/-- Label for corrected curve. -/
structure Label (q : Correction t) (W : Curve C H t) (X : C.Obj) (X' : HPrime → H.Obj) where
  raw : W.Bundle X X'
  port : q.Port H
  sensor : q.samples → port.Sensor X'
  sensorsLegal : Legal sensor

open scoped Classical in
abbrev labelSpace (q : Correction t) (W : Curve C H t) : Space.{2} :=
  W.space.prod ((spaceOf (q.Port H)).prod
    ((spaceOf q.samples).hom ((spaceOf q.Idx).hom H.zoneSpace)))

namespace Label

variable {X : C.Obj} {X' : HPrime → H.Obj}

open scoped Classical in
instance : Law (q.Label W X X') (q.labelSpace W) where
  code a := (Law.code a.raw, Law.code a.port, Law.code a.sensor)

open scoped Classical in
instance : AllLegal (q.Label W X X') where
  legal_all a I := ⟨legal_all a.raw I, legal_all a.port I, a.sensorsLegal I⟩

open scoped Classical in
@[legal] theorem legal_raw : Legal (@raw G t _ C _ H q W) := by
  legal_intro I V hV V' hV' a ha
  exact ha.1

open scoped Classical in
@[legal] theorem legal_port : Legal (@port G t _ C _ H q W) := by
  legal_intro I V hV V' hV' a ha
  exact ha.2.1

open scoped Classical in
@[legal] theorem legal_sensor : Legal (@sensor G t _ C _ H q W) := by
  legal_intro I V hV V' hV' a ha
  exact ha.2.2

open scoped Classical in
@[legal] theorem legal_mk : Legal (@mk G t _ C _ H q W) := by
  legal_intro I V hV V' hV' a ha p hp n hn e he
  exact ⟨ha,hp,hn⟩

open scoped Classical in
theorem legal_hot (a : q.Label W X X') : Legal X' := a.raw.legal_hot

open scoped Classical in
def reading (a : q.Label W X X') (U : X.Sub) (s : q.samples) : a.port.total.Sub :=
  a.port.read a.raw (a.sensor s) U

open scoped Classical in
@[legal] theorem legal_reading : Legal (@reading G t q _ C _ H W) := by
  unfold reading
  legal

open scoped Classical in
theorem legal_reading_at (a : q.Label W X X') (U : X.Sub) :
    Legal (a.reading U) := by
  have : Legal X' := a.legal_hot
  legal

end Label

end Correction

end OAI.NumberTheory.RankCircuits.SQ
