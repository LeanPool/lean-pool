/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Correction
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Portal
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Coat

/-! # Turns, tuned maps and labels of slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} (k : Setup z)

open scoped Classical in
/-- The roof of the correction. -/
abbrev roof := k.corr.roof

open scoped Classical in
theorem pays_iff (p : HPrime) : p ∈ k.roof.pays ↔ z.Has p ∧ ¬ k.Remote p := by
  change p ∈ z.primes \ k.remote ↔ _
  rw [HFinset.mem_sdiff,mem_remote]

open scoped Classical in
/-- Vertical action on a portal node. -/
def act (s : Slot) (i : k.Rix) (A : z.mat) : k.node s i ⟶ₕ k.node s i :=
  z.beam (k.low s i) k.B (k.prime i)
    (z.vertical (k.prime i) A) (z.vertical (k.prime i) A)

open scoped Classical in
/-- Tuned low sensor, allowing the default slot twist. -/
def tuned (s : Slot) (i : k.Rix) (m : Mode) : z.Y s (k.prime i) m ⟶ₕ k.node s i :=
  (k.act s i (z.powMat k.p₀ k.offset)).comp <|
    (k.lo s i).comp (z.changeY s (k.prime i) m .canon)

open scoped Classical in
/-- The action at the slot `s` and prime `i` of the scalar matrix of the dial `k.dial d i`. -/
def turn (s : Slot) (d : k.corr.samples) (i : k.Rix) :=
  k.act s i (z.scalar (k.dial d i))

open scoped Classical in
/-- The turn at `d` composed with the tuned map at the mode `m`. -/
def tunedAt (s : Slot) (d : k.corr.samples) (i : k.Rix) (m : Mode) :=
  (k.turn s d i).comp (k.tuned s i m)

open scoped Classical in
@[legal] theorem legal_act : Legal k.act := by unfold act; legal
open scoped Classical in
@[legal] theorem legal_tuned : Legal k.tuned := by unfold tuned; legal
open scoped Classical in
@[legal] theorem legal_turn : Legal k.turn := by unfold turn; legal
open scoped Classical in
@[legal] theorem legal_tunedAt : Legal k.tunedAt := by unfold tunedAt; legal

open scoped Classical in
/-- The curve of the correction built from the station's curve. -/
abbrev curve : Curve z.C z.H k.roof := k.corr.curve z.curve

open scoped Classical in
/-- The family of objects `z.Y s p (M p)` over the primes. -/
abbrev SlotHot (z : Station) (s : Slot) (M : Swatch) :=
  fun p => z.Y s p (M p)

open scoped Classical in
/-- The label of the slot `s` at `x`, with raw slot `z.slot s x M`, the port of `s` and the tuned
sensors. -/
def label (s : Slot) (x : ℝˢ) (M : Swatch) : k.corr.Label z.curve (z.X s) (SlotHot z s M) where
  raw := z.slot s x M
  port := k.port s
  sensor d i := k.tunedAt s d i (M (k.prime i))
  sensorsLegal := by legal

open scoped Classical in
/-- Corrected bundle: arbitrary width and swatch.
Same hot model as the raw bundle with given swatch. -/
def slot (s : Slot) (x : ℝˢ) (M : Swatch) :
    k.curve.Bundle (z.X s) (fun p => z.Y s p (M p)) :=
  (k.label s x M).out

open scoped Classical in
/-- Default corrected bundle at given width. -/
abbrev body (s : Slot) (x : ℝˢ) := k.slot s x k.coat

open scoped Classical in
@[legal] theorem legal_SlotHot (z : Station) : Legal (SlotHot z) := by unfold SlotHot; legal
open scoped Classical in
@[legal] theorem legal_label : Legal k.label := by unfold label; legal
open scoped Classical in
@[legal] theorem legal_slot : Legal k.slot := by unfold slot; legal
open scoped Classical in
@[legal] theorem legal_body : Legal k.body := by unfold body; legal

open scoped Classical in
theorem slot_red_raw (s x M) : (k.slot s x M).red = (z.slot s x M).red := rfl

open scoped Classical in
theorem slot_spec_iff (s t x y M N p f f') :
    (k.slot s x M).Spec (k.slot t y N) p f f' ↔
      (z.slot s x M).Spec (z.slot t y N) p f f' :=
  (k.label s x M).spec_iff (k.label t y N) p f f'

open scoped Classical in
theorem slot_red {s p M} (hs : z.Live s) (hp : z.Has p) (x)
    (hm : z.Valid ((M : Swatch) p)) :
    (k.slot s x M).red p = z.paint s p (M p) :=
  z.slot_red hs hp x hm

end OAI.NumberTheory.RankCircuits.SQ.Setup
