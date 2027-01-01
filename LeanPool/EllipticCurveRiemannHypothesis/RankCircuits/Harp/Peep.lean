/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Ping
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Ladder
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Fee.Part

/-! # Chirps and peeps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool
variable (z : Archive) [z.Ukulele]

variable {I A : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {u : Query z.E I}

open scoped Classical in
/-- One component of the virtual probe. -/
def chirp (s : Rod z.E) (T : Pick z.E) (q : ℝˢ) (r : Rung z.E) : Loss z.Z :=
  if EmitAt z.E q 0 (hval r) then
    z.ping (probeLine (up s (hval r)) T) (octaveTotal z.E q 0)
  else 0

open scoped Classical in
@[legal] theorem legal_chirp : Legal z.chirp := by unfold chirp; legal

open scoped Classical in
theorem mute_chirp (s) {T} (p : Priced T) (q r) :
    Loss.Mute z.sounds (z.chirp s T q r) := by
  unfold chirp
  split
  · exact z.mute_ping (p.vivid _) _
  · exact Loss.mute_zero

open scoped Classical in
/-- Charge via the full prefix, even in dense use. -/
def peep (s : Rod z.E) (T : Pick z.E) (q : ℝˢ) : Loss z.Z :=
  Loss.rsum (z.chirp s T q)

open scoped Classical in
@[legal] theorem legal_peep : Legal z.peep := by unfold peep; legal

open scoped Classical in
theorem mute_peep (s) {T} (p : Priced T) (q) : Loss.Mute z.sounds (z.peep s T q) :=
  .rsum (z.mute_chirp s p q)

open scoped Classical in
theorem part_chirp (s) {T} (p : Priced T) (q r) :
    Loss.Part z.sounds (z.chirp s T q r) (z.peep s T q) :=
  Loss.part_rsum (z.mute_chirp s p q) (by legal) r

open scoped Classical in
theorem peep_literal (s T) {q} (l : Literal z.E q) :
    z.peep s T q = z.ping (probeLine s T) q := by
  have he : z.chirp s T q =
      fun r => if rungZero z.E = r then z.ping (probeLine s T) q else 0 := by
    funext r
    rw [chirp, l.emit, octaveTotal_dense _ l]
    rw [show hval r = 0 ↔ rungZero z.E = r by standardize; rw [Fin.ext_iff]; exact eq_comm]
    split
    · subst r; rw [val_rungZero, up, octave_zero]
      rw [show (1 : ℕˢ) • s = s by standardize; simp]
    · rfl
  rw [peep,he]
  exact Loss.rsum_spike _ _

open scoped Classical in
/-- Charge a query. -/
def plunk (P : Pool z.E I) (u : Query z.E I) : Loss z.Z :=
  z.peep (P.rod u.vec) u.test u.rate

open scoped Classical in
@[legal] theorem legal_plunk : Legal (z.plunk (I:=I)) := by unfold plunk; legal

open scoped Classical in
theorem mute_plunk (h : P.Valid g u) : Loss.Mute z.sounds (z.plunk P u) :=
  z.mute_peep _ h.priced _

open scoped Classical in
theorem plunk_literal (P : Pool z.E I) (l : Literal z.E u.rate) :
    z.plunk P u = z.ping (P.line u) u.rate :=
  z.peep_literal _ _ l

open scoped Classical in
/-- Cost of a linear combination of queries. -/
def yieldSum [topS.Small A] (P : Pool z.E I) (X) (a : QPack z.E I A) (c : A ⟶ᵢ ℝˢ) :=
  Scale.sum (fun i => tuning (c i) * z.plunk P (a i) X)

open scoped Classical in
@[legal] theorem legal_yieldSum [topS.Small A] : Legal (z.yieldSum (I:=I) (A:=A)) := by
  unfold yieldSum; legal

end OAI.NumberTheory.RankCircuits.Archive
