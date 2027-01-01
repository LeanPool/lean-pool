/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Bridge.Share
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Move.Virgin
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Song.Track
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Ord.Pile

/-! # Linking packets to displays -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

variable {A : Type}

open scoped Classical in
/-- Seat playing a particular packet. -/
abbrev Player (r : Shard) (p : t.Packet A) :=
  (t.lab r).Seat (Kit.st p.desk.2)

open scoped Classical in
lemma packet_rate (r : Shard) (p : t.Packet A) :
    (t.lab r).rate (Kit.st p.desk.2) = t.Pe r p := by
  rw [Env.rate,← Kit.e_eq,t.DZ]
  exact (div_eq_mul_inv ..).symm

open scoped Classical in
lemma packet_ht (r : Shard) (p : t.Packet A) :
    (t.lab r).ht (Kit.st p.desk.2) = t.Ph r p := by
  rw [Env.ht,← Kit.ht_eq]

open scoped Classical in
lemma Display.price {s} {f : t.Ω r → A} {x : Flow.Deck t.P.flow A}
    (h : Display s f x) : H₀ s f = x.ent / t.E r := by
  rw [h.H,t.DZ,div_eq_mul_inv]

namespace Player
variable {p : t.Packet A} (w : Player r p)

open scoped Classical in
/-- Root symbol in packet encoding. -/
abbrev note := p.signal ∘ w.sym

open scoped Classical in
lemma display : Display {w.root} w.note p.deck :=
  Display.packet ..

open scoped Classical in
lemma L : L₀ {w.root} w.note := w.display.live

open scoped Classical in
lemma H : H₀ {w.root} w.note = t.Pe r p := by
  rw [w.display.price,Flow.Packet.ent_deck]

open scoped Classical in
lemma height : w.root.ht = t.Ph r p := w.ht.trans (packet_ht ..)

open scoped Classical in
lemma from_sym (d) : tap w.note d ≤ tap w.sym d :=
  Test.exact_le.mpr fun _ _ e => congrArg p.signal (e.eq le_rfl)

open scoped Classical in
lemma to_sym (d) : tap w.sym d ≤ tap w.note d :=
  Test.exact_le.mpr fun _ _ e => p.inj (e.eq le_rfl)

open scoped Classical in
lemma tune {p : t.Reg r a} (w : Player r p)
    (h : t.Tone r a p) : t.Tune a w.note :=
  fun x => Hue.seat (E := t.space r) w (h x.1 x.2)

end Player

open scoped Classical in
/-- The frame with root set `s` and a good-roots witness at level `0`. -/
abbrev Theater.clean (t : Theater) (r : Shard) (s : Finset (t.lab r).Root) : t.Frame r :=
  ⟨_,_,good_roots s 0⟩

open scoped Classical in
/-- The players of the packet of the pile `x`. -/
abbrev Pile.Seat (x : Pile t r a) := Player r x.packet

namespace Pile.Seat
variable {x : Pile t r a} (w : x.Seat)

open scoped Classical in
lemma tuned : t.Tune a w.note := w.tune x.tone

open scoped Classical in
lemma on {s} (m : w.root ∈ s) : L₀ s w.note :=
  L₀_sub (Finset.singleton_subset_iff.mpr m) w.L

open scoped Classical in
/-- Seat signal as track at clean start. -/
abbrev sing {s} (m : w.root ∈ s) : (t.clean r s).Track a :=
  ⟨w.note,w.tuned,w.on m⟩

open scoped Classical in
/-- Entropy equals pile rate at clean start. Not the `Steady` property. -/
lemma steady {s} (m : w.root ∈ s) : (w.sing m).H = x.e :=
  (H₀_subset (Finset.singleton_subset_iff.mpr m) w.L).trans w.H

open scoped Classical in
lemma fresh (x : Pile t r a) (s : Finset (t.lab r).Root) :
    ∃ w : x.Seat, w.root ∉ s := LEX.Env.Seat.exists_fresh _ _

end Pile.Seat

open scoped Classical in
lemma Pile.cap (x : Pile t r a) : x.e ≤ a.vol := by
  let w : x.Seat := ⟨0⟩
  rw [← w.steady (Finset.mem_singleton_self _)]
  exact Track.cap _

namespace Theater
variable (t : Theater) {r : Shard} (a : Shape (t.g r))

open scoped Classical in
/-- Full-rate ordinary pile. -/
def fountain : Pile t r a where
  packet := ⟨(t.lab r).bundle (t.spring a),id,fun _ _ => id⟩
  tone i z := t.spring_hue a (i,z)

open scoped Classical in
lemma fountain_e : (t.fountain a).e = a.vol :=
  (packet_rate r _).symm.trans (t.spring_open a).rate

open scoped Classical in
lemma fountain_ht : (t.fountain a).ht = 0 := by
  apply (packet_ht r _).symm.trans
  change (t.lab r).ht (t.spring a) = _
  rw [Env.ht,(t.spring_open a).height,zero_div]

end Theater
end OAI.NumberTheory.EllipticRank.Gate
