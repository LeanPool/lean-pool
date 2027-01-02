/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Span.Cone
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Delta.Ribbon
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Delta.Cog
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Voices: convoys with a parameter and their flags -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable {z : Archive}

/-- An admissible parameter together with a convoy of deck drivers. -/
structure Voice (F : Cab z) where
  /-- The parameter of the voice, admissible in the sense of `NS`. -/
  q : HParam
  ns : NS q
  /-- The deck driver whose convoy accompanies the parameter. -/
  w : DeckDriver z
  convoy : Convoy w

namespace Voice

variable {F : Cab z} (V : Voice F) {s : Slot} {p : HPrime}

/-- The voice with the same parameter and the convoy retagged by `j`. -/
def tag (j : ℤˢ) : Voice F := ⟨V.q,V.ns,_,V.convoy.retag j⟩

lemma untag (j) : (V.tag (-j)).tag j = V := by
  rcases V with ⟨q,ns,w,c⟩
  simp [tag,← Deck.retag_add,Deck.retag_zero]

/-- The home lamp flag of a landing acted on by the voice's deck driver. -/
def launch (d : Landing z s p .canon) : (z.main.Y s p .canon).Flag :=
  V.w _ _ d.deck • z.main.dyHome s p .canon (F.lamp s V.q)

/-- The engraved lamp flag of a hold acted on by the voice's deck driver. -/
def reach {e} (h : Hold z s p e) : (z.main.vault s p e).Flag :=
  V.w _ _ h.deck • z.main.engrave s p e (F.lamp s V.q)

lemma reach_eq {e} (h : Hold z s p e) :
    (z.main.vl_surjective s p e).push (V.launch h.landing) = V.reach h :=
  (V.convoy.across (h.landing.link_vl e)).push _ _

lemma box (d : Landing z s p .canon) : (V.launch d).box amplitude := by
  rw [launch]
  unfold Station.dyHome Curve.Bundle.dy
  rw [dite_eq_left (show p ∈ z.main.roof.primes from d.prime)]
  exact ((F.lamp_box s V.ns).map _).move _

variable {e : ℕˢ} (h : Hold z s p e)

lemma box_reach : (V.reach h).box amplitude := by
  rw [← V.reach_eq]
  exact (V.box _).map (z.main.vl_surjective s p e).cutMap

lemma circle_link (x) : h.deck.Link h.deck (h.vaulted.room.circle x) := by
  have r : h.landing.deck.Link h.deck (z.main.vl s p e) := h.landing.link_vl e
  refine r.cancel (z.main.vl_surjective s p e) ?_
  rw [h.vaulted.room.through]
  exact r.comp (h.landing.link_rad x)

lemma ignited : h.vaulted.room.ignited (V.launch h.landing) := by
  rw [Station.Room.ignited,V.reach_eq h,reach]
  refine (h.vaulted.room.fired
    (F.lamp_stable h.vaulted.good V.ns)).smul _ ?_
  exact fun x => (V.convoy.across (circle_link h x)).eq

variable {L T H : Slot} {k : ℕˢ} (a : Arrival z L T H p k) (hp : InPacket p)

/-- The launched flag of the lower landing of an arrival, pushed along the lower surjection. -/
def low (a : Arrival z L T H p k) (hp : InPacket p) :=
  a.lowEpi.push (V.launch (a.lowLand hp))

/-- The launched flag of the upper landing of an arrival, pushed along the upper surjection. -/
def high (a : Arrival z L T H p k) (hp : InPacket p) :=
  a.highEpi.push (V.launch (a.highLand hp))

lemma box_low : (V.low a hp).box amplitude := (V.box _).map a.lowEpi.cutMap
lemma box_high : (V.high a hp).box amplitude := (V.box _).map a.highEpi.cutMap

lemma cross (s : Signal (F.ret V.q) H p) :
    Mist (z.main.G.res gS.v) (V.low a hp) ((V.tag k).high a hp) := by
  obtain ⟨M,l,h⟩ := a.cone hp
  unfold low high launch
  dsimp only [tag]
  rw [(V.convoy.across l).push,(V.convoy.across h).push,a.lowPush,a.highPush]
  apply Mist.smul
  apply Mist.of_d₁ (by trop) (by trop)
  · exact ⟨by trop, a.unit_lens, ((F.lamp_box _ V.ns).map _).mono (by trop) (by trop)⟩
  · exact ⟨by trop, a.unit_lens, ((F.lamp_box _ V.ns).map _).mono (by trop) (by trop)⟩
  · unfold lamp
    trop only [s.nd₁ (F.dawn_ret V.ns) a]

end Voice
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
