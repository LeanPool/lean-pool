/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Radio.Relay
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Marina.Mayday

/-! # Relays between calls -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape

namespace Run
variable (z : Run)

/-- The proposition `P.Relay f a b` that the arrow `f` relays the call `a` to the call `b`. -/
@[internal] def Relay {R S : z.feed.sig.Wire} {r : z.Horn R} {s : z.Horn S}
    (f : z.Via R S) (a : z.Call r) (b : z.Call s) :=
  ℙᵖ(P.Relay f a b)

/-- A hot session carries a feed, horn and pin. -/
structure Session (p : HPrime) (o : Obs z.G) where
  /-- The wire of the feed signature serving as the session's port. -/
  port : z.feed.sig.Wire
  /-- The element of the pool on the wire `port` carried by the session. -/
  load : z.Pool port
  /-- The horn on the wire `port`. -/
  horn : z.Horn port
  cued : z.Cued load horn
  /-- The pin for the observation `o` on `port`, belonging to `z.flood p load`. -/
  pin : z.H.Pin o port
  mem : pin ∈ₕ z.flood p load

section
variable {R S T : z.feed.sig.Wire} {r : z.Horn R} {s : z.Horn S} {q : z.Horn T}

lemma relay_id (a : z.Call r) : z.Relay (Knobs.id (K := z.feed.knobs) _) a a := by
  pstd; exact Production.Relay.refl P a

variable {z} in
lemma Relay.trans {f : z.Via R S} {g : z.Via S T}
    {a : z.Call r} {b : z.Call s} {c : z.Call q}
    (h : z.Relay f a b) (k : z.Relay g b c) :
    z.Relay (g.comp f) a c := by
  pstd with h k; exact h.trans k

lemma relay_fst (a : z.Call r) (s : z.Horn S) :
    z.Relay (Knobs.fst (K := z.feed.knobs) ..) (z.feed.stereo a (0 : z.Call s)) a := by
  pstd; exact Production.Relay.fst P a s

lemma relay_snd (r : z.Horn R) (b : z.Call s) :
    z.Relay (Knobs.snd (K := z.feed.knobs) ..) (z.feed.stereo (0 : z.Call r) b) b := by
  pstd; exact Production.Relay.snd P r b

end

variable {z} {p : HPrime} {o : Obs z.G}

namespace Session
variable (b d : z.Session p o)

/-- The predicate that the pin of `b` lies in the mute of `b.load` by the call `t` at `p`. -/
def Silent (t : z.Call b.horn) :=
  b.pin ∈ₕ z.mute p b.load t

lemma silent_zero : b.Silent 0 := by
  rw [Silent,mute,z.press.mute_zero _ b.cued.listen]
  exact b.mem

lemma silent_add {t u : z.Call b.horn} (ht : z.Valid t) (hu : z.Valid u) :
    b.Silent (t+u) ↔ b.Silent t ∧ b.Silent u := by
  rw [Silent,z.mute_add p b.cued ht hu,Zone.mem_inf]
  rfl

/-- b accesses d, relaying valid calls. -/
structure Access (f : z.Via b.port d.port) : Prop where
  projects : z.Projects b.load d.load f
  pin : z.H.act f b.pin = d.pin
  listen {t} : z.Valid t → ∃ a, z.Valid a ∧ z.Relay f a t ∧ (b.Silent a ↔ d.Silent t)

lemma access_id : b.Access b (Knobs.id (K := z.feed.knobs) _) :=
  ⟨z.projects_id _,act_id ..,fun ht => ⟨_,ht,z.relay_id _,Iff.rfl⟩⟩

variable {b d} in
lemma Access.trans {e : z.Session p o} {f g}
    (h : b.Access d f) (k : d.Access e g) :
    b.Access e (g.comp f) := by
  refine ⟨h.projects.trans k.projects,by rw [act_comp,h.pin,k.pin],fun ht => ?_⟩
  obtain ⟨_,hu,r,s⟩ := k.listen ht
  obtain ⟨_,hv,r',s'⟩ := h.listen hu
  exact ⟨_,hv,r'.trans r,s'.trans s⟩

instance : Preorder (z.Session p o) where
  le b d := ∃ f, d.Access b f
  le_refl b := ⟨_,b.access_id⟩
  le_trans _ _ _ := by rintro ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,k.trans h⟩

/-- The product session of `b` and `d`, with product port, combined load, horn, cues and pins. -/
abbrev prod : z.Session p o where
  port := Knobs.prod (K := z.feed.knobs) b.port d.port
  load := z.combine b.load d.load
  horn := z.Both b.horn d.horn
  cued := b.cued.combine d.cued
  pin := b.pin.pair d.pin
  mem := by
    rw [z.flood_combine p b.cued.toFeed d.cued.toFeed]
    simpa using And.intro b.mem d.mem

lemma silent_stereo {t : z.Call b.horn} {u : z.Call d.horn}
    (ht : z.Valid t) (hu : z.Valid u) :
    (b.prod d).Silent (z.feed.stereo t u) ↔ b.Silent t ∧ d.Silent u := by
  simp [Silent,mute,prod,combine,z.press.mute_stereo _ b.cued.listen d.cued.listen ht hu]

open FQ.Input

instance : IsDirectedOrder (z.Session p o) where
  directed b d := by
    refine ⟨b.prod
        d,⟨_,z.projects_fst ..,by simp [prod],?_⟩,⟨_,z.projects_snd ..,by simp [prod],?_⟩⟩
    · exact fun ht => ⟨_,ht.stereo valid_zero,z.relay_fst ..,
        (silent_stereo b d ht valid_zero).trans (and_iff_left d.silent_zero)⟩
    · exact fun ht => ⟨_,valid_zero.stereo ht,z.relay_snd ..,
        (silent_stereo b d valid_zero ht).trans (and_iff_right b.silent_zero)⟩

open Filter
lemma reaches : ∀ᶠ b in atTop, ∃ f, Session.Access b d f :=
  eventually_ge_atTop d

end Session
end Run

end OAI.NumberTheory.EllipticRank.Casting
