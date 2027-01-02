/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank: pointed observation instead of seeing a whole permutation.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Marker.Route
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Actor
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Opack

/-! # Ears and hearing of packets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Igneous
open NSA
open scoped Rack

namespace Rack

variable {r : Rack} {E : EC.Env} {j : EC.Job E}

/-- Ears: the radio reels of the job. -/
abbrev Ear (r : Rack) (j : EC.Job E) := Radio.Reel r j

/-- The homomorphism from permutations of packets to permutations of ears, composing feed, encode
and repeater. -/
def hitEar : Equiv.Perm (r.Packet j) →* Equiv.Perm (r.Ear j) :=
  (Radio.repeater r j).comp ((Radio.encode r j).comp (Radio.feed r j))

/-- The ear of an actor: the ear component of its observed pod. -/
def seen (a : r.Actor j) : r.Ear j := (observe a.2).2

/-- The actor with tile `b` and cell packed from `ρ`, the dirt `d` and the ear `ω`. -/
def satActor (b : r.Tile) (ρ : r.Registry j) (d : Radio.Dirt r) (ω : r.Ear j) :
    r.Actor j :=
  (b, packCell ρ (d, ω))

@[simp] theorem seen_satActor (b : r.Tile) (ρ : r.Registry j) (d ω) :
    seen (satActor b ρ d ω) = ω :=
  congrArg Prod.snd (observe_packCell ρ (d, ω))

/-- The equivalence between tuples of tile, registry, dirt and ear and actors. -/
def stationSeat (r : Rack) (j : EC.Job E) :
    (r.Tile × r.Registry j × Radio.Dirt r × r.Ear j) ≃ r.Actor j where
  toFun := fun (b, ρ, d, ω) => satActor b ρ d ω
  invFun := fun a => (a.1, a.2.1, observe a.2)
  left_inv := by
    rintro ⟨b, ρ, d, ω⟩
    change (b, (packCell ρ (d, ω)).1, observe (packCell ρ (d, ω))) = (b, ρ, d, ω)
    exact Prod.ext rfl (Prod.ext (fst_packCell ρ (d, ω)) (observe_packCell ρ (d, ω)))
  right_inv := fun a => Prod.ext rfl (packCell_observe _)

end Rack

/-- Ears: the radio reels of the environment. -/
abbrev Ear (E : EC.Env) := Radio.Reel E

variable {E : EC.Env} {B : Obj.{0}}

/-- The internal permutation of ears obtained by radio hearing of the packet permutation `p`. -/
abbrev hitEar (p : HPerm (Packet E)) := Radio.hear p

theorem hitEar_mul (p q : HPerm (Packet E)) :
    hitEar (p*q) = hitEar p * hitEar q := by
  standardize; exact map_mul Rack.hitEar p q

@[simp] theorem hitEar_one : hitEar (1 : HPerm (Packet E)) = 1 := by
  standardize; exact map_one Rack.hitEar

theorem hitEar_inv (p : HPerm (Packet E)) :
    hitEar p⁻¹ = (hitEar p)⁻¹ := by standardize; exact map_inv Rack.hitEar p

/-- The ear seen by an actor. -/
@[internal] def seen (a : Actor E) : Ear E := ★(Rack.seen a)

theorem seen_actorShift (a : Actor E) (x : Stroke E) :
    seen (actorShift x a) = hitEar (advance (x (ifst a))) (seen a) := by
  standardize
  exact congrArg (fun p => p.2) (Rack.observe_cellShift (x a.1) a.2)

theorem seen_moveActor (a : Actor E) (s : Move) :
    seen (moveActor E s a) = hitEar (movePacket E s (ifst a)) (seen a) := by
  standardize
  exact congrArg (fun p => p.2) (Rack.observe_paintCell (s.paint a.1) a.2)

/-- The internal actor with tile `b`, registry `ρ`, dirt `d` and ear `ω`. -/
@[internal] def satActor (b : Tile) (ρ : Registry E) (d : Radio.Dirt) (ω : Ear E) :
    Actor E :=
  ★(Rack.satActor b ρ d ω)

@[simp] theorem seen_satActor (b : Tile) (ρ : Registry E) (d ω) :
    seen (satActor b ρ d ω) = ω := by
  standardize; exact Rack.seen_satActor ..

example : Nonempty (Ear E) := inferInstance

/-- The reading of a packet by its letters. -/
@[internal] def letterbook (E : EC.Env) : Packet E ⟶ᵢ Letters E := opack letters

/-- The reading of a packet by the pair of its marks and bits. -/
@[internal] def codon (E : EC.Env) : Packet E ⟶ᵢ (Marks E ×ᵢ Bits E) :=
  opack fun p => ipair (marks p) (bits p)

theorem letterbook_apply (p : Packet E) : letterbook E p = letters p := by standardize; rfl
theorem codon_apply (p : Packet E) : codon E p = ipair (marks p) (bits p) := by standardize; rfl

end Igneous
end OAI.NumberTheory.RankCircuits
