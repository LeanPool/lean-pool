/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Bisq.Force
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Cast

/-! # Lifting ear permutations to actors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally

variable {z : Archive}
open Igneous.Radio
open scoped Rack

section
variable {r : Rack} {E : EC.Env} {j : EC.Job E}

/-- The permutation of actors induced by the permutation `p` of ears, acting on the last coordinate
of the actor. -/
def loftPerm (p : Equiv.Perm (r.Ear j)) : Equiv.Perm (r.Actor j) :=
  (Rack.stationSeat _ _).permCongr
    (.prodCongr (.refl _) (.prodCongr (.refl _) (.prodCongr (.refl _) p)))

theorem loft_seat (p : Equiv.Perm (r.Ear j)) (t ρ d i) :
    loftPerm p (r.stationSeat j (t,ρ,d,i)) = r.stationSeat j (t,ρ,d,p i) := by
  simp [loftPerm]

theorem seat_seen (t ρ d) (i : r.Ear j) :
    Rack.seen (r.stationSeat j (t,ρ,d,i)) = i :=
  Rack.seen_satActor ..

end

variable {E : EC.Env}

/-- The permutation of actors given by `loftPerm p`. -/
@[internal] def loft (p : HPerm (Ear E)) : HPerm (Actor E) := ★(loftPerm p)

theorem loft_one : loft (E := E) 1 = 1 := by
  standardize; ext1 a
  obtain ⟨⟨t,ρ,d,i⟩,rfl⟩ := (Rack.stationSeat _ _).surjective a
  rw [loft_seat]; rfl

theorem loft_mul (p q : HPerm (Ear E)) : loft (p*q) = loft p * loft q := by
  standardize; ext1 a
  obtain ⟨⟨t,ρ,d,i⟩,rfl⟩ := (Rack.stationSeat _ _).surjective a
  simp only [Equiv.trans_apply,loft_seat]

theorem loft_seen (p : HPerm (Ear E)) (a) : seen (loft p a) = p (seen a) := by
  standardize
  obtain ⟨⟨t,ρ,d,i⟩,rfl⟩ := (Rack.stationSeat _ _).surjective a
  simp [loft_seat,seat_seen]

/-- The monoid homomorphism from permutations of ears to the automorphisms of `z.Z`, sending `p` to
the actor permutation of `loft p`. -/
def action (z : Archive) [z.Ukulele] : HPerm (Ear z.E) →* z.Z.Aut where
  toFun p := z.permActor (loft p)
  map_one' := by rw [loft_one,permActor_one]
  map_mul' p q := by rw [loft_mul,permActor_mul]

@[legal] theorem legal_action [z.Ukulele] : Legal (fun p => action z p) := by
  change Legal (fun p => z.permActor (loft p))
  legal

/-- The ear `seen (isnd i)` of the span `i`. -/
@[internal] def listen (i : Span E) := seen (isnd i)

theorem listen_pair (f) (a : Actor E) : listen (ipair f a) = seen a := by standardize; rfl

theorem listen_avg {g : Scale} (x : Ear E → g.R) (l : Legal x := by legal) :
    (ravg fun i => x (listen i)) = ravg x := by
  rw [ravg_prod.{0,0}] <;> [skip; legal]
  simp only [listen_pair]
  rw [ravg_const, ravg_seen (fun _ i => x i) (by legal), ravg_const]

end OAI.NumberTheory.RankCircuits.Bisque
