/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Turnstile
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rocket.Cable
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rocket.Air
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rocket.Coat
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rocket.Glass
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Shellac
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Broadcast estimates onto actors at low levels -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Tunnel
variable (z : Archive) [z.Ukulele]
variable {s : Slot}

open Harp
lemma hiHarp_eq : z.hiHarp = z.stageHarp hiSlot := by
  unfold hiHarp stageHarp
  congr 1
  ext i x
  exact z.atop_actor (varnish_noteLine i) x

lemma broadcast_express (l : Low s) :
    (z.express l).Telecasts z.hiHarp (z.poolHarp s) := by
  rw [z.hiHarp_eq]
  apply Tube.telecasts_of_couples
  exact fun i => z.express_varnish l (varnish_noteLine i)

omit [z.Ukulele] in
lemma broadcast_local (l : Low s) :
    (z.localTube l).Telecasts (z.stageHarp s) (z.poolHarp s) := by
  apply Tube.telecasts_of_couples
  exact fun i => z.localTube_varnish l (varnish_noteLine i)

lemma onto_actor (l : Low s) {A} (h : Varnish z.E A) {x : z.Z.Pt} (f : x.Fits gS) :
    z.onto l (z.driveActor A x) = z.poolAct s A (z.onto l x) := by
  rw [onto_eq,z.forward_actor h f]
  exact (z.express l).map_ship (z.express_varnish l h) _

namespace Exposed

variable {z} {l : Low s} {x : z.Z.Pt} (p : z.Exposed l x)
include p

lemma onto_drive {A} (h : Varnish z.E A) :
    z.onto l (z.driveActor A x) = z.poolAct s A (z.onto l x) :=
  z.onto_actor l h p.fits

lemma drive {A} (h : Varnish z.E A) :
    z.Exposed l (z.driveActor A x) := by
  obtain ⟨u,k⟩ := p.lower
  apply of_link (((z.driveActor _).embeds.fits_iff _).mpr p.fits) _
    ((z.localTube_varnish l h).link k)
  rw [z.forward_actor h p.fits]
  exact (z.express_varnish l h).link p.link

end Exposed
end OAI.NumberTheory.RankCircuits.Archive
