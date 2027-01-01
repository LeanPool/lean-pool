/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Curtain
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Overtone

/-! # Resonance of ready pools -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool
variable {z : Archive} [z.Ukulele]

variable {I : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {u : Query z.E I} {X Y : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}

theorem Sounding.stable (a : z.Sounding g P.expanded X)
    (h : P.Ready g) (v : P.Valid g u)
    (t : Loss.Rise g z.sounds X Y) :
    z.plunk P u Y =ₐ[g.v] z.plunk P u X := by
  have := rung_small z.E h.scope
  have := h.small.finite
  rw [plunk_apply,plunk_apply]
  vfocus_sum
  intro r
  by_cases e : EmitAt z.E u.rate 0 (hval r)
  · rw [z.chirp_component v e,← z.plunk_spread h]
    exact (a.plays (h.spread_clear (v.component r))).rise t
  rw [chirp,ite_eq_right e,Loss.zero_apply,Loss.zero_apply]
  rtrop

variable [z.PitchEngine] [topS.Small I]

theorem Venue.disclose (s : z.Venue g Z) (h : P.Ready g)
    (e : Loss.Exposed g z.sounds (z.poolLoad P) L)
    (w) (v : P.Valid g u) :
    z.Disclosed g Z L w (z.plunk P u) := by
  have b := (z.exposes_expanded h).trans e
  exact (PitchEngine.disclose s h.expands b w (h.portrait_clear v)).like s
    (z.mute_plunk v)
    (fun _ j => ConcertLaw.portrait (s.sounding h.expands (b.trans j) w).law h v)
    (fun _ t => (s.sounding h.expands b w).stable h v t)

/-- Pool energy theorem. At the proximal optimizer of a muted objective
exposing the aggregate priced axis pairs, all valid queries are responsive
and their costs obey the gram law (`Resonates.compare`). -/
theorem Venue.resonates (s : z.Venue g Z) (r : P.Ready g)
    (e : Loss.Exposed g z.sounds (z.poolLoad P) L) (w) :
    z.Resonates g P (L.prox w Z) :=
  ⟨r,s.prox e.big w,s.fits L w,fun v => (s.disclose r e w v).1⟩

end OAI.NumberTheory.RankCircuits.Archive
