/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Play.Screen
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Play.Output
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Play.Connect
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Play.Tower
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Play.Build

/-! # Running a play -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable [Cloudy Ω]
variable {I : NSA.Obj.{0}} [HFinite I] {k : Seats I} {m : Menu I}
variable {act : HPerm (Packet I) → HPerm Ω} {O : C.Obj} {P : Recipient B}
open Dither

namespace Deck
variable {d : Deck (room Ω pos)}

/-- From written deck: find variance band, slice, dither, carry vertically;
enforce Late statistics, live exchangeability and Accent; produce output. -/
private theorem playing (c : Carries O P) (store : Solid O V) (size : Seating k)
    (r : Sampling (fun p => every (tilt G).Col (act p)))
    (h : d.First) (ev : d.Even) (ac : d.Accent k m act) (p : d.Plays) (box : d.Box pathRad) :
    Show P m := by
  obtain ⟨b⟩ := h.band p
  have big : (tilt G).B⁻¹ ≺ₐ[peak G] b.slice.tray.share := by
    rtrop only [b.slice.thick,b.slice.tray.share_pos]
  obtain ⟨A⟩ := screen b.slice.packed big
  have store' := store.project A big
  obtain ⟨e,ex,eb,ep,em⟩ := dance p box b.slice A
  obtain ⟨W,ok,wt,z,recip,zb,zp,safe,zx,zm⟩ :=
    carry c store'.stack store'.mass Cloudy.fits eb ep
  have late := h.late p ev b (ex.trans zx) (by trop) zp
  have sh (g) (q : d.Rest g) : d.Shadow z g (every (tilt G).Col g) :=
    fun _ _ _ y => zm _ _ _ (em g (q.raw p) _ _ y)
  exact output late (ev.release (fun g q => ⟨_,sh g q⟩)) zb recip safe size
    (ac.send (fun _ q => sh _ q)) r

/-- Write programs via `Writes` then play. -/
theorem play (fields : Fields O P) (store : Solid O V) (size : Seating k)
    (r : Sampling (fun p => every (tilt G).Col (act p)))
    (h : d.First) (ev : d.Even) (ac : d.Accent k m act) (box : d.Box rawRad) :
    Show P m := by
  obtain ⟨e,eq,b,p⟩ := write store.stack fields.writes box
  have sh (g) : d.Shadow e g g := by unfold Shadow; rw [eq]; intros; assumption
  exact playing fields.carries store size r (h.copy eq) (ev.send (fun _ => ⟨_,sh _⟩))
    (ac.send (fun _ _ => sh _)) p b

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
