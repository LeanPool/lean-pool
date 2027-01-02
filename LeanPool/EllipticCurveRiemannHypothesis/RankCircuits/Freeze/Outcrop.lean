/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Museum
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Wavelength
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Outcrops -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

variable {g : Scale} {z : Archive} {s : Slot}

variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

namespace Cruise.Arrived
variable {R : Cruise z} {Y : Family z} (h : R.Arrived Y)

variable (l : Low s)
include l

omit l in
private theorem floor (j : ℤˢ) :
    shearAmount s.a (phase s.a j) = j := by
  unfold shearAmount phase
  have p : 0 < shearBase := by trop only
  have q : 0 < hsqrt s.a := by trop only
  field_simp
  standardize; simp

include h

theorem wave {p q : Pano z} (a : NS p) (b : NS q)
    (j : ℤˢ) (n : NS (phase s.a j)) :
    ((atSlot s (R.burner.returner j) ((Y p).Ypt s)).d ((Y q).Ypt s)).val ≤ₐ[2]
      hdist (p.chamber (phase s.a j)) (q.chamber 0) := by
  let i := inbound s (R.burner.returner j)
  have u := small_shear l n
  obtain ⟨_,v,_⟩ := h.played
  have d := h.geo.tilt l v a b n
  rw [floor] at u d
  change ((i _).d _).val ≤ₐ[2] _ at d
  have k := R.burner.returner_couple l u
  rw [((k _ _ _).mpr ((h.dawn a).local_ticket l)).d ((h.dawn b).local_ticket l)]
  change ((i _).d _).val ≤ₐ[2] _
  have t := (i ((Y p).Poolpt s)).abs_d_sub_pair (i (R.land l p)) ((Y q).Poolpt s) (R.land l q)
  rw [i.d] at t
  rtrop only [d,t,h.tiny l a,h.tiny l b]

theorem remote :
    Remote R.burner (fun p => display s (Y (inset p))) := by
  intro p q a b j m
  have n := ns_real.mpr m
  have d := h.wave l (inset_ns a) (inset_ns b) j n
  rw [inset_view] at d
  have pa := h.dawn (inset_ns a)
  have pb := h.dawn (inset_ns b)
  let u := R.burner.rock (iconst _ j)
  have f : (R.burner.dock s le_rfl u (display s (Y (inset p)))).Fits gS := by
    obtain ⟨_,k,v⟩ := display_fits pa s
    exact ⟨_,k,(Arena.Obj.Iso.box ..).mpr v⟩
  have e := (skimStage z s).d f (display_fits pb s)
  rw [skim_display pb] at e
  rw [show skimStage z s (R.burner.dock s le_rfl u (display s (Y (inset p)))) =
      atSlot s (R.burner.returner j) (skimStage z s (display s (Y (inset p)))) from
      R.burner.skim_dock _ (display_fits pa s) _, skim_display pa] at e
  unfold u at e
  rtrop only [d,e,(a.pan_chamber n).hdist (b.pan_chamber (t:=0) (ns_std _))]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Arrived
