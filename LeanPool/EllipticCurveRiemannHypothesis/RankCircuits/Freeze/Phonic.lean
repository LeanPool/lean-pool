/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Ashore
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Score
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Grooves and tracks of domes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

variable {g : Scale} {z : Archive} {s : Slot}

variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

namespace Cruise
variable (R : Cruise z)

omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem row_gilt : Gilt z.E (R.lane true) R.C.base R.C.eta := by
  have e := Gilt.level (E:=z.E) (r:=duetRow R.C.duet 0)
  rw [duetRow_level,duetRow_true] at e; exact e

/-- The groove of `x`: the pole `tracePole z.E R.C.gamma (idir x)` scaled by `pound R.C.base`. -/
abbrev groove (x : Dot z.E → ℤ) :=
  pound R.C.base (tracePole z.E R.C.gamma (idir x))

omit [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem stamp_relay (x) {T} (j : Blue T) :
    z.Relays (z.rowQuery (R.lane true) (R.groove x) T R.C.eta) (R.C.stamping x T) := by
  have k : R.C.radio.emit (test R.C.base (idir x) T) =
      sky (pickup (R.lane true) (R.groove x) T) := by
    rw [pickup,groove,oneRow_pound]
    exact R.C.displays.spool ..
  rw [Course.stamping,Torch.inject k,R.row_gilt.cost]
  exact (z.relays_actor (pickup_varnish _ _ j) (by rtrop only)).smul
    (tracks_res (by trop) (by trop))

namespace Presto
variable {R} (h : R.Presto) {x : Dot z.E → ℤ} {T} (j : Blue T)
include h j

omit [z.Airtime] in
private theorem price_stamp {p : Pano z} (a : NS p) :
    R.C.stamping x T (R.phon p) ≤ₐ[2] gS.res (p.price (std (pixelVector z.E x))) := by
  rw [h.phon a]
  have k := h.price (h.tuned x) R.row_gilt.toGlint j.priced a
  have e := (R.stamp_relay x j).value (h.float a)
  unfold groove at e
  rtrop only [k,e,(a.pan_price (ns_std (pixelVector z.E x))).bounded]

theorem phonic (n : x ≠ 0) :
    HCalibrated R.phon (std (pixelVector z.E x)) (R.C.stamping x T) := by
  have nx := pixelVector_nonzero n
  apply Calibrated.extend _ h.phon_mirror nx (fun _ => h.price_stamp j)
  apply Mine.calibrated_of_burst h.phon_mirror.mirror nx
  · intro p
    have a := h.price_stamp (x:=x) j (ns_std p)
    rwa [HPanel.price_std,Scale.res_std] at a
  intro p
  rw [h.phon (ns_std p)]
  have k := h.burst (h.tuned x) R.row_gilt j.priced nx p
  let τ := Real.exp 3 / p.price (pixelVector z.E x)
  have m : Arena.Tracks (topS.ofReal τ) (gS.ofReal τ) := by rtrop only [z.forward.le]
  have e := ((R.stamp_relay x j).smul m).moreau (h.float (ns_std p))
  unfold groove τ at e
  unfold Mine.Burst at k ⊢
  rtrop only [k,e]

end Presto

/-- The track of the dome `p`: the phon of its inset. -/
def track (p : Dome z.E) := R.phon (inset p)

omit [z.Airtime] [z.Weld] [z.RichHarp] in
theorem track_swap (p : Dome z.E) : R.track p.swap = R.showboat (inset p) := by
  rw [track,phon,inset_swap,show pan true (inset p).swap = inset p by
    simp only [pan,↓reduceIte]; standardize; rw [Panel.swap_swap]]

namespace Presto
variable {R} (h : R.Presto)
include h

omit [z.Weld] [z.RichHarp] in
theorem track_mirror : HMirror R.track := mirror_inset (Y:=R.phon) h.phon_mirror

theorem track_calibrated {x} (n : x ≠ 0) {T} (j : Blue T) :
    HCalibrated R.track (std (fun i => (x i : ℝ))) (R.C.stamping x T) :=
  calibrated_inset (Y:=R.phon) (h.phonic j n)

theorem album :
    R.C.Album (fun p => R.track (std p)) where
  mirror := h.track_mirror.mirror
  free p := h.embark (ns_pan true (inset_ns (ns_std p)))
  calibrates _ n _ j := (h.track_calibrated n j).std_calibrated

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Presto
