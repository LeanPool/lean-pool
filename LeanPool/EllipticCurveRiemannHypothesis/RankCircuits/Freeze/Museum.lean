/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Manifest
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Display and staging of outputs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

variable {g : Scale} {z : Archive} {s : Slot}

variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

/-- The drop from the wharf at slot `s` to its stage view, obtained by `skim`. -/
abbrev skimStage (z : Archive) (s : Slot) : (wharf z s).Drop (z.stageView s) :=
  skim z s (by trop)

omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem skim_display {o : Output z} (h : Dawn o) (s) :
    skimStage z s (display s o) = o.Ypt s :=
  ((z.stageView s).drop_project ⟨by trop,le_rfl⟩ (h.Ypt s).fits).trans (h.Ypt s).eq

omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem display_fits {o : Output z} (h : Dawn o) (s) :
    (display s o).Fits gS := by
  refine ⟨Camp.main.G.res amplitude,?_, ((wharf z s).projects_project _ _).box ?_ (h.boxY s)⟩
    <;> rtrop

namespace Cruise.Arrived
variable {R : Cruise z} {Y : Family z} (h : R.Arrived Y)
include h

omit [z.Weld] [z.RichHarp] in
theorem tiny (l : Low s) {p} (b : NS p) :
    ((Y p).Poolpt s).d (R.land l p) ≺ 1 := by
  obtain ⟨_,v,_⟩ := h.played
  have m₁ := (R.accepts (keepsake_ns b)).sails (u:=0) (ns_std _)
  have m₂ := (R.accepts b).sails (u:=0) (ns_std _)
  have e := h.geo.reached l m₁ m₂
  rw [HPanel.hdist_chamber,v.reached_zero l (keepsake_ns b), v.reached_zero l b] at e
  have t := ((Y p).Poolpt s).d_triangle (R.land l (keepsake p)) (R.land l p)
  have a : (R.land l (keepsake p)).d (R.land l p) ≺ 1 := by
    unfold land
    rtrop only [e,(office z l).d (R.fore l (keepsake p)) (R.fore l p),keepsake_dist b]
  rtrop only [a,t,h.near l b]

variable (hs : s.Good gS)
include hs

omit [z.Weld] [z.RichHarp] in
theorem d_stage {p q} (a : NS p) (b : NS q) :
    (((Y p).Ypt s).d ((Y q).Ypt s)).val =ₐ[2] hdist p q := by
  obtain ⟨_,v,_⟩ := h.played; obtain ⟨_,f⟩ := h.placid
  rw [((h.dawn a).post hs low0_low).d ((h.dawn b).post hs low0_low)]
  rtrop only [h.geo.dry v f a b,h.tiny low0_low a,h.tiny low0_low b,
    ((Y p).Poolpt _).abs_d_sub_pair (R.land low0_low p) ((Y q).Poolpt _) (R.land low0_low q)]

omit [z.Weld] [z.RichHarp] in
theorem museum : HMirror (fun p => display s (Y p)) := by
  intro p q a b
  have e := (skimStage z s).d (display_fits (h.dawn a) s) (display_fits (h.dawn b) s)
  rw [skim_display (h.dawn a), skim_display (h.dawn b)] at e
  rtrop only [e,h.d_stage hs a b,a.hdist b]

omit [z.Weld] [z.RichHarp] in
private theorem tail_land {p q} (a : NS p) (b : NS q) {u v}
    (k : Arena.Tracks (h := Camp.main.G) (g := gS) u v) :
    ((display s (Y p)).tail (display s (Y q)) u).val =ₐ[2]
      ((R.land low0_low p).tail (R.land low0_low q) v).val := by
  have e := (skimStage z s).tail (display_fits (h.dawn a) s) (display_fits (h.dawn b) s) k
  rw [skim_display (h.dawn a), skim_display (h.dawn b),
    ((h.dawn a).post hs low0_low).tail ((h.dawn b).post hs low0_low)] at e
  have diff := ((Y p).Poolpt _).abs_tail_sub ((Y q).Poolpt _)
    (R.land low0_low p) (R.land low0_low q) v
  rtrop only [e,diff,h.tiny low0_low a,h.tiny low0_low b]

omit [z.Weld] [z.RichHarp] in
private theorem tails {p q} (a : NS p) (b : NS q) :
    (display s (Y p)).UITail (display s (Y q)) := by
  obtain ⟨_,v,_⟩ := h.played
  intro t pos big
  let u := min t (Camp.main.G.res gS.v)
  let r := gS.res u.val
  have k : Arena.Tracks (-u) (-r) := by unfold r u; rtrop
  have l := (land_ui low0_low h.geo v a b).pos (a := r)
    (by unfold r u; rtrop) (by unfold r u; rtrop)
  rtrop only [l,h.tail_land hs a b k,
    (display s (Y p)).tail_mono (display s (Y q)) _ _ le_rfl le_rfl
      (show -t ≤ -u from neg_le_neg (min_le_left ..))]

omit [z.Weld] [z.RichHarp] in
theorem ui {p q} (a : NS p) (b : NS q) :
    (display s (Y p)).UI (display s (Y q)) :=
  ⟨h.tails hs a b,h.tails hs b a⟩

omit [z.Weld] [z.RichHarp] in
theorem anti (x : ℝ) :
    (display s (Y (inset 0))).tail (display s (Y (inset (std antiTest))))
      (Camp.main.G.ofReal x) =ₐ[2]
        Camp.main.G.ofReal (Normal.tail (Real.sqrt 2) x) := by
  obtain ⟨_,v,_⟩ := h.played
  obtain ⟨_,f⟩ := h.placid
  rw [inset_zero, show inset (std antiTest) = polar z by unfold polar; standardize; simp [antiTest]]
  rtrop only [land_anti low0_low h.geo v f x,
    h.tail_land (p:=0) (q:=polar z) hs (ns_std _) (ns_std _)
      (u:=Camp.main.G.ofReal x) (v:=gS.ofReal x) (by rtrop only)]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Arrived
