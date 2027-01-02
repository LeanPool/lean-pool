/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Pixel
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lens.SlotReading

/-! # Wet and scan dimension estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees

open HitSide

variable {z : Station} (k : Setup z)

open scoped Classical in
/-- The footprint fits the interval. For misses it won't matter. -/
@[internal, trop_unfold] def Catch (s : Slot) (i : k.Rix) (x y : ℝˢ) : Prop :=
  x ≤ (k.low s i).a ∧ (k.low s i).b ≤ y

open scoped Classical in
/-- High reading mass inside a cell. -/
def catchHigh (s : Slot) (Z : k.space.Sub) (x y : ℝˢ) : z.G.R :=
  Scale.sum fun i => if k.Catch s i x y then (k.glint s Z i).dim else 0

open scoped Classical in
/-- Boundary node bill. -/
def wets (s : Slot) (x : ℝˢ) (i : k.Rix) : z.G.R :=
  if (k.low s i).a ≤ x ∧ x ≤ (k.low s i).b then (k.node s i).dim else 0

open scoped Classical in
@[legal] theorem legal_wets : Legal k.wets := by unfold wets; legal

namespace Sail
variable {k} {s : Slot} (hs : k.Sail s)
include hs

open scoped Classical in
theorem strong_dim {U} (hu : (z.rad s).Split k.J U) :
    (k.read s U).dim.val =ₐ[k.T.v] (z.rad s).hl s U * k.B.mu := by
  let := hs.cross.light_G
  let price p := (z.lensLowAt .hi s k.B p U).dim
  rw [read_sum, hs.gather (S := HitSide.hi.eligible s k.B) (fun _ t => t) _ price]
  · have h := (hs.cross.lowRead (by trop) hs.reads U (fun _ => hu)).total
    unfold price; trop [hs.tinyErr]
  · intro i; rw [hit]; split
    · exact hs.pixel_dim ‹_› U
    · exact off_dim k ‹_› _

open scoped Classical in
theorem glints {Z} (hz : k.Fixed Z) : z.HighRead k.J .hi s k.B
    (HitSide.hi.eligible s k.B) (z.rad k.B) Z (fun p => (z.lensHighAt .hi s k.B p Z).dim) :=
  hs.cross.highRead (by trop) hs.reads
    (fun _ hp => by trop [(hs.remote hp).log]) Z (by simp) hz

open scoped Classical in
theorem scan_dim {Z} (hz : k.Fixed Z) :
    (k.scan s Z).dim.val =ₐ[k.T.v] Z.dim.val * s.nu := by
  let := hs.cross.light_G
  rw [scan_sum, hs.gather (S := HitSide.hi.eligible s k.B) (fun _ t => t) _
    (fun p => (z.lensHighAt .hi s k.B p Z).dim)]
  · rw [mul_comm]
    trop only [(hs.glints hz).total,hs.tinyErr]
  · intro i; rw [hit]; split
    · exact hs.glint_dim ‹_› Z
    · exact off_dim k ‹_› _

open scoped Classical in
theorem screen_dim :
    (k.screen s).dim.val =ₐ[k.T.v] k.B.mu * s.nu := by
  have h := hs.scan_dim (Z := ⊤) ScalarStableFor.top
  rw [scan_top, Sub.dim_top, Sub.dim_top] at h
  have dim : k.space.dim = z.G.res k.B.mu := z.dim_X k.live_B
  xrtrop [h,dim]

open scoped Classical in
theorem wet_edge (x) : k.T.Tiny (Scale.sum (k.wets s x)) := by
  let := hs.cross.light_G
  have sub : HitSide.hi.across s k.B (HitSide.hi.eligible s k.B) x ⊆ HitSide.hi.eligible s k.B :=
    fun _ h => (mem_across.mp h).1
  rw [hs.gather sub _ (fun p => (z.lensObj .hi s k.B p).dim)]
  · trop only [hs.cross.volume_across x, hs.tinyErr] -- lensObj
  · intro i
    rw [wets, mem_across, hit, hi_tile]
    by_cases h : k.Hit s i
    · rw [and_iff_right h, hs.tile h, hs.node_lens h]; split <;> rfl
    · rw [ite_eq_right (And.left.mt h), k.miss_dim h, ite_self]

open scoped Classical in
theorem catch_high {Z} (hz : k.Fixed Z) {x y} (c : s.Cell x y) :
    (k.catchHigh s Z x y).val =ₐ[k.T.v] Z.dim.val * s.nuOn x y := by
  let := hs.cross.light_G
  have sub : HitSide.hi.inside s k.B (HitSide.hi.eligible s k.B) x y ⊆ HitSide.hi.eligible s k.B :=
    fun _ h => (mem_inside.mp h).1
  rw [catchHigh, hs.gather sub _ (fun p => (z.lensHighAt .hi s k.B p Z).dim)]
  · rw [mul_comm]
    have h := (hs.glints hz).inside c
    simp only [pick_hi,← Scale.R.val_sub,(hs.glints hz).on.lenUp_full] at h
    trop only [h, hs.tinyErr]
  · intro i
    rw [Catch, mem_inside, hit, hi_tile]
    by_cases h : k.Hit s i
    · rw [and_iff_right h, hs.tile h, hs.glint_dim h]
    · rw [ite_eq_right (And.left.mt h), off_dim k h, ite_self]

end Sail
end OAI.NumberTheory.RankCircuits.SQ.Setup
