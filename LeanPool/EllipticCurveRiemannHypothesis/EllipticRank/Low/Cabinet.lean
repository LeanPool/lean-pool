/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Jewels

/-! # Chart constructions for the gem and face portals -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

/-- The chart over `z.Y₂ s p` obtained by transporting the glaze chart along the total comparison
`ey₂`. -/
def first (s p) : a.Chart p (z.Y₂ s p) :=
  (a.glaze _ p).via _ (a.total.ey₂_all s p)

@[legal] theorem legal_first : Legal a.first := by unfold first; legal

open Classical in
/-- The chart over `z.Y s p m`, built from a tray sub-object of `first` when `s` is live and from
`middle` otherwise. -/
def gem (s p m) : a.Chart p (z.Y s p m) :=
  if h : z.Live s then
    ((a.first s p).sub (z.tray s p 0 m)).via _ (a.total.pour_all h p m)
  else
    (a.middle s.mu p).relabel (letI := a.pages; z.Y_off h p m)

theorem gem_off {s} (h : ¬ z.Live s) (p m) :
    (a.gem s p m).obj = a.sheets.Vy s.mu p := by
  rw [gem,dite_eq_right h,Booth.Facet.relabel_obj]; rfl

@[legal] theorem legal_gem : Legal a.gem := by unfold gem; legal

/-- The chart over `z.Lens s t p`, transported from the canonical `gem` chart along the total
comparison `lo`. -/
def face (s t p) : a.Chart p (z.Lens s t p) :=
  (a.gem s p .canon).via _ (a.total.lo_all s t p)

@[legal] theorem legal_face : Legal a.face := by unfold face; legal

/-- The tuned score of the cost `z.cost s p m`. -/
def tab (s p m) := a.b.tune.score (z.cost s p m)

theorem fits_cost (s p m) : a.b.tune.Fits (z.cost s p m) := by
  have h : |z.cost s p m / z.unit| ≤ z.B ^ 2 := by
    rw [abs_div,abs_of_pos a.pos,div_le_iff₀ a.pos,mul_comm]
    exact a.total.cost_all s p m
  rw [abs_le,sq] at h
  change r.L.Mod (z.cost s p m / z.unit).val
  rtrop [r.bigger]

theorem span_cost (s p m) : a.b.tune.Span (z.cost s p m) (a.tab s p m) :=
  (a.fits_cost s p m).span

@[legal] theorem legal_tab : Legal a.tab := by
  legal_intro P s hs p hp m hm
  exact plot_iff_legal.mpr (Tune.legal_score (by legal) (fun _ => a.fits_cost ..))

end Ask

end OAI.NumberTheory.EllipticRank.Low
