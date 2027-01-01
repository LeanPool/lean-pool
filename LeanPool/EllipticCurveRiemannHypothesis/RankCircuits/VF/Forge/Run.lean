/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Pair
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Frost
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.VF.Close

/-! # Sweeps and fuel bounds over pairs of slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

variable {z : Archive} {s : Slot}
/-- Flags on the space `z.vf.space`. -/
abbrev Core (z : Archive) := z.vf.space.Flag
/-- A family of flags, one on each low slot `p.L i`. -/
abbrev Flurries (z : Archive) (p : Pair) := ∀ i, Snow z (p.L i)

/-- A run through the three-card square. -/
structure Run (p : Pair) (X : Wind z) (Y : Flurries z p)
    (Z : Core z) (R : Wind z) (T : Flurries z p) : Prop where
  sleet : Sleet X
  frost (i) : Frost (p.L i) X (Y i)
  response : (trio z p).Response X Y Z R T

section sweep
theorem sweep (p : Pair) {I : NSA.Obj.{0}} [Testable I] (X : I → Wind z) (Y : I → Flurries z p)
    (lx : Legal X) (ly : ∀ i, Legal (fun j => Y j i)) :
    ∃ (Z : I → Core z) (R : I → Wind z), Legal Z ∧ Legal R ∧ ∀ j,
      Sleet (X j) → (∀ i, Frost (p.L i) (X j) (Y j i)) →
      ∃ T, Run p (X j) (Y j) (Z j) (R j) T := by
  obtain ⟨Z,R,T,lZ,lR,-,h⟩ := SQ.VFSweep.sweep (trio z p) X Y lx ly
  exact ⟨Z,R,lZ,lR,fun j x y => ⟨_,x,y,h j ⟨x.grid,x.paid⟩
    (fun i => ⟨(y i).grid,(y i).paid x⟩)⟩⟩

end sweep

/-- Sum of high cost and scaled deficit. -/
def fuel (Z : Core z) (R : Wind z) :=
  highCost z R + z.main.G.res lever * z.vf.deficit Z

theorem high_floor {R : Wind z} (h : R.box amplitude) :
    -1 ≤ highCost z R := (z.hReg low0_low).forge_floor h

theorem lever_nonneg {Z : Core z} (h : z.vf.FixedFlag Z) :
    0 ≤ₐ[z.main.G.res mist.v] z.main.G.res lever * z.vf.deficit Z := by
  xrtrop only [h.deficit_nonneg]

theorem high_fuel {Z : Core z} (h : z.vf.FixedFlag Z) (R : Wind z) :
    highCost z R ≤ₐ[z.main.G.res mist.v] fuel Z R := by
  unfold fuel
  trop -triggers only [lever_nonneg h]

end OAI.NumberTheory.RankCircuits.VF.Forge
