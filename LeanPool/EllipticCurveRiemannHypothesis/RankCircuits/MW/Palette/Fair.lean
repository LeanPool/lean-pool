/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Palette.Doublet
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Fair palettes as markets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Basin Assembly

/-- Setup for interpreting marked prices and energy for a noncollapsed palette. -/
structure Fair (B : Basin R) (s : ℝ) : Prop where
  eq : B.rate = P.ρ * s
  pos : 0 < s
  bg : R.BG
  brokers : R.Brokers

namespace Fair
variable {P} {B : Basin R} {s : ℝ} (f : P.Fair B s)

/-- The market on basin points built from a fair palette, with pigments of the environment, regular
points `P.Reg`, prices `P.spot` and energy `P.Energy s L`. -/
def market (f : P.Fair B s) : Market ι B.Pt where
  R := pigment C.E
  fine := fine C.E
  seg := Basin.seg
  cat := Basin.cat
  joint := Basin.joint
  Reg := P.Reg
  Price := P.spot
  Energy L := P.Energy s L
  epi _ _ := B.epi _
  restore := by
    intro W v Y r t pos X h p
    obtain ⟨Z,k,c,q,a⟩ := restore (P.works v) Y t pos p
    exact ⟨Z,k,cool r c,q,a⟩
  energy_nn := by
    rintro L X J ⟨e,_,h⟩
    exact nonneg_of_mul_nonneg_right
      ((HasSt.zero.le h).mpr (.of_le (R.energy_nn ..))) f.pos
  bg _ v := doublet f.bg f.eq v

theorem post {X : B.Pt} (g : P.Reg X) {L : Pole ι} {J}
    (p : Capped (R.pulse (P.loop L) false X.flag) (s * J))
    (n : NearLower (P.Energy s L) X J) :
    f.market.Post X L J where
  reg := g
  pos := nonneg_of_mul_nonneg_right (p.down (.of_le (R.energy_nn ..))).nonneg f.pos
  near := n
  koszul W z h v a price := by
    obtain ⟨h₁,h₂,u,w,k⟩ := split f.brokers v a g price p
    refine ⟨h₁,h₂,u,w,(mul_le_mul_iff_right₀ B.pos).mp (k.trans_eq ?_)⟩
    rw [f.eq]; ring

end Fair
end OAI.NumberTheory.RankCircuits.MW.Palette
