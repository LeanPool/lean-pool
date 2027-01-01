/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Feed
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Readout
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Bounded

/-! # Listening to feeds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run) {R T : z.Reg}

/-- The real number `P.heardEnt x f`, the heard entropy of the pool `x` along `f`. -/
@[internal] def heard (x : z.Pool R) (f : z.Via R T) : ℝˢ := ℙᵖ(P.heardEnt x f)

variable {x : z.Pool R}

lemma Feed.plain {z : Run} {R : z.Reg} {x : z.Pool R} (h : z.Feed x) :
    ℙᵖ(P.Plain x) := by
  have s : z.feed.countOre x ≤ z.feed.M ^ 5 := by trop [h.fine]
  have q := h.cue
  pstd with q s; exact ⟨q,by exact_mod_cast s⟩

lemma listen (ω : Oracle.Eye) {F : Oracle.Read} {v} (b : Oracle.Bounded F)
    (e : ∀ w, z.feed.Good w → F w = v) :
    ω.eval F =ₐ[z.G.v] v := by
  obtain ⟨w,d,l⟩ := z.feed.optimistic ω b
  obtain ⟨w',d',l'⟩ := z.feed.pessimistic ω b
  rw [e w d] at l
  rw [e w' d'] at l'
  trop only [l,l']

/-- Wiring read on a feed: image dimension matches physical entropy
(after normalization, in residue), since Gate's plain commitment
forces the oracle value. -/
lemma size_image (h : z.Feed x) (f : z.Via R T) :
    ((z.rc x).image f).dim.val =ₐ[z.G.v] z.heard x f := by
  refine (z.press.fee_ingot h.fine f).symm.trans ?_
  refine z.listen _ (z.feed.feeMap_bounded x f) ?_
  have b := h.plain
  pstd with b
  intro w hw; exact P.cold_heard b hw f

end Run

end OAI.NumberTheory.EllipticRank.Casting
