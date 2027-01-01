/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Listener
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.API.Mix
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.API.Reindex

/-! # Humming differences of songs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape

namespace Production
variable (P : Production) {R : P.Shape}

/-- The difference homomorphism from `R.prod R` to `R`, left projection minus right projection. -/
abbrev delta (R : P.Shape) : (R.prod R).Hom R :=
  LinearMap.fst .. - LinearMap.snd ..

/-- The difference of the codes of the left and right components of `a` under the voice `r`. -/
def diffSong (r : FQ.Voice R) (a : (R.prod R).Label) :=
  r.code (fun i => (a i).1) - r.code (fun i => (a i).2)

/-- A physical difference of songs depends only on the cyclic difference. -/
def Audible (x : P.Ore R) (r : FQ.Voice R) :=
  ∀ a b, P.hear (x.prod x) (P.delta R) a = P.hear (x.prod x) (P.delta R) b →
    P.diffSong r (P.call (x.prod x) a) = P.diffSong r (P.call (x.prod x) b)

lemma sing_le [DeskTheory.Laws P.theater.P] {x} {r : FQ.Voice R} (h : P.Plain (x.prod x))
    (a : P.Audible x r) {w} (hw : P.frame.Good w) :
    P.frame.joint x r w ≤ P.heardEnt (x.prod x) (P.delta R) := by
  have laws : DeskTheory.Laws P.script.P := ‹DeskTheory.Laws P.theater.P›
  have e : P.frame.joint x r w =
      P.reader.fresh ⟨(x.prod x).ctx,none,0,.exact 1 (P.diffSong r)⟩ w :=
    ((P.reader.blanket w).reindex ((x.prodView x).map P.frame.C.offer)
      none 0 (.exact 1 (fun u => r.code u.1 - r.code u.2))).symm
  rw [e,P.cold h hw]
  exact div_le_div_of_nonneg_right ((P.floor _).ent_mono a) (P.stage.E_pos _).le

end Production

namespace Run
variable (z : Run)

/-- Lifted voice, often integral. -/
abbrev Horn := z.feed.Voices

variable {R : z.feed.sig.Wire}

/-- The proposition that the pool `x` is audible for the horn `r`. -/
@[internal] def Audible (x : z.Pool R) (r : z.Horn R) := ℙᵖ(P.Audible x r)

/-- Difference audibility implies clearance. -/
lemma clear [z.toPlayhouse.OffBook] {x : z.Pool R} {r}
    (h : z.Feed x) (a : z.Audible x r) :
    z.feed.Clear x r := by
  let g := h.combine h
  let f : z.Via (Knobs.prod R R) R := Knobs.fst .. - Knobs.snd ..
  have low : ((z.rc (z.combine x x)).image f).dim ≤ (z.rc x).dim := by
    apply Zone.dim_mono
    rw [z.rc_combine h h]
    refine Zone.image_le_iff.mpr fun y hy => ?_
    rw [Zone.mem_prod] at hy
    unfold f; rw [HX.act_sub_map]
    exact Zone.sub_mem _ hy.1 hy.2
  have b := g.plain
  have s := z.score
  refine z.feed.clear_of h.fine fun w hw => ?_
  have le : z.feed.joint x r w ≤ z.heard (z.combine x x) f := by
    pstd with a b s hw
    have := s.laws
    exact P.sing_le b a hw
  rtrop only [low, le, z.size_image g f, z.press.dim_ingot h.fine]

end Run

end OAI.NumberTheory.EllipticRank.Casting
