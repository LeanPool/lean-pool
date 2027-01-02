/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Echo.Stage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Echo.Lyrics
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Echo.Sponsor
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Shares and verses of a play -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes

variable {z : Station} {k : Setup z}

open Prism

namespace Scene

variable {f : Scene k}

open Eng

variable {I : Type} {Q : Board z (I × Bool)} {L P : Q.Flags}

namespace Play

variable {t : f.Play} (h : f.Stage Q t.y L t.Y)

/-- The share of the index `i`: the fund grant from `a` to `b` of the slot `Q.s (i, true)`. -/
def share (t : f.Play) (Q : Board z (I × Bool)) (i : I) :=
  t.fund.grant (Q.s (i,true)).a (Q.s (i,true)).b

/-- The verse of the play at the index `i`: the line of the side with the pair `P i` and prime `Q.p
i`. -/
def verse (t : f.Play) (L P : Q.Flags) (i) :=
  t.line (side Q t.y L i) (P i) (Q.p i)

theorem verse_sum [Fintype I] :
    ∑ i, t.verse L P i =
      Q.echoCost (fun i => t.y (Q.s i)) L P + 4 * f.η * f.ε * Q.h f.ε * t.ρ.val := by
  unfold Board.h verse line
  rw [Finset.sum_add_distrib, Finset.mul_sum,Finset.sum_mul]
  rfl

include h

theorem verses (p : ∀ i, t.Presents (side Q t.y L i) (P i)) (i : I) :
    0 ≾ₒ[f.ε * f.h] (∑ b, t.verse L P (i,b)) + (t.share Q i).val := by
  have a := h.flash.fair.active (i,false)
  rw [Fintype.sum_bool,verse,verse,h.flash.matched i]
  exact lyrics (h.pair i) (p _) (p _) a.1.le a.2.1

variable [Fintype I]

theorem shares :
    ∑ i, (t.share Q i).val ≾ₒ[f.ε * f.h] t.fund.balance.val := by
  obtain ⟨a,ha,span⟩ := h.flash.span
  have budget : ∑ i, t.share Q i ≤ₐ[z.G.res f.m.v] t.fund.balance := by
    rw [←t.fund.full ha]
    apply t.fund.pay _ (fun i => Q.s (i,true)) _ (Shell.full _ ha) (fun i _ => span i)
    exact fun i j n => h.flash.fair.apart (fun e => n (congrArg Prod.fst e))
  have s : (∑ i, t.share Q i).val = ∑ i, (t.share Q i).val :=
    map_sum z.G.coefficient.subtype (t.share Q) _
  rw [←s]
  xrtrop only [budget]

theorem concert (p : ∀ i, t.Presents (side Q t.y L i) (P i)) :
    0 ≾ₒ[f.ε * f.h] t.fund.balance.val + Q.echoCost (fun i => t.y (Q.s i)) L P
      + 4 * f.η * f.ε * Q.h f.ε * t.ρ.val := by
  have e := Lax.sum Finset.univ (fun i _ => verses h p i)
  rw [Finset.sum_const_zero,Finset.sum_add_distrib,
    ←Fintype.sum_prod_type (t.verse L P),verse_sum] at e
  xtrop only [e,shares h]

omit [Fintype I] in
theorem presents {c} (clean : k.CleanFlag c t.Z)
    (ps : ∀ i, k.Portrait (Q.s i) t.Z (P i)) (boxes : ∀ i, (P i).box (20 * f.m.v))
    (i) : t.Presents (side Q t.y L i) (P i) :=
  ⟨rfl,h.still (ps i) ((boxes i).fits (by xtrop only)),ps i,
    (ps i).receives (h.good i) clean⟩

end Play

namespace Stage

variable [Fintype I] {y : ∀ s, (z.X s).Flag} {X Y : k.space.Flag}

theorem echo (h : f.Stage Q y L Y) {lam b}
    (lit : k.LitFrom f.m f.ε lam X Y)
    (eq : f.h = f.ε / b) (slow : b * f.ε ≺ 1) :
    Q.Echo k f.m f.ε lam b (4*f.η) X Y (fun i => y (Q.s i)) L where
  gap := by xtrop only
  bound Z P _ clean ps box boxes near := by
    obtain ⟨F,cost⟩ := lit.sponsor f.range (by xtrop only) f.photo.2.1 (by xtrop only [f.photo])
      f.width.1 (by xtrop only) f.width.2.2 clean box
    let t : f.Play := ⟨Z,Y,y,F,h.center,by xrtrop only [near,eq]⟩
    have ans := Play.concert (t := t) (P := P) h (Play.presents h clean ps boxes)
    dsimp only [Play.ρ,t] at ans
    xtrop only [cost,ans,slow,eq]

end Stage
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
