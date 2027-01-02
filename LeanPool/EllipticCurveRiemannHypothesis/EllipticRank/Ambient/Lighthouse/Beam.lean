/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Lighthouse.Letterhead
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Lighthouse.ChannelBuoy
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Blues.Playback
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Beams and cued lots -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape FQ.Input.many

namespace Run
section
variable (z : Run) {p : HPrime}
-- Specialized forms to help discrimination tree matching.
/-- The multiplication on the pens `z.cfg.Pen p` given by composition of rods. -/
scoped instance : Mul (z.cfg.Pen p) := ⟨Params.Rod.comp⟩
/-- The unit of the pens `z.cfg.Pen p` given by the identity rod. -/
scoped instance : One (z.cfg.Pen p) := ⟨.id⟩
end
end Run

namespace Run.CardSound
open Filter
variable {z : Run} [z.toPlayhouse.OffBook]
    {p : HPrime} {o : Obs z.G}
    {s : Slot} {u w : ℝˢ} {a : z.Col}
    (k : z.CardSound s u w a)
include k

lemma cued : z.Cued (z.lot (z.cardKey s u w a)) z.bull :=
  z.horn_on (z.card_fit k.stamp k.left k.right k.player) k.code

variable (l : s.b ≤ z.bar)
    {r : z.cfg.Pen p} {e : ℕˢ}
    (n : z.cfg.Note s r (z.cfg.atPrime p a))
    (pay : ((z.cfg.stroke (p := p) e).pen * r).Sends (z.cfg.plain s) (z.cfg.plain s))
include l n pay

lemma letter {R : z.feed.sig.Wire} {x : z.Pool R} {g : z.Via R z.Sock}
    (pr : z.Projects x (z.lot (z.cardKey s u w a)) g)
    (D : z.specimen p x) (safe : z.Safe s (z.cell D)) :
    Same ((z.cfg.stroke e).pen.pull (z.cfg.ghost s ⊔ z.cfg.sea))
      (r.hit (z.wave D (z.pull.comp g))) (z.wave D (z.push.comp g)) := by
  rw [Same,Params.Rod.holds_pull]
  have c := z.curtain
  have h := k.code
  dstd with c h l n pay pr safe
  exact F.letter D pr h c l safe (e * D.c.beat) n (@pay D.c)

lemma beam [z.Starry] (hp : z.cfg.Has p)
    {i j : z.Bit o} (m : i.pair j ∈ₕ z.base.red₂ p (z.pairzone s u w a))
    {Y : z.cfg.soil p}
    (wide : (z.cfg.stroke e).pen.pull (z.cfg.ghost s ⊔ z.cfg.sea) ≤ Y)
    (send : r.Sends z.cfg.sea Y) (low : z.cfg.sea ≤ Y) :
    ∀ᶠ ω in z.deep p o, Same Y (r.hit (ω.color i)) (ω.color j) := by
  rw [pairzone,(z.tapped_pair k.stamp k.left k.right k.player).redImage] at m
  obtain ⟨_,mem,eq⟩ := Zone.mem_image.mp m
  rw [both,HX.act_pair] at eq
  have i' := congrArg Pin.fst eq
  have j' := congrArg Pin.snd eq
  rw [Pin.fst_pair,Pin.fst_pair] at i'
  rw [Pin.snd_pair,Pin.snd_pair] at j'
  subst i; subst j
  refine (z.deep_safe p o s).mp ((z.sonar_reach k.cued mem ?_).filter_mono (z.deep_sonar ..))
  intro b g a
  filter_upwards [z.reading k.cued mem hp a (k.short_pull a.projects),
    z.reading k.cued mem hp a (k.short_push a.projects)] with D x y safe
  exact (x.hit send).trans (((k.letter l n pay a.projects D safe).mono wide).trans
    (y.symm.mono low))

end Run.CardSound

end OAI.NumberTheory.EllipticRank.Casting
