/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Ensemble
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Prelude

/-! # Playing pre- and post-multiplication -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow

open HX Obj
attribute [local implicit_reducible] Knobs.prod FQ.Input.pairShape

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

/-- Echoes with Slide lyric (at good worlds) force `sa=bt`.
Use with Voice commitments below for four action properties! -/
private theorem slide {a b} (ha : z.Valid a) (hb : z.Valid b)
    (s t : z.input.sig.Arr z.padWire z.padWire)
    (h : ∀ w, z.input.Good w →
      ℙᵖ(Slides (P.db w) P.dial.s s t (.gate a) (.gate b))) :
    letI := z.instWholeHall m
    ((z.hall m).byMap (z.hall m) s).comp (z.play m a) =
      (z.play m b).comp ((z.hall m).byMap (z.hall m) t) := by
  have := z.instWholeHall m
  apply Chime.slides
  apply z.quartet m ha hb ha ha
  intro w hw
  have hr := h w hw
  standardize with hr
  exact hr

/-- The table `Housing.Stencil.Post z.env z.stock u a`. -/
@[internal] def post (u : z.Scalar) (a : z.Table) : z.Table :=
    Housing.Stencil.Post z.env z.stock u a
/-- The table `Housing.Stencil.Pre z.env z.stock a u`. -/
@[internal] def pre (a : z.Table) (u : z.Scalar) : z.Table := Housing.Stencil.Pre z.env z.stock a u

theorem play_post {a u} (hu : z.Admits u) (ha : z.Valid a) :
    z.play m (z.post u a) = (z.button m u).comp (z.play m a) := by
  have hp : z.Valid (z.post u a) := by standardize with hu ha; exact ha.post hu
  rw [z.button_eq m hu, z.slide m ha hp (z.slot u) (Knobs.id _) ?_]
  · exact (Hom.comp_id _).symm
  intro w hw; pstd with hu ha hp hw
  exact (P.voice hw).post u a hu ha hp

theorem play_pre {a u} (ha : z.Valid a) (hu : z.Admits u) :
    z.play m (z.pre a u) = (z.play m a).comp (z.button m u) := by
  have hp : z.Valid (z.pre a u) := by standardize with hu ha; exact ha.pre hu
  rw [z.button_eq m hu, ← z.slide m hp ha (Knobs.id _) (z.slot u) ?_]
  · exact (Hom.id_comp _).symm
  intro w hw; pstd with hu ha hp hw
  exact (P.voice hw).pre u a hu ha hp

theorem play_lane (a k) :
    (z.channel m k).comp (z.play m a) = (z.play m a).comp (z.channel m k) := by
  by_cases ha : z.Valid a
  · apply z.slide m ha ha (z.lane k) (z.lane k)
    intro w hw; pstd with ha hw
    exact (P.voice hw).lane a k ha
  · ext; simp [z.play_invalid m ha]

theorem play_missing {a} (ha : z.Valid a)
    (h : Housing.Stencil.Miss z.env z.stock a) : z.play m a = 0 := by
  have he := z.slide m ha ha (Knobs.id _) 0 (by
    intro w hw; pstd with ha h hw
    exact (P.voice hw).missing a ha h)
  change (Hom.id (z.hall m)).comp _ = (z.play m a).comp 0 at he
  rw [Hom.id_comp] at he
  rw [he]; ext; simp

end OAI.NumberTheory.EllipticRank.Casting.Performance
