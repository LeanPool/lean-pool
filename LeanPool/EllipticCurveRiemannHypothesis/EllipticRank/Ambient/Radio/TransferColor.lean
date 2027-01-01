/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Radio.Tonal
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Radio.Waveband
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Blues.Dyestuff
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Color transfer of waves -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape FQ.Input.many

namespace Run.Bench
variable {z : Run} {p : HPrime}
    (b : z.Bench) (D : z.specimen p b.x)

lemma wave_diff {f g h} (e : b.dye h = b.dye f - b.dye g) :
    z.wave D h = z.wave D f - z.wave D g := by
  dstd with e; exact F.wave_diff D e

lemma wave_nib {M : z.cfg.mat} {f g}
    (e : b.dye g = b.belt (z.cfg.vert M) (b.dye f)) :
    z.wave D g = (z.cfg.nib M).hit (z.wave D f) := by
  dstd with e; exact F.wave_nib D e

end Run.Bench

end OAI.NumberTheory.EllipticRank.Casting
