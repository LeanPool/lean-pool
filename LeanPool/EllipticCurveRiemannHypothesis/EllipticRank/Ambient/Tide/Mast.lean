/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Tide.Rigging
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Tide.Deadweight
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Reel
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Masts and braces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape FQ.Input.many

namespace Run
variable (z : Run)

/-- The lineup over `z.cfg.L` and the bull given by the halyard at the path `.inl 0`. -/
@[internal] def halyard : z.Lineup z.cfg.L z.bull :=
  ℙᶠ(F.halyard (.inl 0))

/-- The pair `z.Both z.bull z.bull` of bull horns. -/
abbrev bulls := z.Both z.bull z.bull

/-- The lineup over `z.cfg.twin` and the bull pair given by the braces at the path `.inl 0`. -/
@[internal] def braces : z.Lineup z.cfg.twin z.bulls :=
  ℙᶠ(F.braces (.inl 0))

variable [z.toPlayhouse.OffBook]

/-- Sail of width x. -/
abbrev sail (x : ℝˢ) := z.lot (z.cubeKey x)

/-- The sail `z.sail z.master`. -/
abbrev mast := z.sail z.master
/-- The combination `z.combine z.mast z.mast` of two masts. -/
abbrev masts := z.combine z.mast z.mast

lemma cued_sail {x} (hx : z.Size x) : z.Cued (z.sail x) z.bull :=
  z.horn_on (z.cube_fit hx) (z.cube_print hx)

lemma focus_sail {x} (hx : z.Size x) :
    z.Focus (z.sail x) z.halyard (z.rangeLog x) := by
  have h := z.cube_print hx; have c := z.curtain
  have e := z.empty_cube_width x
  have d := z.cube_width x
  gstd with h c e d
  simpa only [d] using F.focus_halyard h c e

lemma focus_masts : z.Focus z.masts z.braces (z.rangeLog z.master) := by
  have h := z.cube_print z.size_master; have c := z.curtain
  have e := z.empty_cube_width z.master
  have d := z.cube_width z.master
  gstd with h c e d
  simpa only [d] using F.focus_braces h c e

lemma aboard : z.Cued z.mast z.bull := z.cued_sail z.size_master
lemma together : z.Cued z.masts z.bulls := z.aboard.combine z.aboard

variable [z.Starry]

lemma weight_sail {x} (hx : z.Size x) :
    (z.rc (z.sail x)).dim = z.base.unit * z.G.res x :=
  (z.tapped_axis hx).dim.symm.trans (z.dims hx)

lemma laden : z.Laden z.mast z.halyard := by
  refine ⟨z.aboard,z.focus_sail z.size_master,z.cfg.modL,?_⟩
  rw [z.cfg.multiple_L, Scale.res_one, one_mul]
  exact z.weight_sail z.size_master

lemma laden₂ : z.Laden z.masts z.braces := by
  refine ⟨z.together,z.focus_masts,z.cfg.modTwin,?_⟩
  rw [masts,z.rc_combine z.aboard.toFeed z.aboard.toFeed,Zone.dim_prod,
    z.cfg.multiple_twin, Scale.res_ofNat, mast, z.weight_sail z.size_master,
    two_mul, mul_add]

end Run

end OAI.NumberTheory.EllipticRank.Casting
