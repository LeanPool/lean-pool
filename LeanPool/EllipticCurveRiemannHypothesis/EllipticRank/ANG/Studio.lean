/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Fresh
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Raw.Type
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Support

/-! # Studios and kinds -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Wind
open Filter

/-- Pressure Kit with an angular chart and normalization units. -/
structure Studio (ι : Type) [Fintype ι] where
  /-- The field of the studio, equipped with a number field structure. -/
  K : Type
  [field : Field K]
  [num : NumberField K]
  /-- The scene underlying the studio. -/
  S : Scene
  /-- The configuration costs for the scene `S` over the number field `K`. -/
  C : Config.Costs S K
  /-- The pressure kit built on the costs `C`. -/
  kit : Kit C
  /-- The angular chart of the scene `S` with axes indexed by `ι`. -/
  a : Chart S ι
  /-- The real normalization unit `D`, positive by `D_pos`. -/
  D : ℝ
  D_pos : 0 < D
  /-- The real normalization unit `Z`, positive by `Z_pos`. -/
  Z : ℝ
  Z_pos : 0 < Z

attribute [instance] Studio.field Studio.num

variable {ι : Type} [Fintype ι]

namespace Studio

/-- A kind of split: a nonzero modulus `m` together with left and right sectors `l` and `r`. -/
structure Kind (ι : Type) [Fintype ι] where
  /-- The nonzero natural number modulus of this kind of split. -/
  m : ℕ
  [ne : NeZero m]
  /-- The left sector of this kind of split. -/
  l : Sector ι
  /-- The right sector of this kind of split. -/
  r : Sector ι

attribute [instance] Kind.ne

variable (E : Studio ι)

/-- LEX environment for angular calculus. Menu of split declarations
by sum in a cyclic group; fresh pads on a pair of sectors.
The Key.Legal price-test will certify these for arguments typed
on a sector segmented into the pair. -/
abbrev lex : LEX.Env where
  K := E.K
  S := E.S
  C := E.C
  kit := E.kit
  D := E.D
  D_pos := E.D_pos
  Z := E.Z
  Z_pos := E.Z_pos
  Kind := Kind ι
  Arg k := ZMod k.m
  Pad k := ZMod k.m × ZMod k.m
  pad k := ((sectorReady E.C E.a k.l (ZMod k.m)).prod (sectorReady E.C E.a k.r (ZMod k.m))).box
  Out k := ZMod k.m
  residual _ x p := x - p.1 - p.2

/-- The outcome type `E.lex.Ω` of the studio `E`. -/
abbrev Ω := E.lex.Ω

end Studio

/-- The station `(Kit.rig_ready c.ctx).box` on the outcomes of the chart `c`. -/
abbrev gallery {E : LEX.Env} (c : E.Chart) : Station E.C c.ctx.Ω :=
  (Kit.rig_ready c.ctx).box

/-- Sector type in the universal product. -/
structure Typed {E : Studio ι} {A : Type} (K : Sector ι) (f : E.Ω → A) : Prop where
  on_ : LEX.Env.On Set.univ f
  hue : ∀ᶠ c in E.lex.charts, Hue E.a (gallery c) K (f ∘ c.emb)

end OAI.NumberTheory.EllipticRank.ANG
