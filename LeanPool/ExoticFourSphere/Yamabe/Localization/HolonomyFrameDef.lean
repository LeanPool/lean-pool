/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.NormedInstances.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Localization.HolonomyDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Pullback
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.Metric

/-!
# Frames for holonomy tests
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Localization.Holonomy
open Manifolds Monopole
open Set

/-- A map into the ambient space, equipped with a trivialization of
the pulled-back combined principal bundle. Raw; smoothness separate. -/
@[ext]
structure FrameTest (X Y : Type) where
  /-- Dom of `FrameTest`, of type `Set Y`. -/
  dom : Set Y
  /-- F of `FrameTest`, of type `Y → X`. -/
  f : Y → X
  /-- Map *to* the trivial bundle. -/
  k : Y → SpinGaugeGroup

namespace FrameTest

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {Z : Type}

/-- The pull w used in `FrameTest`, with type `FrameTest X Z`. -/
def pullW (T : FrameTest X Y) (p : Z → Y) (s : Set Z) : FrameTest X Z :=
  ⟨s, T.f ∘ p, T.k ∘ p⟩

/-- Pullback used in `FrameTest`, with type `FrameTest X Z`. -/
abbrev pull (T : FrameTest X Y) (p : Z → Y) : FrameTest X Z :=
  T.pullW p univ

/-- The reframe used in `FrameTest`, with type `FrameTest X Y`. -/
def reframe (T : FrameTest X Y) (h : Y → SpinGaugeGroup) : FrameTest X Y :=
  ⟨T.dom, T.f, fun y => h y * T.k y⟩

/-- The regular with `ud`, `so`, `ho`. -/
structure Regular (T : FrameTest X Y) (B : Bundle X SpinGaugeGroup) : Prop where
  ud : UniqueDiffOnLeaves T.dom
  so : SmoothOn ⊤ T.f T.dom
  ho : (B.pull T.f).SmoothBundleMapOn 1 ⊤ T.k T.dom

/--
Configuration defined by
`(B.pull T.f).actWithin 1 T.k (Configuration.pullW T.f z T.dom) T.dom`.
-/
def configuration (T : FrameTest X Y) (B : Bundle X SpinGaugeGroup) (z : Configuration X) :
    Configuration Y :=
  (B.pull T.f).actWithin 1 T.k (Configuration.pullW T.f z T.dom) T.dom

/-- Pull the solder form back through the frame test and rotate by the test gauge. -/
def θ (T : FrameTest X Y) (σ : Solder X E4) : Solder Y E4 :=
  fun y => (SO4.gl (SpinGaugeGroup.rot (T.k y))).toContinuousLinearMap ∘L
    Solder.pullWithin T.f T.dom σ y

/-- Abbreviation for `Holonomy.holonomy (T.configuration B z).A γ`. -/
abbrev holonomy (T : FrameTest X Y) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (γ : ℝ → Y) : GaugeGroup :=
  Holonomy.holonomy (T.configuration B z).A γ

end FrameTest

end Yamabe.Localization.Holonomy

end

end

end ExoticFourSphere
