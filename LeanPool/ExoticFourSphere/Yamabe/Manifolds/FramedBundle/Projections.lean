/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.ConfigurationBundles
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FramedBundle.Sections

/-!
# Framed Bundle: Projections
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
namespace Yamabe.Manifolds
open Yamabe.Manifolds Yamabe.Monopole

variable {L R X Y : Type}

namespace FramedBundle

variable (B : FramedBundle X Y SpinGaugeGroup)

/-- Framed rotation bundle. -/
def rotationBundle : FramedBundle X Y SO4 := B.push SpinGaugeGroup.rot

/-- Framed gauge algebra bundle. -/
def gaugeAlgebraBundle : FramedVectorBundle X Y GaugeAlgebra := B.push SpinGaugeGroup.adGauge

@[simp] theorem bundle_rotationBundle : B.rotationBundle.bundle = B.bundle.rotationBundle := rfl
@[simp] theorem frame_rotationBundle (p : ℝ × Y) : B.rotationBundle.frame p
  = SpinGaugeGroup.rot (B.frame p) := rfl
@[simp] theorem bundle_gaugeAlgebraBundle : B.gaugeAlgebraBundle.bundle
  = B.bundle.gaugeAlgebraBundle := rfl

end FramedBundle

namespace BundleGluing

variable (b : BundleGluing L R X Y SpinGaugeGroup)

/-- Rotation bundle defined by `b.push SpinGaugeGroup.rot`. -/
def rotationBundle : BundleGluing L R X Y SO4 := b.push SpinGaugeGroup.rot
/-- Gauge algebra bundle defined by `b.push SpinGaugeGroup.adGauge`. -/
def gaugeAlgebraBundle : VectorBundleGluing L R X Y GaugeAlgebra := b.push SpinGaugeGroup.adGauge

@[simp] theorem left_rotationBundle : b.rotationBundle.left = b.left.rotationBundle := rfl
@[simp] theorem right_rotationBundle : b.rotationBundle.right = b.right.rotationBundle := rfl
@[simp] theorem whole_rotationBundle : b.rotationBundle.whole = b.whole.rotationBundle := rfl
@[simp] theorem left_gaugeAlgebraBundle : b.gaugeAlgebraBundle.left = b.left.gaugeAlgebraBundle
  := rfl
@[simp] theorem right_gaugeAlgebraBundle : b.gaugeAlgebraBundle.right
  = b.right.gaugeAlgebraBundle := rfl
@[simp] theorem whole_gaugeAlgebraBundle : b.gaugeAlgebraBundle.whole
  = b.whole.gaugeAlgebraBundle := rfl

end BundleGluing

end Yamabe.Manifolds

end

end

end ExoticFourSphere
