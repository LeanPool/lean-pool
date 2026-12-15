/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.Domain
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.MonopoleMap
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.LieGroup
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Pullback
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.EquationPullbackDef
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
public import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Pullback of the gauge equations

A smooth map with invertible tangent map identifies the domain bundle with a
pullback of the target bundle. Configurations, gauges and equation values
pull back in the opposite direction to the base map. This includes restriction
to a compact domain with boundary.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section


namespace Yamabe.Gauge
open Yamabe.Manifolds Yamabe.Sobolev Yamabe.Monopole
open scoped Yamabe.NormedInstances

/-- Restriction data between combined bundles. -/
@[ext] structure Restriction {X₁ X₂ : Type} (B₁ : Bundle X₁ SpinGaugeGroup) (B₂
  : Bundle X₂ SpinGaugeGroup) where
  /-- F of `Restriction`, of type `X₁ → X₂`. -/
  f : X₁ → X₂
  /-- U of `Restriction`, of type `X₁ → SpinGaugeGroup`. -/
  u : X₁ → SpinGaugeGroup

namespace Restriction

/-- Vertical defined by `⟨id, u⟩`. -/
def vertical {X : Type} (B₁ B₂ : Bundle X SpinGaugeGroup) (u : X → SpinGaugeGroup) :
    Restriction B₁ B₂ :=
  ⟨id, u⟩

/-- The value of `vertical B B 1`. -/
def id {X : Type} (B : Bundle X SpinGaugeGroup) : Restriction B B :=
  vertical B B 1

/-- Composition defined by `⟨s.f ∘ r.f, r.u * (s.u ∘ r.f)⟩`. -/
def comp {X₁ X₂ X₃ : Type}
    {B₁ : Bundle X₁ SpinGaugeGroup} {B₂ : Bundle X₂ SpinGaugeGroup} {B₃ : Bundle X₃ SpinGaugeGroup}
    (s : Restriction B₂ B₃) (r : Restriction B₁ B₂) : Restriction B₁ B₃ :=
  ⟨s.f ∘ r.f, r.u * (s.u ∘ r.f)⟩

section
sobModels X₁ E₁
sobModels X₂ E₂
variable {B₁ : Bundle X₁ SpinGaugeGroup} {B₂ : Bundle X₂ SpinGaugeGroup}

/-- Smooth full-rank restriction with bundle identification. -/
structure Regular (r : Restriction B₁ B₂) : Prop where
  sm : Smooth ⊤ r.f
  bij : ∀ p, Function.Bijective (diff r.f p)
  hsm : (B₂.pull r.f).SmoothBundleMap B₁ ⊤ r.u

/-- Equations match under restriction. -/
def Fits (r : Restriction B₁ B₂) (q₁ : Equation X₁) (q₂ : Equation X₂) : Prop :=
  q₁ = (q₂.pull r.f).frame (B₂.rotationBundle.pull r.f) B₁.rotationBundle (SpinGaugeGroup.rot ∘ r.u)

/-- Restrict Sobolev configurations. -/
def pullbackConfig (r : Restriction B₁ B₂) (m : ℕ) :
    ConfigurationSpace B₂ m →ᴬ[ℝ] ConfigurationSpace B₁ m :=
  @Classical.epsilon _ ⟨0⟩ fun F => ∀ x,
    configuration (F x) = (B₂.pull r.f).act B₁ r.u (Configuration.pull r.f (configuration x))

/-- Restrict Sobolev residuals. -/
def pullbackOutput (r : Restriction B₁ B₂) (m : ℕ) : OutputSpace B₂ m →L[ℝ] OutputSpace B₁ m :=
  @Classical.epsilon _ ⟨0⟩ fun F => ∀ y, (F y).val = Output.act r.u (y.val ∘ r.f)

end

sobDomain X₁
sobDomain X₂
variable [CompactSpace X₁] [CompactSpace X₂]
variable {B₁ : Bundle X₁ SpinGaugeGroup} {B₂ : Bundle X₂ SpinGaugeGroup}
variable [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular ⊤)]

/-- Restrict Sobolev gauges. -/
def pullbackGauge (r : Restriction B₁ B₂) (m : ℕ) [HighOrder m] :
    SobolevGaugeGroup B₂ m →G SobolevGaugeGroup B₁ m :=
  @Classical.epsilon _ ⟨1⟩ fun F => ∀ g, (F g).val = r.u * (g.val ∘ r.f) * r.u⁻¹

end Restriction
end Yamabe.Gauge

end

end ExoticFourSphere
