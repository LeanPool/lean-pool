/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FilterLimit.Space
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Configurations
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.IsolatedPoints

/-! At a discrete cloud point, slice regularity suffices. -/

namespace ExoticFourSphere

public section

namespace Yamabe.Uhlenbeck.Compactness
open Manifolds Monopole Filter Topology Set
open scoped Yamabe.NormedInstances


variable {I X : Type} [TopologicalSpace X] [Space X]
  {l : Filter I} {i : I} {x : X} {n : ℕ∞}
  {G : Type} [Group G] [TopologicalSpace G] [Space G]

local notation "F" => FilterLimit l × X

theorem goodAt_cloud {B : Bundle F G}
    (h : (B.pull (Prod.mk (.at i))).RegularAt n x) :
    B.RegularAt n (.at i, x) :=
  (Bundle.regularAt_iff_slice (FilterLimit.isOpen_at i)).mpr h

theorem ha_cloud {B C : Bundle F G} {k : F → G}
    (h : (B.pull (Prod.mk (.at i))).SmoothBundleMapAt (C.pull (Prod.mk (.at i))) n
      (k ∘ Prod.mk (.at i)) x) :
    B.SmoothBundleMapAt C n k (.at i, x) :=
  (Bundle.smoothBundleMapAt_iff_slice (FilterLimit.isOpen_at i)).mpr h

theorem va_cloud {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : VectorBundle F W} {y : F → W}
    (h : (B.pull (Prod.mk (.at i))).SmoothSectionAt n (y ∘ Prod.mk (.at i)) x) :
    B.SmoothSectionAt n y (.at i, x) :=
  (Bundle.smoothSectionAt_iff_slice (FilterLimit.isOpen_at i)).mpr h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]

theorem ca_cloud [LieGroup G]
    {B : Bundle F G} {A : Connection F G}
    (h : (B.pull (Prod.mk (.at i))).SmoothConnectionAt n (A ∘ Prod.mk (.at i)) x) :
    B.SmoothConnectionAt n A (.at i, x) :=
  (Bundle.smoothConnectionAt_iff_slice (FilterLimit.isOpen_at i)).mpr h

theorem xa_cloud {B : Bundle F SpinGaugeGroup} {z : Configuration F}
    (h : (B.pull (Prod.mk (.at i))).SmoothConfigAt n (z ∘ Prod.mk (.at i)) x) :
    B.SmoothConfigAt n z (.at i, x) :=
  ⟨ca_cloud h.A, va_cloud h.v⟩

end Yamabe.Uhlenbeck.Compactness

end

end ExoticFourSphere
