/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.BundleLinearEquivCharts
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.LocalFrames

/-!
# Bundle: Vector Bundle
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Yamabe.Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Abbreviation for `Bundle X (E ≃L[ℝ] E)`. -/
abbrev VectorBundle (X E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Bundle X (E ≃L[ℝ] E)

namespace Bundle

variable {X : Type*}

/-- The hom continuous linear map of type `VectorBundle X (E →L[ℝ] F)`. -/
def hom (P : VectorBundle X E) (Q : VectorBundle X F) : VectorBundle X (E →L[ℝ] F) :=
  ⟨fun x y => (P.frame x y).arrowCongr (Q.frame x y)⟩

@[simp] theorem frame_hom (P : VectorBundle X E) (Q : VectorBundle X F) (x y : X) :
    (P.hom Q).frame x y = (P.frame x y).arrowCongr (Q.frame x y) := rfl

/-- Abbreviation for `P.hom 1`. -/
abbrev dual (P : VectorBundle X E) : VectorBundle X (E →L[ℝ] ℝ) := P.hom 1

/-- The direct sum of the two vector bundles, with product frames. -/
def sum (P : VectorBundle X E) (Q : VectorBundle X F) : VectorBundle X (E × F) :=
  ⟨fun x y => (P.frame x y).prodCongr (Q.frame x y)⟩

@[simp] theorem frame_sum (P : VectorBundle X E) (Q : VectorBundle X F) (x y : X) :
    (P.sum Q).frame x y = (P.frame x y).prodCongr (Q.frame x y) := rfl

variable [TopologicalSpace X] [Space X]

/--
The smooth section within condition `SmoothWithin n (fun y => (P.frame x y).symm (f y)) s x`.
-/
def SmoothSectionWithin (P : VectorBundle X E) (n : ℕ∞) (f : X → E) (s : Set X) (x : X) : Prop :=
  SmoothWithin n (fun y => (P.frame x y).symm (f y)) s x

/-- The smooth section at condition `P.SmoothSectionWithin n f univ x`. -/
def SmoothSectionAt (P : VectorBundle X E) (n : ℕ∞) (f : X → E) (x : X) : Prop :=
    P.SmoothSectionWithin n f univ x

/-- The smooth section on condition `∀ x ∈ s, P.SmoothSectionWithin n f s x`. -/
def SmoothSectionOn (P : VectorBundle X E) (n : ℕ∞) (f : X → E) (s : Set X) : Prop :=
    ∀ x ∈ s, P.SmoothSectionWithin n f s x

/-- The condition `∀ x, P.SmoothSectionAt n f x`. -/
def SmoothSection (P : VectorBundle X E) (n : ℕ∞) (f : X → E) : Prop := ∀ x, P.SmoothSectionAt n f x

attribute [jet_goal f] SmoothSectionWithin
attribute [jet_abbrev] SmoothSectionAt SmoothSectionOn SmoothSection

end Bundle
end Yamabe.Manifolds

end

end

end ExoticFourSphere
