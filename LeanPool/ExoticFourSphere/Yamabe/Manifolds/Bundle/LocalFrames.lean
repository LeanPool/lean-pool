/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Space.Smoothness

/-!
# Principal bundles in local frames

A choice of reference element in each fiber identifies sections with
group-valued functions. These reference elements need not vary continuously.
The frame `σ = P.frame x` near `x` gives a fiber coordinate `(σ y)⁻¹ * a`
for the element `a` above `y`.

`P.Regular n` imposes normalization at the chart centers and compatibility
of the local frames to order `n`. In these coordinates, bundle maps act by
left multiplication.
-/

namespace ExoticFourSphere

@[expose] public section

open Filter Topology Set

namespace Yamabe.Manifolds

/-- Data for bundle consisting of `frame`. -/
@[ext] structure Bundle (X G : Type*) where
  /-- Frame of `Bundle`, of type `X → X → G`. -/
  frame : X → X → G

namespace Bundle

variable {X G H Y : Type*}

/-- Trivial bundle. -/
instance [One G] : One (Bundle X G) := ⟨⟨fun _ _ => 1⟩⟩

@[simp] theorem frame_one [One G] (x y : X) : (1 : Bundle X G).frame x y = 1 := rfl

/-- Strict pullback. -/
def pull (P : Bundle X G) (f : Y → X) : Bundle Y G :=
  ⟨fun x y => P.frame (f x) (f y)⟩

@[simp] theorem frame_pull (P : Bundle X G) (f : Y → X) (x y : Y) :
    (P.pull f).frame x y = P.frame (f x) (f y) := rfl

/-- Change of structure group (when ρ is a homomorphism). -/
def push (P : Bundle X G) (ρ : G → H) : Bundle X H :=
  ⟨fun x y => ρ (P.frame x y)⟩

@[simp] theorem frame_push (P : Bundle X G) (ρ : G → H) (x y : X) :
    (P.push ρ).frame x y = ρ (P.frame x y) := rfl

/-- Product bundle, same base X. -/
def prod (P : Bundle X G) (Q : Bundle X H) : Bundle X (G × H) :=
  ⟨fun x y => (P.frame x y, Q.frame x y)⟩

@[simp] theorem frame_prod (P : Bundle X G) (Q : Bundle X H) (x y : X) :
    (P.prod Q).frame x y = (P.frame x y, Q.frame x y) := rfl

/-- Arbitrary fiber-wise equivariant bijection, transporting the frame choice. -/
def rebase [Group G] (P : Bundle X G) (g : X → G) : Bundle X G :=
  ⟨fun x y => g y * P.frame x y * (g x)⁻¹⟩

@[simp] theorem frame_rebase [Group G] (P : Bundle X G) (g : X → G) (x y : X) :
    (P.rebase g).frame x y = g y * P.frame x y * (g x)⁻¹ := rfl

variable [Group G]
variable [TopologicalSpace X] [Space X] [TopologicalSpace G] [Space G]

/-- Local regularity of frame. -/
def SmoothFrameWithin (P : Bundle X G) (n : ℕ∞) (f : X → G) (s : Set X) (x : X) : Prop :=
  SmoothWithin n (fun y => (P.frame x y)⁻¹ * f y) s x

/-- The smooth frame at condition `P.SmoothFrameWithin n f univ x`. -/
def SmoothFrameAt (P : Bundle X G) (n : ℕ∞) (f : X → G) (x : X) : Prop :=
  P.SmoothFrameWithin n f univ x

/-- The smooth frame on condition `∀ x ∈ s, P.SmoothFrameWithin n f s x`. -/
def SmoothFrameOn (P : Bundle X G) (n : ℕ∞) (f : X → G) (s : Set X) : Prop :=
  ∀ x ∈ s, P.SmoothFrameWithin n f s x

/-- The smooth frame condition `∀ x, P.SmoothFrameAt n f x`. -/
def SmoothFrame (P : Bundle X G) (n : ℕ∞) (f : X → G) : Prop :=
  ∀ x, P.SmoothFrameAt n f x

/-- Local regularity of a bundle homomorphism P→Q. It acts by left multiplication by g. -/
def SmoothBundleMapWithin (P Q : Bundle X G) (n : ℕ∞) (g : X → G) (s : Set X) (x : X) : Prop :=
  SmoothWithin n (fun y => (Q.frame x y)⁻¹ * g y * P.frame x y) s x

/-- The smooth bundle map at condition `P.SmoothBundleMapWithin Q n g univ x`. -/
def SmoothBundleMapAt (P Q : Bundle X G) (n : ℕ∞) (g : X → G) (x : X) : Prop :=
  P.SmoothBundleMapWithin Q n g univ x

/-- The smooth bundle map on condition `∀ x ∈ s, P.SmoothBundleMapWithin Q n g s x`. -/
def SmoothBundleMapOn (P Q : Bundle X G) (n : ℕ∞) (g : X → G) (s : Set X) : Prop :=
  ∀ x ∈ s, P.SmoothBundleMapWithin Q n g s x

/-- The smooth bundle map condition `∀ x, P.SmoothBundleMapAt Q n g x`. -/
def SmoothBundleMap (P Q : Bundle X G) (n : ℕ∞) (g : X → G) : Prop :=
  ∀ x, P.SmoothBundleMapAt Q n g x

/-- The germ at x (within s) of a C^n principal bundle. Says that y's
nearby have normalized frame at y and that the x-based frame satisfies
`SmoothFrameWithin` at y. At x itself we just need normalization, since `SmoothFrameWithin` of
`P.frame x` at x is automatic. -/
def RegularWithin (P : Bundle X G) (n : ℕ∞) (s : Set X) (x : X) : Prop :=
  P.frame x x = 1 ∧
  ∀ᶠ y in 𝓝[s] x, P.frame y y = 1 ∧ P.SmoothFrameWithin n (P.frame x) (insert x s) y

/-- The regular at condition `P.RegularWithin n univ x`. -/
def RegularAt (P : Bundle X G) (n : ℕ∞) (x : X) : Prop :=
  P.RegularWithin n univ x

/-- The regular on condition `∀ x ∈ s, P.RegularWithin n s x`. -/
def RegularOn (P : Bundle X G) (n : ℕ∞) (s : Set X) : Prop :=
  ∀ x ∈ s, P.RegularWithin n s x

/-- The regular condition `∀ x, P.RegularAt n x`. -/
def Regular (P : Bundle X G) (n : ℕ∞) : Prop :=
  ∀ x, P.RegularAt n x

end Bundle

end Yamabe.Manifolds

end

end ExoticFourSphere
