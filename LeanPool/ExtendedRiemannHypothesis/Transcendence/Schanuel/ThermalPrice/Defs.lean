/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Flat.Profile

/-! # Thermal price definitions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Matrix

section
variable {X Y : Type}

open scoped Classical in
/-- Euclidean length -/
def eu [Fintype X] (x : X → ℂ) : ℝ := ‖WithLp.toLp 2 x‖

open scoped Classical in
/-- Read matrix as (output × input) coefficient tensor -/
def vec {R : Type*} (M : Matrix X Y R) (p : X × Y) := M p.1 p.2

open scoped Classical in
/-- Operator norm bound (valid irrespective of matrix norm scopes) -/
def Op [Fintype X] [Fintype Y] (M : Matrix X Y ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ u : Y → ℂ, eu (M *ᵥ u) ≤ b * eu u

end

open scoped Classical in
/-- Nonnegative tensor evaluation satisfying the thermal-price laws at temperature t. -/
structure Thermal (t : ℝ) where
  tpos : 0 < t
  /-- Evaluation of a coefficient tensor equipped with its layout. -/
  ρ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ ρ L x
  pos {X} [Finite X] [Nonempty X] (L : Layout Plane X) {x} : x ≠ 0 → 0 < ρ L x
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  smul {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) (c : ℂ) :
    ρ L (c • x) = ‖c‖ ^ t * ρ L x
  continuous {X} [Finite X] [Nonempty X] (L : Layout Plane X) : Continuous (ρ L)
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    ρ (Layout.pi L) (tpi x) = ∏ i, ρ (L i) (x i)
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hop : Op M b) (y) :
    ρ LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * ρ LY y
  sum {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s) (x : I → X → ℂ) :
    ρ L (∑ i, x i) ^ (width s + t)⁻¹ ≤ ∑ i, ρ L (x i) ^ (width s + t)⁻¹
  direct {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] {x : I → X → ℂ} (hx : Profile.Block s L x) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) :
    ρ L (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, ρ L (x i) ^ (width s + t/2)⁻¹

variable {t : ℝ}

open scoped Classical in
/-- Address a price coordinate. -/
structure Coord where
  /-- Finite index type of the tensor being evaluated. -/
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  /-- Layout recording the sites attached to the tensor indices. -/
  layout : Layout Plane X
  /-- Complex coefficient function of the tensor being evaluated. -/
  val : X → ℂ

attribute [instance] Coord.fin Coord.ne

open scoped Classical in
/-- Evaluate the coordinate with the specified thermal price. -/
def Thermal.eval (P : Thermal t) (c : Coord) : ℝ := P.ρ c.layout c.val

open scoped Classical in
instance : TopologicalSpace (Thermal t) :=
  TopologicalSpace.induced Thermal.eval inferInstance

open scoped Classical in
/-- Log nat, default 0 -/
def Thermal.log (P : Thermal t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → ℂ) := Real.log (P.ρ L x)

open scoped Classical in
/-- Thermal upper bounds relative to a profile `v`, an embedding `σ`,
and a subfield `K`. Only the values of σ on K matter. -/
structure ProfileBound (P : Thermal t) (v : Profile) (σ : ℂ → ℂ) (K : Subfield ℂ) : Prop where
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X) {x : X → ℂ} (hx : ∀ i, x i ∈ K) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * eu (σ ∘ x) ^ t
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (LX : Layout Plane X) (LY : Layout Plane Y)
    {M : Matrix X Y ℂ} (h : ∀ i j, M i j ∈ K)
    {b : ℝ} (hop : Op (M.map σ) b) (y : Y → ℂ) :
    P.ρ LX (M.map σ *ᵥ y) ≤ v.ρ (LX.prod LY) (vec M) * b ^ t * P.ρ LY y

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
