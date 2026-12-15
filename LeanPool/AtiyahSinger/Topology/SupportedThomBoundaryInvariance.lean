/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportedThomRepresentative

/-!
# Boundary invariance of the supported Thom class

A commuting boundary square identifies the supported Thom representatives of the two triples.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (hinner : Continuous (fun z : TotalSpace Unit (E ×ᵇ E) ↦ inner ℂ z.snd.1 z.snd.2))
  (a : SupportBundleTriple X)

local notation "Even" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0
local notation "Odd" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1
local notation "Source" => fun x : X ↦
  (a.source.Fiber x ⊗[ℂ] Even x) × (a.target.Fiber x ⊗[ℂ] Odd x)
local notation "Target" => fun x : X ↦
  (a.target.Fiber x ⊗[ℂ] Even x) × (a.source.Fiber x ⊗[ℂ] Odd x)
local notation "PullSource" => (π Unit E) *ᵖ Source
local notation "PullTarget" => (π Unit E) *ᵖ Target

-- Compare the original reciprocal tensor blocks under both specified bundle isomorphisms.
/-- The two prescribed bundle isomorphisms intertwine the same reciprocal tensor blocks. -/
private theorem supportedThomProductClass_eq_of_intertwining
    (b : SupportBundleTriple X) (c₀ : { c : C(X, I) × Set X × Set X //
      IsOpen c.2.1 ∧ a.datum.control ⊆ c.2.1 ∧
      (∀ x ∈ c.2.1, c.1 x = 0) ∧ IsCompact c.2.2 ∧ ∀ x ∉ c.2.2, c.1 x = 1 })
    (c₁ : { c : C(X, I) × Set X × Set X //
      IsOpen c.2.1 ∧ b.datum.control ⊆ c.2.1 ∧
      (∀ x ∈ c.2.1, c.1 x = 0) ∧ IsCompact c.2.2 ∧ ∀ x ∉ c.2.2, c.1 x = 1 })
    (u : Iso a.source.Fiber b.source.Fiber) (v : Iso a.target.Fiber b.target.Fiber)
    (hD : ∀ x w, v.linearEquiv x (a.datum.cutoffLinearMap c₀.val.1 x w) =
      b.datum.cutoffLinearMap c₁.val.1 x (u.linearEquiv x w))
    (hD' : ∀ x w, u.linearEquiv x (a.datum.inverse.cutoffLinearMap c₀.val.1 x w) =
      b.datum.inverse.cutoffLinearMap c₁.val.1 x (v.linearEquiv x w)) :
    supportedThomProductClass E hinner a c₀.val.1 c₀.val.2.1
      c₀.property.1 c₀.property.2.1 c₀.property.2.2.1
      c₀.val.2.2 c₀.property.2.2.2.1 c₀.property.2.2.2.2 =
    supportedThomProductClass E hinner b c₁.val.1 c₁.val.2.1
      c₁.property.1 c₁.property.2.1 c₁.property.2.2.1
      c₁.val.2.2 c₁.property.2.2.2.1 c₁.property.2.2.2.2 := by
  have thom_square {A₀ : Type _} {A₁ : Type _} {B₀ : Type _} {B₁ : Type _} {W : Type _}
      [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
      [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W]
      (d : A₀ →ₗ[ℂ] A₁) (d' : A₁ →ₗ[ℂ] A₀)
      (e : B₀ →ₗ[ℂ] B₁) (e' : B₁ →ₗ[ℂ] B₀)
      (u : A₀ →ₗ[ℂ] B₀) (v : A₁ →ₗ[ℂ] B₁) (w : W)
      (h : ∀ x, v (d x) = e (u x)) (h' : ∀ x, u (d' x) = e' (v x)) :
      ((TensorProduct.map v LinearMap.id).prodMap (TensorProduct.map u LinearMap.id)).comp
          (thomTensorSymbol d d' w) =
        (thomTensorSymbol e e' w).comp
          ((TensorProduct.map u LinearMap.id).prodMap (TensorProduct.map v LinearMap.id)) := by
    as_aux_lemma =>
      apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
        intro a b <;> apply Prod.ext <;> simp [thomTensorSymbol, h, h']
  classical
  let Z := TotalSpace Unit E
  let p : C(Z, X) := ⟨π Unit E, continuous_proj⟩
  let S := fun x : X ↦
    (b.source.Fiber x ⊗[ℂ] Even x) × (b.target.Fiber x ⊗[ℂ] Odd x)
  let T := fun x : X ↦
    (b.target.Fiber x ⊗[ℂ] Even x) × (b.source.Fiber x ⊗[ℂ] Odd x)
  let : IsFiniteRank PullSource := isFiniteRank_pullback (E := Source) p
  let : IsFiniteRank PullTarget := isFiniteRank_pullback (E := Target) p
  let : IsFiniteRank (p *ᵖ S) := isFiniteRank_pullback (E := S) p
  let : IsFiniteRank (p *ᵖ T) := isFiniteRank_pullback (E := T) p
  let representative₀ :=
    supportedThomTripleData E hinner a c₀.val.1 c₀.val.2.1
      c₀.property.1 c₀.property.2.1 c₀.property.2.2.1
      c₀.val.2.2 c₀.property.2.2.2.1 c₀.property.2.2.2.2
  let representative₁ :=
    supportedThomTripleData E hinner b c₁.val.1 c₁.val.2.1
      c₁.property.1 c₁.property.2.1 c₁.property.2.2.1
      c₁.val.2.2 c₁.property.2.2.2.1 c₁.property.2.2.2.2
  let U : Iso PullSource (p *ᵖ S) :=
    ((u.tensor (Iso.refl Even)).sum (v.tensor (Iso.refl Odd))).pullback p
  let V : Iso PullTarget (p *ᵖ T) :=
    ((v.tensor (Iso.refl Even)).sum (u.tensor (Iso.refl Odd))).pullback p
  have hu (z : Z) (w : PullSource z) :
      U.linearEquiv z w =
        ((TensorProduct.map (u.linearEquiv z.proj).toLinearMap LinearMap.id).prodMap
          (TensorProduct.map (v.linearEquiv z.proj).toLinearMap LinearMap.id)) w := rfl
  have hv (z : Z) (w : PullTarget z) :
      V.linearEquiv z w =
        ((TensorProduct.map (v.linearEquiv z.proj).toLinearMap LinearMap.id).prodMap
          (TensorProduct.map (u.linearEquiv z.proj).toLinearMap LinearMap.id)) w := rfl
  change representative₀.val.compactSupportClass = representative₁.val.compactSupportClass
  clear_value representative₀ representative₁ U V
  obtain ⟨A₀, _, hboundary₀⟩ := representative₀
  obtain ⟨A₁, _, hboundary₁⟩ := representative₁
  let K := A₀.control ∪ A₁.control
  have hK : IsCompact K := A₀.isCompact_control.union A₁.isCompact_control
  refine A₀.compactSupportClass_eq_of_boundary_restrictions A₁ U V K hK
    Set.subset_union_left Set.subset_union_right ?_
  intro z w
  have hsquare := thom_square
    (a.datum.cutoffLinearMap c₀.val.1 z.val.proj)
    (a.datum.inverse.cutoffLinearMap c₀.val.1 z.val.proj)
    (b.datum.cutoffLinearMap c₁.val.1 z.val.proj)
    (b.datum.inverse.cutoffLinearMap c₁.val.1 z.val.proj)
    (u.linearEquiv z.val.proj).toLinearMap (v.linearEquiv z.val.proj).toLinearMap
    z.val.snd (hD z.val.proj) (hD' z.val.proj)
  let z₀ : (A₀.controlᶜ : Set Z) := ⟨z.val, fun hz ↦ z.property (Set.subset_union_left hz)⟩
  let z₁ : (A₁.controlᶜ : Set Z) := ⟨z.val, fun hz ↦ z.property (Set.subset_union_right hz)⟩
  have hleft := (hv z.val _).trans (congrArg _ (hboundary₀ z₀ w))
  have hright := (congrArg (A₁.boundary.linearEquiv z₁) (hu z.val w)).trans (hboundary₁ z₁ _)
  refine Eq.trans hleft ?_
  refine Eq.trans (LinearMap.congr_fun hsquare w) ?_
  exact hright.symm

omit a in
/-- A common cutoff carries an actual boundary isomorphism to the same Thom class. -/
theorem supportedThomProductClass_eq_of_isomorphic
    (a : SupportBundleTriple X)
    (b : SupportBundleTriple X)
    (K : Set X) (hK : IsCompact K) (ha : a.datum.control ⊆ K)
    (hb : b.datum.control ⊆ K)
    (u : Iso a.source.Fiber b.source.Fiber) (v : Iso a.target.Fiber b.target.Fiber)
    (hs : ∀ (x : (Kᶜ : Set X)) (w : a.source.Fiber x),
      v.linearEquiv x ((a.datum.enlarge K hK ha).boundary.linearEquiv x w) =
        (b.datum.enlarge K hK hb).boundary.linearEquiv x (u.linearEquiv x w))
    (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (hKU : K ⊆ U)
    (hzero : ∀ x ∈ U, ρ x = 0) (L : Set X) (hL : IsCompact L)
    (hone : ∀ x ∉ L, ρ x = 1) :
    supportedThomProductClass E hinner a ρ U hU (ha.trans hKU) hzero L hL hone =
      supportedThomProductClass E hinner b ρ U hU (hb.trans hKU) hzero L hL hone := by
  obtain ⟨hforward, hinverse⟩ := cutoffSquare a b K hK ha hb u v hs ρ
    (fun x hx ↦ hzero x (hKU hx))
  exact supportedThomProductClass_eq_of_intertwining E hinner a b
    ⟨(ρ, U, L), hU, ha.trans hKU, hzero, hL, hone⟩
    ⟨(ρ, U, L), hU, hb.trans hKU, hzero, hL, hone⟩ u v hforward hinverse

-- Identify the original direct-sum tensor symbol with the sum of its two support classes.

end AtiyahSinger.ComplexBundle
