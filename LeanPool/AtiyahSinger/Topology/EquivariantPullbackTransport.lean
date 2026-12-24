/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.EquivariantBundlePullback

/-!
# Equivariance of the canonical pullback composition comparison

Public module ID: M1801.

The original vector-preserving comparison between iterated and composite
pullbacks intertwines the actual transported actions. Its proof keeps the
moving-base equalities by lifting both sides into the original total space.
This supplies the endpoint comparisons in equivariant bundle homotopy
invariance and the zero-section/projection comparisons for cotangent bundles.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle

section EquivariantIsomorphisms

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {E F : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
  {σ : EquivariantStructure G E} {τ : EquivariantStructure G F} {e : Iso E F}

/-- The inverse of an equivariant bundle isomorphism intertwines the reversed actions. -/
theorem Iso.IsEquivariant.symm (he : e.IsEquivariant σ τ) : e.symm.IsEquivariant τ σ := by
  intro g x v
  apply (e.linearEquiv (g • x)).injective
  change e.linearEquiv (g • x) ((e.linearEquiv (g • x)).symm (τ.linearMap g x v)) =
    e.linearEquiv (g • x) (σ.linearMap g x ((e.linearEquiv x).symm v))
  exact ((e.linearEquiv (g • x)).apply_symm_apply _).trans
    (((he g x ((e.linearEquiv x).symm v)).trans
      (congrArg (τ.linearMap g x) ((e.linearEquiv x).apply_symm_apply v))).symm)

/-- Composing two bundle isomorphisms intertwines the original endpoint actions. -/
theorem Iso.IsEquivariant.trans {K : X → Type*} [∀ x, AddCommGroup (K x)]
    [∀ x, Module ℂ (K x)] [TopologicalSpace (TotalSpace Unit K)]
    {υ : EquivariantStructure G K} {f : Iso F K}
    (he : e.IsEquivariant σ τ) (hf : f.IsEquivariant τ υ) :
    (e.trans f).IsEquivariant σ υ := by
  intro g x v
  exact (congrArg (f.linearEquiv (g • x)) (he g x v)).trans (hf g x (e.linearEquiv x v))

end EquivariantIsomorphisms

variable {G X Y Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  {E : Y → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
  [TopologicalSpace (TotalSpace Unit E)]

/-- Lifting a pulled action into the original total space retains the exact original action. -/
theorem EquivariantStructure.pullback_lift_action (ρ : EquivariantStructure G E)
    (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (g : G) (x : X) (v : E (f x)) :
    (⟨f (g • x), (ρ.pullback f hf).linearMap g x v⟩ : TotalSpace Unit E) =
      ⟨g • f x, ρ.linearMap g (f x) v⟩ := by
  have hcast (a b : Y) (hab : a = b) (L : E (f x) →ₗ[ℂ] E b) :
      (⟨a, (Eq.mpr (congrArg (fun y ↦ E (f x) →ₗ[ℂ] E y) hab) L) v⟩ :
        TotalSpace Unit E) = ⟨b, L v⟩ := by
    subst b
    rfl
  exact hcast (f (g • x)) (g • f x) (hf g x) (ρ.linearMap g (f x))

-- Keep the definitionally identical native pullback fibers visible during transport.
/-- The specified iterated-pullback comparison intertwines the transported original actions. -/
theorem EquivariantStructure.pullbackCompIso_isEquivariant (ρ : EquivariantStructure G E)
    (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (p : C(Z, X)) (hp : ∀ (g : G) (z : Z), p (g • z) = g • p z) :
    (pullbackCompIso (E := E) f p).IsEquivariant ((ρ.pullback f hf).pullback p hp)
      (ρ.pullback (f.comp p) (fun g z ↦ (congrArg f (hp g z)).trans (hf g (p z)))) := by
  intro g z v
  change (pullbackCompIso (E := E) f p).linearEquiv (g • z)
    (((ρ.pullback f hf).pullback p hp).linearMap g z v) =
      (ρ.pullback (f.comp p) _).linearMap g z
        ((pullbackCompIso (E := E) f p).linearEquiv z v)
  rw [pullbackCompIso_apply (E := E) f p (g • z)
    (((ρ.pullback f hf).pullback p hp).linearMap g z v), pullbackCompIso_apply (E := E) f p z v]
  apply TotalSpace.mk_injective (F := Unit) (f (p (g • z)))
  have h₁ := (ρ.pullback f hf).pullback_lift_action p hp g z v
  have h₂ := congrArg (Pullback.lift (E := E) (f : X → Y)) h₁
  change (⟨f (p (g • z)), ((ρ.pullback f hf).pullback p hp).linearMap g z v⟩ :
      TotalSpace Unit E) = ⟨f (g • p z), (ρ.pullback f hf).linearMap g (p z) v⟩ at h₂
  exact h₂.trans ((ρ.pullback_lift_action f hf g (p z) v).trans
    (ρ.pullback_lift_action (f.comp p) _ g z v).symm)

/-- An equivariant isomorphism composed with pullback reassociation retains its fiber map. -/
theorem exists_pullbackCompEquivariantIso
    {F : Y → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
    [TopologicalSpace (TotalSpace Unit F)] {ρ : EquivariantStructure G E}
    {τ : EquivariantStructure G F} (e : Iso E F) (he : e.IsEquivariant ρ τ)
    (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (p : C(Z, X)) (hp : ∀ (g : G) (z : Z), p (g • z) = g • p z) :
    let h := fun g z ↦ (congrArg f (hp g z)).trans (hf g (p z))
    ∃ d : Iso (p *ᵖ (f *ᵖ E)) ((f.comp p) *ᵖ F),
      d.IsEquivariant ((ρ.pullback f hf).pullback p hp) (τ.pullback (f.comp p) h) ∧
      ∀ z v, d.linearEquiv z v = e.linearEquiv (f (p z)) v := by
  intro h
  let d := (pullbackCompIso (E := E) f p).trans (e.pullback (f.comp p))
  exact ⟨d, (ρ.pullbackCompIso_isEquivariant f hf p hp).trans
    ((ρ.pullback_maps τ (f.comp p) h).2 e he),
    fun z v ↦ congrArg (e.linearEquiv (f (p z))) (pullbackCompIso_apply (E := E) f p z v)⟩

end AtiyahSinger.ComplexBundle
