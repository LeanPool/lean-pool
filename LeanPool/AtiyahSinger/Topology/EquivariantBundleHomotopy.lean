/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.BundleHomotopyType
public import LeanPool.AtiyahSinger.Topology.EquivariantBundlePullback
public import LeanPool.AtiyahSinger.Topology.EquivariantCylinder
public import LeanPool.AtiyahSinger.Topology.EquivariantPullbackTransport

/-!
# Equivariant homotopy invariance of actual bundle pullbacks

Public module ID: M1766.

An actual equivariant homotopy induces an equivariant isomorphism between
the two endpoint pullbacks of the original locally finite-rank bundle.
The source is paracompact Hausdorff and may be noncompact. The acting group
is compact Hausdorff; its action fixes the interval coordinate. No smooth
structure, global rank bound or properness of the homotopy is required.

Karoubi I.9.31(f,g), printed p.50, states the compact-group equivariant
cylinder result with compact base. The paracompact extension uses the
numerable assembly of Hatcher, Vector Bundles and K-Theory, Theorem 1.6
and Proposition 1.7, pp.20--21, together with near-identity equivariant
transport. The combined noncompact equivariant generality is an explicit
project supplement. Neither ordinary
forgetting nor averaging an arbitrary isomorphism supplies this result.

The theorem is a prerequisite for reducing bundles on a vector-bundle
total space to pullbacks from the zero section. Such a contraction need
not be proper and is not being used as a compact-support K pullback.
The proof uses identity-normalized Haar transport and positive invariant
local time steps, followed by the original vector-preserving endpoint comparisons.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped unitInterval

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [hGC : CompactSpace G] [hGT : T2Space G]
  [TopologicalSpace X] [hXT : T2Space X] [hXP : ParacompactSpace X]
  [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {E : Y → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
  [TopologicalSpace (TotalSpace Unit E)] [hE : IsFiniteRank E]

include hGC hGT hXT hXP hE

-- Endpoint comparisons keep the native definitionally identical pullback fibers visible.
/-- Equivariantly homotopic maps induce equivariantly isomorphic original pullback bundles. -/
theorem EquivariantStructure.exists_pullback_iso_of_homotopy
    (ρ : EquivariantStructure G E) (f₀ f₁ : C(X, Y))
    (hf₀ : ∀ (g : G) (x : X), f₀ (g • x) = g • f₀ x)
    (hf₁ : ∀ (g : G) (x : X), f₁ (g • x) = g • f₁ x)
    (H : ContinuousMap.Homotopy f₀ f₁)
    (hH : ∀ (t : unitInterval) (g : G) (x : X), H (t, g • x) = g • H (t, x)) :
    ∃ e : Iso ((f₀ : X → Y) *ᵖ E) ((f₁ : X → Y) *ᵖ E),
      e.IsEquivariant (ρ.pullback f₀ hf₀) (ρ.pullback f₁ hf₁) := by
  classical
  -- The original homotopy pulls the given action to a cylinder whose time
  -- coordinate is fixed by the group. This is a bundle pullback, with no properness requirement.
  let : MulAction G (X × unitInterval) := {
    smul g z := (g • z.1, z.2)
    one_smul z := Prod.ext (one_smul G z.1) rfl
    mul_smul g h z := Prod.ext (mul_smul g h z.1) rfl }
  let : ContinuousSMul G (X × unitInterval) :=
    ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)⟩
  let c : C(X × unitInterval, Y) :=
    ⟨fun z ↦ H (z.2, z.1), H.continuous.comp continuous_swap⟩
  have hc (g : G) (z : X × unitInterval) : c (g • z) = g • c z := hH z.2 g z.1
  let p₀ : C(X, X × unitInterval) :=
    ⟨fun x ↦ (x, 0), continuous_id.prodMk continuous_const⟩
  let p₁ : C(X, X × unitInterval) :=
    ⟨fun x ↦ (x, 1), continuous_id.prodMk continuous_const⟩
  have hp₀ (g : G) (x : X) : p₀ (g • x) = g • p₀ x := rfl
  have hp₁ (g : G) (x : X) : p₁ (g • x) = g • p₁ x := rfl
  let := isFiniteRank_pullback (E := E) c
  obtain ⟨i, hi⟩ := (ρ.pullback c hc).exists_equivariant_endpoint_iso
    (E := (c : X × unitInterval → Y) *ᵖ E) (fun _ _ _ ↦ rfl)
  have h₀ : c.comp p₀ = f₀ := by
    apply ContinuousMap.ext
    intro x
    exact H.apply_zero x
  have h₁ : c.comp p₁ = f₁ := by
    apply ContinuousMap.ext
    intro x
    exact H.apply_one x
  -- The comparison isomorphisms preserve actual vectors and intertwine the
  -- iterated pulled actions. Endpoint equalities change only their base labels.
  let e₀ := pullbackCompIso (E := E) c p₀
  let e₁ := pullbackCompIso (E := E) c p₁
  revert hf₀ hf₁
  rw [← h₀, ← h₁]
  intro hf₀ hf₁
  let σ₀ := (ρ.pullback c hc).pullback p₀ hp₀
  let σ₁ := (ρ.pullback c hc).pullback p₁ hp₁
  let τ₀ := ρ.pullback (c.comp p₀) hf₀
  let τ₁ := ρ.pullback (c.comp p₁) hf₁
  have he₀ : e₀.IsEquivariant σ₀ τ₀ := ρ.pullbackCompIso_isEquivariant c hc p₀ hp₀
  have he₁ : e₁.IsEquivariant σ₁ τ₁ := ρ.pullbackCompIso_isEquivariant c hc p₁ hp₁
  refine ⟨e₀.symm.trans (i.trans e₁), ?_⟩
  intro g x v
  let u := (e₀.linearEquiv x).symm v
  have hu : e₀.linearEquiv x u = v := (e₀.linearEquiv x).apply_symm_apply v
  have hinv : (e₀.linearEquiv (g • x)).symm (τ₀.linearMap g x v) =
      σ₀.linearMap g x u := by
    apply (e₀.linearEquiv (g • x)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (τ₀.linearMap g x) hu).symm.trans (he₀ g x u).symm
  change e₁.linearEquiv (g • x) (i.linearEquiv (g • x)
      ((e₀.linearEquiv (g • x)).symm (τ₀.linearMap g x v))) =
    τ₁.linearMap g x (e₁.linearEquiv x (i.linearEquiv x u))
  have hcompatible : i.linearEquiv (g • x) (σ₀.linearMap g x u) =
      σ₁.linearMap g x (i.linearEquiv x u) := hi g x u
  rw [hinv, hcompatible]
  exact he₁ g x (i.linearEquiv x u)

end AtiyahSinger.ComplexBundle
