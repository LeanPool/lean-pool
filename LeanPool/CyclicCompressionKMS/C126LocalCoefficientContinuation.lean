/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Order.WellFounded

/-!
# Finite-dimensional local matrix-coefficient continuation

A coefficient of a finite-dimensional group representation that vanishes on an
identity neighborhood vanishes on the identity component. The representation
need not be continuous: the proof uses finite-dimensional stabilization of the
local orbit span and an open algebraic stabilizer subgroup.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace C126

private def localOrbitSpan {K G V : Type*} [DivisionRing K] [Group G]
    [AddCommGroup V] [Module K V] (U : G →* Module.End K V) (v : V)
    (N : Set G) : Submodule K V :=
  Submodule.span K ((fun g : G => U g v) '' N)

/-- A finite-dimensional representation coefficient which vanishes near the
identity vanishes throughout the identity component. No continuity assumption
on the representation, the coefficient map, or the vector spaces is needed. -/
theorem coefficient_eq_zero_on_identityComponent
    {K G V W : Type*} [DivisionRing K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (U : G →* Module.End K V) (v : V) (L : V →ₗ[K] W)
    (hlocal : ∀ᶠ g in 𝓝 (1 : G), L (U g v) = 0) :
    ∀ g ∈ connectedComponent (1 : G), L (U g v) = 0 := by
  classical
  let A : Set G := {g | L (U g v) = 0}
  have hA : A ∈ 𝓝 (1 : G) := hlocal
  let Neighborhood := {N : Set G // N ∈ 𝓝 (1 : G) ∧ N ⊆ A}
  let : Nonempty Neighborhood := ⟨⟨A, hA, Set.Subset.rfl⟩⟩
  let d : Neighborhood → ℕ := fun N => Module.finrank K (localOrbitSpan U v N.val)
  let N : Neighborhood := Function.argmin d
  let S : Submodule K V := localOrbitSpan U v N.val
  obtain ⟨M, hM, _hMclosed, hMinv, hMM⟩ :=
    exists_closed_nhds_one_inv_eq_mul_subset N.property.1
  have h1M : (1 : G) ∈ M := mem_of_mem_nhds hM
  have hMN : M ⊆ N.val := by
    intro m hm
    exact hMM ⟨m, hm, 1, h1M, by simp⟩
  let M' : Neighborhood := ⟨M, hM, hMN.trans N.property.2⟩
  have hMS : localOrbitSpan U v M = S := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_mono (Set.image_mono hMN)
    · exact Function.argmin_le d M'
  have hstable : ∀ m ∈ M, ∀ w ∈ S, U m w ∈ S := by
    intro m hm w hw
    have hle : localOrbitSpan U v M ≤ S.comap (U m) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, hn, rfl⟩
      change U m (U n v) ∈ S
      have hmn : m * n ∈ N.val := hMM ⟨m, hm, n, hn, rfl⟩
      have hv : U (m * n) v ∈ S := Submodule.subset_span ⟨m * n, hmn, rfl⟩
      simpa only [map_mul, mul_apply_eq_comp] using hv
    exact hle (hMS.symm ▸ hw)
  let H : Subgroup G :=
    { carrier := {g | ∀ w ∈ S, U g w ∈ S ∧ U g⁻¹ w ∈ S}
      one_mem' := by
        intro w hw
        simpa using And.intro hw hw
      mul_mem' := by
        intro a b ha hb w hw
        constructor
        · simpa only [map_mul, mul_apply_eq_comp] using
            (ha (U b w) (hb w hw).1).1
        · simpa only [mul_inv_rev, map_mul, mul_apply_eq_comp] using
            (hb (U a⁻¹ w) (ha w hw).2).2
      inv_mem' := by
        intro g hg w hw
        exact ⟨(hg w hw).2, by simpa using (hg w hw).1⟩ }
  have hMH : M ⊆ (H : Set G) := by
    intro m hm w hw
    have hmi : m⁻¹ ∈ M := by
      rw [← hMinv]
      exact Set.inv_mem_inv.mpr hm
    exact ⟨hstable m hm w hw, hstable m⁻¹ hmi w hw⟩
  have hHopen : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (mem_of_superset hM hMH)
  have hHclopen : IsClopen (H : Set G) := ⟨H.isClosed_of_isOpen hHopen, hHopen⟩
  have hcomponent : connectedComponent (1 : G) ⊆ (H : Set G) :=
    hHclopen.connectedComponent_subset H.one_mem
  have hvS : v ∈ S := by
    have h1N : (1 : G) ∈ N.val := mem_of_mem_nhds N.property.1
    have hv : U 1 v ∈ S := Submodule.subset_span ⟨1, h1N, rfl⟩
    simpa using hv
  have hSzero : S ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    exact N.property.2 hg
  intro g hg
  exact hSzero ((hcomponent hg v hvS).1)


end C126
