/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import Mathlib.Topology.Connected.Clopen

/-! # The geometric open edges are the connected components of the punctured boundary

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.2, lines 185–213.
DAG node: `G03_ChebyshevEdgeComponents`.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.ChebyshevGeometry

/-- Every component of the boundary with its vertices removed is exactly one enumerated
open edge. Source: §§2.1–2.2, lines 185–213. Closed edge images are compact; off the
vertices their intersections are disjoint. The closed edge and the union of the other
closed edges separate any connected subset meeting both. Conversely each open edge
is connected as a continuous image of an interval. -/
theorem Geometry.connectedComponentIn_eq_edge {s : ℕ} (g : Geometry s)
    (p : ℝ × ℝ) (hp : p ∈ ChebyshevData.boundary s \ range g.vertex) :
    ∃ e, connectedComponentIn (ChebyshevData.boundary s \ range g.vertex) p =
      g.edge e '' Ioo 0 1 := by
  classical
  let S := ChebyshevData.boundary s \ range g.vertex
  let K := fun e ↦ g.edge e '' Icc (0 : ℝ) 1
  let O := fun e ↦ g.edge e '' Ioo (0 : ℝ) 1
  have hcont (e) : ContinuousOn (g.edge e) (Icc (0 : ℝ) 1) :=
    fun r hr ↦ (g.edge_smooth e r hr).continuousAt.continuousWithinAt
  have hclosed (e) : IsClosed (K e) := (isCompact_Icc.image_of_continuousOn (hcont e)).isClosed
  have hsub (e) : O e ⊆ S := by
    rw [show S = ⋃ i, O i from g.edge_partition]
    exact subset_iUnion O e
  have hKo (e) (z) (hz : z ∈ S) (hk : z ∈ K e) : z ∈ O e := by
    obtain ⟨r, hr, rfl⟩ := hk
    have h0 : r ≠ 0 := by
      intro h
      apply hz.2
      rw [h, g.edge_start]
      exact mem_range_self e
    have h1 : r ≠ 1 := by
      intro h
      apply hz.2
      rw [h, g.edge_finish]
      exact mem_range_self (next e)
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 (Ne.symm h0), lt_of_le_of_ne hr.2 h1⟩, rfl⟩
  obtain ⟨e, he⟩ := mem_iUnion.mp (g.edge_partition ▸ hp)
  refine ⟨e, subset_antisymm ?_ ?_⟩
  · let C := connectedComponentIn S p
    let U := ⋃ j ∈ Finset.univ.erase e, K j
    have hU : IsClosed U := isClosed_biUnion_finset fun j _ ↦ hclosed j
    have hCS : C ⊆ S := connectedComponentIn_subset S p
    have hcover : C ⊆ K e ∪ U := by
      intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp (g.edge_partition ▸ (show z ∈ ChebyshevData.boundary s
        \ range g.vertex from hCS hz))
      have hjK : z ∈ K j := image_mono Ioo_subset_Icc_self hj
      by_cases hje : j = e
      · exact Or.inl (hje ▸ hjK)
      · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨hje, Finset.mem_univ _⟩, hjK⟩⟩)
    have hdisjoint : C ∩ (K e ∩ U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hze, hzU⟩
      obtain ⟨j, hjz⟩ := mem_iUnion.mp hzU
      obtain ⟨hj, hzj⟩ := mem_iUnion.mp hjz
      exact (Set.disjoint_left.mp (g.edge_disjoint j e (Finset.mem_erase.mp hj).1))
        (hKo j z (hCS hz) hzj) (hKo e z (hCS hz) hze)
    have hc := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (F := S) (x := p))
      (K e) U (hclosed e) hU hcover hdisjoint
    rcases hc with hc | hc
    · exact fun z hz ↦ hKo e z (hCS hz) (hc hz)
    · have hpC : p ∈ C := mem_connectedComponentIn hp
      obtain ⟨j, hjp⟩ := mem_iUnion.mp (hc hpC)
      obtain ⟨hj, hpj⟩ := mem_iUnion.mp hjp
      exact False.elim ((Set.disjoint_left.mp (g.edge_disjoint j e
        (Finset.mem_erase.mp hj).1)) (hKo j p hp hpj) he)
  · exact (isPreconnected_Ioo.image (g.edge e) ((hcont e).mono
    Ioo_subset_Icc_self)).subset_connectedComponentIn he (hsub e)

end Hilbert16.ChebyshevGeometry
