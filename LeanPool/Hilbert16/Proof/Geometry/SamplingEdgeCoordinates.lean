/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.BoundaryEdgeFactors

/-! Regular coordinates on actual boundary components, source §2.1, lines 185–193,
and §2.3, lines 217–227. DAG node `G04P_EdgeCoordinates`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set
open scoped ContDiff

/-- Every actual open edge inherits a regular closed coordinate from the source geometry.
Source: §2.1, lines 185–193. Proof: identify the vertex set with the geometry's vertex
range. The closed arcs are compact; after deleting the vertices they are the disjoint
open arcs. The finite closed cover separates a connected component from all other arcs,
so the component lies in one arc. Connectedness of that arc gives the reverse inclusion.
Continuity, compactness and density of (0,1) in [0,1] identify its closure with the
closed arc. Transfer injectivity, smoothness, nonzero derivatives and endpoint membership.
This expands the same argument used in G04B_BoundaryEdgeEndpoints, retaining its coordinate.
-/
theorem samplingEdgeCoordinate (s : ℕ) (g : ChebyshevGeometry.Geometry s)
    (E : Set (ℝ × ℝ)) (hE : E ∈ openEdges s) :
    ∃ γ : ℝ → ℝ × ℝ,
      γ '' Ioo 0 1 = E ∧ γ '' Icc 0 1 = closure E ∧ InjOn γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) ∧
      γ 0 ∈ vertices s ∧ γ 1 ∈ vertices s := by
  classical
  have hV : vertices s = range g.vertex := by
    rw [g.vertex_range]
    ext p
    constructor
    · rintro ⟨hb, hab | hac | hbc⟩
      · exact Or.inl hab
      · exact ((g.unused_bottom_outside p hac.1 hac.2).2 hb).elim
      · exact Or.inr hbc
    · intro h
      have hr : p ∈ range g.vertex := by rw [g.vertex_range]; exact h
      obtain ⟨i, rfl⟩ := hr
      exact ⟨g.vertex_on_boundary i, h.imp_right Or.inr⟩
  let D := boundary s \ vertices s
  let P := fun i ↦ g.edge i '' Ioo (0 : ℝ) 1
  let K := fun i ↦ g.edge i '' Icc (0 : ℝ) 1
  have hpart : D = ⋃ i, P i := by simpa [D, hV, P] using g.edge_partition
  have hPsub (i) : P i ⊆ D := by rw [hpart]; exact subset_iUnion P i
  have hcont (i) : ContinuousOn (g.edge i) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (g.edge_smooth i t ht).continuousAt.continuousWithinAt
  have hclosed (i) : IsClosed (K i) := (isCompact_Icc.image_of_continuousOn (hcont i)).isClosed
  have hKtoP (i) {p : ℝ × ℝ} (hp : p ∈ D) (hk : p ∈ K i) : p ∈ P i := by
    obtain ⟨t, ht, rfl⟩ := hk
    have ht0 : t ≠ 0 := by
      intro heq
      apply hp.2
      rw [heq, g.edge_start, hV]
      exact mem_range_self _
    have ht1 : t ≠ 1 := by
      intro heq
      apply hp.2
      rw [heq, g.edge_finish, hV]
      exact mem_range_self _
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, rfl⟩
  obtain ⟨hsub, hconn⟩ := openEdge_connected s hE
  obtain ⟨p, hp⟩ := hconn.1
  obtain ⟨i, hpi⟩ := mem_iUnion.mp (hpart ▸ (show p ∈ D from hsub hp))
  let O : Set (ℝ × ℝ) := ⋃ j : {j // j ≠ i}, K j.val
  have hOclosed : IsClosed O := isClosed_iUnion_of_finite (fun j ↦ hclosed j.val)
  have hcover : E ⊆ K i ∪ O := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hpart ▸ (show z ∈ D from hsub hz))
    have hjK := image_mono Ioo_subset_Icc_self hj
    by_cases heq : j = i
    · exact Or.inl (heq ▸ hjK)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, heq⟩, hjK⟩)
  have hdis : E ∩ (K i ∩ O) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hzi, hzo⟩
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzo
    exact Set.disjoint_left.mp (g.edge_disjoint i j.val (Ne.symm j.property))
      (hKtoP i (hsub hz) hzi) (hKtoP j.val (hsub hz) hzj)
  have hEP : E ⊆ P i := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.2 _ _
      (hclosed i) hOclosed hcover hdis with h | h
    · exact fun z hz ↦ hKtoP i (hsub hz) (h hz)
    · obtain ⟨j, hpj⟩ := mem_iUnion.mp (h hp)
      exact (Set.disjoint_left.mp (g.edge_disjoint i j.val (Ne.symm j.property))
        hpi (hKtoP j.val (hsub hp) hpj)).elim
  have hPE : P i ⊆ E := by
    obtain ⟨z, hz⟩ := hE
    have hpcomp : p ∈ connectedComponentIn D z.val := by
      change connectedComponentIn D z.val = E at hz
      rwa [hz]
    have heq := (connectedComponentIn_eq hpcomp).symm.trans hz
    rw [← heq]
    exact (isPreconnected_Ioo.image (g.edge i)
      ((hcont i).mono Ioo_subset_Icc_self)).subset_connectedComponentIn hpi (hPsub i)
  have hEq : E = P i := Subset.antisymm hEP hPE
  have hcl : closure (P i) = K i := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono Ioo_subset_Icc_self) (hclosed i)
    · have hc : ContinuousOn (g.edge i) (closure (Ioo (0 : ℝ) 1)) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact hcont i
      change g.edge i '' Icc (0 : ℝ) 1 ⊆ closure (g.edge i '' Ioo (0 : ℝ) 1)
      convert hc.image_closure using 1
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  refine ⟨g.edge i, hEq.symm, ?_, g.edge_injective i, g.edge_smooth i,
    g.edge_regular i, ?_, ?_⟩
  · rw [hEq, hcl]
  · rw [g.edge_start, hV]; exact mem_range_self _
  · rw [g.edge_finish, hV]; exact mem_range_self _

end Hilbert16.SamplingData
