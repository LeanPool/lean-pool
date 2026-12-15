/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevEdgeComponents
public import LeanPool.Hilbert16.Proof.Geometry.SourceIncidentFactors

/-!
# Cyclic labels for the exact source boundary

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, lines 166–195,
and §2.3, lines 217–227; `coord/PROOF_ROUTE.md`, Section 2, items 1–3.
DAG node: `G11_SourceLabeling`.

The existing geometry enumerates parametrized arcs, whereas the existing sampling
definitions describe intrinsic connected components of the boundary minus its vertices.
This module states their identification, including the distinct incoming and outgoing
component labels at each corner. Every set and label retains its existing definition.
-/

@[expose] public section

namespace Hilbert16.HostSourceFamily

/-- The exact Chebyshev boundary admits all the labels required by the source host.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, Lemma `lem:geom`
(3)–(4), lines 185–193, and the connection decomposition in §2.3, lines 217–227.
DAG node: `G11_SourceLabeling`.

Proof (to be formalized in stage 3):

1. Obtain `g : ChebyshevGeometry.Geometry s` from `exists_geometry s hs`. Put
   `V = Set.range g.vertex` and `B = ChebyshevData.boundary s \ V`. The field
   `vertex_range` identifies V with the union of the A=B and B=C intersections,
   and `vertex_on_boundary` places every member on the boundary. Conversely,
   a `SamplingData.vertices s` member has two vanishing factors. The A=B and
   B=C cases belong to V; the A=C case contradicts `unused_bottom_outside`.
   Thus V equals precisely `SamplingData.vertices s`, including at the bottom
   corners and excluding both auxiliary A=C interpolation nodes.

2. For each edge index e, put E_e = g.edge e '' (0,1) and
   K_e = g.edge e '' [0,1]. The field `edge_smooth` gives continuity on [0,1],
   so K_e is compact and hence closed in the plane. E_e is nonempty (use 1/2)
   and connected, as a continuous image of the connected interval (0,1).
   The partition `edge_partition` implies E_e is contained in B. The endpoint
   identities put g.edge e 0 and g.edge e 1 in V. Splitting a parameter in
   [0,1] into its endpoints and interior therefore proves K_e intersect B = E_e.
   Consequently each E_e is relatively closed in B. The E_e form a finite
   disjoint cover of B, so B minus E_e is the finite union of the other E_j
   and is relatively closed as well. Hence every E_e is relatively clopen.

3. If x belongs to E_e, connectedness and containment in B give
   E_e contained in connectedComponentIn B x. Conversely, in the subspace B,
   a connected component meeting the clopen E_e cannot meet its complement:
   the intersections would separate that component into two nonempty open sets.
   Thus connectedComponentIn B x = E_e. For the forward inclusion of the
   required equality of sets of edges, choose x = g.edge e (1/2); for the
   reverse inclusion, the partition supplies an e containing any given x in B.
   Substitute the vertex equality from step 1 to obtain exactly
   Set.range (edgeSet g) = SamplingData.openEdges s, whose point indices are
   restricted to B and hence never introduce the empty component.

4. Each E_e is therefore an intrinsic open edge and is nonempty. On E_e the
   factor indexed by g.active e vanishes by `edge_factor_zero`. Checking the
   three values of Fin 3 identifies that factor with
   SamplingData.componentValue s (component g e). These three facts are exactly
   `SamplingData.IsComponentEdge s (component g e) (edgeSet g e)`.

5. Fix k and p = g.vertex k. The modular definitions give
   next (previous k) = k: with n = size s > 0 and k.val < n,
   (((k.val+n-1) mod n)+1) mod n = (k.val+n) mod n = k.val.
   Thus the incoming edge ends at p, also when k=0 and previous k is last s.
   The endpoint zero-factor identities show that both incident active factors
   vanish at p. Choose a `CornerChart s p`. Its `other_negative` clause shows
   that each incident active factor is one of its two distinct chart factors.

6. Suppose the two incident component labels coincide. The conversion from
   Fin 3 to Component is injective, so both active factors equal a factor F.
   Let G be the other chart factor. The chart's transversality gives
   d = dG(p)(J gradient F(p)) nonzero: in coordinate notation this is
   det(gradient F(p), gradient G(p)), equal up to sign to its nonzero determinant.
   The source factors are polynomials, hence differentiable. Apply the chain
   rule to G composed with each incident smooth edge. On the incoming edge,
   G is negative for 0<t<1 and zero at t=1. Its left difference quotients
   (G(edge(t))-0)/(t-1) are nonnegative, so the derivative at 1 is nonnegative.
   On the outgoing edge, G is zero at t=0 and negative for 0<t<1, so its right
   difference quotients are nonpositive and the derivative at 0 is nonpositive.
   By `edge_oriented` these two derivatives are respectively a_in*d and
   a_out*d with a_in,a_out strictly positive. They force d >= 0 and d <= 0,
   contradicting d nonzero. This proves `incident_distinct` for every k.

7. Assemble `Labeling s` from g, the vertex equality in step 1, the edge equality
   in step 3, the component-edge assertions in step 4, and the incident-label
   distinction in steps 5–6. This is a witness in the conclusion, with only the
   standing source hypothesis `2 ≤ s`; no geometric or dynamical assumption
   has been added to the host theorem.
-/
theorem exists_labeling (s : ℕ) (hs : 2 ≤ s) : Nonempty (Labeling s) := open Set
  ChebyshevGeometry in by
  classical
  obtain ⟨g⟩ := exists_geometry s hs
  have hv : range g.vertex = SamplingData.vertices s := by
    ext p
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · obtain ⟨k, rfl⟩ := hp
        exact g.vertex_on_boundary k
      · rw [g.vertex_range] at hp
        rcases hp with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · rintro ⟨hb, hab | hac | hbc⟩
      · rw [g.vertex_range]
        exact Or.inl hab
      · exact False.elim ((g.unused_bottom_outside p hac.1 hac.2).2 hb)
      · rw [g.vertex_range]
        exact Or.inr hbc
  have hsub (e : Edge s) : edgeSet g e ⊆ ChebyshevData.boundary s \ range g.vertex := by
    rw [g.edge_partition]
    exact subset_iUnion _ e
  have hmid (e : Edge s) : g.edge e (1 / 2) ∈ edgeSet g e :=
    ⟨1 / 2, by constructor <;> norm_num, rfl⟩
  have hcomponent (e : Edge s) : edgeSet g e ∈ SamplingData.openEdges s := by
    have hp := hsub e (hmid e)
    obtain ⟨j, hj⟩ := g.connectedComponentIn_eq_edge (g.edge e (1 / 2)) hp
    have hm : g.edge e (1 / 2) ∈ g.edge j '' Ioo 0 1 :=
      hj ▸ mem_connectedComponentIn hp
    have hje : j = e := by
      by_contra hne
      exact (Set.disjoint_left.mp (g.edge_disjoint j e hne)) hm (hmid e)
    refine ⟨⟨g.edge e (1 / 2), by simpa only [← hv] using hp⟩, ?_⟩
    simpa only [← hv, hje, edgeSet] using hj
  have he : range (edgeSet g) = SamplingData.openEdges s := by
    apply subset_antisymm
    · rintro E ⟨e, rfl⟩
      exact hcomponent e
    · rintro E ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨e, he⟩ := g.connectedComponentIn_eq_edge p (by simpa only [hv] using hp)
      exact ⟨e, by simpa only [hv, edgeSet] using he.symm⟩
  refine ⟨⟨g, hv, he, ?_, ?_⟩⟩
  · intro e
    refine ⟨hcomponent e, ⟨g.edge e (1 / 2), hmid e⟩, ?_⟩
    rintro p ⟨t, ht, rfl⟩
    have hfactor : SamplingData.componentValue s (component g e) =
        factor s (g.active e) := by
      unfold component
      generalize g.active e = i
      fin_cases i <;> rfl
    change SamplingData.componentValue s (component g e) (g.edge e t) = 0
    rw [hfactor]
    exact g.edge_factor_zero e t (Ioo_subset_Icc_self ht)
  · intro k hsame
    have hnext : next (previous k) = k := by
      apply Fin.ext
      simp only [next, previous]
      have hn : 0 < size s := by unfold size; omega
      rw [Nat.mod_add_mod]
      rw [show k.val + size s - 1 + 1 = k.val + size s by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    apply g.incident_active_ne (previous k) k hnext
    unfold component at hsame
    generalize g.active (previous k) = i at *
    generalize g.active k = j at *
    fin_cases i <;> fin_cases j <;> simp_all

end Hilbert16.HostSourceFamily
