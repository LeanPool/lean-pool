/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Explore.Cluster
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Russo
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice

/-!
# The oriented exploration bound

Partitioning by the cluster and the last forward exit edge reduces the
connection probability to a sum of products on disjoint edge sets. The cluster
event uses internal edges touching the cluster, the exit event uses a single
boundary edge, and the remaining connection uses edges disjoint from the
cluster. The boundary sum defines the monotone quantity `orientedPhi`.

The exploration argument follows Duminil-Copin and Tassion, arXiv:1502.03051,
§2.1, with the path and boundary restricted to forward steps.

Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Percolation/Exploration.lean
Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Percolation/Monotonicity.lean
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal
open CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

/-- The two oriented successors `x + e₁`, `x + e₂`. -/
@[expose] def orientedSucc (x : Vertex 1) : Finset (Vertex 1) :=
  {(x.1 + 1, x.2), (x.1, x.2 + 1)}

theorem mem_orientedSucc {x y : Vertex 1} : y ∈ orientedSucc x ↔ IsOrientedStep x y := by
  simp only [orientedSucc, Finset.mem_insert, Finset.mem_singleton, IsOrientedStep]

/-- Membership in the forward edge boundary of a finite vertex set. -/
theorem mem_oriented_boundary {S : Finset (Vertex 1)} {x y : Vertex 1} :
    y ∈ (orientedSucc x).filter (· ∉ S) ↔ IsOrientedStep x y ∧ y ∉ S := by
  rw [Finset.mem_filter, mem_orientedSucc]

/-- The decomposition of the exit event along the values of `𝒞` and the exit edge. -/
theorem oriented_exit_subset {S : Finset (Vertex 1)} {v : Vertex 1}
    (hv : v ∈ S) (W : Set (Vertex 1)) :
    {ω : Edge 1 → Bool | ∃ w ∈ W, w ∉ orientedClusterIn ω S v ∧ OrientedConnected ω Set.univ v w} ⊆
      ⋃ A ∈ S.powerset, ⋃ x ∈ A, ⋃ y ∈ (orientedSucc x).filter (· ∉ S),
        {ω | orientedClusterIn ω S v = A} ∩ {ω | IsOpenEdge (latticeGraph 1) ω s(x, y)} ∩
          {ω | ∃ w ∈ W, OrientedConnected ω (edgesWithin (A : Set (Vertex 1))ᶜ) y w} := by
  rintro ω ⟨w, hw, hwC, q, ho, hq⟩
  rcases oriented_avoids_or_exits q ho hq hwC with hav | ⟨x, y, hx, hs, hy, hxy, hyw⟩
  · exact absurd (mem_orientedClusterIn.2 ⟨hv, OrientedConnected.refl _ _ _⟩) (hav v
    q.start_mem_support)
  · simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_powerset,
      exists_prop]
    refine ⟨orientedClusterIn ω S v, orientedClusterIn_subset ω S v, x, hx, y, ?_, ⟨rfl, hxy⟩, w,
      hw, hyw⟩
    exact mem_oriented_boundary.2 ⟨hs, hy⟩

/-- One term of the exploration bound: the three events depend on disjoint sets of edges. -/
theorem measure_oriented_exit_term_le {S A : Finset (Vertex 1)} {v x y : Vertex 1}
    (hv : v ∈ S) (hx : x ∈ A) (hxy : IsOrientedStep x y) (hy : y ∉ S) (W : Set (Vertex 1)) (p :
      unitInterval) :
    percolation (latticeGraph 1) p
      ({ω | orientedClusterIn ω S v = A} ∩ {ω | IsOpenEdge (latticeGraph 1) ω s(x, y)} ∩
        {ω | ∃ w ∈ W, OrientedConnected ω (edgesWithin (A : Set (Vertex 1))ᶜ) y w}) ≤
      percolation (latticeGraph 1) p {ω | orientedClusterIn ω S v = A} * ENNReal.ofReal p *
        percolation (latticeGraph 1) p {ω | ∃ w ∈ W, OrientedConnected ω Set.univ y w} := by
  have h1 := dependsOn_orientedClusterIn_eq hv A
  have h2 := dependsOn_isOpenEdge (G := latticeGraph 1) s(x, y)
  have h3 := dependsOn_exists_orientedConnected (edgesWithin (A : Set (Vertex 1))ᶜ) y W
  have hd12 : Disjoint {e : Edge 1 | e.val ∈ orientedClusterEdges S A}
      {f : Edge 1 | f.val = s(x, y)} := by
    rw [Set.disjoint_left]
    intro e he he'
    have he1 : e.val ∈ edgesWithin (S : Set (Vertex 1)) := he.1
    have he2 : e.val = s(x, y) := he'
    rw [he2] at he1
    exact hy (mk_mem_edgesWithin.1 he1).2
  have hd3 : Disjoint
      ({e : Edge 1 | e.val ∈ orientedClusterEdges S A} ∪ {f : Edge 1 | f.val = s(x, y)})
      {e : Edge 1 | e.val ∈ edgesWithin (A : Set (Vertex 1))ᶜ} := by
    rw [Set.disjoint_left]
    intro e he he3
    have he3' : ∀ z ∈ e.val, z ∉ (A : Set (Vertex 1)) := he3
    rcases he with ⟨-, z, hz, hzA⟩ | he
    · exact he3' z hz hzA
    · have he2 : e.val = s(x, y) := he
      exact he3' x (he2 ▸ Sym2.mem_mk_left x y) hx
  rw [measure_inter_eq_mul_of_dependsOn
      ((measurableSet_orientedClusterIn_eq S v A).inter (measurableSet_isOpenEdge _))
      (measurableSet_exists_orientedConnected _ y W) (dependsOn_inter h1 h2) h3 hd3 p,
    measure_inter_eq_mul_of_dependsOn (measurableSet_orientedClusterIn_eq S v A)
      (measurableSet_isOpenEdge _) h1 h2 hd12 p,
    percolation_isOpenEdge p (isOrientedStep_adj hxy)]
  exact mul_le_mul' le_rfl (measure_mono fun ω ⟨w, hw, h⟩ =>
    ⟨w, hw, h.mono_edges (Set.subset_univ _)⟩)

/-- Summing `{𝒞 = A}` over the values `A ∋ x` gives `P_p(v ↔ x in S)`. -/
theorem sum_measure_orientedClusterIn_eq {S : Finset (Vertex 1)} {v x : Vertex 1}
    (hx : x ∈ S) (p : unitInterval) :
    ∑ A ∈ S.powerset.filter (x ∈ ·),
      percolation (latticeGraph 1) p {ω | orientedClusterIn ω S v = A} =
      percolation (latticeGraph 1) p {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v
        x} := by
  rw [← measure_biUnion_finset]
  · congr 1
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_powerset,
      exists_prop]
    constructor
    · rintro ⟨A, ⟨-, hxA⟩, rfl⟩
      exact (mem_orientedClusterIn.1 hxA).2
    · intro h
      exact ⟨orientedClusterIn ω S v, ⟨orientedClusterIn_subset ω S v, mem_orientedClusterIn.2 ⟨hx,
        h⟩⟩, rfl⟩
  · intro A _ B _ hAB
    exact Set.disjoint_left.2 fun ω hA hB => hAB (hA.symm.trans hB)
  · exact fun A _ => measurableSet_orientedClusterIn_eq S v A

/-- **The exploration bound** ([Duminil-Copin and Tassion, §2.1]): the probability that `v` is
joined to some `w ∈ W` outside the cluster `𝒞` of `v` in `S` is at most
`∑_{{x,y} ∈ ΔS} p P_p(v ↔ x in S) P_p(y ↔ W)`. -/
theorem measure_oriented_exit_le {S : Finset (Vertex 1)} {v : Vertex 1}
    (hv : v ∈ S) (W : Set (Vertex 1)) (p : unitInterval) :
    percolation (latticeGraph 1) p
        {ω | ∃ w ∈ W, w ∉ orientedClusterIn ω S v ∧ OrientedConnected ω Set.univ v w} ≤
      ∑ x ∈ S, ∑ y ∈ (orientedSucc x).filter (· ∉ S),
        ENNReal.ofReal p *
          percolation (latticeGraph 1) p {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1)))
          v x} *
          percolation (latticeGraph 1) p {ω | ∃ w ∈ W, OrientedConnected ω Set.univ y w} := by
  set P := percolation (latticeGraph 1) p
  calc P {ω | ∃ w ∈ W, w ∉ orientedClusterIn ω S v ∧ OrientedConnected ω Set.univ v w}
      ≤ ∑ A ∈ S.powerset, ∑ x ∈ A, ∑ y ∈ (orientedSucc x).filter (· ∉ S),
          P ({ω | orientedClusterIn ω S v = A} ∩ {ω | IsOpenEdge (latticeGraph 1) ω s(x, y)} ∩
            {ω | ∃ w ∈ W, OrientedConnected ω (edgesWithin (A : Set (Vertex 1))ᶜ) y w}) := by
        refine (measure_mono (oriented_exit_subset hv W)).trans ?_
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ A ∈ S.powerset, ∑ x ∈ A, ∑ y ∈ (orientedSucc x).filter (· ∉ S),
          P {ω | orientedClusterIn ω S v = A} * ENNReal.ofReal p *
            P {ω | ∃ w ∈ W, OrientedConnected ω Set.univ y w} := by
        refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun x hx =>
          Finset.sum_le_sum fun y hy => ?_
        obtain ⟨hxy, hyS⟩ := mem_oriented_boundary.1 hy
        exact measure_oriented_exit_term_le hv hx hxy hyS W p
    _ = ∑ x ∈ S, ∑ A ∈ S.powerset.filter (x ∈ ·), ∑ y ∈ (orientedSucc x).filter (· ∉ S),
          P {ω | orientedClusterIn ω S v = A} * ENNReal.ofReal p *
            P {ω | ∃ w ∈ W, OrientedConnected ω Set.univ y w} := by
        refine Finset.sum_comm' fun A x => ?_
        simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun ⟨hA, hx⟩ => ⟨⟨hA, hx⟩, hA hx⟩, fun ⟨⟨hA, hx⟩, _⟩ => ⟨hA, hx⟩⟩
    _ = ∑ x ∈ S, ∑ y ∈ (orientedSucc x).filter (· ∉ S),
          ENNReal.ofReal p * P {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v x} *
            P {ω | ∃ w ∈ W, OrientedConnected ω Set.univ y w} := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_comm, ← sum_measure_orientedClusterIn_eq hx p]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        ring

/-- The quantity `φ_p(S)` of Duminil-Copin and Tassion for oriented percolation, rooted at `v`. -/
@[expose] noncomputable def orientedPhi (p : unitInterval) (v : Vertex 1) (S : Finset (Vertex 1)) :
ℝ :=
  p * ∑ x ∈ S, ∑ _y ∈ (orientedSucc x).filter (· ∉ S),
    (percolation (latticeGraph 1) p {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v
    x}).toReal

theorem ofReal_orientedPhi (p : unitInterval) (v : Vertex 1) (S : Finset (Vertex 1)) :
    ENNReal.ofReal (orientedPhi p v S) = ∑ x ∈ S, ∑ _y ∈ (orientedSucc x).filter (· ∉ S),
      ENNReal.ofReal p *
        percolation (latticeGraph 1) p {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v
        x} := by
  rw [orientedPhi, ENNReal.ofReal_mul p.property.1,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **The exploration bound in terms of `φ_p(S)`**: if every target `w ∈ W` lies outside `S` and
every vertex `y` just outside `S` reaches `W` with probability at most `a`, then `v` reaches `W`
with probability at most `φ_p(S) a`. -/
theorem measure_exists_orientedConnected_le_orientedPhi {S : Finset (Vertex 1)} {v : Vertex 1}
    (hv : v ∈ S) {W : Set (Vertex 1)}
    (hW : ∀ w ∈ W, w ∉ S) (p : unitInterval) {a : ℝ≥0∞}
    (ha : ∀ x ∈ S, ∀ y ∈ orientedSucc x, y ∉ S →
      percolation (latticeGraph 1) p {ω | ∃ w ∈ W, OrientedConnected ω Set.univ y w} ≤ a) :
    percolation (latticeGraph 1) p {ω | ∃ w ∈ W, OrientedConnected ω Set.univ v w} ≤
      ENNReal.ofReal (orientedPhi p v S) * a := by
  have hsub : {ω : Edge 1 → Bool | ∃ w ∈ W, OrientedConnected ω Set.univ v w} ⊆
      {ω | ∃ w ∈ W, w ∉ orientedClusterIn ω S v ∧ OrientedConnected ω Set.univ v w} :=
    fun ω ⟨w, hw, h⟩ => ⟨w, hw, fun hwC => hW w hw (mem_orientedClusterIn.1 hwC).1, h⟩
  refine (measure_mono hsub).trans ((measure_oriented_exit_le hv W p).trans ?_)
  rw [ofReal_orientedPhi, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨hys, hyS⟩ := Finset.mem_filter.1 hy
  exact mul_le_mul' le_rfl (ha x hx y hys hyS)

private theorem finite_oriented_edgesWithin (S : Finset (Vertex 1)) :
    {e : Edge 1 | e.val ∈ edgesWithin (S : Set (Vertex 1))}.Finite := by
  have hS : (⋃ x ∈ (S : Set (Vertex 1)), (latticeGraph 1).incidenceSet x).Finite :=
    S.finite_toSet.biUnion fun x _ => ((latticeGraph 1).incidenceSet x).toFinite
  refine (hS.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨e, he⟩ h
  induction e using Sym2.ind with
  | _ x y =>
    exact Set.mem_biUnion (x := x) (h x (Sym2.mem_mk_left x y)) ⟨he, Sym2.mem_mk_left x y⟩

/-- Oriented connection inside a finite set is increasing in the Bernoulli parameter. -/
theorem monotone_percolation_orientedConnected_edgesWithin (S : Finset (Vertex 1))
    (v x : Vertex 1) :
    Monotone fun p : unitInterval =>
      percolation (latticeGraph 1) p {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v
      x} := by
  classical
  refine monotone_bernoulliProduct_of_isUpperSet (finite_oriented_edgesWithin S).toFinset
    (measurableSet_orientedConnected_in _ v x) ?_ ?_
  · rw [Set.Finite.coe_toFinset]
    exact dependsOn_orientedConnected _ v x
  · intro ω ω' hω ⟨q, hq, ho⟩
    exact ⟨q, hq, ho.mono_config hω⟩

theorem monotone_orientedPhi (v : Vertex 1) (S : Finset (Vertex 1)) :
    Monotone fun p => orientedPhi p v S := by
  intro p q hpq
  unfold orientedPhi
  refine mul_le_mul hpq (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun _ _ => ?_)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) q.property.1
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (monotone_percolation_orientedConnected_edgesWithin S v x hpq)

end FPPCurvature.Oriented

end
