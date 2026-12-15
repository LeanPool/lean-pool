/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Algebra.Polynomial
public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.FunProp

/-!
# Active factors on the actual connected boundary edges

Source: §2.1, lines 179–193, and §2.3, line 217 of the source TeX.
DAG node `G04B_BoundaryEdgeFactors`. This uses only continuity of the defining
polynomials and the definition of vertices. No geometric enumeration is assumed.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- Each source defining function is continuous. -/
theorem continuous_componentValue (s : ℕ) (F : PerturbationFamily.Component) :
    Continuous (componentValue s F) := by
  cases F <;> unfold componentValue A B C H q f <;> fun_prop

/-- Every defining factor is nonpositive on the actual boundary. Continuity extends
its negative sign in the domain to the closure. -/
theorem boundary_factor_nonpos (s : ℕ) {p : ℝ × ℝ} (hp : p ∈ boundary s)
    (F : PerturbationFamily.Component) : componentValue s F p ≤ 0 := by
  have hclosed : IsClosed {p | componentValue s F p ≤ 0} :=
    isClosed_le (continuous_componentValue s F) continuous_const
  apply closure_minimal (t := {p | componentValue s F p ≤ 0}) ?_ hclosed
    (frontier_subset_closure hp)
  intro z hz
  rcases hz with ⟨ha, hb, hc⟩
  cases F
  · exact ha.le
  · exact hb.le
  · exact hc.le

/-- A boundary point has a vanishing factor: if all three were negative, it would
belong to the open domain and hence could not lie on its frontier. -/
theorem boundary_has_zero (s : ℕ) {p : ℝ × ℝ} (hp : p ∈ boundary s) :
    A s p = 0 ∨ B s p = 0 ∨ C p = 0 := by
  have ha := boundary_factor_nonpos s hp .A
  have hb := boundary_factor_nonpos s hp .B
  have hc := boundary_factor_nonpos s hp .C
  have ho : IsOpen (domain s) := by
    exact ((isOpen_lt (continuous_componentValue s .A) continuous_const).inter
      ((isOpen_lt (continuous_componentValue s .B) continuous_const).inter
        (isOpen_lt (continuous_componentValue s .C) continuous_const)))
  by_contra hn
  have hn' : A s p ≠ 0 ∧ B s p ≠ 0 ∧ C p ≠ 0 := by tauto
  have hd : p ∈ domain s :=
    ⟨lt_of_le_of_ne ha hn'.1, lt_of_le_of_ne hb hn'.2.1, lt_of_le_of_ne hc hn'.2.2⟩
  change p ∈ frontier (domain s) at hp
  rw [ho.frontier_eq] at hp
  exact hp.2 hd

/-- Two distinct zero factors at a boundary point make it a removed vertex. -/
theorem mem_vertices_of_two_zeros (s : ℕ) {p : ℝ × ℝ} (hp : p ∈ boundary s)
    {F G : PerturbationFamily.Component} (hFG : F ≠ G)
    (hF : componentValue s F p = 0) (hG : componentValue s G p = 0) :
    p ∈ vertices s := by
  refine ⟨hp, ?_⟩
  cases F <;> cases G <;> simp_all [componentValue]

/-- Each open edge is nonempty and connected and avoids every vertex. -/
theorem openEdge_connected (s : ℕ) {E : Set (ℝ × ℝ)} (hE : E ∈ openEdges s) :
    E ⊆ boundary s \ vertices s ∧ IsConnected E := by
  obtain ⟨p, rfl⟩ := hE
  exact ⟨connectedComponentIn_subset _ _,
    ⟨⟨p.val, mem_connectedComponentIn p.property⟩, isPreconnected_connectedComponentIn⟩⟩

/-- On an edge with a specified zero factor, every other factor is strictly negative.
The boundary signs are nonpositive; equality would create a removed vertex. -/
theorem edge_inactive_negative (s : ℕ) (F : PerturbationFamily.Component)
    (E : Set (ℝ × ℝ)) (hE : IsComponentEdge s F E) (p : ℝ × ℝ) (hp : p ∈ E)
    (G : PerturbationFamily.Component) (hG : G ≠ F) : componentValue s G p < 0 := by
  have hb := (openEdge_connected s hE.1).1 hp
  apply lt_of_le_of_ne (boundary_factor_nonpos s hb.1 G)
  intro hz
  exact hb.2 (mem_vertices_of_two_zeros s hb.1 hG hz (hE.2.2 hp))

/-- Each actual connected edge has exactly one active source factor.

Proof: the three zero sets are closed, cover the boundary, and are pairwise disjoint
after deleting vertices. Separate the A zero set from the union of the B and C zero
sets using preconnectedness; in the second case separate B from C. Nonemptiness and
the absence of two active factors give uniqueness. This also covers every value of s.
-/
theorem edge_unique_component (s : ℕ) (E : Set (ℝ × ℝ)) (hE : E ∈ openEdges s) :
    ∃! F : PerturbationFamily.Component, IsComponentEdge s F E := by
  obtain ⟨hsub, hconn⟩ := openEdge_connected s hE
  have hc (F : PerturbationFamily.Component) : IsClosed {p | componentValue s F p = 0} :=
    isClosed_eq (continuous_componentValue s F) continuous_const
  have hcov : E ⊆ {p | A s p = 0} ∪ ({p | B s p = 0} ∪ {p | C p = 0}) := by
    intro p hp
    exact boundary_has_zero s (hsub hp).1
  have hdis : E ∩ ({p | A s p = 0} ∩ ({p | B s p = 0} ∪ {p | C p = 0})) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp, ha, hb | hc⟩
    · exact (hsub hp).2 ⟨(hsub hp).1, Or.inl ⟨ha, hb⟩⟩
    · exact (hsub hp).2 ⟨(hsub hp).1, Or.inr (Or.inl ⟨ha, hc⟩)⟩
  have hex : ∃ F, IsComponentEdge s F E := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.2 _ _
      (hc .A) ((hc .B).union (hc .C)) hcov hdis with ha | hbc
    · exact ⟨.A, hE, hconn.1, ha⟩
    · have hdis' : E ∩ ({p | B s p = 0} ∩ {p | C p = 0}) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro p ⟨hp, hb, hc⟩
        exact (hsub hp).2 ⟨(hsub hp).1, Or.inr (Or.inr ⟨hb, hc⟩)⟩
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.2 _ _
        (hc .B) (hc .C) hbc hdis' with hb | hc
      · exact ⟨.B, hE, hconn.1, hb⟩
      · exact ⟨.C, hE, hconn.1, hc⟩
  obtain ⟨F, hF⟩ := hex
  refine ⟨F, hF, ?_⟩
  intro G hG
  by_contra hne
  obtain ⟨p, hp⟩ := hconn.1
  exact (ne_of_lt (edge_inactive_negative s F E hF p hp G hne)) (hG.2.2 hp)

end Hilbert16.SamplingData
