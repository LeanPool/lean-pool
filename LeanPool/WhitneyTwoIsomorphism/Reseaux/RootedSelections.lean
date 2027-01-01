/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.RestrictedNetworks

/-! # Reduced Laplacians and rooted edge selections

The converse to boundary nonsingularity is proved using an integer
potential constant on each component. Total unimodularity then makes
Cauchy–Binet a counting identity. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Every vertex can reach at least one prescribed boundary vertex. -/
def Network.ReachesBoundary (G : Network V E) (B : Finset V) : Prop :=
  ∀ v : V, ∃ b ∈ B, G.Reaches v b

section Determinants

variable [Fintype V] [DecidableEq V]

/-- A component missing the boundary yields a nonzero integer kernel vector. -/
theorem Network.reducedLaplacian_int_det_eq_zero_of_not_reachesBoundary [Fintype E]
    (G : Network V E) (B : Finset V) (h : ¬ G.ReachesBoundary B) :
    (G.reducedLaplacian B ℤ).det = 0 := by
  classical
  change ¬ (∀ v : V, ∃ b ∈ B, G.Reaches v b) at h
  obtain ⟨a, ha⟩ := not_forall.mp h
  let u : V → ℤ := fun v => if (∃ b ∈ B, G.Reaches v b) then 0 else 1
  have huB (v : V) (hv : v ∈ B) : u v = 0 := by
    have hv' : ∃ b ∈ B, G.Reaches v b := ⟨v, hv, Relation.ReflTransGen.refl⟩
    simp [u, hv']
  have he (e : E) : u (G.tail e) = u (G.head e) := by
    have ht : G.Reaches (G.tail e) (G.head e) :=
      Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
    have hh : G.Reaches (G.head e) (G.tail e) :=
      Relation.ReflTransGen.single (Or.inr ⟨e, rfl, rfl⟩)
    have heq : (∃ b ∈ B, G.Reaches (G.tail e) b) ↔
        (∃ b ∈ B, G.Reaches (G.head e) b) := by
      constructor
      · rintro ⟨b, hb, hr⟩
        exact ⟨b, hb, hh.trans hr⟩
      · rintro ⟨b, hb, hr⟩
        exact ⟨b, hb, ht.trans hr⟩
    simp only [u, heq]
  have hcur : (G.incidence ℤ)ᵀ *ᵥ u = 0 := by
    funext e
    change ((G.incidence ℤ)ᵀ *ᵥ u) e = 0
    rw [G.transpose_incidence_mulVec u e, he e, sub_self]
  have hfull : G.laplacian ℤ *ᵥ u = 0 := by
    change (G.incidence ℤ * (G.incidence ℤ)ᵀ) *ᵥ u = 0
    rw [← Matrix.mulVec_mulVec, hcur]
    simp
  let z : {v : V // v ∉ B} → ℤ := fun v => u v.val
  have hzext : zeroExtend B z = u := by
    funext v
    by_cases hv : v ∈ B
    · rw [zeroExtend_boundary B z hv, huB v hv]
    · exact zeroExtend_interior B z ⟨v, hv⟩
  have haz : a ∉ B := by
    intro hab
    exact ha ⟨a, hab, Relation.ReflTransGen.refl⟩
  have hz : z ≠ 0 := by
    intro hz0
    have hz1 := congrFun hz0 (⟨a, haz⟩ : {v : V // v ∉ B})
    change u a = 0 at hz1
    simp [u, ha] at hz1
  have hker : G.reducedLaplacian B ℤ *ᵥ z = 0 := by
    funext v
    rw [G.reducedLaplacian_mulVec B z v, hzext, hfull]
    rfl
  have hleft : Matrix.vecMul z (G.reducedLaplacian B ℤ) = 0 := by
    funext j
    change (∑ i, z i * G.reducedLaplacian B ℤ i j) = 0
    calc
      _ = ∑ i, G.reducedLaplacian B ℤ j i * z i := by
        apply Finset.sum_congr rfl
        intro i _
        have hs := congrFun (congrFun (G.reducedLaplacian_transpose B ℤ) j) i
        change G.reducedLaplacian B ℤ i j = G.reducedLaplacian B ℤ j i at hs
        rw [hs, mul_comm]
      _ = 0 := congrFun hker j
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨z, hz, hleft⟩

/-- The integer reduced determinant is nonzero exactly for boundary-reaching networks. -/
theorem Network.reducedLaplacian_int_det_ne_zero_iff [Fintype E]
    (G : Network V E) (B : Finset V) :
    (G.reducedLaplacian B ℤ).det ≠ 0 ↔ G.ReachesBoundary B := by
  classical
  constructor
  · intro hd
    by_contra hn
    exact hd (G.reducedLaplacian_int_det_eq_zero_of_not_reachesBoundary B hn)
  · intro hr
    exact G.reducedLaplacian_int_det_ne_zero B hr

variable [DecidableEq E]

omit [DecidableEq E] in
/-- Every reduced determinant on an edge selection of interior size is zero or one. -/
theorem Network.reducedLaplacian_restrictEdges_det_zero_or_one
    (G : Network V E) (B : Finset V)
    (s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ B}}) :
    ((G.restrictEdges s.val).reducedLaplacian B ℤ).det = 0 ∨
      ((G.restrictEdges s.val).reducedLaplacian B ℤ).det = 1 := by
  classical
  rw [G.reducedLaplacian_restrictEdges_det_eq_minor_sq B ℤ s]
  obtain ⟨t, ht⟩ := (Matrix.isTotallyUnimodular_iff_fintype _).mp
    (G.reducedIncidence_isTotallyUnimodular B) {v : V // v ∉ B} id
      (subsetIndexMap s)
  rw [← ht]
  cases t <;> decide

omit [DecidableEq E] in
/-- Each Cauchy–Binet summand is the indicator of boundary reachability. -/
theorem Network.reducedLaplacian_restrictEdges_det_eq_indicator
    (G : Network V E) (B : Finset V)
    (s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ B}}) :
    ((G.restrictEdges s.val).reducedLaplacian B ℤ).det =
      (by classical exact if (G.restrictEdges s.val).ReachesBoundary B then 1 else 0) := by
  classical
  by_cases hr : (G.restrictEdges s.val).ReachesBoundary B
  · rw [ite_eq_left hr]
    have hn := ((G.restrictEdges s.val).reducedLaplacian_int_det_ne_zero_iff B).mpr hr
    exact (G.reducedLaplacian_restrictEdges_det_zero_or_one B s).resolve_left hn
  · rw [ite_eq_right hr]
    exact (G.restrictEdges s.val).reducedLaplacian_int_det_eq_zero_of_not_reachesBoundary B hr

variable [Fintype E]

/-- Edge selections of interior cardinality whose spanning restriction reaches the boundary. -/
noncomputable def Network.rootedEdgeSelections (G : Network V E) (B : Finset V) :
    Finset {s : Finset E // s.card = Fintype.card {v : V // v ∉ B}} := by
  classical
  exact Finset.univ.filter (fun s => (G.restrictEdges s.val).ReachesBoundary B)

omit [DecidableEq E] in
/-- The reduced integer Laplacian determinant counts rooted edge selections. -/
theorem Network.reducedLaplacian_det_eq_card_rootedEdgeSelections
    (G : Network V E) (B : Finset V) :
    (G.reducedLaplacian B ℤ).det = (G.rootedEdgeSelections B).card := by
  classical
  calc
    _ = ∑ s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ B}},
        ((G.restrictEdges s.val).reducedLaplacian B ℤ).det :=
      G.reducedLaplacian_det_eq_sum_restrictEdges B ℤ
    _ = ∑ s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ B}},
        (if (G.restrictEdges s.val).ReachesBoundary B then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro s _
      exact G.reducedLaplacian_restrictEdges_det_eq_indicator B s
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [Network.rootedEdgeSelections]

end Determinants

end Theorie.Reseaux
