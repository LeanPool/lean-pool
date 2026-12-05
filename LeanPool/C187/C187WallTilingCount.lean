/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import LeanPool.C187.C187LongitudinalWedges

/-! # Wall tiling count -/

@[expose] public section

open Set

namespace C187.PassB

variable {N M : ℕ}

theorem longitudinalFirst_relabel_perm (p : SpeciesPermutations N M) (x : Configuration N M)
    (i : Fin N) : longitudinalFirst (relabel p x) i = longitudinalFirst x (p.1.symm i) := by
  have h : (particleRelabel p).symm (Fin.castAdd M i) = Fin.castAdd M (p.1.symm i) := by
    apply (particleRelabel p).injective
    simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
  simp [longitudinalFirst, trapAxis, h]

theorem longitudinalSecond_relabel_perm (p : SpeciesPermutations N M) (x : Configuration N M)
    (i : Fin M) : longitudinalSecond (relabel p x) i = longitudinalSecond x (p.2.symm i) := by
  have h : (particleRelabel p).symm (Fin.natAdd N i) = Fin.natAdd N (p.2.symm i) := by
    apply (particleRelabel p).injective
    simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
  simp [longitudinalSecond, trapAxis, h]

/-- Whole-particle relabeling acts by left multiplication on chamber labels. -/
theorem relabel_mem_longitudinalWedge_mul {p : SpeciesPermutations N M} {x : Configuration N M}
    (hx : x ∈ longitudinalWedge p) (q : SpeciesPermutations N M) :
    relabel q x ∈ longitudinalWedge (q * p) := by
  constructor
  · intro i j hij
    simpa [Function.comp_apply, longitudinalFirst_relabel_perm, Equiv.Perm.mul_apply] using hx.1 hij
  · intro i j hij
    simpa [Function.comp_apply, longitudinalSecond_relabel_perm, Equiv.Perm.mul_apply] using
        hx.2 hij

/-- Vanishing on every longitudinal wall confines every nonzero connected
component to one ordering wedge. -/
theorem component_subset_longitudinalWedge {f : Configuration N M → ℝ}
    (hwalls : ∀ x, f x ≠ 0 → OffLongitudinalWalls x)
    {p : SpeciesPermutations N M} {x : Configuration N M} (hn : f x ≠ 0)
    (hx : x ∈ longitudinalWedge p) :
    connectedComponentIn {z | f z ≠ 0} x ⊆ longitudinalWedge p := by
  intro y hy
  have hx' : x ∈ connectedComponentIn {z | f z ≠ 0} x :=
    mem_connectedComponentIn hn
  have lt_of_base (i j : Fin (N + M))
      (hne : ∀ z ∈ connectedComponentIn {z | f z ≠ 0} x, z (i, 0) ≠ z (j, 0))
      (hlt : x (i, 0) < x (j, 0)) : y (i, 0) < y (j, 0) := by
    by_contra! h
    obtain ⟨z, hz, heq⟩ := isPreconnected_connectedComponentIn.intermediate_value₂ hx' hy
      (PiLp.continuous_apply 2 _ (i, 0)).continuousOn
      (PiLp.continuous_apply 2 _ (j, 0)).continuousOn hlt.le h
    exact hne z hz heq
  constructor
  · intro i j hij
    exact lt_of_base _ _ (fun z hz heq ↦ hij.ne (p.1.injective
      ((hwalls z (connectedComponentIn_subset _ _ hz)).1 heq))) (hx.1 hij)
  · intro i j hij
    exact lt_of_base _ _ (fun z hz heq ↦ hij.ne (p.2.injective
      ((hwalls z (connectedComponentIn_subset _ _ hz)).2 heq))) (hx.2 hij)

/-- A single permutation orbit of nodal domains has one member per ordering
wedge once longitudinal collision walls are zeros. -/
theorem natCard_nodalDomains_of_wall_vanishing_and_tiling {f : Configuration N M → ℝ}
    (ha : SeparatelyAntisymmetric f) (base : {x : Configuration N M // f x ≠ 0})
    (hwalls : ∀ x, f x ≠ 0 → OffLongitudinalWalls x)
    (htile : permutationNodalOrbit ha base = univ) :
    Nat.card (NodalDomains f) = N.factorial * M.factorial := by
  let F (p : SpeciesPermutations N M) : NodalDomains f := relabelNonzero ha p base
  obtain ⟨r, hr⟩ := exists_longitudinalWedge (hwalls base.val base.property)
  have hsurj : Function.Surjective F := by
    intro d
    have hm : d ∈ permutationNodalOrbit ha base := by rw [htile]; exact mem_univ _
    exact hm
  have hinj : Function.Injective F := by
    intro p q heq
    let yp := relabelNonzero ha p base
    let yq := relabelNonzero ha q base
    have hp : yp.val ∈ longitudinalWedge (p * r) := relabel_mem_longitudinalWedge_mul hr p
    have hq : yq.val ∈ longitudinalWedge (q * r) := relabel_mem_longitudinalWedge_mul hr q
    have hm : yp ∈ connectedComponent yq := ConnectedComponents.coe_eq_coe'.1 heq
    have hc : yp.val ∈ connectedComponentIn {z | f z ≠ 0} yq.val := by
      rw [connectedComponentIn_eq_image yq.property]
      exact ⟨yp, hm, rfl⟩
    have hq' := component_subset_longitudinalWedge hwalls yq.property hq hc
    have hlabels : p * r = q * r := by
      obtain ⟨h₁, h₂⟩ := hwalls yp.val yp.property
      exact Prod.ext
        (Equiv.ext fun i ↦ h₁ (congrFun (Tuple.unique_monotone hp.1.monotone hq'.1.monotone) i))
        (Equiv.ext fun i ↦ h₂ (congrFun (Tuple.unique_monotone hp.2.monotone hq'.2.monotone) i))
    exact mul_right_cancel hlabels
  rw [Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩).symm]
  simp [SpeciesPermutations, Nat.card_eq_fintype_card, Fintype.card_perm]

end C187.PassB
