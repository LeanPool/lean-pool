/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordTwin

/-! # Coord Part -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
/-- The vertices of `S` not adjacent to `v`, which form its class in a complete multipartite
shadow. -/
def coordClass (G : V → V → Prop) (S : Finset V) (v : V) : Finset V :=
  S.filter fun u => ¬adj G v u

open scoped Classical in
/-- Quadratic cost of a part of size `t` in the multipartite calculation. -/
def coordPartCost (n t : ℤ) : ℤ := (t - n) * (t - 2 * n)

open scoped Classical in
theorem coord_class_card (G : V → V → Prop) (S : Finset V) (v : V) :
    ((coordClass G S v).card: ℤ) = (S.card : ℤ) - deg (adj G) S v := by
  have h := coord_deg_compl (adj G) S v
  have he : deg (fun x y => ¬adj G x y) S v = ((coordClass G S v).card: ℤ) := by
    calc
      _ = ∑ _y ∈ coordClass G S v, (1 : ℤ) := by
        rw [coordClass, sum_filter]
        exact sum_congr rfl fun y _ => by simp [bit]
      _ = _ := by simp
  omega

open scoped Classical in
theorem coord_flat_tri (G : V → V → Prop) (S : Finset V) (hf : coordFlat G S) :
    tri6 (adj G) S = 2 * squares (adj G) S - (S.card : ℤ) * links G S S := by
  let R := adj G
  have he (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (z : V) (hz : z ∈ S) :
      bit (R x y) * bit (R x z) * bit (R y z) =
      bit (R x y) * bit (R x z) + bit (R x y) * bit (R y z) - bit (R x y) := by
    by_cases hxy : R x y
    · by_cases hxz : R x z
      · simp [bit, hxy, hxz]
      have hyz : R y z := Or.symm ((hf x hx z hz hxz y hy).mp hxy)
      simp [bit, hxy, hxz, hyz]
    · simp [bit, hxy]
  have h1 : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, bit (R x y) * bit (R x z)) = squares R S := by
    unfold squares deg
    simp only [← mul_sum, ← sum_mul]
    exact sum_congr rfl fun x _ => by ring
  have h2 : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, bit (R x y) * bit (R y z)) = squares R S := by
    rw [sum_comm, ← h1]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [show R y x = R x y from propext or_comm]
  have h3' : (∑ x ∈ S, ∑ y ∈ S, ∑ _z ∈ S, bit (R x y)) = (S.card : ℤ) * links G S S := by
    simp only [sum_const, nsmul_eq_mul, ← mul_sum]
    rfl
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
        (bit (R x y) * bit (R x z) + bit (R x y) * bit (R y z) - bit (R x y)) :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz =>
        he x hx y hy z hz
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib]
      rw [h1, h2, h3', two_mul]

open scoped Classical in
theorem coord_flat_h3 {G : V → V → Prop} (ho : oriented G) (S : Finset V) (n : ℤ)
    (hs : (S.card : ℤ) = 3 * n) (hf : coordFlat G S) :
    h3 G S n = -∑ x ∈ S, coordPartCost n ((coordClass G S x).card : ℤ) := by
  have ht : (∑ x ∈ S, coordPartCost n ((coordClass G S x).card : ℤ)) =
      squares (adj G) S - 3 * n * links G S S + (S.card : ℤ) * (2 * n ^ 2) := by
    calc
      _ = ∑ x ∈ S, ((deg (adj G) S x) ^ 2 - 3 * n * deg (adj G) S x + 2 * n ^ 2) := by
        refine sum_congr rfl fun x _ => ?_
        rw [coord_class_card, hs, coordPartCost]
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        unfold squares links
        ring
  rw [ht, h3, coord_flat_tri G S hf, links_diag ho, hs]
  ring

open scoped Classical in
theorem coord_class_eq {G : V → V → Prop} {S : Finset V} (hf : coordFlat G S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ coordClass G S x) :
    coordClass G S y = coordClass G S x := by
  obtain ⟨hyS, hxy⟩ := mem_filter.mp hy
  ext z
  by_cases hz : z ∈ S
  · simp only [coordClass, mem_filter, hf x hx y hyS hxy z hz]
  · simp [coordClass, hz]

open scoped Classical in
theorem coord_class_out {G : V → V → Prop} {S : Finset V} (hf : coordFlat G S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S \ coordClass G S x) :
    coordClass G S y ⊆ S \ coordClass G S x := by
  obtain ⟨hyS, hyX⟩ := mem_sdiff.mp hy
  intro z hz
  refine mem_sdiff.mpr ⟨(mem_filter.mp hz).1, ?_⟩
  intro hzX
  have hyz : ¬adj G y z := (mem_filter.mp hz).2
  have hy' : y ∈ coordClass G S z :=
    mem_filter.mpr ⟨hyS, fun h => hyz (Or.symm h)⟩
  rw [coord_class_eq hf hx hzX] at hy'
  exact hyX hy'

open scoped Classical in
theorem coord_class_arcs {G : V → V → Prop} {S : Finset V}
    (hf : coordFlat G S) {x : V} (hx : x ∈ S) :
    arcs G (coordClass G S x) = 0 := by
  refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
  have hc : v ∈ coordClass G S u := by rw [coord_class_eq hf hx hu]; exact hv
  have hn : ¬G u v := fun h => (mem_filter.mp hc).2 (Or.inl h)
  simp [bit, hn]

open scoped Classical in
theorem coord_class_small {G : V → V → Prop} {S : Finset V} {n : ℤ}
    (hf : coordFlat G S) (h0 : ¬hasCore G S n)
    {x y : V} (hx : x ∈ S) (hn : n < ((coordClass G S x).card : ℤ))
    (hy : y ∈ S \ coordClass G S x) :
    ((coordClass G S y).card: ℤ) ≤ n := by
  have hyS := (mem_sdiff.mp hy).1
  have hsub := coord_class_out hf hx hy
  have hm : miss G (coordClass G S x) (coordClass G S y) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have hv' : v ∉ coordClass G S u := by
      rw [coord_class_eq hf hx hu]
      exact (mem_sdiff.mp (hsub hv)).2
    have ht : ¬¬adj G u v := fun h => hv' (mem_filter.mpr ⟨(mem_filter.mp hv).1, h⟩)
    exact ite_eq_right ht
  by_contra! hny
  apply h0
  refine ⟨coordClass G S x, coordClass G S y, filter_subset _ _, filter_subset _ _,
    (sdiff_disjoint.mono_left hsub).symm, hn, hny, ?_⟩
  rw [score, err, coord_class_arcs hf hx, coord_class_arcs hf hyS, hm]
  simpa using mul_pos (sub_pos.mpr hn) (sub_pos.mpr hny)

end Fdf
