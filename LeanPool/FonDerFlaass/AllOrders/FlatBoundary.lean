/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedCore
public import LeanPool.FonDerFlaass.AllOrders.ShiftedDefs

/-!
# Equality on a complete multipartite shadow

If one class exceeds the threshold and a second class attains it, those
classes are an error - free zero core. Excluding that case makes the
multipartite upper estimate strict.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {S : Finset V} {t s : ℤ}

open scoped Classical in
private theorem smaller_class (hf : coordFlat G S) (hn : ¬hasCore G S t)
    (hw : ¬WeakCore G S t) {x y : V} (hx : x ∈ S)
    (ha : t < ((coordClass G S x).card : ℤ)) (hy : y ∈ S \ coordClass G S x) :
    ((coordClass G S y).card : ℤ) < t := by
  have hsub := coord_class_out hf hx hy
  apply lt_of_le_of_ne (coord_class_small hf hn hx ha hy)
  intro he
  have hm : miss G (coordClass G S x) (coordClass G S y) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have hne : v ∉ coordClass G S u := by
      rw [coord_class_eq hf hx hu]
      exact (mem_sdiff.mp (hsub hv)).2
    exact ite_eq_right (fun h => hne (mem_filter.mpr ⟨(mem_filter.mp hv).1, h⟩))
  apply hw
  refine ⟨coordClass G S x, coordClass G S y, filter_subset _ _, filter_subset _ _,
    (sdiff_disjoint.mono_left hsub).symm, ha.le, he.ge, by omega, ?_⟩
  rw [score, err, coord_class_arcs hf hx, coord_class_arcs hf (mem_sdiff.mp hy).1, hm, he]
  ring

open scoped Classical in
theorem shiftedH3_flat_weak (ho : oriented G) (ht : 0 < t) (hs : 0 < s)
    (hN : (S.card : ℤ) = 3 * t + 2 * s) (hf : coordFlat G S) (hn : ¬hasCore G S t)
    (hpos : 0 ≤ shiftedH3 G S t s) : WeakCore G S t := by
  by_contra hwk
  have hstrict := (shiftedH3_flat_bounds ho S t s ht.le hs.le hN hf hn).2 ht hs
  exact (not_lt_of_ge hpos) (hstrict fun _ hx ha _ hy => smaller_class hf hn hwk hx ha hy)

end FonDerFlaassV2
