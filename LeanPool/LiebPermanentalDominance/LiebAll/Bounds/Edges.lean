/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Circuit
public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Matching
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Matching the first edge of each oriented cycle -/

public section

namespace Lieb.Phase
open Finset Matching
variable {a b n : ℕ}

open scoped Classical in
/-- Identifies the pair of endpoints of each edge with the corresponding fixed or free slot. -/
def endsEquiv (a b : ℕ) : (Fin a ⊕ Fin b) × Bool ≃ Fixed a b ⊕ Fin b where
  toFun
    | (.inl i,t) => .inl (.inl (i,t))
    | (.inr i,false) => .inl (.inr i)
    | (.inr i,true) => .inr i
  invFun
    | .inl (.inl (i,t)) => (.inl i,t)
    | .inl (.inr i) => (.inr i,false)
    | .inr i => (.inr i,true)
  left_inv := by rintro ⟨(i|i),(_|_)⟩ <;> rfl
  right_inv := by rintro ((⟨i,t⟩|i)|i) <;> rfl

open scoped Classical in
/-- The vertex at a specified end of a labeled edge. -/
def point (v : Fixed a b ⊕ Fin b ↪ Fin n) (j : Fin (a + b)) (t : Bool) :=
  v (endsEquiv a b (finSumFinEquiv.symm j, t))

open scoped Classical in
theorem point_inj (v : Fixed a b ⊕ Fin b ↪ Fin n) {i j : Fin (a + b)} {s t : Bool}
    (h : point v i s = point v j t) : i = j ∧ s = t := by
  have he := (endsEquiv a b).injective (v.injective h)
  exact ⟨finSumFinEquiv.symm.injective (congrArg Prod.fst he), congrArg Prod.snd he⟩

open scoped Classical in
/-- The injective list of ordered edges obtained from distinct endpoint labels. -/
def edgeList (v : Fixed a b ⊕ Fin b ↪ Fin n) : Fin (a+b) ↪ Fin n × Fin n :=
  ⟨fun j => (point v j false,point v j true),
    fun _ _ h => (point_inj v (congrArg Prod.fst h)).1⟩

open scoped Classical in
theorem edgeList_inj : Function.Injective (@edgeList a b n) := by
  intro v w h
  apply DFunLike.ext; intro i
  obtain ⟨⟨j,t⟩,rfl⟩ := (endsEquiv a b).surjective i
  have he : (point v (finSumFinEquiv j) false, point v (finSumFinEquiv j) true) =
      (point w (finSumFinEquiv j) false, point w (finSumFinEquiv j) true) :=
    DFunLike.congr_fun h _
  simp only [point, Equiv.symm_apply_apply] at he
  cases t
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

open scoped Classical in
theorem edgeList_mem (v : Fixed a b ⊕ Fin b ↪ Fin n) :
    univ.map (edgeList v) ∈ matchings n (a+b) := by
  rw [mem_matchings]
  refine ⟨⟨?_, by simp⟩, ?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    exact mem_filter.mpr ⟨mem_univ _, fun h => Bool.false_ne_true (point_inj v h).2⟩
  · intro e he e' he' h
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    obtain ⟨j,_,rfl⟩ := mem_map.mp he'
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [ends, mem_insert, mem_singleton, edgeList] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with hy|hy <;>
      exact h (congrArg (edgeList v) (point_inj v hy).1)

open scoped Classical in
/-- The product of weights for all short edges and all pairs of path endpoints. -/
@[expose] noncomputable def edgeProduct (w : Fin n × Fin n → ℝ) (v : Fixed a b ⊕ Fin b ↪ Fin n) :=
  (∏ i, w (v (.inl (.inl (i,false))), v (.inl (.inl (i,true))))) *
    ∏ i, w (v (.inl (.inr i)), v (.inr i))

open scoped Classical in
/-- The ratio of ordered sampling without replacement to sampling with replacement from half the
vertices. -/
@[expose] noncomputable def saving (n r : ℕ) : ℝ :=
  ((n/2).descFactorial r : ℝ) / ((n/2 : ℕ) : ℝ)^r

open scoped Classical in
theorem edges_bound (hb : a + b ≤ n / 2) (w : Fin n × Fin n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∑ v : Fixed a b ⊕ Fin b ↪ Fin n, edgeProduct w v ≤
      saving n (a+b) * (∑ e ∈ edges n, w e)^(a+b) := by
  have h (v : Fixed a b ⊕ Fin b ↪ Fin n) : edgeProduct w v = ∏ i, w (edgeList v i) := by
    rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    simp only [edgeList, Function.Embedding.coeFn_mk, point, Equiv.symm_apply_apply]
    rfl
  simp_rw [h]
  refine le_trans ?_ (matching_bound hb w hw)
  rw [← sum_image (f := fun u : Fin (a+b) ↪ Fin n × Fin n => ∏ i, w (u i))
    edgeList_inj.injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _,edgeList_mem v⟩
  · exact fun _ _ _ => prod_nonneg fun _ _ => hw _

end Lieb.Phase
