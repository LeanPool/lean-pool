/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Nerve
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RefineComponents

/-!
# Exact stars for a finite refinement by components

On a selected component use the original coordinate function, setting it
to zero off that component. A boundary point cannot be in the original
open set, so taking the positive part makes this operation continuous.
Normalization preserves all the positive sets, including when a point
belongs to several of the original open sets.
-/

@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect

variable {X J K : Type*} [TopologicalSpace X]

/-- Divide a finite family of nonnegative continuous functions by its
pointwise sum without changing any of the positive sets. -/
theorem normalize_weights [Fintype K] (V : K → Set X) (cov : ∀ x, ∃ i, x ∈ V i)
    (b : K → C(X, ℝ)) (nn : ∀ i x, 0 ≤ b i x) (pos : ∀ i x, 0 < b i x ↔ x ∈ V i) :
    ∃ w : C(X,K → ℝ), (∀ x i, 0 ≤ w x i) ∧ (∀ x, (∑ i, w x i) = 1) ∧
      ∀ x i, 0 < w x i ↔ x ∈ V i := by
  let total (x : X) := ∑ i, b i x
  have ht : Continuous total := continuous_finsetSum _ fun i _ => (b i).continuous
  have htpos (x : X) : 0 < total x := by
    obtain ⟨i,hi⟩ := cov x
    exact lt_of_lt_of_le ((pos i x).mpr hi)
      (Finset.single_le_sum (f := fun k => b k x) (fun k _ => nn k x) (Finset.mem_univ i))
  refine ⟨⟨fun x i => b i x / total x,continuous_pi fun i =>
    (b i).continuous.div ht (fun x => (htpos x).ne')⟩,
    fun x i => div_nonneg (nn i x) (htpos x).le,?_,?_⟩
  · intro x
    change (∑ i, b i x / total x) = 1
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ (htpos x).ne'
  · intro x i
    change 0 < b i x / total x ↔ x ∈ V i
    rw [lt_div_iff₀ (htpos x),zero_mul,pos]

variable [LocallyPathConnectedSpace X]

/-- Extend one coordinate by zero away from a given path component. -/
theorem component_weight {U V : Set X} (op : IsOpen U) (b : C(X, ℝ))
    (pos : ∀ x, 0 < b x ↔ x ∈ U) (comp : ∃ x ∈ U, V = pathComponentIn U x) :
    ∃ f : C(X,ℝ), (∀ x, 0 ≤ f x) ∧ (∀ x, 0 < f x ↔ x ∈ V) ∧
      ∀ x ∈ V, f x = b x := by
  classical
  obtain ⟨u,_,rfl⟩ := comp
  let V := pathComponentIn U u
  let f (x : X) := if x ∈ V then max (b x) 0 else 0
  have hc : Continuous f := by
    refine Continuous.if ?_ (b.continuous.max continuous_const) continuous_const
    intro x hx
    have hout : x ∉ U := frontier_pathComponentIn_outside op u hx
    exact max_eq_right (not_lt.mp (mt (pos x).mp hout))
  have hi (x : X) (hx : x ∈ V) : f x = b x := by
    have hp := (pos x).mpr (pathComponentIn_subset hx)
    exact (ite_eq_left hx).trans (max_eq_left hp.le)
  refine ⟨⟨f,hc⟩,?_,?_,hi⟩
  · intro x
    change 0 ≤ f x
    unfold f
    split
    · exact le_max_right _ _
    · exact le_rfl
  · intro x
    change 0 < f x ↔ x ∈ V
    by_cases h : x ∈ V
    · exact iff_of_true (by rw [hi x h]; exact (pos x).mpr (pathComponentIn_subset h)) h
    · simp [f,h]

theorem component_weights [Fintype K] (U : J → Set X) (op : ∀ j, IsOpen (U j))
    (b : C(X, J → ℝ)) (pos : ∀ x j, 0 < b x j ↔ x ∈ U j)
    (V : K → Set X) (φ : K → J) (cov : ∀ x, ∃ i, x ∈ V i)
    (comp : ∀ i, ∃ x ∈ U (φ i), V i = pathComponentIn (U (φ i)) x) :
    ∃ w : C(X,K → ℝ), (∀ x i, 0 ≤ w x i) ∧ (∀ x, (∑ i, w x i) = 1) ∧
      ∀ x i, 0 < w x i ↔ x ∈ V i := by
  let d (i : K) : C(X,ℝ) :=
    ⟨fun x => b x (φ i),(continuous_apply (φ i)).comp b.continuous⟩
  choose f nn hp _ using fun i => component_weight (op (φ i)) (d i)
    (fun x => pos x (φ i)) (comp i)
  exact normalize_weights V cov f nn hp

theorem refine_nerve [CompactSpace X] (U : J → Set X) (op : ∀ j, IsOpen (U j))
    (cov : ∀ x, ∃ j, x ∈ U j) (b : C(X, J → ℝ)) (pos : ∀ x j, 0 < b x j ↔ x ∈ U j) :
    ∃ (n : ℕ) (V : Fin n → Set X) (φ : Fin n → J) (f : C(X,Nerve V)),
      (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
      (∀ i, IsPathConnected (V i)) ∧ (∀ i, V i ⊆ U (φ i)) ∧
      (∀ i j x, x ∈ V i → x ∈ V j → φ i = φ j → i = j) ∧
      ∀ i, f ⁻¹' Nerve.star V i = V i := by
  obtain ⟨n,V,φ,vo,vc,vp,vs,vu,comp⟩ := refine_components_full U op cov
  obtain ⟨w,nn,ht,hp⟩ := component_weights U op b pos V φ vc comp
  have mem (x : X) : w x ∈ Nerve V :=
    ⟨nn x,ht x,x,fun i hi => (hp x i).mp (lt_of_le_of_ne (nn x i) (Ne.symm hi))⟩
  refine ⟨n,V,φ,⟨fun x => ⟨w x,mem x⟩,w.continuous.subtype_mk _⟩,vo,vc,vp,vs,vu,?_⟩
  intro i
  exact Set.ext fun x => hp x i

end WhiteheadDirect
