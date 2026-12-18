/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Geometry

/-!
# The geometric nerve of a finite family

A point has nonnegative barycentric coordinates, of total weight one.
Its positive coordinates index a family of sets with a common point.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

variable {X J : Type*} [Fintype J]

/-- Barycentric vectors with support contained in a nonempty intersection of cover members. -/
def Nerve (V : J → Set X) : Set (J → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ (∑ j, y j) = 1 ∧ ∃ x : X, ∀ j, y j ≠ 0 → x ∈ V j}

namespace Nerve

variable (V : J → Set X)

/-- The part of the nerve where the corresponding barycentric coordinate is positive. -/
def star (j : J) : Set (Nerve V) := {y | 0 < y.val j}

theorem opened (i : J) : IsOpen (star V i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

theorem cover (y : Nerve V) : ∃ i, y ∈ star V i := by
  by_contra hn
  have h (i : J) : y.val i = 0 := le_antisymm
    (not_lt.mp fun hi => hn ⟨i,hi⟩) (y.property.1 i)
  have he := y.property.2.1
  simp [h] at he

theorem mem_star_iff (i : J) (y : Nerve V) : y ∈ star V i ↔ y.val i ≠ 0 :=
  ⟨fun h => ne_of_gt h,fun h => lt_of_le_of_ne (y.property.1 i) (Ne.symm h)⟩

theorem overlap_witness (i j : J) (h : (star V i ∩ star V j).Nonempty) :
    (V i ∩ V j).Nonempty := by
  obtain ⟨y,hi,hj⟩ := h
  obtain ⟨x,hx⟩ := y.property.2.2
  exact ⟨x,hx i ((mem_star_iff _ _ _).mp hi),hx j ((mem_star_iff _ _ _).mp hj)⟩

variable {V} {Y : Type*} [TopologicalSpace Y]

/-- Interpolate two barycentric vectors coordinate by coordinate. -/
def blend (t : I) (a b : J → ℝ) (i : J) := (1 - (t : ℝ)) * a i + (t : ℝ) * b i

omit [Fintype J] in
theorem blend_continuous {t : Y → I} {a b : Y → J → ℝ}
    (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => blend (t y) (a y) (b y)) := by
  refine continuous_pi fun i => ?_
  have h := continuous_subtype_val.comp ht
  exact ((continuous_const.sub h).mul ((continuous_apply i).comp ha)).add
    (h.mul ((continuous_apply i).comp hb))

theorem blend_mem (t : I) (a b : Nerve V)
    (h : ∃ x, ∀ j, a.val j ≠ 0 ∨ b.val j ≠ 0 → x ∈ V j) :
    blend t a.val b.val ∈ Nerve V := by
  obtain ⟨x,hx⟩ := h
  refine ⟨fun j => add_nonneg
    (mul_nonneg (sub_nonneg.mpr t.property.2) (a.property.1 j))
    (mul_nonneg t.property.1 (b.property.1 j)),?_,x,?_⟩
  · simp only [blend,Finset.sum_add_distrib,← Finset.mul_sum,a.property.2.1,b.property.2.1]
    ring
  · intro j hj
    apply hx
    by_contra h
    push Not at h
    exact hj (by simp [blend,h.1,h.2])

theorem homotopic (f g : C(Y, Nerve V))
    (h : ∀ y, ∃ x, ∀ j, (f y).val j ≠ 0 ∨ (g y).val j ≠ 0 → x ∈ V j) :
    f.Homotopic g := by
  refine ⟨{
    toFun := fun p => ⟨_,blend_mem p.1 (f p.2) (g p.2) (h p.2)⟩
    continuous_toFun := (blend_continuous continuous_fst
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
      (continuous_subtype_val.comp (g.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro y
    exact Subtype.ext (funext fun j => by simp [blend])
  · intro y
    exact Subtype.ext (funext fun j => by simp [blend])

omit [Fintype J] in
private theorem blend_pos (t : I) (a b : J → ℝ) (i : J) (ha : 0 < a i) (hb : 0 < b i) :
    0 < blend t a b i := by
  rcases t.property.2.lt_or_eq with ht|ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) ha) (mul_nonneg t.property.1 hb.le)
  · simpa only [blend,ht,sub_self,zero_mul,one_mul,zero_add] using hb

variable (V)

theorem pair_contractible (i j : J) (h : (V i ∩ V j).Nonempty) :
    ContractibleSpace ↥(star V i ∩ star V j) := by
  classical
  obtain ⟨x,hi,hj⟩ := h
  let c : J → ℝ := fun k => (if i = k then 1 / 2 else 0) + (if j = k then 1 / 2 else 0)
  have hc : ∀ k, c k ≠ 0 → i = k ∨ j = k := by
    intro k hk
    by_contra hn
    obtain ⟨ha,hb⟩ := not_or.mp hn
    exact hk (by simp [c,ha,hb])
  have ci : 0 < c i := by simp only [c,ite_true]; split <;> norm_num
  have cj : 0 < c j := by simp only [c,ite_true]; split <;> norm_num
  have mem : c ∈ Nerve V := by
    refine ⟨?_,?_,x,?_⟩
    · intro k
      unfold c
      split_ifs <;> norm_num
    · simp [c,Finset.sum_add_distrib]
      norm_num
    · intro k hk
      rcases hc k hk with rfl|rfl
      · exact hi
      · exact hj
  let D := star V i ∩ star V j
  let z : D := ⟨⟨c,mem⟩,ci,cj⟩
  have share (y : D) : ∃ w, ∀ k, y.val.val k ≠ 0 ∨ c k ≠ 0 → w ∈ V k := by
    obtain ⟨w,hw⟩ := y.val.property.2.2
    refine ⟨w,fun k h => hw k (h.elim id fun hk => ?_)⟩
    rcases hc k hk with rfl|rfl
    · exact ne_of_gt y.property.1
    · exact ne_of_gt y.property.2
  let g (p : I × D) : D :=
    ⟨⟨_,blend_mem p.1 p.2.val z.val (share p.2)⟩,
      blend_pos p.1 p.2.val.val c i p.2.property.1 ci,
      blend_pos p.1 p.2.val.val c j p.2.property.2 cj⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨z,⟨{
    toFun := g
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · exact ((blend_continuous continuous_fst
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const).subtype_mk _).subtype_mk _
  · intro y
    exact Subtype.ext (Subtype.ext (funext fun k => by simp [g,blend]))
  · intro y
    exact Subtype.ext (Subtype.ext (funext fun k => by simp [g,z,blend]))

theorem star_contractible (i : J) (h : (V i).Nonempty) : ContractibleSpace (star V i) := by
  exact (congrArg (fun S : Set (Nerve V) => ContractibleSpace S) (inter_self (star V i))).mp
    (pair_contractible V i i (by rwa [inter_self]))

theorem overlap (i j : J) (h : (star V i ∩ star V j).Nonempty) :
    IsPathConnected (star V i ∩ star V j) := by
  let := pair_contractible V i j (overlap_witness V i j h)
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end Nerve
end WhiteheadDirect
