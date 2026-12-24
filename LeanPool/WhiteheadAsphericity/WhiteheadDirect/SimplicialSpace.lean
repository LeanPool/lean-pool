/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Mesh
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TopologyImports

/-!
# A weak realization of a two-dimensional simplicial complex

The family may be infinite and need only list generating faces. Coordinates
identify common subfaces. The topology is final for the simplex charts.
-/

@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect

/-- A simplicial realization specified by a family of finite generating faces. -/
structure Simplices (J T : Type*) where
  /-- The set of vertices of a generating face. -/
  face : T → Finset J
  cover : ∀ i, ∃ t, i ∈ face t
  small : ∀ t, (face t).card ≤ 3

namespace Simplices

variable {J T : Type*} (D : Simplices J T)

/-- The barycentric coordinate vectors supported on the given generating face. -/
def simplex (t : T) : Set (J → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ (∑ i ∈ D.face t, y i) = 1 ∧ ∀ i, i ∉ D.face t → y i = 0}

theorem convex (t : T) : Convex ℝ (D.simplex t) := by
  rintro y ⟨hy,sy,zy⟩ z ⟨hz,sz,zz⟩ a b ha hb h
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hy i)) (mul_nonneg hb (hz i)),?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,sy,sz,mul_one,h]
  · intro i hi
    simp [zy i hi,zz i hi]

/-- The union of the simplices equipped with the weak topology. -/
@[ext]
structure Space where
  /-- The barycentric coordinate function of a point in the realization. -/
  val : J → ℝ
  property : ∃ t, val ∈ D.simplex t

/-- Include a simplex into the realization. -/
def chart (t : T) (x : D.simplex t) : D.Space := ⟨x.val,t,x.property⟩

/-- Present the realization as a quotient of the disjoint union of its simplices. -/
def q : (Σ t, D.simplex t) → D.Space := fun p => D.chart p.1 p.2

instance : TopologicalSpace D.Space := TopologicalSpace.coinduced D.q inferInstance

theorem quotient : IsQuotientMap D.q := by
  refine ⟨⟨rfl⟩,?_⟩
  rintro ⟨y,t,hy⟩
  exact ⟨⟨t,⟨y,hy⟩⟩,rfl⟩

theorem continuous_chart (t : T) : Continuous (D.chart t) :=
  D.quotient.continuous.comp continuous_sigmaMk

theorem continuous_val : Continuous (fun y : D.Space => y.val) :=
  D.quotient.continuous_iff.mpr (continuous_sigma_iff.mpr fun _ => continuous_subtype_val)

instance localPath : LocallyPathConnectedSpace D.Space := by
  let (t : T) : LocallyPathConnectedSpace (D.simplex t) := (D.convex t).locallyPathConnectedSpace _
  exact D.quotient.locallyPathConnectedSpace

/-- The open star where the specified vertex has strictly positive weight. -/
def star (i : J) : Set D.Space := {y | 0 < y.val i}

theorem opened (i : J) : IsOpen (D.star i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp D.continuous_val)

theorem support (y : D.Space) : ∃ t, ∀ i, y ∈ D.star i → i ∈ D.face t := by
  obtain ⟨t,_,_,hz⟩ := y.property
  exact ⟨t,fun i hi => by_contra fun hn => ne_of_gt hi (hz i hn)⟩

theorem covered (y : D.Space) : ∃ i, y ∈ D.star i := by
  obtain ⟨t,nonneg,one,_⟩ := y.property
  by_contra hn
  have zero (i : J) : y.val i = 0 := le_antisymm (not_lt.mp fun hi => hn ⟨i,hi⟩) (nonneg i)
  simp [zero] at one

theorem refines (t : T) (h : (D.face t).Nonempty) :
    ∃ y : D.Space, ∀ i, i ∈ D.face t → y ∈ D.star i := by
  classical
  have hp : (0 : ℝ) < (D.face t).card := by exact_mod_cast Finset.card_pos.mpr h
  let y (i : J) := if i ∈ D.face t then ((D.face t).card : ℝ)⁻¹ else 0
  have mem : y ∈ D.simplex t := by
    refine ⟨fun i => ite_nonneg (inv_nonneg.mpr hp.le) le_rfl,?_,fun i hi => ite_eq_right hi⟩
    simp [y,nsmul_eq_mul,hp.ne']
  refine ⟨⟨y,t,mem⟩,fun i hi => ?_⟩
  change 0 < y i
  simp [y,hi,hp]

theorem star_nonempty (i : J) : (D.star i).Nonempty := by
  obtain ⟨t,hi⟩ := D.cover i
  obtain ⟨y,hy⟩ := D.refines t ⟨i,hi⟩
  exact ⟨y,hy i hi⟩

theorem order : Mesh.OrderThree D.star := by
  classical
  intro i j k l y hi hj hk hl
  obtain ⟨t,h⟩ := D.support y
  by_contra hn
  push Not at hn
  have sub : ({i,j,k,l} : Finset J) ⊆ D.face t := by
    intro m hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact h _ hi
    · exact h _ hj
    · exact h _ hk
    · exact h _ hl
  have card := (Finset.card_le_card sub).trans (D.small t)
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hn
  simp [hij,hik,hil,hjk,hjl,hkl] at card

end Simplices
end WhiteheadDirect
