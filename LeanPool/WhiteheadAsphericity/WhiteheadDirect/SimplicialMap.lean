/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialSpace

/-!
# Inclusion of a simplicial subcomplex

A generating face only needs to be contained in some ambient face.
Extend coordinates by zero. Continuity for the weak topology follows
by checking the simplex charts individually.
-/
@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect.Simplices
universe u

variable {K L J T : Type*} (D : Simplices K L) (M : Simplices J T)

/-- A vertex injection carrying each generating face into an ambient face. -/
structure Inclusion where
  /-- The injection on vertex indices. -/
  vertex : K → J
  inj : Function.Injective vertex
  faces : ∀ l, ∃ t, ∀ i, i ∈ D.face l → vertex i ∈ M.face t

namespace Inclusion
variable {D M} (e : D.Inclusion M)

open scoped Classical in
/-- Push the source weights to the ambient vertices, assigning zero outside the image. -/
def extend (w : K → ℝ) (i : J) : ℝ :=
  if h : ∃ k, e.vertex k = i then w h.choose else 0

theorem on_vertex (w : K → ℝ) (k : K) : e.extend w (e.vertex k) = w k := by
  have h : ∃ j, e.vertex j = e.vertex k := ⟨k,rfl⟩
  rw [extend,dite_eq_left h,e.inj h.choose_spec]

theorem outside (w : K → ℝ) (i : J) (h : i ∉ range e.vertex) : e.extend w i = 0 :=
  dite_eq_right h

theorem in_simplex (l : L) (t : T) (sub : ∀ i, i ∈ D.face l → e.vertex i ∈ M.face t)
    {w : K → ℝ} (hw : w ∈ D.simplex l) : e.extend w ∈ M.simplex t := by
  classical
  have off (i) (hi : i ∉ (D.face l).image e.vertex) : e.extend w i = 0 := by
    by_cases hr : i ∈ range e.vertex
    · obtain ⟨k,rfl⟩ := hr
      rw [e.on_vertex]
      exact hw.2.2 k (fun h => hi (Finset.mem_image.mpr ⟨k,h,rfl⟩))
    exact e.outside w _ hr
  have inc : (D.face l).image e.vertex ⊆ M.face t := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact sub k hk
  refine ⟨fun i => ?_,?_,fun i hi => off i (fun h => hi (inc h))⟩
  · unfold extend
    split
    · exact hw.1 _
    · exact le_rfl
  · rw [← Finset.sum_subset inc (fun i _ h => off i h),Finset.sum_image e.inj.injOn]
    simpa only [e.on_vertex] using hw.2.1

/-- The continuous map induced on the simplicial realizations. -/
def map : C(D.Space,M.Space) := by
  classical
  let f (z : D.Space) : M.Space := ⟨e.extend z.val,by
    obtain ⟨l,hl⟩ := z.property
    obtain ⟨t,ht⟩ := e.faces l
    exact ⟨t,e.in_simplex l t ht hl⟩⟩
  refine ⟨f,D.quotient.continuous_iff.mpr (continuous_sigma_iff.mpr fun l => ?_)⟩
  obtain ⟨t,ht⟩ := e.faces l
  let g (x : D.simplex l) : M.simplex t := ⟨e.extend x.val,e.in_simplex l t ht x.property⟩
  have cg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    unfold extend
    split
    · exact (continuous_apply _).comp continuous_subtype_val
    · exact continuous_const
  exact (M.continuous_chart t).comp cg

theorem map_val (z : D.Space) : (e.map z).val = e.extend z.val := rfl

/-- Compose two inclusions of simplicial complexes. -/
def trans {A B : Type*} {N : Simplices A B} (d : M.Inclusion N) :
    D.Inclusion N := by
  refine ⟨d.vertex ∘ e.vertex,d.inj.comp e.inj,?_⟩
  intro l
  obtain ⟨t,ht⟩ := e.faces l
  obtain ⟨s,hs⟩ := d.faces t
  exact ⟨s,fun i hi => hs _ (ht i hi)⟩

end Inclusion
end WhiteheadDirect.Simplices
