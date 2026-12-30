/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TriangleParam

/-!
# Barycentric charts for the vertices, edges and triangles of a nerve

The colour order specifies the edge orientations. The bottom of a
triangle square traverses AB, BC, CA, and the other sides are sent to A.
-/

@[expose] public section

open Set Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Nerve

variable {X : Type*} {ι J : Type} [Fintype ι] [LinearOrder J]
    (V : ι → Set X) (ne : ∀ i, (V i).Nonempty)

/-- The point of the nerve with all its weight at one cover index. -/
def vertex (i : ι) : Nerve V := by
  classical
  refine ⟨fun k => if k = i then 1 else 0, ?_, by simp, (ne i).choose, ?_⟩
  · intro k
    by_cases h : k = i <;> simp [h]
  · intro k hk
    by_cases h : k = i
    · exact h.symm ▸ (ne i).choose_spec
    · exact (hk (ite_eq_right h)).elim

theorem vertex_val [de : DecidableEq ι] (i k : ι) :
    (vertex V ne i).val k = if k = i then 1 else 0 := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) de
  rfl

variable {V} {φ : ι → J}

/-- Parametrize the edge joining two cover indices whose sets intersect. -/
def line (e : Edge V φ) : C(I, Nerve V) := by
  classical
  let d (t : I) (k : ι) := (if k = e.val.1 then 1 - (t : ℝ) else 0) +
    (if k = e.val.2 then (t : ℝ) else 0)
  have mem (t : I) : d t ∈ Nerve V := by
    obtain ⟨x, hi, hj⟩ := e.property.2
    refine ⟨?_, ?_, x, ?_⟩
    · intro k
      exact add_nonneg (ite_nonneg (sub_nonneg.mpr t.property.2) le_rfl)
          (ite_nonneg t.property.1 le_rfl)
    · simp [d, Finset.sum_add_distrib]
    · intro k hk
      by_cases h : k = e.val.1
      · exact h.symm ▸ hi
      by_cases g : k = e.val.2
      · exact g.symm ▸ hj
      exact (hk (by simp [d, h, g])).elim
  refine ⟨fun t => ⟨d t, mem t⟩, Continuous.subtype_mk (continuous_pi fun k => ?_) _⟩
  unfold d
  split_ifs <;> fun_prop

theorem line_val [de : DecidableEq ι] (e : Edge V φ) (t : I) (k : ι) :
    (line e t).val k = (if k = e.val.1 then 1 - (t : ℝ) else 0) +
      (if k = e.val.2 then (t : ℝ) else 0) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) de
  rfl

/-- Parametrize the face determined by three cover indices with a common point. -/
def tri (a : Face V φ) : C(Disk 2, Nerve V) := by
  classical
  let d (z : Disk 2) (k : ι) := (if k = a.val.1 then 1 - Triangle.b z - Triangle.c z else 0) +
    (if k = a.val.2.1 then Triangle.b z else 0) +
    (if k = a.val.2.2 then Triangle.c z else 0)
  have mem (z : Disk 2) : d z ∈ Nerve V := by
    obtain ⟨x, ⟨hi, hj⟩, hl⟩ := a.property.2.2
    obtain ⟨hb, hc, hbc⟩ := Triangle.nonneg z
    refine ⟨?_, ?_, x, ?_⟩
    · intro k
      have ha : 0 ≤ 1 - Triangle.b z - Triangle.c z := by linarith
      exact add_nonneg (add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg hb le_rfl))
        (ite_nonneg hc le_rfl)
    · simp only [d, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · intro k hk
      by_cases h : k = a.val.1
      · exact h.symm ▸ hi
      by_cases g : k = a.val.2.1
      · exact g.symm ▸ hj
      by_cases f : k = a.val.2.2
      · exact f.symm ▸ hl
      exact (hk (by simp [d, h, g, f])).elim
  refine ⟨fun z => ⟨d z, mem z⟩, Continuous.subtype_mk (continuous_pi fun k => ?_) _⟩
  unfold d
  split_ifs <;> fun_prop

theorem tri_val [de : DecidableEq ι] (a : Face V φ) (z : Disk 2) (k : ι) :
    (tri a z).val k = (if k = a.val.1 then 1 - Triangle.b z - Triangle.c z else 0) +
      (if k = a.val.2.1 then Triangle.b z else 0) +
      (if k = a.val.2.2 then Triangle.c z else 0) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) de
  rfl

theorem line_zero (e : Edge V φ) : line e 0 = vertex V ne e.val.1 := by
  classical
  apply Subtype.ext
  funext k
  simp [line_val, vertex_val]

theorem line_one (e : Edge V φ) : line e 1 = vertex V ne e.val.2 := by
  classical
  apply Subtype.ext
  funext k
  simp [line_val, vertex_val]

theorem tri_ab (a : Face V φ) (s t : I) (h : (s : ℝ) * 3 = (t : ℝ)) :
    tri a (Rose.square s 0) = line a.ab t := by
  classical
  obtain ⟨hb, hc⟩ := Triangle.ab s t h
  apply Subtype.ext
  funext k
  simp [tri_val, line_val, hb, hc, Face.ab]

theorem tri_bc (a : Face V φ) (s t : I) (h : (s : ℝ) * 3 = 1 + (t : ℝ)) :
    tri a (Rose.square s 0) = line a.bc t := by
  classical
  obtain ⟨hb, hc⟩ := Triangle.bc s t h
  apply Subtype.ext
  funext k
  simp [tri_val, line_val, hb, hc, Face.bc]

theorem tri_ca (a : Face V φ) (s t : I) (h : (s : ℝ) * 3 = 2 + (t : ℝ)) :
    tri a (Rose.square s 0) = line a.ac (σ t) := by
  classical
  obtain ⟨hb, hc⟩ := Triangle.ca s t h
  apply Subtype.ext
  funext k
  simp [tri_val, line_val, hb, hc, Face.ac]

theorem tri_sides (a : Face V φ) (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 1) :
    tri a (Rose.square s t) = vertex V ne a.val.1 := by
  classical
  obtain ⟨hb, hc⟩ := Triangle.sides s t h
  apply Subtype.ext
  funext k
  simp [tri_val, vertex_val, hb, hc]

end WhiteheadDirect.Nerve
