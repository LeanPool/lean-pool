/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveSupport
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveCharts

/-!
# Coverage of a two-dimensional nerve by its characteristic charts

A singleton support gives the vertex. For two positive coordinates
the second is the edge parameter. For three, use the surjectivity of
the triangle parametrization on the second and third coordinates.
-/

@[expose] public section

open Set OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Nerve.Coloring

variable {X Y : Type*} {ι B : Type} [Fintype ι] [LinearOrder B]
    {V : ι → Set X} {U : B → Set Y} {φ : ι → B} (C : Coloring V U φ)

include C in
theorem onto (ne : ∀ i, (V i).Nonempty)
    (h : ∀ y : Nerve V, {i | 0 < y.val i}.ncard ≤ 3) (y : Nerve V) :
    (∃ i, vertex V ne i = y) ∨ (∃ (e : Edge V φ) (t : I), line e t = y) ∨
      ∃ (a : Face V φ) (z : Disk 2), tri a z = y := by
  classical
  obtain ⟨s, total, off, hs⟩ := C.support y (h y)
  rcases hs with ⟨i, rfl⟩|⟨e, rfl⟩|⟨a, rfl⟩
  · rw [Finset.sum_singleton] at total
    refine .inl ⟨i, Subtype.ext (funext fun k => ?_)⟩
    rw [vertex_val]
    by_cases hk : k = i
    · rw [hk, ite_eq_left rfl, total]
    · rw [ite_eq_right hk, off k (by simp [hk])]
  · have ne₁₂ : e.val.1 ≠ e.val.2 := fun eq => e.property.1.ne (congrArg φ eq)
    rw [Finset.sum_pair ne₁₂] at total
    let t : I := ⟨y.val e.val.2, y.property.1 _, by linarith [y.property.1 e.val.1]⟩
    refine .inr (.inl ⟨e, t, Subtype.ext (funext fun k => ?_)⟩)
    rw [line_val]
    by_cases hk : k = e.val.1
    · rw [hk, ite_eq_left rfl, ite_eq_right ne₁₂, add_zero]
      change 1 - y.val e.val.2 = _
      linarith
    by_cases hl : k = e.val.2
    · rw [ite_eq_right hk, ite_eq_left hl, zero_add, hl]
    · rw [ite_eq_right hk, ite_eq_right hl, zero_add, off k (by simp [hk, hl])]
  · have ne₁₂ : a.val.1 ≠ a.val.2.1 := fun eq => a.property.1.ne (congrArg φ eq)
    have ne₂₃ : a.val.2.1 ≠ a.val.2.2 := fun eq => a.property.2.1.ne (congrArg φ eq)
    have ne₁₃ : a.val.1 ≠ a.val.2.2 := fun eq =>
      (a.property.1.trans a.property.2.1).ne (congrArg φ eq)
    rw [Finset.sum_insert (by simp [ne₁₂, ne₁₃]), Finset.sum_pair ne₂₃] at total
    obtain ⟨z, hb, hc⟩ := Triangle.onto (y.val a.val.2.1) (y.val a.val.2.2)
      (y.property.1 _) (y.property.1 _) (by linarith [y.property.1 a.val.1])
    refine .inr (.inr ⟨a, z, Subtype.ext (funext fun k => ?_)⟩)
    rw [tri_val, hb, hc]
    by_cases hk : k = a.val.1
    · rw [hk, ite_eq_left rfl, ite_eq_right ne₁₂, ite_eq_right ne₁₃]
      linarith
    by_cases hl : k = a.val.2.1
    · rw [ite_eq_right hk, ite_eq_left hl, hl, ite_eq_right ne₂₃, zero_add, add_zero]
    by_cases hm : k = a.val.2.2
    · rw [ite_eq_right hk, ite_eq_right hl, ite_eq_left hm, zero_add, zero_add, hm]
    · rw [ite_eq_right hk, ite_eq_right hl, ite_eq_right hm, zero_add, zero_add, off k (by simp
      [hk, hl, hm])]

end WhiteheadDirect.Nerve.Coloring
