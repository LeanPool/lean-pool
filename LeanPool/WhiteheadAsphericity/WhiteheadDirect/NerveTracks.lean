/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveCharts

/-!
# Moving the images of vertices of a nerve

First deform the identity, within each simplex, so a closed neighborhood
of a chosen vertex maps to that vertex. This allows us to run the given
path there, keeping all other vertices fixed. Iterate over the vertices.
-/

@[expose] public section

open Set
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Nerve

variable {X Z : Type*} {J : Type} [Fintype J] [TopologicalSpace Z]
    (U : J → Set X) (ne : ∀ i, (U i).Nonempty)

private theorem vertexCollar (i : J) :
    ∃ r : C(Nerve U, Nerve U), (ContinuousMap.id _).Homotopic r ∧
      (∀ y : Nerve U, y.val i = 0 → r y = y) ∧
      ∀ y : Nerve U, 1 ≤ 2 * y.val i → r y = vertex U ne i := by
  classical
  let v := vertex U ne i
  let time (y : Nerve U) : I := ⟨min (2 * y.val i) 1,
    le_min (mul_nonneg (by norm_num) (y.property.1 _)) zero_le_one, min_le_right _ _⟩
  have ct : Continuous time := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).min
      continuous_const
  let val (y : Nerve U) := blend (time y) y.val v.val
  have support (y : Nerve U) (j : J) (hj : val y j ≠ 0) : y.val j ≠ 0 := by
    intro hy
    apply hj
    by_cases h : j = i
    · subst j
      simp [val, blend, time, hy]
    · simp [val, blend, v, vertex_val, h, hy]
  have mem (y : Nerve U) : val y ∈ Nerve U := by
    obtain ⟨x, hx⟩ := y.property.2.2
    refine ⟨fun j => add_nonneg
      (mul_nonneg (sub_nonneg.mpr (time y).property.2) (y.property.1 j))
      (mul_nonneg (time y).property.1 (v.property.1 j)), ?_, x,
        fun j hj => hx j (support y j hj)⟩
    simp only [val, blend, Finset.sum_add_distrib, ← Finset.mul_sum, y.property.2.1, v.property.2.1]
    ring
  let r : C(Nerve U, Nerve U) :=
    ⟨fun y => ⟨val y, mem y⟩,
      (blend_continuous ct continuous_subtype_val continuous_const).subtype_mk _⟩
  refine ⟨r, homotopic _ _ ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := y.property.2.2
    exact ⟨x, fun j hj => hx j (hj.elim id (support y j))⟩
  · intro y hy
    exact Subtype.ext (funext fun j => by
      change val y j = y.val j
      simp [val, blend, time, hy])
  · intro y hy
    exact Subtype.ext (funext fun j => by
      change val y j = v.val j
      simp [val, blend, time, min_eq_right hy])

private theorem moveVertex (f : C(Nerve U, Z)) (i : J) (z : Z)
    (track : Joined (f (vertex U ne i)) z) :
    ∃ g : C(Nerve U, Z), f.Homotopic g ∧ g (vertex U ne i) = z ∧
      ∀ j, j ≠ i → g (vertex U ne j) = f (vertex U ne j) := by
  classical
  obtain ⟨p⟩ := track
  obtain ⟨r, hr, h0, h1⟩ := vertexCollar U ne i
  let time (y : Nerve U) : I := ⟨min 1 (max 0 (2 * y.val i - 1)),
    le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have ct : Continuous time := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.min (continuous_const.max
      ((continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).sub
        continuous_const))
  let step (u : I × Nerve U) := if 1 ≤ 2 * u.2.val i then p (u.1 * time u.2) else f (r u.2)
  have hc : Continuous step := by
    refine Continuous.if_le (p.continuous.comp (continuous_fst.mul (ct.comp continuous_snd)))
      (f.continuous.comp (r.continuous.comp continuous_snd)) continuous_const
      (continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp
        continuous_snd)))
      ?_
    intro u hu
    change 1 = 2 * u.2.val i at hu
    have e : time u.2 = 0 := Subtype.ext (by simp [time, ← hu])
    change p (u.1 * time u.2) = f (r u.2)
    rw [e, mul_zero, p.source, h1 _ hu.le]
  let g : C(Nerve U, Z) := ⟨fun y => step (1, y), hc.comp (continuous_const.prodMk continuous_id)⟩
  have hg : (f.comp r).Homotopic g := by
    refine ⟨⟨⟨step, hc⟩, ?_, fun _ => rfl⟩⟩
    intro y
    change step (0, y) = f (r y)
    by_cases h : 1 ≤ 2 * y.val i
    · simp [step, h, h1 y h]
    · simp [step, h]
  refine ⟨g, ((ContinuousMap.Homotopic.refl f).comp hr).trans hg, ?_, ?_⟩
  · have e : time (vertex U ne i) = 1 := Subtype.ext (by norm_num [time, vertex_val])
    change step (1, vertex U ne i) = z
    norm_num [step, e, vertex_val]
  · intro j hj
    have h : (vertex U ne j).val i = 0 := by simp [vertex_val, hj.symm]
    change step (1, vertex U ne j) = f (vertex U ne j)
    simp [step, h, h0 _ h]

theorem moveVertices (f : C(Nerve U, Z)) (w : J → Z)
    (track : ∀ i, Joined (f (vertex U ne i)) (w i)) :
    ∃ g : C(Nerve U, Z), f.Homotopic g ∧ ∀ i, g (vertex U ne i) = w i := by
  classical
  suffices move : ∀ s : Finset J, ∃ g : C(Nerve U, Z), f.Homotopic g ∧
      ∀ i, g (vertex U ne i) = if i ∈ s then w i else f (vertex U ne i) by
    simpa using move Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f, .refl _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, eg⟩ := ih
    have step : Joined (g (vertex U ne i)) (w i) := by
      rw [eg, ite_eq_right hi]
      exact track i
    obtain ⟨k, hk, ek, rest⟩ := moveVertex U ne g i (w i) step
    refine ⟨k, hg.trans hk, fun j => ?_⟩
    by_cases h : j = i
    · simp [h, ek]
    · simp [rest j h, eg j, h]

end WhiteheadDirect.Nerve
