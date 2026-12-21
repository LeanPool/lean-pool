/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! The two outward partitions of an anchored grid, and their endpoint sums. -/

public section

open scoped NNReal

namespace KPZDirectedLandscape.Brownian

/-- Distance from the anchor to the closest inner grid predecessor on the same ray.
Use distance zero if no such site exists. -/
@[expose] noncomputable def gridPredecessorDistance (a : ℝ) (J : Finset ℝ) (x : J) : ℝ := by
  classical
  let inner := J.filter fun y =>
    (y - a) * ((x : ℝ) - a) > 0 ∧ |y - a| < |(x : ℝ) - a|
  let distances := inner.image fun y => |y - a|
  exact (insert (0 : ℝ) distances).max' (Finset.insert_nonempty _ _)

/-- The diffusion multiplied by the length of the arriving grid cell. -/
@[expose] noncomputable def gridIncrementVariance
    (d : ℝ≥0) (a : ℝ) (J : Finset ℝ) (x : J) : ℝ≥0 := by
  classical
  refine ⟨(d : ℝ) * (|(x : ℝ) - a| - gridPredecessorDistance a J x), ?_⟩
  apply mul_nonneg d.property
  apply sub_nonneg.mpr
  unfold gridPredecessorDistance
  apply Finset.max'_le
  intro r hr
  rcases Finset.mem_insert.mp hr with hr | hr
  · rw [hr]
    exact abs_nonneg _
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp hy).2.2.le

/-- Sum the cells between the anchor and the observed site along its ray. -/
@[expose] noncomputable def gridBrownian
    (a : ℝ) (J : Finset ℝ) (w : J → ℝ) (x : J) : ℝ := by
  classical
  exact ∑ y : J, if ((y : ℝ) - a) * ((x : ℝ) - a) > 0 ∧
    |(y : ℝ) - a| ≤ |(x : ℝ) - a| then w y else 0

private theorem grid_same_ray_prefix {a x t : ℝ} :
    (0 < (x - a) * (t - a) ∧ |x - a| ≤ |t - a|) ↔
      (a < x ∧ x ≤ t) ∨ (t ≤ x ∧ x < a) := by
  rw [mul_pos_iff]
  rcases lt_trichotomy x a with hx | hx | hx <;>
    rcases lt_trichotomy t a with ht | ht | ht <;>
    simp [sub_pos, sub_neg, abs_of_nonneg, abs_of_nonpos,
      le_of_lt, hx, ht] <;> grind

theorem gridBrownian_sub_eq_sum_gridCells (a : ℝ) (J : Finset ℝ) (w : J → ℝ)
    (s t : J) (_hst : (s : ℝ) ≤ t) :
    gridBrownian a J w t - gridBrownian a J w s =
      (∑ x : J, if (s : ℝ) < x ∧ (x : ℝ) ≤ t ∧ a < x then w x else 0) -
        ∑ x : J, if (s : ℝ) ≤ x ∧ (x : ℝ) < t ∧ (x : ℝ) < a then w x else 0 := by
  classical
  unfold gridBrownian
  simp_rw [← Finset.sum_sub_distrib, grid_same_ray_prefix]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp_all <;> grind

private noncomputable def gridCut {ι : Type*} [Fintype ι]
    (p : ι → Prop) (r : ι → ℝ) (u : ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun i => p i ∧ r i ≤ u

private theorem mem_gridCut {ι : Type*} [Fintype ι] {p : ι → Prop} {r : ι → ℝ}
    {u : ℝ} {i : ι} : i ∈ gridCut p r u ↔ p i ∧ r i ≤ u := by
  classical simp [gridCut]

private noncomputable def gridCutPred {ι : Type*} [Fintype ι]
    (p : ι → Prop) (r : ι → ℝ) (u : ℝ) : ℝ := by
  classical
  exact (insert (0 : ℝ) ((Finset.univ.filter fun i => p i ∧ r i < u).image r)).max'
    (Finset.insert_nonempty _ _)

private theorem gridCutPred_spec {ι : Type*} [Fintype ι] (p : ι → Prop) (r : ι → ℝ)
    (u : ℝ) :
    (gridCutPred p r u = 0 ∨ ∃ i, p i ∧ r i < u ∧ r i = gridCutPred p r u) ∧
      (∀ i, p i → r i < u → r i ≤ gridCutPred p r u) := by
  classical
  constructor
  · have hm := Finset.max'_mem _ (Finset.insert_nonempty (0 : ℝ)
        ((Finset.univ.filter fun i => p i ∧ r i < u).image r))
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact Or.inl hm
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
      exact Or.inr ⟨i, (Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2, he⟩
  · intro i hi hir
    unfold gridCutPred
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hir⟩, rfl⟩)

private theorem sum_gridCut_length {ι : Type*} [Fintype ι] (p : ι → Prop)
    (r : ι → ℝ) (hp : ∀ i, p i → 0 < r i)
    (hinj : ∀ {i j}, p i → p j → r i = r j → i = j)
    (u : ℝ) (hu : u = 0 ∨ ∃ i, p i ∧ r i = u) :
    ∑ i ∈ gridCut p r u, (r i - gridCutPred p r (r i)) = u := by
  classical
  suffices ∀ S : Finset ι, ∀ v, (v = 0 ∨ ∃ i, p i ∧ r i = v) →
      gridCut p r v = S → ∑ i ∈ S, (r i - gridCutPred p r (r i)) = v from
    this _ _ hu rfl
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
    intro v hv hS
    subst S
    rcases hv with rfl | ⟨x, hx, rfl⟩
    · have he : gridCut p r 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hip, hir⟩ := mem_gridCut.mp hi
        exact (not_le_of_gt (hp i hip)) hir
      rw [he, Finset.sum_empty]
    · obtain ⟨hm, hle⟩ := gridCutPred_spec p r (r x)
      have hlt : gridCutPred p r (r x) < r x := by
        rcases hm with he | ⟨i, _, hil, hie⟩
        · rw [he]
          exact hp x hx
        · exact hie ▸ hil
      have hcut : gridCut p r (gridCutPred p r (r x)) = (gridCut p r (r x)).erase x := by
        ext i
        simp only [Finset.mem_erase, mem_gridCut]
        constructor
        · rintro ⟨hi, hir⟩
          exact ⟨fun h => (not_le_of_gt hlt) (h ▸ hir), hi, hir.trans hlt.le⟩
        · rintro ⟨hne, hi, hir⟩
          exact ⟨hi, hle i hi (lt_of_le_of_ne hir fun h => hne (hinj hi hx h))⟩
      have hxmem : x ∈ gridCut p r (r x) := mem_gridCut.mpr ⟨hx, le_rfl⟩
      have hsum := ih _ (Finset.erase_ssubset hxmem) (gridCutPred p r (r x))
        (hm.imp id (fun ⟨i, hi, _, he⟩ => ⟨i, hi, he⟩)) hcut
      rw [← Finset.sum_erase_add _ _ hxmem, hsum]
      ring

private theorem gridPred_eq_gridCutPred (a : ℝ) (J : Finset ℝ)
    (p : J → Prop) (x : J)
    (hp : ∀ y : J, p y ↔ 0 < ((y : ℝ) - a) * ((x : ℝ) - a)) :
    gridPredecessorDistance a J x = gridCutPred p (fun y => |(y : ℝ) - a|) |(x : ℝ) - a| := by
  classical
  have hsets :
      ((J.filter fun y => 0 < (y - a) * ((x : ℝ) - a) ∧ |y - a| < |(x : ℝ) - a|).image
        fun y => |y - a|) =
      (Finset.univ.filter fun y : J => p y ∧ |(y : ℝ) - a| < |(x : ℝ) - a|).image
        (fun y : J => |(y : ℝ) - a|) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hp]
    exact ⟨fun ⟨y, ⟨hy, h⟩, he⟩ => ⟨⟨y, hy⟩, h, he⟩,
      fun ⟨y, h, he⟩ => ⟨y, ⟨y.property, h⟩, he⟩⟩
  unfold gridPredecessorDistance gridCutPred
  dsimp only
  apply le_antisymm <;> apply Finset.max'_subset <;> simp only [hsets, Finset.Subset.rfl]

private theorem sum_grid_length_prefix (a : ℝ) (J : Finset ℝ) (t : J) (right : Bool) :
    (∑ x : J, if (if right then a < (x : ℝ) ∧ (x : ℝ) ≤ t else
        (t : ℝ) ≤ x ∧ (x : ℝ) < a) then |(x : ℝ) - a| - gridPredecessorDistance a J x else 0) =
      max (if right then (t : ℝ) - a else a - (t : ℝ)) 0 := by
  classical
  let p (x : J) := if right then a < (x : ℝ) else (x : ℝ) < a
  let r (x : J) := |(x : ℝ) - a|
  let u := max (if right then (t : ℝ) - a else a - (t : ℝ)) 0
  have hr (x : J) (hx : p x) : r x = if right then (x : ℝ) - a else a - (x : ℝ) := by
    cases right
    · simp [p] at hx
      simp [r, abs_of_nonpos (sub_nonpos.mpr hx.le)]
    · simp [p] at hx
      simp [r, abs_of_nonneg (sub_nonneg.mpr hx.le)]
  have hp (x : J) (hx : p x) : 0 < r x := by
    rw [hr x hx]
    cases right <;> simpa [p, sub_pos] using hx
  have hinj {x y : J} (hx : p x) (hy : p y) (he : r x = r y) : x = y := by
    rw [hr x hx, hr y hy] at he
    apply Subtype.ext
    cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at he <;> linarith only [he]
  have hu : u = 0 ∨ ∃ x, p x ∧ r x = u := by
    by_cases ht : p t
    · exact Or.inr ⟨t, ht, by dsimp only [u]; rw [← hr t ht, max_eq_left (hp t ht).le]⟩
    · left
      apply max_eq_right
      cases right <;> simpa [p, sub_nonpos] using ht
  have hcut (x : J) : (if right then a < (x : ℝ) ∧ (x : ℝ) ≤ t else
        (t : ℝ) ≤ x ∧ (x : ℝ) < a) ↔ p x ∧ r x ≤ u := by
    by_cases hx : p x
    · have hpos := hp x hx
      rw [le_max_iff, or_iff_left (not_le_of_gt hpos), hr x hx]
      cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind
    · cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind
  simp_rw [hcut]
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun x => p x ∧ r x ≤ u) = gridCut p r u := by
    ext x
    simp [mem_gridCut]
  rw [hfilter]
  refine Eq.trans ?_ (sum_gridCut_length p r hp hinj u hu)
  apply Finset.sum_congr rfl
  intro x hx
  rw [gridPred_eq_gridCutPred a J p x]
  intro y
  have hxp := (mem_gridCut.mp hx).1
  cases right <;> simp [p, mul_pos_iff, sub_pos, sub_neg] at hxp ⊢ <;> grind

theorem sum_gridIncrementVariance_cells (d : ℝ≥0) (a : ℝ) (J : Finset ℝ)
    (s t : J) (_hst : (s : ℝ) ≤ t) :
    (∑ x : J, if (s : ℝ) < x ∧ (x : ℝ) ≤ t ∧ a < x then gridIncrementVariance d a J x else 0) +
      (∑ x : J, if (s : ℝ) ≤ x ∧ (x : ℝ) < t ∧ (x : ℝ) < a then gridIncrementVariance d a J x else
        0) =
        d * Real.toNNReal ((t : ℝ) - (s : ℝ)) := by
  classical
  let len (x : J) := |(x : ℝ) - a| - gridPredecessorDistance a J x
  have hout (v : J) : (∑ x : J, if a < (x : ℝ) ∧ (x : ℝ) ≤ v then len x else 0) =
      max ((v : ℝ) - a) 0 := sum_grid_length_prefix a J v true
  have hin (v : J) : (∑ x : J, if (v : ℝ) ≤ x ∧ (x : ℝ) < a then len x else 0) =
      max (a - (v : ℝ)) 0 := sum_grid_length_prefix a J v false
  have hright : (∑ x : J, if (s : ℝ) < x ∧ (x : ℝ) ≤ t ∧ a < x then len x else 0) =
      max ((t : ℝ) - a) 0 - max ((s : ℝ) - a) 0 := by
    rw [← hout t, ← hout s, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp_all <;> grind
  have hleft : (∑ x : J, if (s : ℝ) ≤ x ∧ (x : ℝ) < t ∧ (x : ℝ) < a then len x else 0) =
      max (a - (s : ℝ)) 0 - max (a - (t : ℝ)) 0 := by
    rw [← hin s, ← hin t, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp_all <;> grind
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul,
    Real.coe_toNNReal _ (sub_nonneg.mpr _hst)]
  have hcoe (P : Prop) [Decidable P] (x : J) :
      ((if P then gridIncrementVariance d a J x else 0 : ℝ≥0) : ℝ) =
        (d : ℝ) * (if P then len x else 0) := by
    split_ifs
    · rfl
    · simp
  simp_rw [hcoe, ← Finset.mul_sum, hright, hleft, ← mul_add]
  congr 1
  simp only [max_def]
  split_ifs <;> linarith

end KPZDirectedLandscape.Brownian
