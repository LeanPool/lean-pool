/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Standard.Reduction

/-!
# Extreme points in counterclockwise order

The points of a list where none lies in the hull of the others can be
reordered so that every triple, taken in list order, turns counterclockwise:
start at the lowest point and sort the others by the argument of their offset
from it.
-/

@[expose] public section


namespace BellmanForest

theorem orient_cyclic (first second third : ℂ) :
    orient second third first = orient first second third := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

theorem orient_swap (first second third : ℂ) :
    orient first third second = -orient first second third := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

/-- Every triple, taken in list order, turns counterclockwise. -/
def ConvexCCW (points : List ℂ) : Prop :=
  ∀ ⦃first second third : ℕ⦄ (first_lt : first < second) (second_lt : second < third)
    (third_lt : third < points.length),
    0 < orient points[first] points[second] points[third]

theorem Extreme.tail {point : ℂ} {rest : List ℂ} (extreme : Extreme (point :: rest)) :
    Extreme rest := by
  intro front other back split
  refine fun inside => extreme (point :: front) other back (by simp [split]) ?_
  exact convexHull_mono (fun member within => by simp_all) inside

theorem Extreme.nodup : ∀ {points : List ℂ}, Extreme points → points.Nodup
  | [], _ => List.nodup_nil
  | point :: rest, extreme => by
    refine List.nodup_cons.mpr ⟨fun member => extreme [] point rest rfl ?_, extreme.tail.nodup⟩
    exact subset_convexHull ℝ _ (by simpa using member)

/-- A point of an extreme list lies in no hull of other points of the list. -/
theorem Extreme.not_mem_convexHull {points : List ℂ} (extreme : Extreme points) {point : ℂ}
    (member : point ∈ points) {others : Set ℂ}
    (subset : others ⊆ {other | other ∈ points ∧ other ≠ point}) :
    point ∉ convexHull ℝ others := by
  obtain ⟨front, back, rfl⟩ := List.append_of_mem member
  refine fun inside => extreme front point back rfl (convexHull_mono (fun other within => ?_)
      inside)
  obtain ⟨other_mem, other_ne⟩ := subset within
  simp only [List.mem_append, List.mem_cons] at other_mem
  simp only [Set.mem_ofPred_eq, List.mem_append]
  tauto

theorem mem_convexHull_pair {first second : ℂ} {ratio : ℝ} (ratio_nonneg : 0 ≤ ratio)
    (ratio_le : ratio ≤ 1) {others : Set ℂ} (first_mem : first ∈ others)
    (second_mem : second ∈ others) :
    first + ratio • (second - first) ∈ convexHull ℝ others := by
  have := (convex_convexHull ℝ others).segment_subset (subset_convexHull ℝ _ first_mem)
    (subset_convexHull ℝ _ second_mem)
  refine this ⟨1 - ratio, ratio, by linarith, ratio_nonneg, by ring, ?_⟩
  simp only [smul_sub, sub_smul, one_smul]; abel

/-- Barycentric coordinates: a point on the inner side of each edge of a
counterclockwise triangle lies in its hull. -/
theorem mem_convexHull_triangle {first second third point : ℂ}
    (turns : 0 < orient first second third) (side_first : 0 ≤ orient first second point)
    (side_second : 0 ≤ orient second third point) (side_third : 0 ≤ orient third first point)
    {others : Set ℂ} (first_mem : first ∈ others) (second_mem : second ∈ others)
    (third_mem : third ∈ others) : point ∈ convexHull ℝ others := by
  set total := orient first second third
  have weights_sum : orient second third point / total + orient third first point / total +
      orient first second point / total = 1 := by
    field_simp
    simp only [total, orient, Complex.sub_re, Complex.sub_im]; ring
  have combination : point = (orient second third point / total) • first +
      (orient third first point / total) • second + (orient first second point / total) • third :=
          by
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      field_simp
      simp only [total, orient, Complex.sub_re, Complex.sub_im]; ring
  have nonneg := div_nonneg side_second turns.le
  have nonneg' := div_nonneg side_third turns.le
  have nonneg'' := div_nonneg side_first turns.le
  have summed := (convex_convexHull ℝ others).sum_mem (t := Finset.univ)
    (w := ![orient second third point / total, orient third first point / total,
      orient first second point / total]) (z := ![first, second, third])
    (fun index _ => by fin_cases index <;> simpa)
    (by simpa [Fin.sum_univ_three] using weights_sum)
    (fun index _ => by
      fin_cases index <;> exact subset_convexHull ℝ others (by simpa))
  rw [combination]
  simpa [Fin.sum_univ_three] using summed

/-- `point` is above `lowest`, or level with it and to its right. -/
def Above (lowest point : ℂ) : Prop :=
  0 < (point - lowest).im ∨ ((point - lowest).im = 0 ∧ 0 < (point - lowest).re)

theorem Above.ne {lowest point : ℂ} (above : Above lowest point) : point - lowest ≠ 0 := by
  intro zero
  rcases above with up | ⟨_, right⟩ <;> simp_all

theorem Above.arg_mem {lowest point : ℂ} (above : Above lowest point) :
    0 ≤ Complex.arg (point - lowest) ∧ Complex.arg (point - lowest) < Real.pi := by
  refine ⟨Complex.arg_nonneg_iff.mpr ?_, Complex.arg_lt_pi_iff.mpr ?_⟩
  · rcases above with up | ⟨level, _⟩ <;> linarith
  · rcases above with up | ⟨_, right⟩
    · exact Or.inr up.ne'
    · exact Or.inl right.le

theorem orient_eq_sin {lowest first second : ℂ} (first_ne : first - lowest ≠ 0)
    (second_ne : second - lowest ≠ 0) :
    orient lowest first second = ‖first - lowest‖ * ‖second - lowest‖ *
      Real.sin (Complex.arg (second - lowest) - Complex.arg (first - lowest)) := by
  rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg first_ne,
    Complex.cos_arg second_ne]
  have first_pos := norm_pos_iff.mpr first_ne
  have second_pos := norm_pos_iff.mpr second_ne
  field_simp
  simp only [orient]; ring

theorem orient_pos_of_arg_le {lowest first second : ℂ} (first_above : Above lowest first)
    (second_above : Above lowest second)
    (ordered : Complex.arg (first - lowest) ≤ Complex.arg (second - lowest))
    (turning : orient lowest first second ≠ 0) : 0 < orient lowest first second := by
  rw [orient_eq_sin first_above.ne second_above.ne] at turning ⊢
  rcases ordered.lt_or_eq with less | same
  · have first_range := first_above.arg_mem
    have second_range := second_above.arg_mem
    exact mul_pos (mul_pos (norm_pos_iff.mpr first_above.ne) (norm_pos_iff.mpr second_above.ne))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rw [same, sub_self, Real.sin_zero, mul_zero] at turning
    exact absurd rfl turning

/-- Two points above the lowest point of an extreme list are never aligned
with it. -/
theorem Extreme.orient_ne {points : List ℂ} (extreme : Extreme points) {lowest first second : ℂ}
    (lowest_mem : lowest ∈ points) (first_mem : first ∈ points) (second_mem : second ∈ points)
    (first_above : Above lowest first) (second_above : Above lowest second)
    (distinct : first ≠ second) : orient lowest first second ≠ 0 := by
  intro aligned
  have first_pos := norm_pos_iff.mpr first_above.ne
  have second_pos := norm_pos_iff.mpr second_above.ne
  have same : Complex.arg (first - lowest) = Complex.arg (second - lowest) := by
    rw [orient_eq_sin first_above.ne second_above.ne] at aligned
    have first_range := first_above.arg_mem
    have second_range := second_above.arg_mem
    have flat := (mul_eq_zero.mp aligned).resolve_left (mul_pos first_pos second_pos).ne'
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp flat
    linarith
  have first_ne_lowest : first ≠ lowest := fun equal => first_above.ne (by simp [equal])
  have second_ne_lowest : second ≠ lowest := fun equal => second_above.ne (by simp [equal])
  have scaled : ∀ {near far : ℂ}, Complex.arg (near - lowest) = Complex.arg (far - lowest) →
      0 < ‖far - lowest‖ →
      near = lowest + (‖near - lowest‖ / ‖far - lowest‖) • (far - lowest) := by
    intro near far same_arg far_pos
    have near_polar := Complex.norm_mul_exp_arg_mul_I (near - lowest)
    have far_polar := Complex.norm_mul_exp_arg_mul_I (far - lowest)
    rw [same_arg] at near_polar
    set near_size := ‖near - lowest‖
    set far_size := ‖far - lowest‖
    set unit := Complex.exp (↑(far - lowest).arg * Complex.I)
    rw [Complex.real_smul, ← far_polar, ← sub_eq_iff_eq_add', ← near_polar]
    have : (far_size : ℂ) ≠ 0 := by exact_mod_cast far_pos.ne'
    push_cast
    field_simp
  rcases le_total ‖first - lowest‖ ‖second - lowest‖ with nearer | farther
  · refine extreme.not_mem_convexHull first_mem (others := {lowest, second}) ?_ ?_
    · rintro other (rfl | rfl)
      · exact ⟨lowest_mem, first_ne_lowest.symm⟩
      · exact ⟨second_mem, distinct.symm⟩
    · rw [scaled same second_pos]
      exact mem_convexHull_pair (div_nonneg (norm_nonneg _) second_pos.le)
        ((div_le_one second_pos).mpr nearer) (by simp) (by simp)
  · refine extreme.not_mem_convexHull second_mem (others := {lowest, first}) ?_ ?_
    · rintro other (rfl | rfl)
      · exact ⟨lowest_mem, second_ne_lowest.symm⟩
      · exact ⟨first_mem, distinct⟩
    · rw [scaled same.symm first_pos]
      exact mem_convexHull_pair (div_nonneg (norm_nonneg _) first_pos.le)
        ((div_le_one first_pos).mpr farther) (by simp) (by simp)

/-- An extreme list has a counterclockwise reordering. -/
theorem Extreme.exists_convexCCW {points : List ℂ} (extreme : Extreme points) :
    ∃ ordered : List ℂ, ordered.Perm points ∧ ConvexCCW ordered := by
  classical
  rcases eq_or_ne points [] with rfl | nonempty
  · exact ⟨[], List.Perm.refl _, fun _ _ _ _ _ inside => absurd inside (by simp)⟩
  have distinct := extreme.nodup
  obtain ⟨lowest, lowest_mem', lowest_least⟩ := points.toFinset.exists_min_image
    (fun point => toLex (point.im, point.re))
    (List.toFinset_nonempty_iff _ |>.mpr nonempty)
  have lowest_mem := List.mem_toFinset.mp lowest_mem'
  have above : ∀ point ∈ points, point ≠ lowest → Above lowest point := by
    intro point member differ
    have := lowest_least point (List.mem_toFinset.mpr member)
    rw [Prod.Lex.toLex_le_toLex] at this
    simp only [Above, Complex.sub_im, Complex.sub_re, sub_pos, sub_eq_zero]
    rcases this with lower | ⟨level, left⟩
    · exact Or.inl lower
    · refine Or.inr ⟨level.symm, left.lt_of_ne fun same => differ ?_⟩
      exact Complex.ext same.symm level.symm
  let rest := points.erase lowest
  let sorted := rest.mergeSort fun first second =>
    decide (Complex.arg (first - lowest) ≤ Complex.arg (second - lowest))
  have sorted_perm : sorted.Perm rest := List.mergeSort_perm _ _
  have rest_mem : ∀ {point}, point ∈ sorted → point ∈ points ∧ point ≠ lowest := by
    intro point member
    have := (distinct.mem_erase_iff).mp (sorted_perm.subset member)
    exact ⟨this.2, this.1⟩
  have sorted_nodup : sorted.Nodup := sorted_perm.nodup_iff.mpr (distinct.erase _)
  have sorted_pairwise : sorted.Pairwise fun first second =>
      Complex.arg (first - lowest) ≤ Complex.arg (second - lowest) := by
    have := List.pairwise_mergeSort (le := fun first second : ℂ =>
      decide (Complex.arg (first - lowest) ≤ Complex.arg (second - lowest)))
      (fun _ _ _ first second => by simp only [decide_eq_true_eq] at *; exact first.trans second)
      (fun first second => by simpa using le_total _ _) rest
    exact this.imp fun ordered => by simpa using ordered
  have turns : ∀ {first second : ℕ} (first_lt : first < second) (second_lt : second <
      sorted.length),
      0 < orient lowest sorted[first] sorted[second] := by
    intro first second first_lt second_lt
    have first_in := rest_mem (List.getElem_mem (first_lt.trans second_lt))
    have second_in := rest_mem (List.getElem_mem second_lt)
    have differ : sorted[first] ≠ sorted[second] := fun same =>
      first_lt.ne ((sorted_nodup.getElem_inj_iff).mp same)
    exact orient_pos_of_arg_le (above _ first_in.1 first_in.2) (above _ second_in.1 second_in.2)
      (List.pairwise_iff_getElem.mp sorted_pairwise first second _ _ first_lt)
      (extreme.orient_ne lowest_mem first_in.1 second_in.1 (above _ first_in.1 first_in.2)
        (above _ second_in.1 second_in.2) differ)
  refine ⟨lowest :: sorted, (sorted_perm.cons _).trans (List.perm_cons_erase lowest_mem).symm, ?_⟩
  intro first second third first_lt second_lt third_lt
  simp only [List.length_cons] at third_lt
  obtain ⟨second, rfl⟩ : ∃ index, second = index + 1 := ⟨second - 1, by omega⟩
  obtain ⟨third, rfl⟩ : ∃ index, third = index + 1 := ⟨third - 1, by omega⟩
  rcases first with _ | first
  · simpa using turns (by omega : second < third) (by omega)
  simp only [List.getElem_cons_succ]
  have first_second := turns (by omega : first < second) (by omega)
  have second_third := turns (by omega : second < third) (by omega)
  have first_third := turns (by omega : first < third) (by omega)
  by_contra flat
  replace flat := not_lt.mp flat
  have middle_in := rest_mem (List.getElem_mem (by omega : second < sorted.length))
  refine extreme.not_mem_convexHull middle_in.1
    (others := {lowest, sorted[first], sorted[third]}) ?_
    (mem_convexHull_triangle first_third first_second.le ?_ ?_ (by simp) (by simp) (by simp))
  · rintro other (rfl | rfl | rfl)
    · exact ⟨lowest_mem, middle_in.2.symm⟩
    · exact ⟨(rest_mem (List.getElem_mem _)).1, fun same =>
        (by omega : first ≠ second) ((sorted_nodup.getElem_inj_iff).mp same)⟩
    · exact ⟨(rest_mem (List.getElem_mem _)).1, fun same =>
        (by omega : third ≠ second) ((sorted_nodup.getElem_inj_iff).mp same)⟩
  · rw [orient_swap]; linarith
  · rw [← orient_cyclic]; exact second_third.le

end BellmanForest
