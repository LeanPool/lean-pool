/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Grid.Gaussian
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.Finset.Max

/-! A retained cell collects precisely the fine cells between its two endpoints. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

private def gridRay (a x y : ℝ) : Prop := 0 < (x - a) * (y - a)

private theorem gridRay_iff {a x y : ℝ} :
    gridRay a x y ↔ (a < x ∧ a < y) ∨ (x < a ∧ y < a) := by
  simp only [gridRay, mul_pos_iff, sub_pos, sub_neg]

private theorem gridRay_symm {a x y : ℝ} (h : gridRay a x y) : gridRay a y x := by
  simp only [gridRay_iff, and_comm] at h ⊢
  exact h

private theorem gridRay_trans {a x y z : ℝ} (h : gridRay a x y) (h' : gridRay a y z) :
    gridRay a x z := by
  simp only [gridRay_iff] at *
  grind

private theorem gridRay_dist_pos {a x y : ℝ} (h : gridRay a x y) : 0 < |x - a| := by
  rw [gridRay_iff] at h
  exact abs_pos.mpr (sub_ne_zero.mpr (by grind))

private theorem gridRay_dist_inj {a x y : ℝ} (h : gridRay a x y)
    (he : |x - a| = |y - a|) : x = y := by
  rcases gridRay_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_pos (sub_pos.mpr hx), abs_of_pos (sub_pos.mpr hy)] at he
    linarith
  · rw [abs_of_neg (sub_neg.mpr hx), abs_of_neg (sub_neg.mpr hy)] at he
    linarith

private theorem grid_pred_mem (a : ℝ) (I : Finset ℝ) (x : I) :
    gridPredecessorDistance a I x = 0 ∨
      ∃ y : I, gridRay a y x ∧ |(y : ℝ) - a| < |(x : ℝ) - a| ∧
        |(y : ℝ) - a| = gridPredecessorDistance a I x := by
  classical
  have hm := Finset.max'_mem _ (Finset.insert_nonempty (0 : ℝ)
    ((I.filter fun y => gridRay a y x ∧ |y - a| < |(x : ℝ) - a|).image fun y => |y - a|))
  rcases Finset.mem_insert.mp hm with hm | hm
  · exact Or.inl hm
  · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
    obtain ⟨hI, hr, hlt⟩ := Finset.mem_filter.mp hy
    exact Or.inr ⟨⟨y, hI⟩, hr, hlt, he⟩

private theorem grid_dist_le_pred {a : ℝ} {I : Finset ℝ} {x y : I}
    (hr : gridRay a y x) (hlt : |(y : ℝ) - a| < |(x : ℝ) - a|) :
    |(y : ℝ) - a| ≤ gridPredecessorDistance a I x := by
  classical
  unfold gridPredecessorDistance
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨y, Finset.mem_filter.mpr ⟨y.property, hr, hlt⟩, rfl⟩)

private noncomputable def gridGroup (a : ℝ) (I J : Finset ℝ) (x : I) : Finset J := by
  classical
  exact Finset.univ.filter fun y => gridRay a y x ∧
    gridPredecessorDistance a I x < |(y : ℝ) - a| ∧ |(y : ℝ) - a| ≤ |(x : ℝ) - a|

private theorem mem_gridGroup {a : ℝ} {I J : Finset ℝ} {x : I} {y : J} :
    y ∈ gridGroup a I J x ↔ gridRay a y x ∧
      gridPredecessorDistance a I x < |(y : ℝ) - a| ∧ |(y : ℝ) - a| ≤ |(x : ℝ) - a| := by
  classical simp [gridGroup]

private theorem gridGroup_unique {a : ℝ} {I J : Finset ℝ} {x z : I} {y : J}
    (hx : y ∈ gridGroup a I J x) (hz : y ∈ gridGroup a I J z) : x = z := by
  obtain ⟨hrx, hpx, hdx⟩ := mem_gridGroup.mp hx
  obtain ⟨hrz, hpz, hdz⟩ := mem_gridGroup.mp hz
  have hr := gridRay_trans (gridRay_symm hrx) hrz
  rcases lt_trichotomy |(x : ℝ) - a| |(z : ℝ) - a| with h | h | h
  · exact False.elim ((not_lt_of_ge (hdx.trans (grid_dist_le_pred hr h))) hpz)
  · exact Subtype.ext (gridRay_dist_inj hr h)
  · exact False.elim ((not_lt_of_ge (hdz.trans (grid_dist_le_pred (gridRay_symm hr) h))) hpx)

private theorem gridGroup_cover {a : ℝ} {I J : Finset ℝ} (t : I) (y : J)
    (hr : gridRay a y t) (hd : |(y : ℝ) - a| ≤ |(t : ℝ) - a|) :
    ∃ x : I, y ∈ gridGroup a I J x ∧ gridRay a x t ∧ |(x : ℝ) - a| ≤ |(t : ℝ) - a| := by
  classical
  -- The first retained endpoint outwards from y owns its fine cell.
  let S := (I.filter fun x => gridRay a y x ∧ |(y : ℝ) - a| ≤ |x - a|).image fun x => |x - a|
  have ht : |(t : ℝ) - a| ∈ S := Finset.mem_image.mpr
    ⟨t, Finset.mem_filter.mpr ⟨t.property, hr, hd⟩, rfl⟩
  have hS : S.Nonempty := ⟨_, ht⟩
  obtain ⟨x, hx, hxmin⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  obtain ⟨hxI, hrx, hdx⟩ := Finset.mem_filter.mp hx
  let u : I := ⟨x, hxI⟩
  have hux : |(u : ℝ) - a| = S.min' hS := hxmin
  refine ⟨u, mem_gridGroup.mpr ⟨hrx, ?_, hdx⟩, gridRay_trans (gridRay_symm hrx) hr, ?_⟩
  · rcases grid_pred_mem a I u with hp | ⟨v, hrv, hlt, hp⟩
    · rw [hp]
      exact gridRay_dist_pos hr
    · rw [← hp]
      by_contra! h
      have hv : |(v : ℝ) - a| ∈ S := Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨v.property, gridRay_trans hrx (gridRay_symm hrv), h⟩, rfl⟩
      exact (not_lt_of_ge (hux ▸ Finset.min'_le S _ hv)) hlt
  · exact hux.trans_le (Finset.min'_le S _ ht)

private noncomputable def groupGridIncrements (a : ℝ) (I J : Finset ℝ)
    (w : J → ℝ) (x : I) : ℝ :=
  ∑ y ∈ gridGroup a I J x, w y

private theorem gridBrownian_group (a : ℝ) {I J : Finset ℝ} (h : I ⊆ J)
    (w : J → ℝ) (t : I) :
    gridBrownian a I (groupGridIncrements a I J w) t =
      gridBrownian a J w ⟨t, h t.property⟩ := by
  classical
  unfold gridBrownian groupGridIncrements
  change (∑ x : I, if gridRay a x t ∧ |(x : ℝ) - a| ≤ |(t : ℝ) - a| then
      ∑ y ∈ gridGroup a I J x, w y else 0) =
    ∑ y : J, if gridRay a y t ∧ |(y : ℝ) - a| ≤ |(t : ℝ) - a| then w y else 0
  have hexpand (x : I) :
      (if gridRay a x t ∧ |(x : ℝ) - a| ≤ |(t : ℝ) - a| then
        ∑ y ∈ gridGroup a I J x, w y else 0) =
      ∑ y : J, if (gridRay a x t ∧ |(x : ℝ) - a| ≤ |(t : ℝ) - a|) ∧
          y ∈ gridGroup a I J x then w y else 0 := by
    by_cases hx : gridRay a x t ∧ |(x : ℝ) - a| ≤ |(t : ℝ) - a|
    · rw [ite_eq_left hx]
      simp only [hx, true_and, Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hx]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : gridRay a y t ∧ |(y : ℝ) - a| ≤ |(t : ℝ) - a|
  · obtain ⟨x, hyx, hxt⟩ := gridGroup_cover t y hy.1 hy.2
    rw [ite_eq_left hy, Finset.sum_eq_single x, ite_eq_left ⟨hxt, hyx⟩]
    · intro z _ hne
      exact ite_eq_right fun hz => hne (gridGroup_unique hz.2 hyx)
    · simp
  · rw [ite_eq_right hy]
    apply Finset.sum_eq_zero
    intro x _
    apply ite_eq_right
    rintro ⟨⟨hrx, hdx⟩, hmem⟩
    obtain ⟨hry, _, hdy⟩ := mem_gridGroup.mp hmem
    exact hy ⟨gridRay_trans hry hrx, hdy.trans hdx⟩

private theorem gridVariance_insert_anchor (d : ℝ≥0) (a : ℝ) (J : Finset ℝ) (y : J) :
    gridIncrementVariance d a (insert a J) ⟨y, Finset.mem_insert_of_mem y.property⟩ =
      gridIncrementVariance d a J y := by
  classical
  have hf : (insert a J).filter (fun z =>
      (z - a) * ((y : ℝ) - a) > 0 ∧ |z - a| < |(y : ℝ) - a|) =
      J.filter (fun z => (z - a) * ((y : ℝ) - a) > 0 ∧ |z - a| < |(y : ℝ) - a|) := by
    ext z
    by_cases hz : z = a
    · simp [hz]
    · simp [hz]
  apply NNReal.eq
  change (d : ℝ) * (|(y : ℝ) - a| - gridPredecessorDistance a (insert a J) _) =
    (d : ℝ) * (|(y : ℝ) - a| - gridPredecessorDistance a J y)
  congr 2
  unfold gridPredecessorDistance
  dsimp only
  apply le_antisymm <;> apply Finset.max'_subset <;> simp only [hf, Finset.Subset.rfl]

private theorem sum_gridVariance_insert_anchor (d : ℝ≥0) (a : ℝ) (J : Finset ℝ)
    (P : ℝ → Prop) [DecidablePred P] (hP : ¬ P a) :
    (∑ y : (insert a J : Finset ℝ), if P y then
      gridIncrementVariance d a (insert a J) y else 0) =
    ∑ y : J, if P y then gridIncrementVariance d a J y else 0 := by
  classical
  let f (y : (insert a J : Finset ℝ)) :=
    if P y then gridIncrementVariance d a (insert a J) y else 0
  let K := Finset.univ.filter fun y : (insert a J : Finset ℝ) => (y : ℝ) ∈ J
  have hK : ∑ y : (insert a J : Finset ℝ), f y = ∑ y ∈ K, f y := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y _ hy
    have hyJ : (y : ℝ) ∉ J := by simpa only [K, Finset.mem_filter, Finset.mem_univ, true_and] using
      hy
    have hea : (y : ℝ) = a := (Finset.mem_insert.mp y.property).resolve_right hyJ
    exact ite_eq_right (fun h => hP (hea ▸ h))
  change ∑ y : (insert a J : Finset ℝ), f y = _
  rw [hK]
  symm
  refine Finset.sum_bij (fun y _ => (⟨y, Finset.mem_insert_of_mem y.property⟩ :
    ↥(insert a J))) ?_ ?_ ?_ ?_
  · intro y _
    simp [K, y.property]
  · intro y _ z _ he
    exact Subtype.ext (congrArg (fun u : (insert a J : Finset ℝ) => (u : ℝ)) he)
  · intro y hy
    have hyJ : (y : ℝ) ∈ J := by simpa only [K, Finset.mem_filter, Finset.mem_univ, true_and] using
      hy
    exact ⟨⟨y, hyJ⟩, Finset.mem_univ _, rfl⟩
  · intro y _
    simp only [f, gridVariance_insert_anchor]

private theorem grid_predecessor_site (a : ℝ) {I J : Finset ℝ} (h : I ⊆ J) (x : I) :
    ∃ b : (insert a J : Finset ℝ), |(b : ℝ) - a| = gridPredecessorDistance a I x ∧
      ((b : ℝ) = a ∨ gridRay a b x ∧ |(b : ℝ) - a| < |(x : ℝ) - a|) := by
  classical
  rcases grid_pred_mem a I x with h0 | ⟨y, hside, hlt, he⟩
  · exact ⟨⟨a, Finset.mem_insert_self _ _⟩, by simp [h0], Or.inl rfl⟩
  · exact ⟨⟨y, Finset.mem_insert_of_mem (h y.property)⟩, he, Or.inr ⟨hside, hlt⟩⟩

private theorem sum_gridGroup_variance (d : ℝ≥0) (a : ℝ) {I J : Finset ℝ}
    (h : I ⊆ J) (x : I) :
    ∑ y ∈ gridGroup a I J x, gridIncrementVariance d a J y =
      gridIncrementVariance d a I x := by
  classical
  -- Insert the anchor so the endpoint identity also applies to the innermost group.
  obtain ⟨b, hb, hbside⟩ := grid_predecessor_site a h x
  let t : (insert a J : Finset ℝ) := ⟨x, Finset.mem_insert_of_mem (h x.property)⟩
  have ht : (t : ℝ) = x := rfl
  have hdiff (s : ℝ≥0) (u : ℝ) (hu : 0 ≤ u)
      (he : u = |(x : ℝ) - a| - gridPredecessorDistance a I x) (hs : s = d * u.toNNReal) :
      s = gridIncrementVariance d a I x := by
    rw [hs]
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hu, he]
    rfl
  have hsum (P : ℝ → Prop) (hP : ¬ P a)
      (hp : ∀ y : J, y ∈ gridGroup a I J x ↔ P y) :
      ∑ y ∈ gridGroup a I J x, gridIncrementVariance d a J y =
        ∑ y : (insert a J : Finset ℝ), if P y then
          gridIncrementVariance d a (insert a J) y else 0 := by
    rw [sum_gridVariance_insert_anchor d a J P hP, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simpa using hp y
  rcases lt_trichotomy (x : ℝ) a with hx | hx | hx
  · have hb' : (x : ℝ) ≤ b ∧ (b : ℝ) ≤ a := by
      rcases hbside with he | ⟨hr, hlt⟩
      · rw [he]; exact ⟨hx.le, le_rfl⟩
      · have hbneg : (b : ℝ) < a := by rw [gridRay_iff] at hr; grind
        rw [abs_of_neg (sub_neg.mpr hbneg), abs_of_neg (sub_neg.mpr hx)] at hlt
        exact ⟨by linarith, hbneg.le⟩
    let P (y : ℝ) := (x : ℝ) ≤ y ∧ y < b ∧ y < a
    have hP : ¬ P a := by simp [P]
    have hp (y : J) : y ∈ gridGroup a I J x ↔ P y := by
      rw [mem_gridGroup, ← hb, gridRay_iff, abs_of_nonpos (sub_nonpos.mpr hb'.2),
        abs_of_neg (sub_neg.mpr hx)]
      by_cases hy : (y : ℝ) < a
      · rw [abs_of_neg (sub_neg.mpr hy)]
        dsimp only [P]
        grind
      · dsimp only [P]
        grind
    rw [hsum P hP hp]
    have hseg := sum_gridIncrementVariance_cells d a (insert a J) t b (ht ▸ hb'.1)
    have hzero : (∑ y : (insert a J : Finset ℝ),
        if (t : ℝ) < y ∧ (y : ℝ) ≤ b ∧ a < y then
          gridIncrementVariance d a (insert a J) y else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      exact ite_eq_right fun hy => (not_lt_of_ge (hy.2.1.trans hb'.2)) hy.2.2
    rw [hzero, zero_add] at hseg
    refine hdiff _ ((b : ℝ) - (x : ℝ)) (sub_nonneg.mpr hb'.1) ?_ ?_
    · rw [← hb, abs_of_nonpos (sub_nonpos.mpr hb'.2), abs_of_neg (sub_neg.mpr hx)]
      ring
    · convert hseg using 1
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : P y <;> simp only [hy, ht, P]
  · have he : gridPredecessorDistance a I x = 0 := by
      rcases grid_pred_mem a I x with he | ⟨y, hy, _, _⟩
      · exact he
      · rw [gridRay_iff] at hy
        grind
    have hg : gridGroup a I J x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hr := gridRay_iff.mp (mem_gridGroup.mp hy).1
      grind
    rw [hg, Finset.sum_empty]
    apply NNReal.eq
    change (0 : ℝ) = (d : ℝ) * (|(x : ℝ) - a| - gridPredecessorDistance a I x)
    simp [hx, he]
  · have hb' : a ≤ (b : ℝ) ∧ (b : ℝ) ≤ x := by
      rcases hbside with he | ⟨hr, hlt⟩
      · rw [he]; exact ⟨le_rfl, hx.le⟩
      · have hbpos : a < (b : ℝ) := by rw [gridRay_iff] at hr; grind
        rw [abs_of_pos (sub_pos.mpr hbpos), abs_of_pos (sub_pos.mpr hx)] at hlt
        exact ⟨hbpos.le, by linarith⟩
    let P (y : ℝ) := (b : ℝ) < y ∧ y ≤ x ∧ a < y
    have hP : ¬ P a := by simp [P]
    have hp (y : J) : y ∈ gridGroup a I J x ↔ P y := by
      rw [mem_gridGroup, ← hb, gridRay_iff, abs_of_nonneg (sub_nonneg.mpr hb'.1),
        abs_of_pos (sub_pos.mpr hx)]
      by_cases hy : a < (y : ℝ)
      · rw [abs_of_pos (sub_pos.mpr hy)]
        dsimp only [P]
        grind
      · dsimp only [P]
        grind
    rw [hsum P hP hp]
    have hseg := sum_gridIncrementVariance_cells d a (insert a J) b t (ht ▸ hb'.2)
    have hzero : (∑ y : (insert a J : Finset ℝ),
        if (b : ℝ) ≤ y ∧ (y : ℝ) < t ∧ (y : ℝ) < a then
          gridIncrementVariance d a (insert a J) y else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      exact ite_eq_right fun hy => (not_lt_of_ge (hb'.1.trans hy.1)) hy.2.2
    rw [hzero, add_zero] at hseg
    refine hdiff _ ((x : ℝ) - (b : ℝ)) (sub_nonneg.mpr hb'.2) ?_ ?_
    · rw [← hb, abs_of_nonneg (sub_nonneg.mpr hb'.1), abs_of_pos (sub_pos.mpr hx)]
      ring
    · convert hseg using 1
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : P y <;> simp only [hy, ht, P]

private theorem grid_eval_indep {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) :
    iIndepFun (fun (i : ι) (w : ι → ℝ) => w i) (Measure.pi fun i => gaussianReal 0 (v i)) := by
  exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

private theorem sum_grid_gaussians {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (S : Finset ι) :
    (Measure.pi (fun i => gaussianReal 0 (v i))).map (fun w => ∑ i ∈ S, w i) =
      gaussianReal 0 (∑ i ∈ S, v i) := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun i => gaussianReal 0 (v i)
  induction S using Finset.induction_on with
  | empty => simp [gaussianReal_zero_var, Measure.map_const]
  | @insert i S hi ih =>
    have hX : HasLaw (fun w : ι → ℝ => ∑ j ∈ S, w j) (gaussianReal 0 (∑ j ∈ S, v j)) μ :=
      ⟨(Finset.measurable_sum _ fun j _ => measurable_pi_apply j).aemeasurable, ih⟩
    have mp := measurePreserving_eval (fun j => gaussianReal 0 (v j)) i
    have hY : HasLaw (fun w : ι → ℝ => w i) (gaussianReal 0 (v i)) μ :=
      ⟨mp.measurable.aemeasurable, mp.map_eq⟩
    have hind := (grid_eval_indep v).indepFun_finsetSum_of_notMem
      (fun j => measurable_pi_apply j) hi
    have hfun : (∑ j ∈ S, (fun w : ι → ℝ => w j)) = fun w => ∑ j ∈ S, w j := by
      funext w
      exact Finset.sum_apply w S _
    rw [hfun] at hind
    have he := gaussianReal_add_gaussianReal_of_indepFun hind.symm hY hX
    have hadd : ((fun w : ι → ℝ => w i) + fun w => ∑ j ∈ S, w j) =
        fun w => w i + ∑ j ∈ S, w j := by
      funext w
      exact Pi.add_apply _ _ w
    rw [hadd, zero_add] at he
    simpa only [Finset.sum_insert hi] using he

private theorem grid_uncurry_pi {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (v : (i : ι) → κ i → ℝ≥0) :
    (Measure.pi (fun i => Measure.pi fun j => gaussianReal 0 (v i j))).map
      (fun (w : (i : ι) → κ i → ℝ) (k : Sigma κ) => w k.1 k.2) =
      Measure.pi (fun k : Sigma κ => gaussianReal 0 (v k.1 k.2)) := by
  symm
  apply Measure.pi_eq
  intro S hS
  have hm : Measurable (fun (w : (i : ι) → κ i → ℝ) (k : Sigma κ) => w k.1 k.2) :=
    Measurable.of_eval fun k => (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have he : (fun (w : (i : ι) → κ i → ℝ) (k : Sigma κ) => w k.1 k.2) ⁻¹' univ.pi S =
      univ.pi (fun i => univ.pi fun j => S ⟨i, j⟩) := by
    ext w
    simp only [mem_preimage, mem_univ_pi, Sigma.forall]
  rw [he, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun k : Sigma κ => gaussianReal 0 (v k.1 k.2) (S k))).symm

private theorem gridGaussian_group (d : ℝ≥0) (a : ℝ) {I J : Finset ℝ} (h : I ⊆ J) :
    (gridGaussian d a J).map (groupGridIncrements a I J) = gridGaussian d a I := by
  classical
  let K (x : I) := gridGroup a I J x
  let e (k : (Σ x : I, ↥(K x))) : J := k.2
  let v (y : J) := gridIncrementVariance d a J y
  let μ := gridGaussian d a J
  let ν (x : I) := Measure.pi (fun y : K x => gaussianReal 0 (v y))
  have : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun y => gaussianReal 0 (v y)))
  have he : Function.Injective e := by
    rintro ⟨x, y⟩ ⟨z, u⟩ hye
    have he' : (y : J) = (u : J) := hye
    have hx : x = z := gridGroup_unique y.property (he'.symm ▸ u.property)
    subst z
    congr 1
    exact Subtype.ext he'
  let proj (w : J → ℝ) (k : (Σ x : I, ↥(K x))) := w (e k)
  let uncurry (w : (x : I) → K x → ℝ) (k : (Σ x : I, ↥(K x))) := w k.1 k.2
  let curry (w : (Σ x : I, ↥(K x)) → ℝ) (x : I) (y : K x) := w ⟨x, y⟩
  have hmproj : Measurable proj := .of_eval fun k => measurable_pi_apply (e k)
  have hmuncurry : Measurable uncurry :=
    .of_eval fun k => (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  have hmcurry : Measurable curry :=
    .of_eval fun x => .of_eval fun y => measurable_pi_apply (⟨x, y⟩ : (Σ x : I, ↥(K x)))
  have hproj : μ.map proj = Measure.pi (fun k : (Σ x : I, ↥(K x)) => gaussianReal 0 (v (e k))) := by
    have hi := (grid_eval_indep v).precomp he
    change (Measure.pi (fun y => gaussianReal 0 (v y))).map (fun w k => w (e k)) = _
    rw [(iIndepFun_iff_map_fun_eq_pi_map
      (fun k : (Σ x : I, ↥(K x)) => (measurable_pi_apply (e k)).aemeasurable)).mp hi]
    congr 1
    funext k
    exact (measurePreserving_eval (fun y => gaussianReal 0 (v y)) (e k)).map_eq
  -- Flattening the product of groups gives the same product on the selected fine cells.
  have hvec : μ.map (curry ∘ proj) = Measure.pi ν := by
    rw [← Measure.map_map hmcurry hmproj, hproj, ← grid_uncurry_pi (fun x (y : K x) => v y),
      Measure.map_map hmcurry hmuncurry]
    change (Measure.pi ν).map id = _
    exact Measure.map_id
  let g (x : I) (w : K x → ℝ) : ℝ := ∑ y, w y
  have hmg (x : I) : Measurable (g x) :=
    Finset.measurable_sum _ fun y _ => measurable_pi_apply y
  have hg (x : I) : (ν x).map (g x) = gaussianReal 0 (gridIncrementVariance d a I x) := by
    have hv : (∑ y : K x, v y) = gridIncrementVariance d a I x := by
      rw [Finset.sum_coe_sort]
      exact sum_gridGroup_variance d a h x
    exact (sum_grid_gaussians (fun y : K x => v y) Finset.univ).trans (congrArg _ hv)
  have (x : I) : SigmaFinite ((ν x).map (g x)) := by
    rw [hg]
    infer_instance
  have hmG : Measurable (fun (w : (x : I) → K x → ℝ) x => g x (w x)) :=
    .of_eval fun x => (hmg x).comp (measurable_pi_apply x)
  have hcomp (w : J → ℝ) :
      groupGridIncrements a I J w = fun x => g x ((curry ∘ proj) w x) := by
    funext x
    change (∑ y ∈ gridGroup a I J x, w y) = ∑ y : K x, w y
    rw [Finset.sum_coe_sort]
  have hc : groupGridIncrements a I J = (fun w x => g x (w x)) ∘ (curry ∘ proj) :=
    funext hcomp
  rw [hc]
  change μ.map ((fun w x => g x (w x)) ∘ (curry ∘ proj)) = _
  rw [← Measure.map_map hmG (hmcurry.comp hmproj), hvec,
    Measure.pi_map_pi (fun x => (hmg x).aemeasurable)]
  simp_rw [hg, gridGaussian]

theorem gridLaw_restrict (d : ℝ≥0) (a m : ℝ) {I J : Finset ℝ} (h : I ⊆ J) :
    (gridLaw d a m J).map (fun b (x : I) => b ⟨x, h x.property⟩) = gridLaw d a m I := by
  classical
  let restrict (b : J → ℝ) (x : I) := b ⟨x, h x.property⟩
  have hr : Measurable restrict := .of_eval fun x => measurable_pi_apply (⟨x, h x.property⟩ : J)
  have hg : Measurable (groupGridIncrements a I J) :=
    .of_eval fun _ => Finset.measurable_sum _ fun y _ => measurable_pi_apply y
  have hcomp : restrict ∘ gridHeights a m 0 J =
      gridHeights a m 0 I ∘ groupGridIncrements a I J := by
    funext w x
    change 0 + gridBrownian a J w ⟨x, h x.property⟩ + m * ((x : ℝ) - a) =
      0 + gridBrownian a I (groupGridIncrements a I J w) x + m * ((x : ℝ) - a)
    rw [gridBrownian_group a h]
  change ((gridGaussian d a J).map (gridHeights a m 0 J)).map restrict =
    (gridGaussian d a I).map (gridHeights a m 0 I)
  rw [Measure.map_map hr (measurable_gridHeights a m 0 J), hcomp,
    ← Measure.map_map (measurable_gridHeights a m 0 I) hg, gridGaussian_group d a h]

end KPZDirectedLandscape.Brownian
