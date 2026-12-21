/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment
public import LeanPool.KPZDirectedLandscape.Brownian.Grid.Gaussian

import LeanPool.KPZDirectedLandscape.Brownian.Grid.Restriction
import Mathlib.Data.Fintype.EquivFin

/-! Equivalence of the independent-increment and grid formulations of Brownian laws. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private noncomputable def predecessor (a : ℝ) (J : Finset ℝ) (x : J) : ℝ :=
  if (x : ℝ) < a then a - gridPredecessorDistance a J x
  else a + gridPredecessorDistance a J x

private theorem predecessor_distance_spec (a : ℝ) (J : Finset ℝ) (x : J) :
    0 ≤ gridPredecessorDistance a J x ∧
    (gridPredecessorDistance a J x = 0 ∨
      ∃ y : J, ((y : ℝ) - a) * ((x : ℝ) - a) > 0 ∧
        |(y : ℝ) - a| < |(x : ℝ) - a| ∧ |(y : ℝ) - a| = gridPredecessorDistance a J x) := by
  classical
  unfold gridPredecessorDistance
  constructor
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · have hm := Finset.max'_mem _ (Finset.insert_nonempty (0 : ℝ)
      ((J.filter fun y => 0 < (y - a) * ((x : ℝ) - a) ∧ |y - a| < |(x : ℝ) - a|).image
        fun y => |y - a|))
    rcases Finset.mem_insert.mp hm with h | h
    · exact Or.inl h
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      obtain ⟨hyJ, hr, hdist⟩ := Finset.mem_filter.mp hy
      exact Or.inr ⟨⟨y, hyJ⟩, hr, hdist, he⟩

private theorem distance_le_predecessor {a : ℝ} {J : Finset ℝ} {x : J} {y : ℝ}
    (hy : y ∈ J) (hr : 0 < (y - a) * ((x : ℝ) - a)) (hd : |y - a| < |(x : ℝ) - a|) :
    |y - a| ≤ gridPredecessorDistance a J x := by
  classical
  unfold gridPredecessorDistance
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hr, hd⟩, rfl⟩)

private theorem predecessor_spec (a : ℝ) (J : Finset ℝ) (x : J) :
    let b := predecessor a J x
    b ∈ insert a J ∧
      (if (x : ℝ) < a then (x : ℝ) < b ∧ b ≤ a
        else a ≤ b ∧ (b < x ∨ (x : ℝ) = a ∧ b = a)) ∧
      (∀ y ∈ J, y ∉ Ioo (min (x : ℝ) b) (max (x : ℝ) b)) ∧
      |(x : ℝ) - b| = |(x : ℝ) - a| - gridPredecessorDistance a J x := by
  classical
  obtain ⟨hp, hpred⟩ := predecessor_distance_spec a J x
  have hn {y : ℝ} (hy : y < a) : |y - a| = a - y := by
    rw [abs_of_neg (sub_neg.mpr hy), neg_sub]
  have hpos {y : ℝ} (hy : a ≤ y) : |y - a| = y - a :=
    abs_of_nonneg (sub_nonneg.mpr hy)
  by_cases hx : (x : ℝ) < a
  · simp only [predecessor, hx, ite_eq_left]
    have hb : (x : ℝ) < a - gridPredecessorDistance a J x := by
      rcases hpred with h | ⟨y, _, hlt, he⟩
      · simpa only [h, sub_zero] using hx
      · rw [hn hx, he] at hlt
        linarith
    have hba : a - gridPredecessorDistance a J x ≤ a := sub_le_self _ hp
    refine ⟨?_, ⟨hb, hba⟩, ?_, ?_⟩
    · rcases hpred with h | ⟨y, hr, _, he⟩
      · simp [h]
      · have hy : (y : ℝ) < a := sub_neg.mp (neg_of_mul_pos_left hr (sub_nonpos.mpr hx.le))
        rw [← he, hn hy, sub_sub_cancel]
        exact Finset.mem_insert_of_mem y.property
    · intro y hy
      rw [min_eq_left hb.le, max_eq_right hb.le]
      rintro ⟨hxy, hyb⟩
      have hya := hyb.trans_le hba
      have h := distance_le_predecessor (x := x) hy
        (mul_pos_of_neg_of_neg (sub_neg.mpr hya) (sub_neg.mpr hx))
        (by rw [hn hya, hn hx]; linarith)
      rw [hn hya] at h
      linarith
    · rw [abs_of_neg (sub_neg.mpr hb), hn hx]
      ring
  · have hax : a ≤ (x : ℝ) := le_of_not_gt hx
    simp only [predecessor, hx, ite_false]
    have hab : a ≤ a + gridPredecessorDistance a J x := le_add_of_nonneg_right hp
    have hb : a + gridPredecessorDistance a J x < (x : ℝ) ∨
        (x : ℝ) = a ∧ a + gridPredecessorDistance a J x = a := by
      rcases hpred with h | ⟨y, _, hlt, he⟩
      · simpa only [h, add_zero, and_true] using hax.lt_or_eq.imp_right Eq.symm
      · rw [hpos hax, he] at hlt
        exact Or.inl (by linarith)
    have hbx : a + gridPredecessorDistance a J x ≤ (x : ℝ) :=
      hb.elim le_of_lt (fun ⟨h, h'⟩ => le_of_eq (h'.trans h.symm))
    refine ⟨?_, ⟨hab, hb⟩, ?_, ?_⟩
    · rcases hpred with h | ⟨y, hr, _, he⟩
      · simp [h]
      · have hy : a < (y : ℝ) := sub_pos.mp (pos_of_mul_pos_left hr (sub_nonneg.mpr hax))
        rw [← he, hpos hy.le, add_sub_cancel]
        exact Finset.mem_insert_of_mem y.property
    · intro y hy
      rw [min_eq_right hbx, max_eq_left hbx]
      rintro ⟨hby, hyx⟩
      have hay := hab.trans_lt hby
      have h := distance_le_predecessor (x := x) hy
        (mul_pos (sub_pos.mpr hay) (sub_pos.mpr (hay.trans hyx)))
        (by rw [hpos hay.le, hpos hax]; linarith)
      rw [hpos hay.le] at h
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hbx), hpos hax]
      ring

private theorem predecessor_mem {a : ℝ} {J : Finset ℝ} (ha : a ∈ J) (x : J) :
    predecessor a J x ∈ J :=
  (Finset.mem_insert.mp (predecessor_spec a J x).1).elim (fun h => h.symm ▸ ha) id

private theorem cells_pairwise (a : ℝ) (J : Finset ℝ) :
    Pairwise fun x y : J =>
      Disjoint (Ioo (min (x : ℝ) (predecessor a J x)) (max (x : ℝ) (predecessor a J x)))
        (Ioo (min (y : ℝ) (predecessor a J y)) (max (y : ℝ) (predecessor a J y))) := by
  intro x y hxy
  have hne : (x : ℝ) ≠ y := fun he => hxy (Subtype.ext he)
  let b := predecessor a J x
  let c := predecessor a J y
  obtain ⟨_, hx, gx, _⟩ := predecessor_spec a J x
  obtain ⟨_, hy, gy, _⟩ := predecessor_spec a J y
  change (if (x : ℝ) < a then (x : ℝ) < b ∧ b ≤ a
    else a ≤ b ∧ (b < x ∨ (x : ℝ) = a ∧ b = a)) at hx
  change (if (y : ℝ) < a then (y : ℝ) < c ∧ c ≤ a
    else a ≤ c ∧ (c < y ∨ (y : ℝ) = a ∧ c = a)) at hy
  change Disjoint (Ioo (min (x : ℝ) b) (max (x : ℝ) b))
    (Ioo (min (y : ℝ) c) (max (y : ℝ) c))
  change ∀ z ∈ J, z ∉ Ioo (min (x : ℝ) b) (max (x : ℝ) b) at gx
  change ∀ z ∈ J, z ∉ Ioo (min (y : ℝ) c) (max (y : ℝ) c) at gy
  rw [Set.disjoint_left]
  intro q hq hq'
  simp only [mem_Ioo] at hq hq'
  split_ifs at hx hy with hxa hya
  · rw [min_eq_left hx.1.le, max_eq_right hx.1.le] at hq
    rw [min_eq_left hy.1.le, max_eq_right hy.1.le] at hq'
    rcases lt_or_gt_of_ne hne with h | h
    · exact gx y y.property (by
        rw [mem_Ioo, min_eq_left hx.1.le, max_eq_right hx.1.le]
        exact ⟨h, hq'.1.trans hq.2⟩)
    · exact gy x x.property (by
        rw [mem_Ioo, min_eq_left hy.1.le, max_eq_right hy.1.le]
        exact ⟨h, hq.1.trans hq'.2⟩)
  · have hcy : c ≤ (y : ℝ) := hy.2.elim le_of_lt (fun ⟨h, h'⟩ => by rw [h, h'])
    rw [min_eq_left hx.1.le, max_eq_right hx.1.le] at hq
    rw [min_eq_right hcy, max_eq_left hcy] at hq'
    exact (not_lt_of_ge (hy.1.trans (hq'.1.le))) (hq.2.trans_le hx.2)
  · have hbx : b ≤ (x : ℝ) := hx.2.elim le_of_lt (fun ⟨h, h'⟩ => by rw [h, h'])
    rw [min_eq_right hbx, max_eq_left hbx] at hq
    rw [min_eq_left hy.1.le, max_eq_right hy.1.le] at hq'
    exact (not_lt_of_ge (hx.1.trans (hq.1.le))) (hq'.2.trans_le hy.2)
  · have hbx : b ≤ (x : ℝ) := hx.2.elim le_of_lt (fun ⟨h, h'⟩ => by rw [h, h'])
    have hcy : c ≤ (y : ℝ) := hy.2.elim le_of_lt (fun ⟨h, h'⟩ => by rw [h, h'])
    rw [min_eq_right hbx, max_eq_left hbx] at hq
    rw [min_eq_right hcy, max_eq_left hcy] at hq'
    rcases lt_or_gt_of_ne hne with h | h
    · exact gy x x.property (by
        rw [mem_Ioo, min_eq_right hcy, max_eq_left hcy]
        exact ⟨hq'.1.trans hq.2, h⟩)
    · exact gx y y.property (by
        rw [mem_Ioo, min_eq_right hbx, max_eq_left hbx]
        exact ⟨hq.1.trans hq'.2, h⟩)

private theorem measurable_grid_eval (J : Finset ℝ) :
    Measurable (fun (f : C(ℝ, ℝ)) (x : J) => f x) :=
  .of_eval fun x => ContinuousMap.measurable_eval (x : ℝ)

private theorem measurable_rel_eval (a : ℝ) (J : Finset ℝ) :
    Measurable (fun (f : C(ℝ, ℝ)) (x : J) => f x - f a) :=
  .of_eval fun x => (ContinuousMap.measurable_eval (x : ℝ)).sub (ContinuousMap.measurable_eval a)

private theorem gridBrownian_at_anchor (a : ℝ) (J : Finset ℝ)
    (w : J → ℝ) (x : J) (hx : (x : ℝ) = a) : gridBrownian a J w x = 0 := by
  classical
  simp [gridBrownian, hx]

private noncomputable def centeredCell (a m : ℝ) (J : Finset ℝ)
    (f : C(ℝ, ℝ)) (x : J) : ℝ :=
  f x - f (predecessor a J x) - m * ((x : ℝ) - predecessor a J x)

private theorem centeredCell_product {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) (a : ℝ) (J : Finset ℝ) :
    HasLaw (centeredCell a m J) (gridGaussian d a J) (W : Measure C(ℝ, ℝ)) := by
  classical
  let b := predecessor a J
  let s (x : J) := min (x : ℝ) (b x)
  let t (x : J) := max (x : ℝ) (b x)
  let e := (Fintype.equivFin ↥J).symm
  let μ : Measure C(ℝ, ℝ) := W
  let φ (x : J) (z : ℝ) := (if (x : ℝ) < b x then -z else z) - m * ((x : ℝ) - b x)
  have hind : iIndepFun (fun (x : J) (f : C(ℝ, ℝ)) => f (t x) - f (s x)) μ := by
    apply iIndepFun.of_precomp (g := e) e.surjective
    exact iIndepFun_increments hW _ (s ∘ e) (t ∘ e) (fun _ => min_le_max)
      (fun _ _ hij => cells_pairwise a J (fun he => hij (e.injective he)))
  have hmφ (x : J) : Measurable (φ x) := by
    unfold φ
    split_ifs
    · exact measurable_neg.sub_const _
    · exact measurable_id.sub_const _
  have he (x : J) : φ x ∘ (fun (f : C(ℝ, ℝ)) => f (t x) - f (s x)) =
      fun f => centeredCell a m J f x := by
    funext f
    dsimp [φ, s, t, centeredCell, b]
    split_ifs with h
    · rw [min_eq_left h.le, max_eq_right h.le, neg_sub]
    · rw [min_eq_right (le_of_not_gt h), max_eq_left (le_of_not_gt h)]
  have hind' : iIndepFun (fun x f => centeredCell a m J f x) μ := by
    simpa only [he] using hind.comp φ hmφ
  have hl (x : J) : HasLaw (fun f => centeredCell a m J f x)
      (gaussianReal 0 (gridIncrementVariance d a J x)) μ := by
    have h := gaussianReal_sub_const (hasLaw_increment hW (b x) x) (m * ((x : ℝ) - b x))
    rw [sub_self] at h
    have hv : d * Real.toNNReal |(x : ℝ) - b x| = gridIncrementVariance d a J x := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _), (predecessor_spec a J x).2.2.2]
      rfl
    rwa [hv] at h
  exact ⟨.of_eval fun x => (hl x).aemeasurable, by
    rw [hind'.map_fun_eq_pi_map (fun x => (hl x).aemeasurable)]
    exact congrArg Measure.pi (funext fun x => (hl x).map_eq)⟩

private theorem gridBrownian_cell_sub (a : ℝ) (J : Finset ℝ) (w : J → ℝ)
    (x y : J) (hy : (y : ℝ) = predecessor a J x) (hx : (x : ℝ) ≠ a) :
    gridBrownian a J w x - gridBrownian a J w y = w x := by
  classical
  obtain ⟨_, hside, hgap, _⟩ := predecessor_spec a J x
  rw [← hy] at hside hgap
  rcases lt_or_gt_of_ne hx with hxa | hax
  · rw [ite_eq_left hxa] at hside
    obtain ⟨hxy, hya⟩ := hside
    simp only [min_eq_left hxy.le, max_eq_right hxy.le] at hgap
    have h := gridBrownian_sub_eq_sum_gridCells a J w x y hxy.le
    have hpos : (∑ z : J, if (x : ℝ) < z ∧ (z : ℝ) ≤ y ∧ a < z then w z else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      exact ite_eq_right fun hz => (not_lt_of_ge (hz.2.1.trans hya)) hz.2.2
    have hneg : (∑ z : J, if (x : ℝ) ≤ z ∧ (z : ℝ) < y ∧ (z : ℝ) < a then w z else 0) =
        w x := by
      rw [Finset.sum_eq_single x, ite_eq_left ⟨le_rfl, hxy, hxa⟩]
      · intro z _ hne
        exact ite_eq_right fun hz => hgap z z.property
          ⟨lt_of_le_of_ne hz.1 (fun he => hne (Subtype.ext he.symm)), hz.2.1⟩
      · simp
    rw [hpos, hneg] at h
    linarith
  · rw [ite_eq_right (not_lt_of_ge hax.le)] at hside
    obtain ⟨hay, hyx | ⟨he, _⟩⟩ := hside
    · simp only [min_eq_right hyx.le, max_eq_left hyx.le] at hgap
      have h := gridBrownian_sub_eq_sum_gridCells a J w y x hyx.le
      have hpos : (∑ z : J, if (y : ℝ) < z ∧ (z : ℝ) ≤ x ∧ a < z then w z else 0) =
          w x := by
        rw [Finset.sum_eq_single x, ite_eq_left ⟨hyx, le_rfl, hax⟩]
        · intro z _ hne
          exact ite_eq_right fun hz => hgap z z.property
            ⟨hz.1, lt_of_le_of_ne hz.2.1 (fun he => hne (Subtype.ext he))⟩
        · simp
      have hneg : (∑ z : J, if (y : ℝ) ≤ z ∧ (z : ℝ) < x ∧ (z : ℝ) < a then w z else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        exact ite_eq_right fun hz => (not_lt_of_ge (hay.trans hz.1)) hz.2.2
      simpa only [hpos, hneg, sub_zero] using h
    · exact (hx he).elim

private theorem gridHeights_centeredCell (a m : ℝ) (J : Finset ℝ) (ha : a ∈ J)
    (f : C(ℝ, ℝ)) (x : J) :
    gridHeights a m 0 J (centeredCell a m J f) x = f x - f a := by
  let r (y z : J) := |(y : ℝ) - a| < |(z : ℝ) - a|
  have : IsTrans J r := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  induction x using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | h x ih =>
    by_cases hx : (x : ℝ) = a
    · rw [gridHeights, gridBrownian_at_anchor a J _ x hx, hx]
      simp
    · let y : J := ⟨predecessor a J x, predecessor_mem ha x⟩
      have hy : (y : ℝ) = predecessor a J x := rfl
      have hyr : r y x := by
        obtain ⟨_, hside, _, _⟩ := predecessor_spec a J x
        rw [← hy] at hside
        rcases lt_or_gt_of_ne hx with hxa | hax
        · rw [ite_eq_left hxa] at hside
          change |(y : ℝ) - a| < |(x : ℝ) - a|
          rw [abs_of_nonpos (sub_nonpos.mpr hside.2), abs_of_neg (sub_neg.mpr hxa)]
          linarith [hside.1]
        · rw [ite_eq_right (not_lt_of_ge hax.le)] at hside
          change |(y : ℝ) - a| < |(x : ℝ) - a|
          rw [abs_of_nonneg (sub_nonneg.mpr hside.1), abs_of_pos (sub_pos.mpr hax)]
          exact sub_lt_sub_right (hside.2.resolve_right (fun h => hx h.1)) a
      have hrec := ih y hyr
      have hc := gridBrownian_cell_sub a J (centeredCell a m J f) x y hy hx
      rw [centeredCell, ← hy] at hc
      unfold gridHeights at hrec ⊢
      linarith

theorem hasLaw_grid_increments {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) (a : ℝ) (J : Finset ℝ) :
    HasLaw (fun (f : C(ℝ, ℝ)) (x : J) => f x - f a)
      (gridLaw d a m J) (W : Measure C(ℝ, ℝ)) := by
  classical
  let K := insert a J
  have ha : a ∈ K := Finset.mem_insert_self _ _
  have hK : HasLaw (fun (f : C(ℝ, ℝ)) (x : K) => f x - f a)
      (gridLaw d a m K) (W : Measure C(ℝ, ℝ)) := by
    have h := centeredCell_product hW a K
    have hl : HasLaw (gridHeights a m 0 K) (gridLaw d a m K) (gridGaussian d a K) :=
      ⟨(measurable_gridHeights a m 0 K).aemeasurable, rfl⟩
    have he : gridHeights a m 0 K ∘ centeredCell a m K =
        fun (f : C(ℝ, ℝ)) (x : K) => f x - f a :=
      funext fun f => funext (gridHeights_centeredCell a m K ha f)
    simpa only [he] using hl.comp h
  have hsub : J ⊆ K := Finset.subset_insert _ _
  let restrict (v : K → ℝ) (x : J) := v ⟨x, hsub x.property⟩
  have hr : HasLaw restrict (gridLaw d a m J) (gridLaw d a m K) :=
    ⟨(Measurable.of_eval fun x : J => measurable_pi_apply (⟨x, hsub x.property⟩ : K)).aemeasurable,
      gridLaw_restrict d a m hsub⟩
  exact hr.comp hK

private noncomputable def intervalCells {J : Finset ℝ} (a : ℝ) (s t : J) : Finset J := by
  classical
  exact Finset.univ.filter fun x =>
    ((s : ℝ) < x ∧ (x : ℝ) ≤ t ∧ a < x) ∨ ((s : ℝ) ≤ x ∧ (x : ℝ) < t ∧ (x : ℝ) < a)

private theorem mem_intervalCells {a : ℝ} {J : Finset ℝ} {s t x : J} :
    x ∈ intervalCells a s t ↔
      ((s : ℝ) < x ∧ (x : ℝ) ≤ t ∧ a < x) ∨ ((s : ℝ) ≤ x ∧ (x : ℝ) < t ∧ (x : ℝ) < a) := by
  classical simp [intervalCells]

private theorem disjoint_intervalCells {a : ℝ} {J : Finset ℝ} {s t u v : J}
    (hst : (s : ℝ) < t) (huv : (u : ℝ) < v)
    (h : Disjoint (Ioo (s : ℝ) t) (Ioo (u : ℝ) v)) :
    Disjoint (intervalCells a s t) (intervalCells a u v) := by
  have horder : (t : ℝ) ≤ u ∨ (v : ℝ) ≤ s := by
    by_contra! h'
    have hm : max (s : ℝ) u < min (t : ℝ) v :=
      max_lt_iff.mpr ⟨lt_min hst h'.2, lt_min h'.1 huv⟩
    obtain ⟨q, hq, hq'⟩ := exists_between hm
    exact Set.disjoint_left.mp h
      ⟨(le_max_left _ _).trans_lt hq, hq'.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hq, hq'.trans_le (min_le_right _ _)⟩
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  rcases mem_intervalCells.mp hx with ⟨hs, ht, ha⟩ | ⟨hs, ht, ha⟩ <;>
    rcases mem_intervalCells.mp hx' with ⟨hu, hv, ha'⟩ | ⟨hu, hv, ha'⟩ <;>
    rcases horder with horder | horder <;> linarith

private noncomputable def signedCell {J : Finset ℝ} (a : ℝ) (w : J → ℝ) (x : J) : ℝ :=
  if (x : ℝ) < a then -w x else w x

private theorem gridHeights_sub (a m : ℝ) {J : Finset ℝ} (s t : J) (hst : (s : ℝ) ≤ t)
    (w : J → ℝ) :
    gridHeights a m 0 J w t - gridHeights a m 0 J w s =
      (∑ x ∈ intervalCells a s t, signedCell a w x) + m * ((t : ℝ) - s) := by
  classical
  have he : ∑ x ∈ intervalCells a s t, signedCell a w x =
      (∑ x : J, if (s : ℝ) < x ∧ (x : ℝ) ≤ t ∧ a < x then w x else 0) -
        ∑ x : J, if (s : ℝ) ≤ x ∧ (x : ℝ) < t ∧ (x : ℝ) < a then w x else 0 := by
    rw [← Finset.sum_sub_distrib]
    unfold intervalCells
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold signedCell
    split_ifs with h₁ h₂ h₃ h₄ <;> grind
  have h := gridBrownian_sub_eq_sum_gridCells a J w s t hst
  rw [he, ← h]
  unfold gridHeights
  ring

private theorem sum_intervalCells_variance (d : ℝ≥0) (a : ℝ) {J : Finset ℝ} (s t : J)
    (hst : (s : ℝ) ≤ t) :
    ∑ x ∈ intervalCells a s t, gridIncrementVariance d a J x =
      d * Real.toNNReal ((t : ℝ) - s) := by
  classical
  rw [← sum_gridIncrementVariance_cells d a J s t hst, ← Finset.sum_add_distrib]
  unfold intervalCells
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> (try simp only [add_zero, zero_add]) <;> grind

private theorem signedCell_law (d : ℝ≥0) (a : ℝ) (J : Finset ℝ) (x : J) :
    HasLaw (fun w => signedCell a w x) (gaussianReal 0 (gridIncrementVariance d a J x))
      (gridGaussian d a J) := by
  have hp := measurePreserving_eval (fun x => gaussianReal 0 (gridIncrementVariance d a J x)) x
  have h : HasLaw (fun w => w x) (gaussianReal 0 (gridIncrementVariance d a J x))
      (gridGaussian d a J) := ⟨hp.measurable.aemeasurable, hp.map_eq⟩
  unfold signedCell
  by_cases hx : (x : ℝ) < a
  · simpa only [hx, ite_true, ← Pi.neg_def, neg_zero] using gaussianReal_neg h
  · simpa only [hx, ite_false] using h

private theorem measurable_signedCell {a : ℝ} {J : Finset ℝ} (x : J) :
    Measurable (fun w : J → ℝ => signedCell a w x) := by
  unfold signedCell
  split_ifs
  · exact (measurable_pi_apply x).neg
  · exact measurable_pi_apply x

private theorem iIndepFun_signedCell (d : ℝ≥0) (a : ℝ) (J : Finset ℝ) :
    iIndepFun (fun x w => signedCell a w x) (gridGaussian d a J) := by
  let φ (x : J) (z : ℝ) := if (x : ℝ) < a then -z else z
  have hm (x : J) : Measurable (φ x) := by
    unfold φ
    split_ifs
    · exact measurable_neg
    · exact measurable_id
  have h : iIndepFun (fun (x : J) (w : J → ℝ) => w x) (gridGaussian d a J) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  exact h.comp φ hm

private theorem hasLaw_sum_signedCell (d : ℝ≥0) (a : ℝ) (J : Finset ℝ) (S : Finset J) :
    HasLaw (fun w => ∑ x ∈ S, signedCell a w x)
      (gaussianReal 0 (∑ x ∈ S, gridIncrementVariance d a J x)) (gridGaussian d a J) := by
  classical
  let μ := gridGaussian d a J
  have : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun x => gaussianReal 0
      (gridIncrementVariance d a J x)))
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (Filter.EventuallyEq.rfl)
  | @insert x S hx ih =>
    have hind := (iIndepFun_signedCell d a J).indepFun_finsetSum_of_notMem
      (fun x => measurable_signedCell (a := a) x) hx
    have hh : (∑ y ∈ S, (fun w : J → ℝ => signedCell a w y)) =
        fun w => ∑ y ∈ S, signedCell a w y :=
      funext fun w => Finset.sum_apply w S _
    rw [hh] at hind
    have hl := gaussianReal_add_gaussianReal_of_indepFun hind.symm (signedCell_law d a J x) ih
    simp only [zero_add] at hl
    refine ⟨(Finset.measurable_sum _ fun y _ => measurable_signedCell (a := a) y).aemeasurable, ?_⟩
    simp only [Finset.sum_insert hx]
    exact hl

-- Project onto the disjoint blocks and compare their product law on flattened rectangles.
private theorem iIndepFun_disjoint_cell_sums {ι : Type*} [Finite ι]
    {J : Finset ℝ} (d : ℝ≥0) (a : ℝ) (S : ι → Finset J)
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    iIndepFun (fun i (w : J → ℝ) => ∑ x ∈ S i, signedCell a w x) (gridGaussian d a J) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let μ := gridGaussian d a J
  let ρ (x : J) := gaussianReal 0 (gridIncrementVariance d a J x)
  let ν (i : ι) := Measure.pi fun x : S i => ρ x
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun x : S i => ρ x))
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ρ))
  let p (z : Σ i, ↥(S i)) : J := z.2
  have hp : Function.Injective p := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    have hxy' : (x : J) = (y : J) := hxy
    have he : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (hS hij) x.property (hxy'.symm ▸ y.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hxy')
  let proj (w : J → ℝ) (z : Σ i, ↥(S i)) := signedCell a w (p z)
  let flat (w : (i : ι) → S i → ℝ) (z : Σ i, ↥(S i)) := w z.1 z.2
  let nest (w : (Σ i, ↥(S i)) → ℝ) (i : ι) (x : S i) := w ⟨i, x⟩
  have hmproj : Measurable proj := .of_eval fun z => measurable_signedCell (p z)
  have hmflat : Measurable flat :=
    .of_eval fun z => (measurable_pi_apply z.2).comp (measurable_pi_apply z.1)
  have hmnest : Measurable nest :=
    .of_eval fun i => .of_eval fun x => measurable_pi_apply (⟨i, x⟩ : Σ j, ↥(S j))
  have hlproj : μ.map proj = Measure.pi (fun z => ρ (p z)) := by
    have hi := (iIndepFun_signedCell d a J).precomp hp
    rw [hi.map_fun_eq_pi_map (fun z => (measurable_signedCell (a := a) (p z)).aemeasurable)]
    exact congrArg Measure.pi (funext fun z => (signedCell_law d a J (p z)).map_eq)
  have hlflat : (Measure.pi ν).map flat = Measure.pi (fun z => ρ (p z)) := by
    symm
    apply Measure.pi_eq
    intro A hA
    rw [Measure.map_apply hmflat (.univ_pi hA)]
    have he : flat ⁻¹' univ.pi A = univ.pi (fun i => univ.pi (fun x => A ⟨i, x⟩)) := by
      ext w
      simp only [mem_preimage, mem_univ_pi, Sigma.forall, flat]
    rw [he, Measure.pi_pi]
    simp only [ν, Measure.pi_pi, Fintype.prod_sigma, p]
  have hl : μ.map (nest ∘ proj) = Measure.pi ν := by
    rw [← Measure.map_map hmnest hmproj, hlproj, ← hlflat, Measure.map_map hmnest hmflat]
    exact Measure.map_id
  let g (i : ι) (v : S i → ℝ) := ∑ x, v x
  have hmg (i : ι) : Measurable (g i) := Finset.measurable_sum _ fun x _ => measurable_pi_apply x
  have hind : iIndepFun (fun i w => g i (w i)) (Measure.pi ν) :=
    iIndepFun_pi (fun i => (hmg i).aemeasurable)
  have hcomp (i : ι) : Measurable (fun (w : (j : ι) → S j → ℝ) => g i (w i)) :=
    (hmg i).comp (measurable_pi_apply i)
  have hm := hmnest.comp hmproj
  have hind' : iIndepFun (fun i (w : J → ℝ) => g i ((nest ∘ proj) w i)) μ := by
    have hm' (i : ι) : Measurable (fun (w : J → ℝ) => g i ((nest ∘ proj) w i)) :=
      (hcomp i).comp hm
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm' i).aemeasurable)).2
    have he (i : ι) :
        μ.map (fun w : J → ℝ => g i ((nest ∘ proj) w i)) =
          (Measure.pi ν).map (fun w => g i (w i)) := by
      change μ.map ((fun w => g i (w i)) ∘ (nest ∘ proj)) = _
      rw [← Measure.map_map (hcomp i) hm, hl]
    simp_rw [he]
    rw [show (fun (w : J → ℝ) i => g i ((nest ∘ proj) w i)) =
      (fun w i => g i (w i)) ∘ (nest ∘ proj) from rfl, ← Measure.map_map (.of_eval hcomp) hm, hl]
    exact hind.map_fun_eq_pi_map (fun i => (hcomp i).aemeasurable)
  simpa only [g, nest, proj, p, Function.comp_apply, Finset.sum_coe_sort] using hind'

private theorem hasLaw_grid_height_sub {d : ℝ≥0} {a m : ℝ} {J : Finset ℝ}
    (s t : J) (hst : (s : ℝ) ≤ t) :
    HasLaw (fun w => gridHeights a m 0 J w t - gridHeights a m 0 J w s)
      (gaussianReal (m * ((t : ℝ) - s)) (d * Real.toNNReal ((t : ℝ) - s)))
      (gridGaussian d a J) := by
  have h := gaussianReal_add_const (hasLaw_sum_signedCell d a J (intervalCells a s t))
    (m * ((t : ℝ) - s))
  simpa only [zero_add, sum_intervalCells_variance d a s t hst, gridHeights_sub a m s t hst] using h

private theorem grid_joint_increments {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : ∀ J : Finset ℝ, (W : Measure C(ℝ, ℝ)).map (fun f (x : J) => f x) = gridLaw d 0 m J)
    (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) :
    iIndepFun (fun i (f : C(ℝ, ℝ)) => f (t i) - f (s i)) (W : Measure C(ℝ, ℝ)) := by
  classical
  let J := insert 0 ((Finset.univ.image s) ∪ (Finset.univ.image t))
  let u (i : Fin k) : J := ⟨s i, Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem s (Finset.mem_univ i)))⟩
  let v (i : Fin k) : J := ⟨t i, Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem t (Finset.mem_univ i)))⟩
  let μ := gridGaussian d 0 J
  let M : Measure C(ℝ, ℝ) := W
  let E (f : C(ℝ, ℝ)) (x : J) := f x
  let G := gridHeights 0 m 0 J
  let D (i : Fin k) (w : J → ℝ) := w (v i) - w (u i)
  have hmD (i : Fin k) : Measurable (D i) := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hmE : Measurable E := measurable_grid_eval J
  have hmG : Measurable G := measurable_gridHeights 0 m 0 J
  have hmap : M.map E = μ.map G := hW J
  have h₁ : iIndepFun (fun i w => ∑ x ∈ intervalCells 0 (u i) (v i), signedCell 0 w x) μ :=
    iIndepFun_disjoint_cell_sums d 0 _ (fun i j hij =>
      disjoint_intervalCells (hst i) (hst j) (hdisj hij))
  have h₂ : iIndepFun (fun i w => D i (G w)) μ := by
    simp only [D, G, gridHeights_sub 0 m (u _) (v _) (le_of_lt (hst _))]
    exact h₁.comp (fun i z => z + m * (t i - s i)) (fun _ => measurable_id.add_const _)
  have hm (i : Fin k) : Measurable (D i ∘ E) := (hmD i).comp hmE
  change iIndepFun (fun i => D i ∘ E) M
  have : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (W : Measure C(ℝ, ℝ)))
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  have he (i : Fin k) : M.map (D i ∘ E) = μ.map (D i ∘ G) := by
    rw [← Measure.map_map (hmD i) hmE, hmap, Measure.map_map (hmD i) hmG]
  simp_rw [he]
  rw [show (fun f i => (D i ∘ E) f) = (fun w i => D i w) ∘ E from rfl,
    ← Measure.map_map (.of_eval hmD) hmE, hmap, Measure.map_map (.of_eval hmD) hmG]
  exact h₂.map_fun_eq_pi_map fun i => ((hmD i).comp hmG).aemeasurable

theorem is_two_sided_brownian_iff_gridLaw (d : ℝ≥0) (m : ℝ) (W : PathLaw) :
    is_two_sided_brownian d m W ↔
      ∀ J : Finset ℝ, (W : Measure C(ℝ, ℝ)).map (fun f (x : J) => f x) = gridLaw d 0 m J := by
  classical
  constructor
  · intro hW J
    have he : (fun (f : C(ℝ, ℝ)) (x : J) => f x) =ᵐ[(W : Measure C(ℝ, ℝ))]
        fun f x => f x - f 0 := by
      filter_upwards [hW.1] with f hf
      ext x
      rw [hf, sub_zero]
    exact (Measure.map_congr he).trans (hasLaw_grid_increments hW 0 J).map_eq
  · intro hW
    refine ⟨?_, ?_, grid_joint_increments hW⟩
    · let J : Finset ℝ := {0}
      let x : J := ⟨0, Finset.mem_singleton_self _⟩
      have hgrid : HasLaw (fun (f : C(ℝ, ℝ)) (y : J) => f y)
          (gridLaw d 0 m J) (W : Measure C(ℝ, ℝ)) :=
        ⟨(measurable_grid_eval J).aemeasurable, hW J⟩
      have h₀ : HasLaw (fun w => gridHeights 0 m 0 J w x)
          (Measure.dirac 0) (gridGaussian d 0 J) := by
        have hμ : IsProbabilityMeasure (gridGaussian d 0 J) :=
          inferInstanceAs (IsProbabilityMeasure (Measure.pi fun y =>
            gaussianReal 0 (gridIncrementVariance d 0 J y)))
        apply hasLaw_dirac_of_ae_eq
        exact Filter.Eventually.of_forall fun w => by
          simp [gridHeights, gridBrownian_at_anchor 0 J w x rfl, show (x : ℝ) = 0 from rfl]
      have hval : HasLaw (fun w : J → ℝ => w x) (Measure.dirac 0) (gridLaw d 0 m J) :=
        ⟨(measurable_pi_apply x).aemeasurable, by
          rw [gridLaw, Measure.map_map (measurable_pi_apply x) (measurable_gridHeights 0 m 0 J)]
          exact h₀.map_eq⟩
      exact (hval.comp hgrid).ae_eq_of_dirac
    · intro s t hst
      let J : Finset ℝ := {s, t}
      let u : J := ⟨s, Finset.mem_insert_self _ _⟩
      let v : J := ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hm : Measurable (fun w : J → ℝ => w v - w u) :=
        (measurable_pi_apply v).sub (measurable_pi_apply u)
      have hval : HasLaw (fun w : J → ℝ => w v - w u)
          (gaussianReal (m * (t - s)) (d * Real.toNNReal (t - s))) (gridLaw d 0 m J) :=
        ⟨hm.aemeasurable, by
          rw [gridLaw, Measure.map_map hm (measurable_gridHeights 0 m 0 J)]
          exact (hasLaw_grid_height_sub (d := d) (a := 0) (m := m) u v hst.le).map_eq⟩
      have hgrid : HasLaw (fun (f : C(ℝ, ℝ)) (x : J) => f x)
          (gridLaw d 0 m J) (W : Measure C(ℝ, ℝ)) :=
        ⟨(measurable_grid_eval J).aemeasurable, hW J⟩
      exact (hval.comp hgrid).map_eq

end KPZDirectedLandscape.Brownian
