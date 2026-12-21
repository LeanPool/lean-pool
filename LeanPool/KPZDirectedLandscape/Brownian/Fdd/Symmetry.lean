/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.GridLaw

import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.LawExt

/-! Transformations of two-sided Brownian laws and uniqueness from finite evaluations. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private theorem eq_of_brownian_laws {d : ℝ≥0} {m : ℝ} {W V : PathLaw}
    (hW : is_two_sided_brownian d m W) (hV : is_two_sided_brownian d m V) : W = V := by
  classical
  apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
  intro k a
  let J := Finset.univ.image fun i : Fin k => (a i : ℝ)
  let e (i : Fin k) : J := ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let select (w : J → ℝ) (i : Fin k) := w (e i)
  let evaluate (f : C(ℝ, ℝ)) (x : J) := f x
  have hm : Measurable select := .of_eval fun i => measurable_pi_apply (e i)
  have he : Measurable evaluate := .of_eval fun x => ContinuousMap.measurable_eval (x : ℝ)
  have heq : (W : Measure C(ℝ, ℝ)).map evaluate = (V : Measure C(ℝ, ℝ)).map evaluate :=
    (((is_two_sided_brownian_iff_gridLaw d m W).1 hW) J).trans
      ((((is_two_sided_brownian_iff_gridLaw d m V).1 hV) J).symm)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [FieldProbability.toMeasure_fieldMarginal]
  change (W : Measure C(ℝ, ℝ)).map (select ∘ evaluate) =
    (V : Measure C(ℝ, ℝ)).map (select ∘ evaluate)
  rw [← Measure.map_map hm he, ← Measure.map_map hm he, heq]

private theorem brownian_of_transformed_increments {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    {T : C(ℝ, ℝ) → C(ℝ, ℝ)} (hT : Measurable T)
    (hzero : ∀ᵐ f ∂(W : Measure C(ℝ, ℝ)), T f 0 = 0)
    (hlaw : ∀ s t : ℝ, s < t → HasLaw (fun f => T f t - T f s)
      (gaussianReal (m * (t - s)) (d * Real.toNNReal (t - s))) (W : Measure C(ℝ, ℝ)))
    (hind : ∀ (k : ℕ) (s t : Fin k → ℝ), (∀ i, s i < t i) →
      Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) →
      iIndepFun (fun i f => T f (t i) - T f (s i)) (W : Measure C(ℝ, ℝ))) :
    is_two_sided_brownian d m (W.map T) := by
  have hm (s t : ℝ) : Measurable (fun f : C(ℝ, ℝ) => f t - f s) :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map]
    have hmeas : MeasurableSet {f : C(ℝ, ℝ) | f 0 = 0} :=
      (ContinuousMap.measurable_eval (0 : ℝ)) (measurableSet_singleton (0 : ℝ))
    exact (ae_map_iff hT.aemeasurable hmeas).2 hzero
  · intro s t hst
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (hm s t) hT]
    exact (hlaw s t hst).map_eq
  · intro k s t hst hdisj
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A hA
    have hmeas (i : Fin k) (hi : i ∈ S) :
        MeasurableSet ((fun f : C(ℝ, ℝ) => f (t i) - f (s i)) ⁻¹' A i) :=
      (hm (s i) (t i)) (hA i hi)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hT (S.measurableSet_biInter hmeas)]
    simp_rw [Finset.prod_congr rfl (fun i hi => Measure.map_apply hT (hmeas i hi)),
      Set.preimage_iInter]
    exact (hind k s t hst hdisj).measure_inter_preimage_eq_mul S hA

theorem map_reanchor {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) (a : ℝ) :
    (W : Measure C(ℝ, ℝ)).map (reanchor a) = (W : Measure C(ℝ, ℝ)) := by
  have hp : is_two_sided_brownian d m (W.map (reanchor a)) := by
    refine brownian_of_transformed_increments (measurable_reanchor a) ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun f => by simp [reanchor]
    · intro s t hst
      have ht : a + s < a + t := add_lt_add_right hst a
      have he : a + t - (a + s) = t - s := by ring
      have h := hasLaw_increment hW (a + s) (a + t)
      rw [abs_of_pos (sub_pos.mpr ht), he] at h
      simpa only [reanchor, ContinuousMap.coe_mk, sub_sub_sub_cancel_right] using h
    · intro k s t hst hdisj
      have hpair : Pairwise fun i j =>
          Disjoint (Ioo (a + s i) (a + t i)) (Ioo (a + s j) (a + t j)) := by
        intro i j hij
        refine Set.disjoint_left.mpr fun q hqi hqj => ?_
        have hi : q - a ∈ Ioo (s i) (t i) :=
          ⟨lt_sub_iff_add_lt.mpr (by simpa only [add_comm (s i)] using hqi.1),
            sub_lt_iff_lt_add.mpr (by simpa only [add_comm (t i)] using hqi.2)⟩
        have hj : q - a ∈ Ioo (s j) (t j) :=
          ⟨lt_sub_iff_add_lt.mpr (by simpa only [add_comm (s j)] using hqj.1),
            sub_lt_iff_lt_add.mpr (by simpa only [add_comm (t j)] using hqj.2)⟩
        exact Set.disjoint_left.mp (hdisj hij) hi hj
      have h := hW.2.2 k (fun i => a + s i) (fun i => a + t i)
        (fun i => add_lt_add_right (hst i) a) hpair
      simpa only [reanchor, ContinuousMap.coe_mk, sub_sub_sub_cancel_right] using h
  exact congrArg ProbabilityMeasure.toMeasure (eq_of_brownian_laws hp hW)

theorem is_two_sided_brownian_map_addDrift {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) (c : ℝ) :
    is_two_sided_brownian d (m + c) (W.map (addDrift c)) := by
  have he (f : C(ℝ, ℝ)) (s t : ℝ) :
      addDrift c f t - addDrift c f s = (f t - f s) + c * (t - s) := by
    change f t + c * t - (f s + c * s) = _
    ring
  refine brownian_of_transformed_increments (measurable_addDrift c) ?_ ?_ ?_
  · filter_upwards [hW.1] with f hf
    simpa only [addDrift, ContinuousMap.coe_mk, mul_zero, add_zero] using hf
  · intro s t hst
    have h := gaussianReal_add_const (hasLaw_increment hW s t) (c * (t - s))
    rw [abs_of_pos (sub_pos.mpr hst), ← add_mul] at h
    simpa only [he] using h
  · intro k s t hst hdisj
    have h := (hW.2.2 k s t hst hdisj).comp (fun i z => z + c * (t i - s i))
      (fun _ => measurable_id.add_const _)
    change iIndepFun (fun i f => f (t i) - f (s i) + c * (t i - s i))
      (W : Measure C(ℝ, ℝ)) at h
    simpa only [he] using h

theorem hasLaw_time_reverse {d : ℝ≥0} {m : ℝ} {W V : PathLaw}
    (hW : is_two_sided_brownian d m W) (hV : is_two_sided_brownian d (-m) V) :
    HasLaw (fun f : C(ℝ, ℝ) => f.comp ⟨Neg.neg, continuous_neg⟩)
      (V : Measure C(ℝ, ℝ)) (W : Measure C(ℝ, ℝ)) := by
  let T (f : C(ℝ, ℝ)) := f.comp ⟨Neg.neg, continuous_neg⟩
  have hT : Measurable T :=
    ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (-t)
  have hp : is_two_sided_brownian d (-m) (W.map T) := by
    refine brownian_of_transformed_increments hT ?_ ?_ ?_
    · simpa only [T, ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_zero] using hW.1
    · intro s t hst
      have hd : -t - -s = -(t - s) := by ring
      have h := hasLaw_increment hW (-s) (-t)
      rw [hd, abs_neg, abs_of_pos (sub_pos.mpr hst), mul_neg, ← neg_mul] at h
      exact h
    · intro k s t hst hdisj
      have hpair : Pairwise fun i j =>
          Disjoint (Ioo (-t i) (-s i)) (Ioo (-t j) (-s j)) := by
        intro i j hij
        refine Set.disjoint_left.mpr fun q hqi hqj => ?_
        have hi : -q ∈ Ioo (s i) (t i) :=
          ⟨by simpa only [neg_neg] using neg_lt_neg hqi.2,
            by simpa only [neg_neg] using neg_lt_neg hqi.1⟩
        have hj : -q ∈ Ioo (s j) (t j) :=
          ⟨by simpa only [neg_neg] using neg_lt_neg hqj.2,
            by simpa only [neg_neg] using neg_lt_neg hqj.1⟩
        exact Set.disjoint_left.mp (hdisj hij) hi hj
      have h := (hW.2.2 k (fun i => -t i) (fun i => -s i)
        (fun i => neg_lt_neg (hst i)) hpair).comp (fun (_ : Fin k) (z : ℝ) => -z)
        (fun _ => measurable_neg)
      change iIndepFun (fun i f => -(f (-s i) - f (-t i))) (W : Measure C(ℝ, ℝ)) at h
      simpa only [T, ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_sub] using h
  exact ⟨hT.aemeasurable, congrArg ProbabilityMeasure.toMeasure (eq_of_brownian_laws hp hV)⟩

theorem hasLaw_neg {d : ℝ≥0} {m : ℝ} {W V : PathLaw}
    (hW : is_two_sided_brownian d m W) (hV : is_two_sided_brownian d (-m) V) :
    HasLaw (fun f : C(ℝ, ℝ) => -f) (V : Measure C(ℝ, ℝ)) (W : Measure C(ℝ, ℝ)) := by
  have hT : Measurable (fun f : C(ℝ, ℝ) => -f) :=
    ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).neg
  have he (f : C(ℝ, ℝ)) (s t : ℝ) : (-f) t - (-f) s = -(f t - f s) := by
    simp only [ContinuousMap.neg_apply, neg_sub_neg, neg_sub]
  have hp : is_two_sided_brownian d (-m) (W.map (fun f => -f)) := by
    refine brownian_of_transformed_increments hT ?_ ?_ ?_
    · filter_upwards [hW.1] with f hf
      simp only [ContinuousMap.neg_apply, hf, neg_zero]
    · intro s t hst
      have h := gaussianReal_neg (hasLaw_increment hW s t)
      rw [abs_of_pos (sub_pos.mpr hst), ← neg_mul] at h
      simpa only [he, Pi.neg_def] using h
    · intro k s t hst hdisj
      have h := (hW.2.2 k s t hst hdisj).comp (fun (_ : Fin k) (z : ℝ) => -z)
        (fun _ => measurable_neg)
      change iIndepFun (fun i f => -(f (t i) - f (s i))) (W : Measure C(ℝ, ℝ)) at h
      simpa only [he] using h
  exact ⟨hT.aemeasurable, congrArg ProbabilityMeasure.toMeasure (eq_of_brownian_laws hp hV)⟩

end KPZDirectedLandscape.Brownian
