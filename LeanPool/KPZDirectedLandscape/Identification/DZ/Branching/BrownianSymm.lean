/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment

import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.Halves

/-!
# Affine symmetries and two-sided resampling of Brownian paths

Used in Dauvergne–Zhang (arXiv:2412.13032) §4 to pass to increments around a grid point:
* `map_branchAffine_brownianLaw`: `x ↦ c (f(z + k x) - f(z))` with `c² |k| = 1` sends Brownian
  motion with drift `a` to Brownian motion with drift `c k a` (recentring, reflection, negation
  and Brownian scaling are all instances);
* `map_branchJoin_brownianLaw`: gluing the left half of one path to the right half of an
  independent copy gives the same Brownian law, i.e. the two halves are independent.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape.Brownian

/-- The path `x ↦ c (f(z + k x) - f(z))`. -/
@[expose] noncomputable def branchAffine (c k z : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => c * (f (z + k * x) - f z), by fun_prop⟩

theorem branchAffine_apply (c k z : ℝ) (f : C(ℝ, ℝ)) (x : ℝ) :
    branchAffine c k z f x = c * (f (z + k * x) - f z) := rfl

theorem measurable_branchAffine (c k z : ℝ) : Measurable (branchAffine c k z) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval (z + k * x)).sub (ContinuousMap.measurable_eval z)).const_mul c

/-- **Affine symmetries of two-sided Brownian motion.** -/
theorem map_branchAffine_brownianLaw (v : ℝ≥0) (a : ℝ) {c k : ℝ} (z : ℝ) (h : c ^ 2 * |k| = 1) :
    (brownianLaw v a : Measure C(ℝ, ℝ)).map (branchAffine c k z) = brownianLaw v (c * k * a) := by
  have hk : k ≠ 0 := by rintro rfl; simp at h
  have hm := measurable_branchAffine c k z
  obtain ⟨-, h1, h2⟩ := is_two_sided_brownian_brownianLaw v a
  have hmi (s t : ℝ) : Measurable fun f : C(ℝ, ℝ) => f t - f s :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  -- Orient each increment: `lo`, `hi` are the endpoints and `e` the signed factor.
  obtain ⟨e, lo, hi, he, hlt, hincr, hmem⟩ : ∃ (e : ℝ) (lo hi : ℝ → ℝ → ℝ),
      (e ^ 2 * |k| = 1 ∧ e * |k| = c * k) ∧
      (∀ s t, s < t → hi s t - lo s t = |k| * (t - s)) ∧
      (∀ s t f, branchAffine c k z f t - branchAffine c k z f s = e * (f (hi s t) - f (lo s t))) ∧
      ∀ s t x, x ∈ Ioo (lo s t) (hi s t) → (x - z) / k ∈ Ioo s t := by
    rcases lt_or_gt_of_ne hk with hk0 | hk0
    · refine ⟨-c, fun _ t => z + k * t, fun s _ => z + k * s, ⟨by rw [neg_sq]; exact h, ?_⟩,
        fun s t _ => ?_, fun s t f => ?_, fun s t x hx => ?_⟩
      · rw [abs_of_neg hk0]; ring
      · rw [abs_of_neg hk0]; ring
      · simp only [branchAffine_apply]; ring
      · exact ⟨by rw [lt_div_iff_of_neg hk0]; linarith [hx.2],
          by rw [div_lt_iff_of_neg hk0]; linarith [hx.1]⟩
    · refine ⟨c, fun s _ => z + k * s, fun _ t => z + k * t, ⟨h, ?_⟩,
        fun s t _ => ?_, fun s t f => ?_, fun s t x hx => ?_⟩
      · rw [abs_of_pos hk0]
      · rw [abs_of_pos hk0]; ring
      · simp only [branchAffine_apply]; ring
      · exact ⟨by rw [lt_div_iff₀ hk0]; linarith [hx.1],
          by rw [div_lt_iff₀ hk0]; linarith [hx.2]⟩
  have hkpos : 0 < |k| := abs_pos.2 hk
  have hlo : ∀ s t, s < t → lo s t < hi s t := fun s t hst => by
    have := hlt s t hst
    have := mul_pos hkpos (sub_pos.2 hst)
    linarith
  have key : is_two_sided_brownian v (c * k * a) ((brownianLaw v a).map (branchAffine c k z)) := by
    refine ⟨?_, fun s t hst => ?_, fun n s t hst hdis => ?_⟩
    · rw [ProbabilityMeasure.toMeasure_map]
      refine (ae_map_iff hm.aemeasurable
        (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).2
        (Filter.Eventually.of_forall fun f => ?_)
      simp [branchAffine_apply]
    · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (hmi s t) hm]
      have hcomp : (fun f : C(ℝ, ℝ) => f t - f s) ∘ branchAffine c k z =
          (fun x => e * x) ∘ fun f : C(ℝ, ℝ) => f (hi s t) - f (lo s t) :=
        funext fun f => hincr s t f
      rw [hcomp, ← Measure.map_map (measurable_const_mul e) (hmi _ _), h1 _ _ (hlo s t hst),
        gaussianReal_map_const_mul, hlt s t hst]
      congr 1
      · rw [← he.2]; ring
      · ext
        have h0 : 0 ≤ t - s := (sub_pos.2 hst).le
        push_cast
        rw [Real.coe_toNNReal _ (mul_nonneg hkpos.le h0), Real.coe_toNNReal _ h0]
        change e ^ 2 * ((v : ℝ) * (|k| * (t - s))) = _
        linear_combination (v : ℝ) * (t - s) * he.1
    · have hdis' : Pairwise fun i j => Disjoint (Ioo (lo (s i) (t i)) (hi (s i) (t i)))
          (Ioo (lo (s j) (t j)) (hi (s j) (t j))) := fun i j hij =>
        Set.disjoint_left.2 fun _ hx hx' =>
          Set.disjoint_left.1 (hdis hij) (hmem _ _ _ hx) (hmem _ _ _ hx')
      have h3 := (h2 n _ _ (fun i => hlo (s i) (t i) (hst i)) hdis').comp (fun _ x => e * x)
        fun _ => measurable_const_mul e
      rw [ProbabilityMeasure.toMeasure_map,
        iIndepFun_iff_map_fun_eq_pi_map fun i => (hmi (s i) (t i)).aemeasurable,
        Measure.map_map (measurable_pi_iff.2 fun i => hmi (s i) (t i)) hm]
      have h4 := (iIndepFun_iff_map_fun_eq_pi_map fun i =>
        ((measurable_const_mul e).comp (hmi (lo (s i) (t i)) (hi (s i) (t i)))).aemeasurable).1 h3
      have e1 : (fun (f : C(ℝ, ℝ)) (i : Fin n) => f (t i) - f (s i)) ∘ branchAffine c k z =
          fun f i => ((fun x => e * x) ∘
            fun f : C(ℝ, ℝ) => f (hi (s i) (t i)) - f (lo (s i) (t i))) f := by
        funext f i; exact hincr _ _ f
      rw [e1]
      refine h4.trans ?_
      congr 1
      funext i
      rw [Measure.map_map (hmi (s i) (t i)) hm]
      exact congrArg (fun g : C(ℝ, ℝ) → ℝ => (brownianLaw v a : Measure C(ℝ, ℝ)).map g)
        (funext fun f => (hincr (s i) (t i) f).symm)
  rw [← ProbabilityMeasure.toMeasure_map, eq_brownianLaw_of_is_two_sided_brownian key]

/-- The increments of a path around `z`. -/
@[expose] noncomputable def branchCenter (z : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => f (z + x) - f z, by fun_prop⟩

theorem branchCenter_apply (z : ℝ) (f : C(ℝ, ℝ)) (x : ℝ) :
    branchCenter z f x = f (z + x) - f z := rfl

theorem measurable_branchCenter (z : ℝ) : Measurable (branchCenter z) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval (z + x)).sub (ContinuousMap.measurable_eval z)

theorem map_branchCenter_brownianLaw (v : ℝ≥0) (a z : ℝ) :
    (brownianLaw v a : Measure C(ℝ, ℝ)).map (branchCenter z) = brownianLaw v a := by
  have e : branchCenter z = branchAffine 1 1 z := by
    funext f; ext x; simp [branchCenter_apply, branchAffine_apply]
  rw [e, map_branchAffine_brownianLaw v a z (by simp)]
  simp

/-- The path following `f` on the left half-line and `g` on the right half-line. -/
@[expose] noncomputable def branchJoin (p : C(ℝ, ℝ) × C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => p.1 (min x 0) + p.2 (max x 0), by fun_prop⟩

theorem branchJoin_apply (p : C(ℝ, ℝ) × C(ℝ, ℝ)) (x : ℝ) :
    branchJoin p x = p.1 (min x 0) + p.2 (max x 0) := rfl

theorem measurable_branchJoin : Measurable branchJoin :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval (min x 0)).comp measurable_fst).add
      ((ContinuousMap.measurable_eval (max x 0)).comp measurable_snd)

open KPZIdentification.DZ.Brownian in
/-- **Two-sided resampling.** The two halves of a Brownian path may be taken from independent
copies. -/
theorem map_branchJoin_brownianLaw {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    ((brownianLaw v a : Measure C(ℝ, ℝ)).prod (brownianLaw v a)).map branchJoin =
      brownianLaw v a := by
  set W : Measure C(ℝ, ℝ) := (brownianLaw v a : Measure C(ℝ, ℝ))
  let R : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → C(ℝ, ℝ) := fun q =>
    ⟨fun x => a * x + Real.sqrt v * (q.1 x.toNNReal + q.2 (-x).toNNReal), by fun_prop⟩
  have hR : Measurable R := ContinuousMap.measurable_iff_eval.mpr fun x =>
    measurable_const.add ((((ContinuousMap.measurable_eval _).comp measurable_fst).add
      ((ContinuousMap.measurable_eval _).comp measurable_snd)).const_mul _)
  have hp := measurable_posHalf v a
  have hn := measurable_negHalf v a
  have hid (p : C(ℝ, ℝ) × C(ℝ, ℝ)) : branchJoin p = R (posHalf v a p.2, negHalf v a p.1) := by
    ext x
    have h1 := eq_posHalf hv a p.2 x.toNNReal
    have h2 := eq_negHalf hv a p.1 (-x).toNNReal
    rw [Real.coe_toNNReal'] at h1 h2
    have e1 : -max (-x) 0 = min x 0 := by rw [← min_neg_neg, neg_neg, neg_zero]
    have e2 : min x 0 + max x 0 = x := by rw [min_add_max, add_zero]
    rw [e1] at h2
    change p.1 (min x 0) + p.2 (max x 0) = a * x + Real.sqrt v * (_ + _)
    have e3 : max (-x) 0 = -min x 0 := by rw [← e1, neg_neg]
    rw [h1, h2, e3]
    linear_combination a * e2
  have hprod : (W.prod W).map (fun p => (posHalf v a p.2, negHalf v a p.1)) =
      (W.map (posHalf v a)).prod (W.map (negHalf v a)) := by
    rw [Measure.map_prod_map _ _ hp hn, ← Measure.prod_swap (μ := W) (ν := W),
      Measure.map_map (hp.prodMap hn) measurable_swap, Measure.prod_swap]
    rfl
  have hdiag : W.map (fun f => (posHalf v a f, negHalf v a f)) =
      (W.map (posHalf v a)).prod (W.map (negHalf v a)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hn.aemeasurable).1
      (indepFun_posHalf_negHalf hv a)
  calc (W.prod W).map branchJoin
      = ((W.prod W).map (fun p => (posHalf v a p.2, negHalf v a p.1))).map R := by
        have hm2 : Measurable fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => (posHalf v a p.2, negHalf v a p.1) :=
          (hp.comp measurable_snd).prodMk (hn.comp measurable_fst)
        rw [Measure.map_map hR hm2]
        exact congrArg (fun g => (W.prod W).map g) (funext hid)
    _ = (W.map (fun f => (posHalf v a f, negHalf v a f))).map R := by rw [hprod, hdiag]
    _ = W.map (fun f => branchJoin (f, f)) := by
        rw [Measure.map_map hR (hp.prodMk hn)]
        exact congrArg (fun g => W.map g) (funext fun f => (hid (f, f)).symm)
    _ = W.map id := by
        refine Measure.map_congr ?_
        filter_upwards [(is_two_sided_brownian_brownianLaw v a).1] with f hf
        ext x
        rw [branchJoin_apply]
        rcases le_total x 0 with h | h
        · simp [min_eq_left h, max_eq_right h, hf]
        · simp [min_eq_right h, max_eq_left h, hf]
    _ = W := Measure.map_id

end KPZIdentification.DZ.Branching

end
