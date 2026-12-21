/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

import Mathlib.Data.Fintype.EquivFin

/-! Pinned path laws, oriented increments, and measurable transformations of paths. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

/-- Probability laws on continuous real-line paths with their compact-open Borel structure. -/
abbrev PathLaw := ProbabilityMeasure C(ℝ, ℝ)

/-- Pinned continuous Brownian laws with diffusion `d` and increasing-time drift `m`. -/
@[expose] def is_two_sided_brownian (d : ℝ≥0) (m : ℝ) (W : PathLaw) : Prop :=
  (∀ᵐ f ∂(W : Measure C(ℝ, ℝ)), f 0 = 0) ∧
  (∀ s t : ℝ, s < t →
    (W : Measure C(ℝ, ℝ)).map (fun f => f t - f s) =
      gaussianReal (m * (t - s)) (d * Real.toNNReal (t - s))) ∧
  (∀ (k : ℕ) (s t : Fin k → ℝ), (∀ i, s i < t i) →
    Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) →
    iIndepFun (fun i (f : C(ℝ, ℝ)) => f (t i) - f (s i)) (W : Measure C(ℝ, ℝ)))

/-- The centered diffusion-two specialization. -/
@[expose] def is_two_sided_wiener₂ (W : PathLaw) : Prop :=
  is_two_sided_brownian 2 0 W

private theorem measurable_increment (s t : ℝ) :
    Measurable (fun f : C(ℝ, ℝ) => f t - f s) :=
  (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)

theorem hasLaw_increment {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) (s t : ℝ) :
    HasLaw (fun f : C(ℝ, ℝ) => f t - f s)
      (gaussianReal (m * (t - s)) (d * Real.toNNReal |t - s|)) (W : Measure C(ℝ, ℝ)) := by
  rcases lt_trichotomy s t with h | rfl | h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact ⟨(measurable_increment s t).aemeasurable, hW.2.1 s t h⟩
  · simp only [sub_self, mul_zero, abs_zero, Real.toNNReal_zero, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  · have hl : HasLaw (fun f : C(ℝ, ℝ) => f s - f t)
        (gaussianReal (m * (s - t)) (d * Real.toNNReal (s - t))) (W : Measure C(ℝ, ℝ)) :=
      ⟨(measurable_increment t s).aemeasurable, hW.2.1 t s h⟩
    rw [abs_of_neg (sub_neg.mpr h), neg_sub, ← neg_sub s t, mul_neg]
    simpa only [Pi.neg_def, neg_sub] using gaussianReal_neg hl

theorem iIndepFun_increments {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W)
    (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i ≤ t i)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) :
    iIndepFun (fun i (f : C(ℝ, ℝ)) => f (t i) - f (s i)) (W : Measure C(ℝ, ℝ)) := by
  classical
  let μ : Measure C(ℝ, ℝ) := W
  let X (i : Fin k) (f : C(ℝ, ℝ)) := f (t i) - f (s i)
  let S := Finset.univ.filter fun i => s i < t i
  have hm (i : Fin k) : Measurable (X i) := measurable_increment (s i) (t i)
  have hS (i : Fin k) : i ∈ S ↔ s i < t i := by simp [S]
  let e := (Fintype.equivFin ↥S).symm
  have hind : iIndepFun (fun i : S => X i) μ := by
    apply iIndepFun.of_precomp (g := e) e.surjective
    exact hW.2.2 _ (fun i => s (e i)) (fun i => t (e i))
      (fun i => (hS (e i)).1 (e i).property)
      (fun _ _ hij => hdisj (fun he => hij (e.injective (Subtype.ext he))))
  have hzero (i : Fin k) (hi : i ∉ S) : X i = fun _ => 0 := by
    have he := le_antisymm (hst i) (le_of_not_gt (fun h => hi ((hS i).2 h)))
    simp [X, he]
  change iIndepFun X μ
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (W : Measure C(ℝ, ℝ)))
  have (i : Fin k) : IsProbabilityMeasure (μ.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  symm
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply (.of_eval hm) (.univ_pi hA)]
  by_cases h : ∃ i ∉ S, (0 : ℝ) ∉ A i
  · obtain ⟨i, hi, hAi⟩ := h
    have hempty : (fun f j => X j f) ⁻¹' univ.pi A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro f hf
      exact hAi (by simpa only [hzero i hi] using (Set.mem_univ_pi.mp hf i))
    have hz : μ.map (X i) (A i) = 0 := by
      rw [hzero i hi, Measure.map_apply measurable_const (hA i)]
      simp [hAi]
    rw [hempty, measure_empty, Finset.prod_eq_zero (Finset.mem_univ i) hz]
  · push Not at h
    have he : (fun f j => X j f) ⁻¹' univ.pi A = ⋂ i ∈ S, X i ⁻¹' A i := by
      ext f
      simp only [mem_preimage, mem_univ_pi, mem_iInter]
      exact ⟨fun hf i _ => hf i, fun hf i => by
        by_cases hi : i ∈ S
        · exact hf i hi
        · simpa only [hzero i hi] using h i hi⟩
    rw [he, ← Finset.prod_subset (Finset.subset_univ S)]
    · have he' : (⋂ i ∈ S, X i ⁻¹' A i) = ⋂ i : S, X i ⁻¹' A i := by
        ext f
        simp only [mem_iInter, mem_preimage, Subtype.forall]
      rw [he', ← Finset.prod_coe_sort]
      simp_rw [Measure.map_apply (hm _) (hA _)]
      simpa only [Finset.mem_univ, iInter_true] using
        hind.measure_inter_preimage_eq_mul Finset.univ (fun i _ => hA i)
    · intro i _ hi
      rw [hzero i hi, Measure.map_apply measurable_const (hA i)]
      simp [h i hi]

/-- Translate time and pin the translated path at zero. -/
@[expose] def reanchor (a : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => f (a + t) - f a,
    (f.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

theorem measurable_reanchor (a : ℝ) : Measurable (reanchor a) :=
  ContinuousMap.measurable_iff_eval.2 fun t => measurable_increment a (a + t)

/-- Translate the path by a linear function of signed time. -/
@[expose] def addDrift (m : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => f t + m * t, f.continuous.add (continuous_const.mul continuous_id)⟩

theorem measurable_addDrift (m : ℝ) : Measurable (addDrift m) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (ContinuousMap.measurable_eval t).add measurable_const

end KPZDirectedLandscape.Brownian
