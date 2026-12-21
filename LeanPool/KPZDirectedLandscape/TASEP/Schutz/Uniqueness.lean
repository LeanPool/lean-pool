/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Generator.Forward
import LeanPool.KPZDirectedLandscape.TASEP.Initial.Zero2
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass
import LeanPool.KPZDirectedLandscape.TASEP.Master.Master
import LeanPool.KPZDirectedLandscape.TASEP.Master.Master2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Agreement of all incoming masses reduces the two forward equations at a
target configuration to a scalar homogeneous equation for their difference. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem schutz_homogeneous_eq_zero {f : ℝ → ℝ} (rate : ℝ)
    (hc : Continuous f) (hzero : f 0 = 0)
    (hd : ∀ s > 0, HasDerivAt f (-rate * f s) s) {t : ℝ} (ht : 0 ≤ t) :
    f t = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · exact hzero
  let g (s : ℝ) := Real.exp (rate * s) * f s
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
  have hgd (s : ℝ) (hs : 0 < s) : HasDerivAt g 0 s := by
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (rate * u))
        (Real.exp (rate * s) * rate) s := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul rate).exp
    convert hexp.mul (hd s hs) using 1
    ring
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope g ht hgc.continuousOn
    (fun s hs => (hgd s hs.1).differentiableAt.differentiableWithinAt)
  rw [(hgd s hs.1).deriv] at hslope
  have hdiff := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht.ne')
  have hgzero : g 0 = 0 := by simp only [g, hzero, mul_zero]
  have hgt : g t = 0 :=
    (sub_eq_zero.mp hdiff).trans hgzero
  exact (mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _)

open Classical in
private theorem schutz_forwardRates_sub {N : ℕ} (p q : Config N → ℝ)
    (x : Config N) (hin : ∀ i, attemptLeft x i ≠ x → p (attemptLeft x i) = q (attemptLeft x i)) :
    forwardRates p x - forwardRates q x =
      -(∑ i : Fin N, if attempt x i = x then (0 : ℝ) else 1) * (p x - q x) := by
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  unfold forwardRates
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hincoming : (if attemptLeft x i = x then 0 else p (attemptLeft x i)) =
      (if attemptLeft x i = x then 0 else q (attemptLeft x i)) := by
    split_ifs with h
    · rfl
    · exact hin i h
  rw [hincoming]
  by_cases h : attempt x i = x
  · simp only [h, ite_true, sub_zero, sub_self, zero_mul, neg_zero]
  · simp only [h, ite_false, one_mul]
    ring

open Classical in
theorem schutz_eq_of_predecessor_eq {N : ℕ} (y x : Config N)
    (hin : ∀ (i : Fin N), attemptLeft x i ≠ x → ∀ t : ℝ≥0,
      (law t y).real {attemptLeft x i} = schutzDet t y (attemptLeft x i).val)
    (t : ℝ≥0) : (law t y).real {x} = schutzDet t y x.val := by
  let f (s : ℝ) := (law s.toNNReal y).real {x} - schutzDet s.toNNReal y x.val
  let rate := ∑ i : Fin N, if attempt x i = x then (0 : ℝ) else 1
  have hc : Continuous f :=
    ((continuous_law_real_apply y {x}).sub (continuous_schutzDet y x.val)).comp
      continuous_real_toNNReal
  have hzero : f 0 = 0 := by
    have hdelta : (law 0 y).real {x} = if x = y then 1 else 0 := by
      rw [law_zero, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x)]
      by_cases h : x = y <;> simp [h]
    simp only [f, Real.toNNReal_zero, schutzDet_zero, hdelta, sub_self]
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f (-rate * f s) s := by
    have h := (hasDerivAt_law_forward y x hs).sub (hasDerivAt_schutzDet_forward y x hs)
    rw [schutz_forwardRates_sub _ _ x (fun i hi => hin i hi s.toNNReal)] at h
    exact h
  have ht := schutz_homogeneous_eq_zero rate hc hzero hd (NNReal.coe_nonneg t)
  simpa only [f, Real.toNNReal_coe, sub_eq_zero] using ht

end KPZDirectedLandscape.TASEP
