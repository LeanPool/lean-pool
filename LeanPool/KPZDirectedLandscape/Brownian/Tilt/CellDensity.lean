/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import LeanPool.KPZDirectedLandscape.Brownian.Grid.Gaussian
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment
import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Finset.Sort

/-! Gaussian changes of density for individual cells and finite partitions. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private noncomputable def cellWeight (h : ℝ≥0) (m x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (m / 2 * x - m ^ 2 * h / 4))

private theorem measurable_cellWeight (h : ℝ≥0) (m : ℝ) : Measurable (cellWeight h m) := by
  unfold cellWeight
  fun_prop

private theorem gaussian_cell_density (h : ℝ≥0) (m : ℝ) :
    gaussianReal (m * h) (2 * h) = (gaussianReal 0 (2 * h)).withDensity (cellWeight h m) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ h) with he | hp
  · subst h
    simp [cellWeight, gaussianReal_zero_var, dirac_withDensity]
  rw [gaussianReal_two_mul_eq_withDensity _ hp, gaussianReal_two_mul_eq_withDensity 0 hp,
    ← withDensity_mul _ (by fun_prop) (measurable_cellWeight h m)]
  congr 1
  funext x
  simp only [Pi.mul_apply, cellWeight]
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div, ← Real.exp_add]
  congr 3
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

private theorem pi_gaussian_cell_density {ι : Type*} [Fintype ι]
    (h : ι → ℝ≥0) (m : ι → ℝ) :
    Measure.pi (fun i => gaussianReal (m i * h i) (2 * h i)) =
      (Measure.pi (fun i => gaussianReal 0 (2 * h i))).withDensity
        (fun w => ∏ i, cellWeight (h i) (m i) (w i)) := by
  classical
  let μ (i : ι) := gaussianReal 0 (2 * h i)
  let d (i : ι) := cellWeight (h i) (m i)
  have hd (i : ι) : Measurable (d i) := measurable_cellWeight _ _
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  -- Include the rectangle in the integrand so independence is used under the probability law.
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have he (w : ι → ℝ) :
      (univ.pi s).indicator (fun w => ∏ i, d i (w i)) w =
        ∏ i, (s i).indicator (d i) (w i) := by
    by_cases hw : w ∈ univ.pi s
    · rw [indicator_of_mem hw]
      exact Finset.prod_congr rfl fun i _ =>
        (indicator_of_mem (hw i (mem_univ i)) (d i)).symm
    · rw [indicator_of_notMem hw]
      rw [mem_univ_pi, not_forall] at hw
      obtain ⟨i, hi⟩ := hw
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  rw [lintegral_congr he]
  have hi (i : ι) : Measurable ((s i).indicator (d i)) := (hd i).indicator (hs i)
  change (∫⁻ w, ∏ i, (s i).indicator (d i) (w i) ∂Measure.pi μ) = _
  have hind : iIndepFun (fun (i : ι) (w : ι → ℝ) => (s i).indicator (d i) (w i))
      (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) fun i => (hi i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => (hi i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← lintegral_map (hi i) (measurable_pi_apply i), Measure.pi_map_eval,
    lintegral_indicator (hs i), gaussian_cell_density, withDensity_apply _ (hs i)]
  simp [μ, d]

/-- Consecutive increments of a continuous path at the specified times. -/
@[expose] public def tiltIncrements {n : ℕ} (p : Fin (n + 1) → ℝ)
    (f : C(ℝ, ℝ)) (i : Fin n) : ℝ :=
  f (p i.succ) - f (p i.castSucc)

private theorem measurable_tiltIncrements {n : ℕ} (p : Fin (n + 1) → ℝ) :
    Measurable (tiltIncrements p) :=
  Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval (p i.succ)).sub
      (ContinuousMap.measurable_eval (p i.castSucc))

private noncomputable def tiltGap {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) : ℝ≥0 :=
  Real.toNNReal (p i.succ - p i.castSucc)

private theorem coe_tiltGap {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : Monotone p) (i : Fin n) :
    (tiltGap p i : ℝ) = p i.succ - p i.castSucc :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (hp (by exact Nat.le_succ i.val)))

private theorem map_tiltIncrements {W : PathLaw} {m : ℝ} (hW : is_two_sided_brownian 2 m W)
    {n : ℕ} (p : Fin (n + 1) → ℝ) (hp : Monotone p) :
    (W : Measure C(ℝ, ℝ)).map (tiltIncrements p) =
      Measure.pi (fun i => gaussianReal (m * tiltGap p i) (2 * tiltGap p i)) := by
  have hle (i : Fin n) : p i.castSucc ≤ p i.succ := hp (by exact Nat.le_succ i.val)
  have hdisj : Pairwise fun i j : Fin n =>
      Disjoint (Ioo (p i.castSucc) (p i.succ)) (Ioo (p j.castSucc) (p j.succ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : i.succ ≤ j.castSucc := h
      exact Set.disjoint_left.mpr fun x hxi hxj => (hxi.2.trans_le (hp h')).not_gt hxj.1
    · have h' : j.succ ≤ i.castSucc := h
      exact Set.disjoint_left.mpr fun x hxi hxj => (hxj.2.trans_le (hp h')).not_gt hxi.1
  have hind := iIndepFun_increments hW n (fun i => p i.castSucc) (fun i => p i.succ) hle hdisj
  have hm (i : Fin n) : Measurable (fun f => tiltIncrements p f i) :=
    (measurable_pi_apply i).comp (measurable_tiltIncrements p)
  rw [show (W : Measure C(ℝ, ℝ)).map (tiltIncrements p) = _ from
    hind.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  congr 1
  funext i
  have hl := (hasLaw_increment hW (p i.castSucc) (p i.succ)).map_eq
  rw [coe_tiltGap hp i]
  simpa only [abs_of_nonneg (sub_nonneg.mpr (hle i)), tiltGap, tiltIncrements] using hl

private theorem lintegral_tilt_cells {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    {n : ℕ} (p : Fin (n + 1) → ℝ) (hp : Monotone p) (m : Fin n → ℝ)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → Fin n → ℝ}
    (hY : Measurable Y)
    (hl : μ.map Y = Measure.pi (fun i => gaussianReal (m i * tiltGap p i) (2 * tiltGap p i)))
    {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g (Y y) ∂μ) = ∫⁻ f,
      (∏ i, cellWeight (tiltGap p i) (m i) (tiltIncrements p f i)) *
        g (tiltIncrements p f) ∂(W : Measure C(ℝ, ℝ)) := by
  have hw : Measurable (fun w : Fin n → ℝ => ∏ i, cellWeight (tiltGap p i) (m i) (w i)) :=
    Finset.measurable_prod _ fun i _ => (measurable_cellWeight _ _).comp (measurable_pi_apply i)
  have hmap := map_tiltIncrements hW p hp
  simp only [zero_mul] at hmap
  rw [← lintegral_map hg hY, hl, pi_gaussian_cell_density,
    lintegral_withDensity_eq_lintegral_mul _ hw hg, ← hmap,
    lintegral_map (hw.mul hg) (measurable_tiltIncrements p)]
  rfl

private theorem exists_tilt_partition (J : Finset ℝ) (hJ : J.Nonempty) :
    ∃ (n : ℕ) (p : Fin (n + 1) ↪o ℝ), range p = (J : Set ℝ) := by
  have hcard := Finset.card_pos.mpr hJ
  have he : J.card = J.card - 1 + 1 := by omega
  exact ⟨J.card - 1, J.orderEmbOfFin he, J.range_orderEmbOfFin he⟩

private noncomputable def tiltPrefix {n : ℕ} (w : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  ∑ i, if i.val < j.val then w i else 0

private theorem measurable_tiltPrefix {n : ℕ} (j : Fin (n + 1)) :
    Measurable (fun w : Fin n → ℝ => tiltPrefix w j) := by
  unfold tiltPrefix
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

private theorem tiltPrefix_succ {n : ℕ} (w : Fin n → ℝ) (j : Fin n) :
    tiltPrefix w j.succ = tiltPrefix w j.castSucc + w j := by
  classical
  unfold tiltPrefix
  have hsingle : (∑ i : Fin n, if i = j then w i else 0) = w j := by simp
  rw [← hsingle, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ, Fin.val_castSucc]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h : i.val < j.val := hij
    simp [h, Nat.lt_succ_of_lt h, ne_of_lt hij]
  · simp
  · have h : j.val < i.val := hij
    simp [Nat.not_lt.mpr h, Nat.not_lt.mpr h.le, ne_of_gt hij]

private theorem tiltPrefix_sub {n : ℕ} (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    tiltPrefix (fun i => v i.succ - v i.castSucc) j = v j - v 0 := by
  induction j using Fin.induction with
  | zero => simp [tiltPrefix]
  | succ i ih => rw [tiltPrefix_succ, ih]; ring

private theorem tiltPrefix_interval {n : ℕ} (w : Fin n → ℝ) (l r : Fin (n + 1)) (h : l ≤ r) :
    (∑ i : Fin n, if l.val ≤ i.val ∧ i.val < r.val then w i else 0) =
      tiltPrefix w r - tiltPrefix w l := by
  unfold tiltPrefix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h' : l.val ≤ r.val := h
  by_cases hi : i.val < l.val
  · simp [hi, hi.trans_le h', Nat.not_le.mpr hi]
  · simp [hi, Nat.le_of_not_gt hi]

private theorem ofReal_exp_sum_cells {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∏ i, ENNReal.ofReal (Real.exp (g i))) = ENNReal.ofReal (Real.exp (∑ i, g i)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => (Real.exp_pos _).le

private theorem eq_of_tilt_lintegrals {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {μ ν : Measure C(X, ℝ)}
    [IsProbabilityMeasure μ]
    (h : ∀ (k : ℕ) (a : Fin k → X) (g : (Fin k → ℝ) → ℝ≥0∞), Measurable g →
      (∫⁻ f, g (fun i => f (a i)) ∂μ) = ∫⁻ f, g (fun i => f (a i)) ∂ν) :
    μ = ν := by
  have : IsProbabilityMeasure ν := ⟨by
    simpa only [lintegral_const, measure_univ, one_mul] using
      (h 0 Fin.elim0 (fun _ => 1) measurable_const).symm⟩
  let μ' : ProbabilityMeasure C(X, ℝ) := ⟨μ, inferInstance⟩
  let ν' : ProbabilityMeasure C(X, ℝ) := ⟨ν, inferInstance⟩
  suffices μ' = ν' from congrArg ProbabilityMeasure.toMeasure this
  apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
  intro k a
  apply ProbabilityMeasure.toMeasure_injective
  simp only [FieldProbability.toMeasure_fieldMarginal]
  ext1 A hA
  let ev := fun (f : C(X, ℝ)) i => f (a i : X)
  have he : Measurable ev := FieldProbability.measurable_fieldMarginal_eval _
  change μ.map ev A = ν.map ev A
  have hm : Measurable (A.indicator (1 : (Fin k → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map hm he, lintegral_map hm he]
  exact h k (fun i => a i) (A.indicator 1) hm

end KPZDirectedLandscape.Brownian
