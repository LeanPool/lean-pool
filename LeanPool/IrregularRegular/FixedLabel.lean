/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.LabelMeasure
public import LeanPool.IrregularRegular.BinomialIntegral
import Mathlib.Tactic

/-! Elementary interval probabilities used when conditioning on the label of a vertex. -/

public section

open MeasureTheory
open scoped ENNReal

namespace IrregularRegular

/-- For a fixed center label `x` in the unit interval, a uniform neighbor passes
its threshold test with probability `x`. -/
theorem uniform_threshold_hit (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnit {y | 1 ≤ x + y} = ENNReal.ofReal x := by
  have he : {y : ℝ | 1 ≤ x + y} = Set.Ici (1 - x) := by
    ext y
    change (1 ≤ x + y) ↔ (1 - x ≤ y)
    constructor <;> intro h <;> linarith
  have hI : Set.Ici (1 - x) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 - x) 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [hx.2, h.1], h.2⟩⟩
  rw [he, uniformUnit, Measure.restrict_apply measurableSet_Ici, hI, Real.volume_Icc]
  congr 1
  ring

/-- For the same fixed label, the threshold miss probability is `1-x`. -/
theorem uniform_threshold_miss (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnit {y | x + y < 1} = ENNReal.ofReal (1 - x) := by
  have he : {y : ℝ | x + y < 1} = Set.Iio (1 - x) := by
    ext y
    change (x + y < 1) ↔ (y < 1 - x)
    constructor <;> intro h <;> linarith
  have hI : Set.Iio (1 - x) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (1 - x) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith [hx.1, h.2]⟩⟩
  rw [he, uniformUnit, Measure.restrict_apply measurableSet_Iio, hI, Real.volume_Ico, sub_zero]

/-- With a center label fixed, every prescribed hit pattern on a finite set of
independent uniform labels has the product probability shown here. -/
theorem threshold_pattern_prob {ι : Type*} [Fintype ι] (S : Finset ι) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (labelMeasure ι) {z | ∀ j, (1 ≤ x + z j ↔ j ∈ S)} =
      (ENNReal.ofReal x) ^ S.card * (ENNReal.ofReal (1 - x)) ^ (Fintype.card ι - S.card) := by
  classical
  let A (j : ι) : Set ℝ := if j ∈ S then {y | 1 ≤ x + y} else {y | x + y < 1}
  have h : {z : ι → ℝ | ∀ j, (1 ≤ x + z j ↔ j ∈ S)} = Set.pi Set.univ A := by
    ext z
    simp only [Set.mem_ofPred, Set.mem_pi, Set.mem_univ, true_implies]
    apply forall_congr'
    intro j
    by_cases hj : j ∈ S <;> simp [A, hj, not_le]
  rw [h, labelMeasure, Measure.pi_pi]
  have hA (j : ι) : uniformUnit (A j) =
      if j ∈ S then ENNReal.ofReal x else ENNReal.ofReal (1 - x) := by
    by_cases hj : j ∈ S
    · simp only [A, ite_eq_left hj, uniform_threshold_hit x hx]
    · simp only [A, ite_eq_right hj, uniform_threshold_miss x hx]
  simp_rw [hA]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset]

/-- For a fixed center label the number of neighbor hits is binomial. -/
theorem fixed_label_binomial {ι : Type*} [Fintype ι] (k : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (labelMeasure ι) {z | (Finset.univ.filter fun j => 1 ≤ x + z j).card = k} =
      ENNReal.ofReal ((Fintype.card ι).choose k * (x ^ k * (1 - x) ^ (Fintype.card ι - k))) := by
  classical
  let T := (Finset.univ : Finset ι).powersetCard k
  let A (S : Finset ι) : Set (ι → ℝ) := {z | ∀ j, (1 ≤ x + z j ↔ j ∈ S)}
  have hAE (S : Finset ι) (z : ι → ℝ) : z ∈ A S ↔
      (Finset.univ.filter fun j => 1 ≤ x + z j) = S := by
    change (∀ j, (1 ≤ x + z j ↔ j ∈ S)) ↔ _
    rw [Finset.ext_iff]
    simp
  have hcover : {z : ι → ℝ | (Finset.univ.filter fun j => 1 ≤ x + z j).card = k} =
      ⋃ S ∈ T, A S := by
    ext z
    rw [Set.mem_iUnion₂]
    constructor
    · intro hz
      refine ⟨Finset.univ.filter (fun j => 1 ≤ x + z j), ?_, (hAE _ _).2 rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hz⟩
    · rintro ⟨S, hS, hz⟩
      have h := (Finset.mem_powersetCard.mp hS).2
      change (Finset.univ.filter fun j => 1 ≤ x + z j).card = k
      rw [(hAE _ _).1 hz, h]
  have hmeas (S : Finset ι) : MeasurableSet (A S) := by
    have he : A S = ⋂ j : ι, {z : ι → ℝ | 1 ≤ x + z j ↔ j ∈ S} := by
      ext z
      simp [A]
    rw [he]
    apply MeasurableSet.iInter
    intro j
    have hhit : MeasurableSet {z : ι → ℝ | 1 ≤ x + z j} :=
      measurableSet_le measurable_const (measurable_const.add (measurable_pi_apply j))
    by_cases hj : j ∈ S
    · simpa only [hj, iff_true] using hhit
    · have hset : {z : ι → ℝ | 1 ≤ x + z j ↔ j ∈ S} = {z : ι → ℝ | 1 ≤ x + z j}ᶜ := by
        ext z
        simp [hj]
      rw [hset]
      exact hhit.compl
  have hdis : (↑T : Set (Finset ι)).PairwiseDisjoint A := by
    intro S _ U _ hSU
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact hSU (((hAE _ _).1 hz).symm.trans ((hAE _ _).1 hw))
  rw [hcover, measure_biUnion_finset hdis (fun S _ => hmeas S)]
  have hval : ∀ S ∈ T, (labelMeasure ι) (A S) =
      ENNReal.ofReal (x ^ k * (1 - x) ^ (Fintype.card ι - k)) := by
    intro S hS
    rw [show (labelMeasure ι) (A S) = _ from threshold_pattern_prob S x hx,
      (Finset.mem_powersetCard.mp hS).2, ENNReal.ofReal_mul (pow_nonneg hx.1 _),
      ENNReal.ofReal_pow hx.1, ENNReal.ofReal_pow (sub_nonneg.mpr hx.2)]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ]
  conv_rhs => rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- On the product with a separate uniform center label, the number of hits is
exactly uniform on `0,…,card ι`. This is the probability computation in (28). -/
theorem uniform_hit_count {ι : Type*} [Fintype ι] (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (uniformUnit.prod (labelMeasure ι))
        {p : ℝ × (ι → ℝ) | (Finset.univ.filter fun j => 1 ≤ p.1 + p.2 j).card = k} =
      ENNReal.ofReal (1 / ((Fintype.card ι : ℝ) + 1)) := by
  classical
  let B (p : ℝ × (ι → ℝ)) : ℕ := (Finset.univ.filter fun j => 1 ≤ p.1 + p.2 j).card
  have hBm : Measurable B := by
    unfold B
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.measurable_fun_sum _
    intro j _
    have h : MeasurableSet {p : ℝ × (ι → ℝ) | 1 ≤ p.1 + p.2 j} :=
      measurableSet_le measurable_const (measurable_fst.add ((measurable_pi_apply j).comp
        measurable_snd))
    have hm := (measurable_const : Measurable (fun _ : ℝ × (ι → ℝ) => (1 : ℕ))).indicator h
    convert hm using 1
    funext p
    simp only [Set.indicator, Set.mem_ofPred]
  have hE : MeasurableSet {p : ℝ × (ι → ℝ) | B p = k} :=
    hBm (measurableSet_singleton k)
  let g (x : ℝ) : ℝ := (Fintype.card ι).choose k *
    (x ^ k * (1 - x) ^ (Fintype.card ι - k))
  change (uniformUnit.prod (labelMeasure ι)) {p | B p = k} = _
  rw [Measure.prod_apply hE]
  have hFiber : (fun x : ℝ => (labelMeasure ι) (Prod.mk x ⁻¹' {p | B p = k})) =ᵐ[uniformUnit]
      fun x => ENNReal.ofReal (g x) := by
    filter_upwards [show ∀ᵐ x ∂uniformUnit, x ∈ Set.Icc (0 : ℝ) 1 from ae_restrict_mem
      measurableSet_Icc]
      with x hx
    exact fixed_label_binomial k x hx
  rw [lintegral_congr_ae hFiber]
  have hg : Continuous g := by unfold g; fun_prop
  have hgi : Integrable g uniformUnit :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hgn : 0 ≤ᵐ[uniformUnit] g := by
    filter_upwards [show ∀ᵐ x ∂uniformUnit, x ∈ Set.Icc (0 : ℝ) 1 from ae_restrict_mem
      measurableSet_Icc]
      with x hx
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr
      hx.2) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hgn]
  congr 1
  change (∫ x in Set.Icc (0 : ℝ) 1, g x) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact integrated_binomial_mass (Fintype.card ι) k hk

end IrregularRegular
