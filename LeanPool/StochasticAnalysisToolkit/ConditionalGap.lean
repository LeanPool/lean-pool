/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# What a conditional expectation costs, exactly

Let `μ` be a measure on `(α, m₀)`, σ-finite on a sub-σ-field `m`. Let `J ≥ 0` and its
conditional expectation `K = μ⁻[J | m]` be almost everywhere finite. For
`h(x) = x log x + 1 - x` (`klFun`),

`∫ h(J) dμ = ∫ h(K) dμ + ∫ K h(J / K) dμ` (`lintegral_klFun_eq_add_klGap`).

This is Jensen's inequality with its defect. The defect vanishes only when `J = K` almost
everywhere (`lintegral_klGap_eq_zero_iff`). The measure `μ` may be infinite, and so may both sides.

Where `K > 0`, the defect `K h(J / K) = J log (J / K) + K - J` is the Bregman divergence
of `x log x`. Where `K = 0`, conditional expectation forces `J = 0` almost everywhere,
and `klGap` takes the value zero there. For squares in place of `h`, the same identity
for a finite measure is Tau Ceti's
`TauCeti.MeasureTheory.lintegral_eNorm_sub_sq_eq_add_condExp`.
This toolkit's `MarkedPointProcessEntropyRate` gives the entropy identity for finite measures
and finite entropy, and the zero-defect criterion for matched weighted integrals. Here the
identity uses conditional expectation directly, allows infinite entropy, and only requires
σ-finiteness on the conditioning σ-field.

## References

* A. Banerjee, X. Guo and H. Wang, *On the optimality of conditional expectation as a Bregman
  predictor*, IEEE Trans. Inform. Theory 51 (2005), 2664–2669, doi:10.1109/TIT.2005.850145 (for
  probability measures and general Bregman divergences).
-/

@[expose] public section

open Set Filter Real InformationTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-- The defect of Jensen's inequality for `h(x) = x log x + 1 - x`. For finite `j` and
finite positive `k` it is `k h(j / k) = j log (j / k) + k - j`. This definition uses
`toReal` and returns zero when `k = 0`. -/
noncomputable def klGap (j k : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (k.toReal * klFun (j.toReal / k.toReal))

theorem measurable_klGap {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => klGap (f x) (g x) :=
  (hg.ennreal_toReal.mul
    (measurable_klFun.comp (hf.ennreal_toReal.div hg.ennreal_toReal))).ennreal_ofReal

@[simp]
theorem klGap_self (j : ℝ≥0∞) : klGap j j = 0 := by
  rcases eq_or_ne j.toReal 0 with h | h
  · simp [klGap, h]
  · rw [klGap, div_self h, klFun_one, mul_zero, ENNReal.ofReal_zero]

theorem klGap_eq_zero_iff {j k : ℝ≥0∞} (hj : j ≠ ∞) (hk : k ≠ ∞) (hk0 : k ≠ 0) :
    klGap j k = 0 ↔ j = k := by
  refine ⟨fun h => ?_, fun h => by rw [h, klGap_self]⟩
  have hk' : 0 < k.toReal := ENNReal.toReal_pos hk0 hk
  have h1 : klFun (j.toReal / k.toReal) = 0 := by
    have h2 := ENNReal.ofReal_eq_zero.1 h
    have h3 : 0 ≤ klFun (j.toReal / k.toReal) :=
      klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hk'.le)
    nlinarith
  rw [klFun_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg hk'.le), div_eq_one_iff_eq hk'.ne'] at h1
  exact (ENNReal.toReal_eq_toReal_iff' hj hk).1 h1

/-- The identity behind the theorem, with nonnegative terms only: `c` bounds `|log k|`. -/
private theorem klFun_add_eq {j k : ℝ≥0∞} (hj : j ≠ ∞) (hk : k ≠ ∞) (hk0 : k ≠ 0) {c : ℝ}
    (hc : 0 ≤ c) (hck : 0 ≤ c + log k.toReal) :
    ENNReal.ofReal (klFun j.toReal) +
        (ENNReal.ofReal c * j + ENNReal.ofReal (c + log k.toReal) * k) =
      ENNReal.ofReal (klFun k.toReal) + klGap j k +
        (ENNReal.ofReal (c + log k.toReal) * j + ENNReal.ofReal c * k) := by
  lift j to ℝ≥0 using hj
  lift k to ℝ≥0 using hk
  have hk' : (0 : ℝ) < k := by
    simpa [pos_iff_ne_zero] using hk0
  have hj0 : (0 : ℝ) ≤ j := j.coe_nonneg
  have e : ∀ (a : ℝ) (b : ℝ≥0), 0 ≤ a → ENNReal.ofReal a * b = ENNReal.ofReal (a * b) :=
    fun a b ha => by rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_coe_nnreal]
  simp only [ENNReal.coe_toReal, klGap] at hck ⊢
  have h0 : 0 ≤ (k : ℝ) * klFun (j / k) := mul_nonneg hk'.le (klFun_nonneg (by positivity))
  have h1 : 0 ≤ klFun (j : ℝ) := klFun_nonneg hj0
  have h2 : 0 ≤ klFun (k : ℝ) := klFun_nonneg hk'.le
  rw [e _ _ hc, e _ _ hck, e _ _ hck, e _ _ hc,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add h1 (by positivity), ← ENNReal.ofReal_add h2 h0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rcases hj0.eq_or_lt with h | h
  · rw [← h]
    simp only [klFun]
    simp
    ring
  · simp only [klFun]
    rw [log_div h.ne' hk'.ne']
    field_simp
    ring

variable {α : Type*} {m m₀ : MeasurableSpace α} {μ : Measure[m₀] α}

/-- **Jensen's inequality for `h(x) = x log x + 1 - x`, with its defect.** -/
theorem lintegral_klFun_eq_add_klGap (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {J : α → ℝ≥0∞}
    (hJ : Measurable[m₀] J) (hJt : ∀ᵐ x ∂μ, J x ≠ ∞) (hKt : ∀ᵐ x ∂μ, μ⁻[J | m] x ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal (klFun (J x).toReal) ∂μ =
      ∫⁻ x, ENNReal.ofReal (klFun (μ⁻[J | m] x).toReal) ∂μ +
        ∫⁻ x, klGap (J x) (μ⁻[J | m] x) ∂μ := by
  set K := μ⁻[J | m] with hK
  have hKm : Measurable[m] K := measurable_condLExp _ _ _
  have hKm' : Measurable[m₀] K := measurable_condLExp' _ _ _
  have hfm : ∀ {f : α → ℝ≥0∞}, Measurable[m₀] f →
      Measurable[m₀] fun x => ENNReal.ofReal (klFun (f x).toReal) := fun hf =>
    (measurable_klFun.comp hf.ennreal_toReal).ennreal_ofReal
  have hgm : Measurable[m₀] fun x => klGap (J x) (K x) := measurable_klGap hJ hKm'
  -- the sets on which everything is finite
  set A : ℕ → Set α := fun n => spanningSets (μ.trim hm) n ∩
    {x | ENNReal.ofReal (exp (-n)) ≤ K x ∧ K x ≤ ENNReal.ofReal (exp n)} with hA
  have hAm : ∀ n, MeasurableSet[m] (A n) := fun n =>
    (measurableSet_spanningSets _ n).inter
      ((measurableSet_le measurable_const hKm).inter (measurableSet_le hKm measurable_const))
  have hAmono : Monotone A := fun i j hij x hx => by
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact ⟨monotone_spanningSets _ hij hx.1,
      (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg h))).trans hx.2.1,
      hx.2.2.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 h))⟩
  have hAU : ⋃ n, A n = {x | K x ≠ 0 ∧ K x ≠ ∞} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, -, h1, h2⟩
      exact ⟨((ENNReal.ofReal_pos.2 (exp_pos _)).trans_le h1).ne',
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2⟩
    · rintro ⟨h0, h1⟩
      have hp := ENNReal.toReal_pos h0 h1
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_spanningSets (μ.trim hm)).symm ▸ mem_univ x)
      obtain ⟨l, hl⟩ := exists_nat_ge |log (K x).toReal|
      have hl' : |log (K x).toReal| ≤ ((max k l : ℕ) : ℝ) :=
        hl.trans (by exact_mod_cast le_max_right k l)
      obtain ⟨h2, h3⟩ := abs_le.1 hl'
      refine ⟨max k l, monotone_spanningSets _ (le_max_left k l) hk, ?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal h1]
        exact ENNReal.ofReal_le_ofReal ((le_log_iff_exp_le hp).1 h2)
      · rw [← ENNReal.ofReal_toReal h1]
        exact ENNReal.ofReal_le_ofReal ((log_le_iff_le_exp hp).1 h3)
  have hKA : ∀ n, ∫⁻ x in A n, K x ∂μ ≠ ∞ := fun n => by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (exp n) * μ (A n)) ?_ ?_
    · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top (measure_spanningSets_lt_top (μ.trim hm) n).ne ?_)
      rw [← trim_measurableSet_eq hm (hAm n)]
      exact measure_mono inter_subset_left
    · rw [← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun x hx => hx.2.2
  -- the identity on these sets
  have key : ∀ n : ℕ, ∫⁻ x in A n, ENNReal.ofReal (klFun (J x).toReal) ∂μ =
      ∫⁻ x in A n, ENNReal.ofReal (klFun (K x).toReal) ∂μ + ∫⁻ x in A n, klGap (J x) (K x) ∂μ := by
    intro n
    have hAn := hm _ (hAm n)
    set a : α → ℝ≥0∞ := fun x => ENNReal.ofReal (n + log (K x).toReal) with ha
    have ham : Measurable[m] a := (hKm.ennreal_toReal.log.const_add _).ennreal_ofReal
    have ham' : Measurable[m₀] a := ham.mono hm le_rfl
    have hbound : ∀ x ∈ A n, 0 ≤ (n : ℝ) + log (K x).toReal ∧ (n : ℝ) + log (K x).toReal ≤ 2 * n ∧
        K x ≠ 0 ∧ K x ≠ ∞ := fun x hx => by
      have h := (hAU ▸ mem_iUnion.2 ⟨n, hx⟩ : x ∈ {x | K x ≠ 0 ∧ K x ≠ ∞})
      have hp := ENNReal.toReal_pos h.1 h.2
      have h1 := hx.2.1
      have h2 := hx.2.2
      rw [← ENNReal.ofReal_toReal h.2, ENNReal.ofReal_le_ofReal_iff hp.le] at h1
      rw [← ENNReal.ofReal_toReal h.2, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at h2
      have h3 := (le_log_iff_exp_le hp).2 h1
      have h4 := (log_le_iff_le_exp hp).2 h2
      exact ⟨by linarith, by linarith, h⟩
    have hi : ∀ g : α → ℝ≥0∞, Measurable[m] g →
        ∫⁻ x in A n, g x * J x ∂μ = ∫⁻ x in A n, g x * K x ∂μ := fun g hg => by
      have h := TauCeti.MeasureTheory.lintegral_mul_condLExp (P := μ) hm hJ.aemeasurable
        (hg.indicator (hAm n))
      rw [← lintegral_indicator hAn, ← lintegral_indicator hAn]
      simp only [indicator_mul_left] at h ⊢
      exact h.symm
    have hfin : ∫⁻ x in A n, a x * K x ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 * n)) (hKA n)) ?_
      rw [← lintegral_const_mul _ hKm']
      exact setLIntegral_mono (hKm'.const_mul _) fun x hx =>
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbound x hx).2.1) _
    have hfin' : ∫⁻ x in A n, ENNReal.ofReal n * K x ∂μ ≠ ∞ := by
      rw [lintegral_const_mul _ hKm']
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hKA n)
    have h := setLIntegral_congr_fun_ae (μ := μ) hAn (hJt.mono fun x hx hxA =>
      klFun_add_eq hx (hbound x hxA).2.2.2 (hbound x hxA).2.2.1 (Nat.cast_nonneg n)
        (hbound x hxA).1)
    have p1 : Measurable[m₀] fun x => ENNReal.ofReal (klFun (K x).toReal) + klGap (J x) (K x) :=
      (hfm hKm').add hgm
    have p2 : Measurable[m₀] fun x => ENNReal.ofReal (n + log (K x).toReal) * J x := ham'.mul hJ
    rw [lintegral_add_left (hfm hJ), lintegral_add_left (hJ.const_mul _),
      lintegral_add_left p1, lintegral_add_left (hfm hKm'), lintegral_add_left p2,
      hi _ measurable_const, hi _ ham,
      add_comm (∫⁻ x in A n, a x * K x ∂μ)] at h
    exact (ENNReal.add_left_inj (ENNReal.add_ne_top.2 ⟨hfin', hfin⟩)).1 h
  -- passage to the union
  have hU : ∀ f : α → ℝ≥0∞, ∫⁻ x in {x | K x ≠ 0 ∧ K x ≠ ∞}, f x ∂μ =
      ⨆ n, ∫⁻ x in A n, f x ∂μ := fun f => by
    rw [← hAU, setLIntegral_iUnion_of_directed f (directed_of_isDirected_le hAmono)]
  have hUm : MeasurableSet[m] {x | K x ≠ 0 ∧ K x ≠ ∞} := hAU ▸ MeasurableSet.iUnion hAm
  have h1 : ∫⁻ x in {x | K x ≠ 0 ∧ K x ≠ ∞}, ENNReal.ofReal (klFun (J x).toReal) ∂μ =
      ∫⁻ x in {x | K x ≠ 0 ∧ K x ≠ ∞}, ENNReal.ofReal (klFun (K x).toReal) ∂μ +
        ∫⁻ x in {x | K x ≠ 0 ∧ K x ≠ ∞}, klGap (J x) (K x) ∂μ := by
    simp only [hU, key]
    exact (ENNReal.iSup_add_iSup_of_monotone (fun i j hij => lintegral_mono_set (hAmono hij))
      fun i j hij => lintegral_mono_set (hAmono hij)).symm
  -- off the union `K = 0`, hence `J = 0`
  have hJ0 : ∀ᵐ x ∂μ, K x = 0 → J x = 0 := by
    have hs : MeasurableSet[m] {x | K x = 0} := hKm (measurableSet_singleton 0)
    have h2 : ∫⁻ x in {x | K x = 0}, J x ∂μ = 0 := by
      rw [← setLIntegral_condLExp hm μ J hs]
      exact (setLIntegral_congr_fun (hm _ hs) fun x hx => hx).trans (by simp)
    exact (ae_restrict_iff' (hm _ hs)).1 ((lintegral_eq_zero_iff hJ).1 h2)
  have h2 : ∫⁻ x in {x | K x ≠ 0 ∧ K x ≠ ∞}ᶜ, ENNReal.ofReal (klFun (J x).toReal) ∂μ =
      ∫⁻ x in {x | K x ≠ 0 ∧ K x ≠ ∞}ᶜ, ENNReal.ofReal (klFun (K x).toReal) ∂μ +
        ∫⁻ x in {x | K x ≠ 0 ∧ K x ≠ ∞}ᶜ, klGap (J x) (K x) ∂μ := by
    rw [← lintegral_add_left (hfm hKm')]
    refine setLIntegral_congr_fun_ae (hm _ hUm.compl) ?_
    filter_upwards [hJ0, hKt] with x h3 h4 h5
    have h6 : K x = 0 := by
      by_contra h
      exact h5 ⟨h, h4⟩
    simp [h6, h3 h6]
  rw [← lintegral_add_compl (fun x => ENNReal.ofReal (klFun (J x).toReal)) (hm _ hUm), h1, h2,
    ← lintegral_add_compl (μ := μ) (fun x => ENNReal.ofReal (klFun (K x).toReal)) (hm _ hUm),
    ← lintegral_add_compl (μ := μ) (fun x => klGap (J x) (K x)) (hm _ hUm)]
  ring

/-- **The equality case**: the defect vanishes only when `J` is known to `m`. -/
theorem lintegral_klGap_eq_zero_iff (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {J : α → ℝ≥0∞}
    (hJ : Measurable[m₀] J) (hJt : ∀ᵐ x ∂μ, J x ≠ ∞) (hKt : ∀ᵐ x ∂μ, μ⁻[J | m] x ≠ ∞) :
    ∫⁻ x, klGap (J x) (μ⁻[J | m] x) ∂μ = 0 ↔ J =ᵐ[μ] μ⁻[J | m] := by
  have hKm : Measurable[m] μ⁻[J | m] := measurable_condLExp _ _ _
  rw [lintegral_eq_zero_iff (measurable_klGap hJ (measurable_condLExp' _ _ _))]
  constructor
  · intro h
    have hs : MeasurableSet[m] {x | μ⁻[J | m] x = 0} := hKm (measurableSet_singleton 0)
    have h2 : ∫⁻ x in {x | μ⁻[J | m] x = 0}, J x ∂μ = 0 := by
      rw [← setLIntegral_condLExp hm μ J hs]
      exact (setLIntegral_congr_fun (hm _ hs) fun x hx => hx).trans (by simp)
    filter_upwards [h, hJt, hKt, (ae_restrict_iff' (hm _ hs)).1 ((lintegral_eq_zero_iff hJ).1 h2)]
      with x h3 h4 h5 h6
    by_cases h7 : μ⁻[J | m] x = 0
    · rw [h7]
      exact h6 h7
    · exact (klGap_eq_zero_iff h4 h5 h7).1 h3
  · intro h
    filter_upwards [h] with x hx
    rw [hx, klGap_self]
    rfl

end MeasureTheory
