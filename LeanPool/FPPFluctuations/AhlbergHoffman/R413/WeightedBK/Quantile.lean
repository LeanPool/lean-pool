/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.CDF
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Nat.Find

/-!
# Dyadic quantile bins of an atomless law

Let `F` be an atomless probability law on `[0, ∞)`. Its distribution function
`G t = F [0, t]` is continuous, so every level `v ∈ (0, 1)` is attained at some `τ v`, and `τ` is
strictly increasing. At precision `r` the thresholds `θ r j = τ (j / 2^r)`, `0 < j < 2^r`, cut
`[0, ∞)` into `2^r` bins of mass `2^{-r}`; `bin F r t` is the index of the bin of `t`, and the
rounded-up weight `θ r (bin F r t + 1)` is at least `t` (outside the top bin).

* `measure_bin_eq`: every bin has mass `2^{-r}`;
* `le_theta_bin`: the rounded-up weight dominates the weight;
* `eventually_theta_bin_le`: for `F`-almost every `t`, the rounded-up weights converge to `t`
  (`measure_compl_goodSet`).

This replaces the representation `t_e = Φ(U_e)` by quantiles of uniform variables; under A1
the law is atomless, which makes the bins exact.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413.WeightedBK

variable (F : Measure ℝ≥0)

/-! ### The distribution function -/

/-- The law of the weights as a measure on `ℝ`. -/
noncomputable def lawR : Measure ℝ := F.map ((↑) : ℝ≥0 → ℝ)

instance [IsProbabilityMeasure F] : IsProbabilityMeasure (lawR F) := by
  unfold lawR; infer_instance

/-- The distribution function `G t = F [0, t]`. -/
noncomputable def G (t : ℝ) : ℝ := cdf (lawR F) t

theorem lawR_Iic (t : ℝ≥0) : lawR F (Iic (t : ℝ)) = F (Iic t) := by
  rw [lawR, Measure.map_apply measurable_coe_nnreal_real measurableSet_Iic]
  congr 1

theorem ofReal_G [IsProbabilityMeasure F] (t : ℝ≥0) : ENNReal.ofReal (G F t) = F (Iic t) := by
  rw [G, ofReal_cdf, lawR_Iic]

theorem G_nonneg (t : ℝ) : 0 ≤ G F t := cdf_nonneg _ t

theorem G_le_one (t : ℝ) : G F t ≤ 1 := cdf_le_one _ t

theorem monotone_G : Monotone (G F) := monotone_cdf _

variable {F}

theorem G_zero [IsProbabilityMeasure F] (hF : ∀ x, F {x} = 0) : G F 0 = 0 := by
  have h := ofReal_G F 0
  have h0 : Iic (0 : ℝ≥0) = {0} := by
    ext x; simp
  rw [h0, hF] at h
  have := G_nonneg F 0
  simp only [NNReal.coe_zero] at h
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h) this

theorem lawR_singleton (hF : ∀ x, F {x} = 0) (x : ℝ) : lawR F {x} = 0 := by
  rw [lawR, Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton x)]
  by_cases hx : 0 ≤ x
  · have : ((↑) : ℝ≥0 → ℝ) ⁻¹' {x} = {x.toNNReal} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · rintro rfl; simp
      · rintro rfl; simp [hx]
    rw [this, hF]
  · have : ((↑) : ℝ≥0 → ℝ) ⁻¹' {x} = ∅ := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      exact hx (h ▸ y.val_nonneg)
    rw [this, measure_empty]

/-- The distribution function of an atomless law is continuous. -/
theorem continuous_G [IsProbabilityMeasure F] (hF : ∀ x, F {x} = 0) : Continuous (G F) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmono := (cdf (lawR F)).mono
  change ContinuousAt (cdf (lawR F)) x
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h := (cdf (lawR F)).measure_singleton x
  rw [measure_cdf, lawR_singleton hF] at h
  have h1 := hmono.leftLim_le (le_refl x)
  have h2 : cdf (lawR F) x - Function.leftLim (cdf (lawR F)) x ≤ 0 :=
    ENNReal.ofReal_eq_zero.1 h.symm
  linarith

/-- Every level in `(0, 1)` is attained. -/
theorem exists_G_eq [IsProbabilityMeasure F] (hF : ∀ x, F {x} = 0) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
  :
    ∃ t : ℝ≥0, G F t = v := by
  obtain ⟨T, hT⟩ := ((tendsto_cdf_atTop (lawR F)).eventually (lt_mem_nhds
    hv.2)).exists_forall_of_atTop
  set T' := max T 0 with hT'
  have hT'v : v < G F T' := hT T' (le_max_left _ _)
  have h0 : G F 0 ≤ v := by rw [G_zero hF]; exact hv.1.le
  obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc (le_max_right T 0)
    (continuous_G hF).continuousOn ⟨h0, hT'v.le⟩
  exact ⟨t.toNNReal, by rw [Real.coe_toNNReal _ ht.1]; exact hGt⟩

variable (F)

/-- A quantile: a point where the distribution function equals `v` (junk outside `(0, 1)`). -/
noncomputable def tau (v : ℝ) : ℝ≥0 :=
  open Classical in
  if h : IsProbabilityMeasure F ∧ (∀ x, F {x} = 0) ∧ v ∈ Ioo (0 : ℝ) 1 then
    (@exists_G_eq F h.1 h.2.1 v h.2.2).choose else 0

variable {F}

variable [IsProbabilityMeasure F]

theorem G_tau (hF : ∀ x, F {x} = 0) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : G F (tau F v) = v := by
  have h : IsProbabilityMeasure F ∧ (∀ x, F {x} = 0) ∧ v ∈ Ioo (0 : ℝ) 1 := ⟨inferInstance, hF, hv⟩
  rw [tau, dite_eq_left_of_eq_true (eq_true h)]
  exact (@exists_G_eq F h.1 h.2.1 v h.2.2).choose_spec

theorem tau_lt_tau (hF : ∀ x, F {x} = 0) {v w : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hvw : v < w) : tau F v < tau F w := by
  by_contra h
  push Not at h
  have := monotone_G F (NNReal.coe_le_coe.2 h)
  rw [G_tau hF hv, G_tau hF hw] at this
  linarith

theorem tau_le_tau (hF : ∀ x, F {x} = 0) {v w : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hvw : v ≤ w) : tau F v ≤ tau F w := by
  rcases hvw.lt_or_eq with h | rfl
  · exact (tau_lt_tau hF hv hw h).le
  · exact le_rfl

/-! ### Dyadic thresholds and bins -/

variable (F)

/-- The threshold `θ r j = τ (j / 2^r)`. -/
noncomputable def theta (r j : ℕ) : ℝ≥0 := tau F (j / 2 ^ r)

/-- The bin of `t` at precision `r`: the number of thresholds `θ r j`, `0 < j < 2^r`, below `t`. -/
noncomputable def bin (r : ℕ) (t : ℝ≥0) : ℕ :=
  Nat.findGreatest (fun j => theta F r j < t) (2 ^ r - 1)

variable {F}

theorem mem_Ioo_div {r j : ℕ} (h0 : 0 < j) (h1 : j < 2 ^ r) :
    ((j : ℝ) / 2 ^ r) ∈ Ioo (0 : ℝ) 1 := by
  have hp : (0 : ℝ) < 2 ^ r := by positivity
  refine ⟨div_pos (by exact_mod_cast h0) hp, (div_lt_one hp).2 (by exact_mod_cast h1)⟩

theorem theta_le_theta (hF : ∀ x, F {x} = 0) {r j k : ℕ} (hj : 0 < j) (hjk : j ≤ k)
    (hk : k < 2 ^ r) : theta F r j ≤ theta F r k :=
  tau_le_tau hF (mem_Ioo_div hj (hjk.trans_lt hk)) (mem_Ioo_div (hj.trans_le hjk) hk)
    (div_le_div_of_nonneg_right (by exact_mod_cast hjk) (by positivity))

theorem G_theta (hF : ∀ x, F {x} = 0) {r j : ℕ} (hj : 0 < j) (hjr : j < 2 ^ r) :
    G F (theta F r j) = j / 2 ^ r :=
  G_tau hF (mem_Ioo_div hj hjr)

omit [IsProbabilityMeasure F] in
theorem bin_le (r : ℕ) (t : ℝ≥0) : bin F r t ≤ 2 ^ r - 1 := Nat.findGreatest_le _

omit [IsProbabilityMeasure F] in
theorem bin_lt (r : ℕ) (t : ℝ≥0) : bin F r t < 2 ^ r := by
  have := bin_le (F := F) r t
  have : 0 < 2 ^ r := by positivity
  omega

/-- `bin F r t ≤ j` iff `t ≤ θ r (j + 1)`, for `j + 1 < 2^r`. -/
theorem bin_le_iff (hF : ∀ x, F {x} = 0) {r j : ℕ} (hj : j + 1 < 2 ^ r) (t : ℝ≥0) :
    bin F r t ≤ j ↔ t ≤ theta F r (j + 1) := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have : j + 1 ≤ bin F r t := Nat.le_findGreatest (P := fun j => theta F r j < t) (m := j + 1)
      (by omega) hlt
    omega
  · intro h
    by_contra hlt
    push Not at hlt
    have hP : theta F r (bin F r t) < t := Nat.findGreatest_of_ne_zero (P := fun j => theta F r j <
      t)
      rfl (by omega)
    have := theta_le_theta hF (r := r) (j := j + 1) (k := bin F r t) (by omega) hlt (bin_lt r t)
    exact absurd (h.trans this) (not_le.2 hP)

theorem setOf_bin_le (hF : ∀ x, F {x} = 0) {r j : ℕ} (hj : j + 1 < 2 ^ r) :
    {t | bin F r t ≤ j} = Iic (theta F r (j + 1)) := by
  ext t
  exact bin_le_iff hF hj t

omit [IsProbabilityMeasure F] in
theorem setOf_bin_le_of_ge {r j : ℕ} (hj : 2 ^ r ≤ j + 1) : {t | bin F r t ≤ j} = univ := by
  ext t
  simp only [mem_ofPred_eq, mem_univ, iff_true]
  have := bin_le (F := F) r t
  omega

theorem measurableSet_setOf_bin_le (hF : ∀ x, F {x} = 0) (r j : ℕ) :
    MeasurableSet {t | bin F r t ≤ j} := by
  rcases lt_or_ge (j + 1) (2 ^ r) with h | h
  · rw [setOf_bin_le hF h]; exact measurableSet_Iic
  · rw [setOf_bin_le_of_ge h]; exact MeasurableSet.univ

omit [IsProbabilityMeasure F] in
theorem setOf_bin_eq (r j : ℕ) :
    {t | bin F r t = j} = {t | bin F r t ≤ j} \ {t | bin F r t ≤ j - 1} ∪
      (if j = 0 then {t | bin F r t ≤ 0} else ∅) := by
  ext t
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hj' : j ≠ 0 := hj.ne'
    simp only [mem_ofPred_eq, mem_union, Set.mem_sdiff, hj', ite_false, mem_empty_iff_false,
      or_false]
    omega

theorem measurable_bin (hF : ∀ x, F {x} = 0) (r : ℕ) : Measurable (bin F r) := by
  refine measurable_to_countable' fun j => ?_
  change MeasurableSet {t | bin F r t = j}
  rw [setOf_bin_eq]
  refine ((measurableSet_setOf_bin_le hF r j).diff (measurableSet_setOf_bin_le hF r _)).union ?_
  split_ifs
  · exact measurableSet_setOf_bin_le hF r 0
  · exact MeasurableSet.empty

theorem measure_setOf_bin_le (hF : ∀ x, F {x} = 0) {r j : ℕ} (hj : j < 2 ^ r) :
    F {t | bin F r t ≤ j} = ENNReal.ofReal ((j + 1) / 2 ^ r) := by
  rcases lt_or_ge (j + 1) (2 ^ r) with h | h
  · rw [setOf_bin_le hF h, ← ofReal_G, G_theta hF (by omega) h]
    push_cast
    rfl
  · have hj' : j + 1 = 2 ^ r := by omega
    rw [setOf_bin_le_of_ge h, measure_univ]
    have : ((j : ℝ) + 1) / 2 ^ r = 1 := by
      rw [div_eq_one_iff_eq (by positivity)]
      exact_mod_cast hj'
    rw [this, ENNReal.ofReal_one]

/-- **Every bin has mass `2^{-r}`.** -/
theorem measure_bin_eq (hF : ∀ x, F {x} = 0) {r j : ℕ} (hj : j < 2 ^ r) :
    F {t | bin F r t = j} = ENNReal.ofReal (1 / 2 ^ r) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have : {t | bin F r t = 0} = {t | bin F r t ≤ 0} := by ext; simp
    rw [this, measure_setOf_bin_le hF hj]
    simp
  · have hsub : {t | bin F r t ≤ j - 1} ⊆ {t | bin F r t ≤ j} := fun t ht => by
      simp only [mem_ofPred_eq] at ht ⊢; omega
    have heq : {t | bin F r t = j} = {t | bin F r t ≤ j} \ {t | bin F r t ≤ j - 1} := by
      ext t; simp only [mem_ofPred_eq, Set.mem_sdiff]; omega
    rw [heq, measure_sdiff hsub (measurableSet_setOf_bin_le hF r _).nullMeasurableSet
      (measure_ne_top _ _), measure_setOf_bin_le hF hj, measure_setOf_bin_le hF (by omega),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    have : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]
    ring

/-- **Rounding up dominates**: outside the top bin, `t ≤ θ r (bin F r t + 1)`. -/
theorem le_theta_bin (hF : ∀ x, F {x} = 0) {r : ℕ} {t : ℝ≥0} (h : bin F r t + 1 < 2 ^ r) :
    t ≤ theta F r (bin F r t + 1) :=
  (bin_le_iff hF h t).1 le_rfl

/-! ### Convergence of the rounded weights -/

variable (F)

/-- The points at which `G` increases strictly to the right. -/
def goodSet : Set ℝ≥0 := {t | ∀ δ : ℝ≥0, 0 < δ → G F t < G F (t + δ)}

variable {F}

/-- At a point of strict increase, the rounded-up weights converge. -/
theorem eventually_theta_bin_le (hF : ∀ x, F {x} = 0) {t : ℝ≥0} (ht : t ∈ goodSet F)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ r in atTop, bin F r t + 1 < 2 ^ r ∧ theta F r (bin F r t + 1) ≤ t + δ := by
  have hgap := ht δ hδ
  set g := G F (t + δ) - G F t with hg
  have hgpos : 0 < g := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 1 / (2 : ℝ) ^ R < g := by
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hgpos (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨R, by rwa [one_div, ← inv_pow, ← one_div]⟩
  refine eventually_atTop.2 ⟨R, fun r hr => ?_⟩
  have hr' : 1 / (2 : ℝ) ^ r < g := by
    refine lt_of_le_of_lt ?_ hR
    gcongr
    · norm_num
  have hp : (0 : ℝ) < 2 ^ r := by positivity
  set j : ℕ := ⌊G F t * 2 ^ r⌋₊ + 1 with hjdef
  have hGt0 := G_nonneg F t
  have hj1 : G F t < j / 2 ^ r := by
    rw [lt_div_iff₀ hp, hjdef]
    push_cast
    exact Nat.lt_floor_add_one _
  have hj2 : (j : ℝ) / 2 ^ r < G F (t + δ) := by
    have h1 : (j : ℝ) ≤ G F t * 2 ^ r + 1 := by
      rw [hjdef]; push_cast
      linarith [Nat.floor_le (mul_nonneg hGt0 hp.le)]
    calc (j : ℝ) / 2 ^ r ≤ (G F t * 2 ^ r + 1) / 2 ^ r := by gcongr
      _ = G F t + 1 / 2 ^ r := by field_simp
      _ < G F (t + δ) := by linarith
  have hjpos : 0 < j := by omega
  have hjlt : j < 2 ^ r := by
    have h3 : (j : ℝ) / 2 ^ r < 1 := lt_of_lt_of_le hj2 (G_le_one F _)
    rw [div_lt_one hp] at h3
    exact_mod_cast h3
  have hθ1 : t < theta F r j := by
    by_contra h
    push Not at h
    have := monotone_G F (NNReal.coe_le_coe.2 h)
    rw [G_theta hF hjpos hjlt] at this
    linarith
  have hθ2 : theta F r j ≤ t + δ := by
    by_contra h
    push Not at h
    have := monotone_G F (NNReal.coe_le_coe.2 h.le)
    rw [G_theta hF hjpos hjlt] at this
    push_cast at this
    linarith
  have hbin : bin F r t < j := by
    by_contra h
    push Not at h
    have hb : bin F r t ≠ 0 := by omega
    have hP : theta F r (bin F r t) < t :=
      Nat.findGreatest_of_ne_zero (P := fun j => theta F r j < t) rfl hb
    have := theta_le_theta hF hjpos h (bin_lt r t)
    exact absurd (this.trans_lt hP) (not_lt.2 hθ1.le)
  refine ⟨by omega, ?_⟩
  exact (theta_le_theta hF (by omega) hbin hjlt).trans hθ2

/-- **Almost every point is a point of strict increase.** -/
theorem measure_compl_goodSet (hF : ∀ x, F {x} = 0) : F (goodSet F)ᶜ = 0 := by
  -- every bad point lies in a flat piece `{t ≤ q | G t = G q}` with `q` rational
  set S : ℚ → Set ℝ≥0 := fun q => {t | (t : ℝ) ≤ q ∧ G F t = G F q} with hS
  have hsub : (goodSet F)ᶜ ⊆ ⋃ q : ℚ, S q := by
    intro t ht
    simp only [goodSet, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at ht
    obtain ⟨δ, hδ, hle⟩ := ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < t + δ by
      have : (0 : ℝ) < δ := hδ; linarith)
    refine mem_iUnion.2 ⟨q, hq1.le, ?_⟩
    have h1 := monotone_G F hq1.le
    have h2 := monotone_G F hq2.le
    linarith
  refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
  -- each flat piece is `F`-null
  by_cases hne : (S q).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]
  have hbdd : BddBelow (S q) := ⟨0, fun _ _ => bot_le⟩
  set a := sInf (S q) with ha
  have hclosed : IsClosed (S q) := by
    have hc : Continuous (fun t : ℝ≥0 => G F t) :=
      (continuous_G hF).comp NNReal.continuous_coe
    have hle : IsClosed {t : ℝ≥0 | (t : ℝ) ≤ (q : ℝ)} :=
      isClosed_le NNReal.continuous_coe continuous_const
    have heq : IsClosed {t : ℝ≥0 | G F t = G F q} := isClosed_eq hc continuous_const
    change IsClosed ({t : ℝ≥0 | (t : ℝ) ≤ (q : ℝ)} ∩ {t : ℝ≥0 | G F t = G F q})
    exact hle.inter heq
  have haS : a ∈ S q := hclosed.csInf_mem hne hbdd
  have hsubI : S q ⊆ Icc a ((q : ℝ).toNNReal) := by
    intro t ht
    refine ⟨csInf_le hbdd ht, ?_⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((a.val_nonneg).trans haS.1)]
    exact ht.1
  refine measure_mono_null hsubI ?_
  have hq0 : (0 : ℝ) ≤ q := (a.val_nonneg).trans haS.1
  have hIcc : Icc a (q : ℝ).toNNReal ⊆ {a} ∪ (Iic (q : ℝ).toNNReal \ Iic a) := by
    intro t ht
    rcases ht.1.lt_or_eq with h | h
    · exact Or.inr ⟨ht.2, not_le.2 h⟩
    · exact Or.inl h.symm
  refine measure_mono_null hIcc (measure_union_null (hF a) ?_)
  rw [measure_sdiff (Iic_subset_Iic.2 (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact haS.1))
    measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _), ← ofReal_G, ← ofReal_G,
    Real.coe_toNNReal _ hq0, ← haS.2, tsub_self]

end AhlbergHoffman.R413.WeightedBK
