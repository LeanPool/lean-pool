/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovPoissonFiltration
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovConverse
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessPoissonExponential

/-!
# Girsanov's theorem for the Poisson process at stopping times

Let `P` be the Poisson process with finite mark intensity `ν` on the canonical space and `Pʸ`
the law with compensator `φ(t, z) dt ν(dz)` for a bounded random predictable factor
`ε ≤ yₙ ≤ C`, `0 < ε`, `C < ∞`. `MarkedPointProcessGirsanovPoissonFiltration` proves
`Pʸ = L_t · P` on `𝓕_t` for every finite `t`, with the explicit density
`L_t = poissonPredGirsanovDensityAt ν y t`. This file proves the same identity at stopping times
`τ` of the natural filtration: `Pʸ(F) = ∫_F L_τ dP` for `F ∈ 𝓕_τ`, with `L_τ(ω) = L_{τ(ω)}(ω)`,

* when `τ` has countably many values, all finite, by cutting `F` along `{τ = v}`;
* when `τ ≤ K` is bounded, by the upward dyadic approximations `τₙ ↓ τ` (stopping times with
  countable range and `𝓕_τ ⊆ 𝓕_{τₙ}`, so `Pʸ(F) = ∫_F L_{τₙ} dP`), the right continuity of
  `t ↦ L_t(ω)` on increasing non-explosive outcomes (on `[Tₘ, Tₘ₊₁)` the density is a constant
  times `exp(-∫_{(T₀, t] × E} (φ - 1))`, and the exponent moves by at most `(C + 1)(t - s) ν(E)`),
  and dominated convergence with the bound `L_t ≤ max(C, 1)^{N_{K+1}} e^{(C + 1)(K + 1) ν(E)}`
  for `t ≤ K + 1`, whose `P`-integral is finite by the exponential formula.

## Main results

* `dyadicUpTime`, `isStoppingTime_dyadicUpTime`, `countable_range_dyadicUpTime`: upward dyadic
  rounding of a stopping time.
* `poissonPredGirsanovDensityAt_of_mem`, `abs_setIntegral_mppPredFactor_sub_le`,
  `poissonPredGirsanovDensityAt_le`, `lintegral_mppProdAt_const_ne_top`: the density on a
  stratum, increments of the exponent, the domination.
* `mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_countable_range`: Girsanov's
  theorem at a stopping time with countable range and finite values.
* `mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_le`: **Girsanov's theorem at a
  bounded stopping time** with a bounded random predictable factor.

Not done here: unbounded stopping times (`τ < ∞` only), and factors which are unbounded or not
bounded away from `0`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} {ε C : ℝ≥0∞}

/-- **Girsanov's theorem for the Poisson process at a stopping time with countable range**.
Let `τ` be a stopping time of the natural filtration with
countably many values, all finite. For every `F ∈ 𝓕_τ`, `Pʸ(F) = ∫_F L_τ dP`, where
`L_τ(ω) = poissonPredGirsanovDensityAt ν y (τ ω) ω`. -/
theorem mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_countable_range
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {τ : (ℕ → ℝ≥0∞ × E) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark) τ)
    (hτc : (range τ).Countable) (hτt : ∀ ω, τ ω ≠ ⊤) {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[hτ.measurableSpace] F) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
        (fun q => hyC n (x, q)) (x (Fin.last n)).1
    mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ F =
      ∫⁻ ω in F, poissonPredGirsanovDensityAt ν y (τ ω) ω
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
      (fun q => hyC n (x, q)) (x (Fin.last n)).1
  set 𝓕 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark
  have := hτc.to_subtype
  have hU : F = ⋃ v : range τ, F ∩ {ω | τ ω = v} := by
    ext ω
    refine ⟨fun h => mem_iUnion.2 ⟨⟨τ ω, ω, rfl⟩, h, rfl⟩, fun h => ?_⟩
    obtain ⟨_, h, _⟩ := mem_iUnion.1 h
    exact h
  have key : ∀ v : range τ, MeasurableSet (F ∩ {ω | τ ω = v}) ∧
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀
          (F ∩ {ω | τ ω = v}) =
        ∫⁻ ω in F ∩ {ω | τ ω = v}, poissonPredGirsanovDensityAt ν y (τ ω) ω
          ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
    intro v
    obtain ⟨ω₀, hω₀⟩ := v.property
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (hτt ω₀)
    have hv : (v : WithTop ℝ≥0) = i := hω₀.symm.trans hi.symm
    rw [hv]
    have hFi : MeasurableSet[𝓕 i] (F ∩ {ω | τ ω = i}) :=
      (hτ.measurableSet_inter_eq_iff F i).1 (hF.inter (hτ.measurableSet_eq' i))
    have hm : MeasurableSet (F ∩ {ω | τ ω = i}) := 𝓕.le i _ hFi
    refine ⟨hm, ?_⟩
    rw [mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀ hy hε hC hyε hyC
      (t := (i : ℝ≥0∞)) ENNReal.coe_lt_top hFi]
    refine setLIntegral_congr_fun hm fun ω hω => ?_
    have : τ ω = (i : ℝ≥0∞) := hω.2
    rw [this]
  rw [hU, measure_iUnion, lintegral_iUnion (fun v => (key v).1)]
  · exact tsum_congr fun v => (key v).2
  · exact fun v w hvw => disjoint_left.2 fun ω h1 h2 =>
      hvw (Subtype.ext (h1.2.symm.trans h2.2))
  · exact fun v w hvw => disjoint_left.2 fun ω h1 h2 =>
      hvw (Subtype.ext (h1.2.symm.trans h2.2))
  · exact fun v => (key v).1

/-! ### Dyadic approximation of stopping times from above -/

section Dyadic

/-- Upward rounding of a time to the grid `2⁻ⁿ ℕ`, keeping `∞`. -/
noncomputable def dyadicUpTime (n : ℕ) : WithTop ℝ≥0 → WithTop ℝ≥0 :=
  WithTop.map fun t => (⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n

theorem dyadicUpTime_coe (n : ℕ) (t : ℝ≥0) :
    dyadicUpTime n t = (((⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) :=
  WithTop.map_coe _ _

theorem dyadicUpTime_eq_top_iff (n : ℕ) (u : WithTop ℝ≥0) : dyadicUpTime n u = ⊤ ↔ u = ⊤ := by
  cases u with
  | top => simp [dyadicUpTime]
  | coe u =>
    rw [dyadicUpTime_coe]
    exact ⟨fun h => absurd h WithTop.coe_ne_top, fun h => absurd h WithTop.coe_ne_top⟩

theorem le_dyadicUpTime (n : ℕ) (u : WithTop ℝ≥0) : u ≤ dyadicUpTime n u := by
  cases u with
  | top => simp [dyadicUpTime]
  | coe u =>
    rw [dyadicUpTime_coe, WithTop.coe_le_coe]
    exact (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)

theorem dyadicUpTime_lt (n : ℕ) (t : ℝ≥0) :
    dyadicUpTime n t < ((t + ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : WithTop ℝ≥0) := by
  rw [dyadicUpTime_coe, WithTop.coe_lt_coe, div_lt_iff₀ (by positivity)]
  simpa [add_mul] using Nat.ceil_lt_add_one (by positivity : 0 ≤ t * (2 : ℝ≥0) ^ n)

theorem dyadicUpTime_le_coe_iff (n : ℕ) (u : WithTop ℝ≥0) (t : ℝ≥0) :
    dyadicUpTime n u ≤ t ↔ u ≤ (((⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) := by
  cases u with
  | top => simp only [dyadicUpTime, WithTop.map_top, WithTop.not_top_le_coe]
  | coe u =>
    rw [dyadicUpTime_coe, WithTop.coe_le_coe, WithTop.coe_le_coe, div_le_iff₀ (by positivity),
      ← Nat.le_floor_iff (by positivity), Nat.ceil_le, le_div_iff₀ (by positivity)]

theorem countable_range_dyadicUpTime {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (n : ℕ) :
    (range fun ω => dyadicUpTime n (τ ω)).Countable := by
  refine ((countable_range (fun k : ℕ =>
    (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0))).insert ⊤).mono ?_
  rintro _ ⟨ω, rfl⟩
  change dyadicUpTime n (τ ω) ∈ _
  cases h : τ ω with
  | top =>
    rw [(dyadicUpTime_eq_top_iff n ⊤).2 rfl]
    exact mem_insert _ _
  | coe t =>
    rw [dyadicUpTime_coe]
    exact mem_insert_of_mem _ ⟨_, rfl⟩

/-- The upward dyadic rounding of a stopping time is a stopping time. -/
theorem isStoppingTime_dyadicUpTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω => dyadicUpTime n (τ ω) := by
  intro t
  simp only [dyadicUpTime_le_coe_iff]
  exact 𝓕.mono (by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)) _ (hτ _)

end Dyadic

/-! ### Bounded stopping times -/

/-- On the stratum `{Tₙ ≤ t < Tₙ₊₁}`, the explicit density is its `n`-th term. -/
theorem poissonPredGirsanovDensityAt_of_mem {n : ℕ} {t : ℝ≥0∞} {ω : ℕ → ℝ≥0∞ × E}
    (h : ω ∈ mppStratum seqTime n t) :
    poissonPredGirsanovDensityAt ν y t ω =
      (∏ k ∈ Finset.range n, y k (mppHist seqTime seqMark k ω, ω (k + 1))) *
        ENNReal.ofReal (Real.exp (-∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
          ((mppPredFactor y ω p).toReal - 1) ∂(ennvolume.prod ν))) := by
  rw [poissonPredGirsanovDensityAt, tsum_eq_single n, indicator_of_mem h]
  intro m hm
  exact indicator_of_notMem (disjoint_left.1 (pairwise_disjoint_mppStratum t hm.symm) h) _

/-- `|a - 1| ≤ C + 1` for `0 ≤ a ≤ C`. -/
theorem norm_toReal_sub_one_le {a C : ℝ≥0∞} (hC : C ≠ ⊤) (ha : a ≤ C) :
    ‖a.toReal - 1‖ ≤ C.toReal + 1 := by
  rw [Real.norm_eq_abs, abs_le]
  have h0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have h1 : a.toReal ≤ C.toReal := ENNReal.toReal_mono hC ha
  have h2 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  constructor <;> linarith

/-- **Increments of the exponent.** For `s ≤ t < ∞` and a factor bounded by `C`,
`|∫_{(T₀, t] × E} (φ - 1) - ∫_{(T₀, s] × E} (φ - 1)| ≤ (C + 1) (t - s) ν(E)`. -/
theorem abs_setIntegral_mppPredFactor_sub_le [IsFiniteMeasure ν] (hy : ∀ n, Measurable (y n))
    (hC : C ≠ ⊤) (hyC : ∀ n p, y n p ≤ C) (ω : ℕ → ℝ≥0∞ × E) {s t : ℝ≥0∞} (hst : s ≤ t)
    (ht : t ≠ ⊤) :
    |(∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((mppPredFactor y ω p).toReal - 1)
        ∂(ennvolume.prod ν)) -
      ∫ p in Ioc (seqTime 0 ω) s ×ˢ univ, ((mppPredFactor y ω p).toReal - 1)
        ∂(ennvolume.prod ν)| ≤ (C.toReal + 1) * ((t - s) * ν univ).toReal := by
  set μ := ennvolume.prod ν
  set f := fun p => (mppPredFactor y ω p).toReal - 1
  have hf : Measurable f := (measurable_mppPredFactor hy ω).ennreal_toReal.sub_const 1
  have hfb : ∀ p, ‖f p‖ ≤ C.toReal + 1 := fun p => norm_toReal_sub_one_le hC (hyC _ _)
  have hAt : μ (Ioc (seqTime 0 ω) t ×ˢ univ) < ⊤ := by
    rw [ennvolume_prod_Ioc_prod_univ]
    exact ENNReal.mul_lt_top (tsub_le_self.trans_lt ht.lt_top) (measure_lt_top ν univ)
  have hint : IntegrableOn f (Ioc (seqTime 0 ω) t ×ˢ univ) μ :=
    IntegrableOn.of_bound hAt hf.aestronglyMeasurable (C.toReal + 1) (Eventually.of_forall hfb)
  have hsub : Ioc (seqTime 0 ω) s ×ˢ (univ : Set E) ⊆ Ioc (seqTime 0 ω) t ×ˢ univ :=
    prod_mono (Ioc_subset_Ioc_right hst) subset_rfl
  rw [← setIntegral_sdiff₀ (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet hint
    hsub, ← Real.norm_eq_abs]
  have hD : (Ioc (seqTime 0 ω) t ×ˢ univ) \ (Ioc (seqTime 0 ω) s ×ˢ univ) ⊆
      Ioc s t ×ˢ (univ : Set E) := fun p hp =>
    ⟨⟨lt_of_not_ge fun h => hp.2 ⟨⟨hp.1.1.1, h⟩, mem_univ _⟩, hp.1.1.2⟩, mem_univ _⟩
  have hμD : μ ((Ioc (seqTime 0 ω) t ×ˢ univ) \ (Ioc (seqTime 0 ω) s ×ˢ univ)) ≤
      (t - s) * ν univ :=
    (measure_mono hD).trans (ennvolume_prod_Ioc_prod_univ s t).le
  refine (norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt hAt)
    fun p _ => hfb p).trans ?_
  rw [measureReal_def]
  gcongr
  exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ht tsub_le_self) (measure_ne_top ν univ)

/-- The exponent itself: `|∫_{(T₀, t] × E} (φ - 1)| ≤ (C + 1) t ν(E)`. -/
theorem abs_setIntegral_mppPredFactor_le [IsFiniteMeasure ν] (hy : ∀ n, Measurable (y n))
    (hC : C ≠ ⊤) (hyC : ∀ n p, y n p ≤ C) (ω : ℕ → ℝ≥0∞ × E) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    |∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((mppPredFactor y ω p).toReal - 1)
        ∂(ennvolume.prod ν)| ≤ (C.toReal + 1) * (t * ν univ).toReal := by
  have h := abs_setIntegral_mppPredFactor_sub_le hy hC hyC ω (show (0 : ℝ≥0∞) ≤ t from zero_le) ht
    (ν := ν)
  rwa [Ioc_eq_empty (not_lt.2 zero_le), empty_prod, Measure.restrict_empty, integral_zero_measure,
    sub_zero, tsub_zero] at h

/-- **A bound for the density up to time `K`**: if the outcome is in the stratum `N` at time
`K < ∞`, then for every `t ≤ K` in the stratum `n`,
`L_t ≤ max(C, 1)^N exp((C + 1) K ν(E))`. -/
theorem poissonPredGirsanovDensityAt_le [IsFiniteMeasure ν] (hy : ∀ n, Measurable (y n))
    (hC : C ≠ ⊤) (hyC : ∀ n p, y n p ≤ C) {ω : ℕ → ℝ≥0∞ × E} {K t : ℝ≥0∞} (hK : K ≠ ⊤)
    (htK : t ≤ K) {n N : ℕ} (hn : ω ∈ mppStratum seqTime n t)
    (hN : ω ∈ mppStratum seqTime N K) :
    poissonPredGirsanovDensityAt ν y t ω ≤
      max C 1 ^ N * ENNReal.ofReal (Real.exp ((C.toReal + 1) * (K * ν univ).toReal)) := by
  rw [poissonPredGirsanovDensityAt_of_mem hn]
  have hnN : n ≤ N := by
    by_contra hlt
    rcases hn.2.1 with h0 | h1
    · omega
    have := (monotone_of_mem_mppIncreasing hN.1) (show N + 1 ≤ n by omega)
    exact absurd (h1.trans htK) (not_le.2 (hN.2.2.trans_le this))
  gcongr
  · calc ∏ k ∈ Finset.range n, y k (mppHist seqTime seqMark k ω, ω (k + 1))
        ≤ max C 1 ^ (Finset.range n).card :=
          Finset.prod_le_pow_card _ _ _ fun k _ => (hyC _ _).trans (le_max_left _ _)
      _ = max C 1 ^ n := by rw [Finset.card_range]
      _ ≤ max C 1 ^ N := pow_le_pow_right₀ (le_max_right _ _) hnN
  · have h := abs_setIntegral_mppPredFactor_le hy hC hyC ω (ν := ν) (ne_top_of_le_ne_top hK htK)
    refine (neg_le_abs _).trans (h.trans ?_)
    gcongr
    exact ENNReal.mul_ne_top hK (measure_ne_top ν univ)

/-- **`E_P[c^{N_K}] < ∞`** for the Poisson process: the integral of `max(C, 1)^N` on the stratum
`N` at time `K < ∞` is finite. -/
theorem lintegral_mppProdAt_const_ne_top [IsFiniteMeasure ν] [MeasurableSingletonClass E]
    (z₀ : E) {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {c : ℝ≥0∞} (hc1 : 1 ≤ c)
    (hc : c ≠ ⊤) {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    ∫⁻ ω, mppProdAt (fun _ => c) K ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) ≠ ⊤ := by
  have h1 := lintegral_mppProdAt_mul_exp (ν := ν) (μ₀ := μ₀) (ψ := fun _ => c) (t := K)
    (ε := 1) (C := c) z₀ measurable_const one_ne_zero hc (fun _ => hc1) (fun _ => le_rfl)
    hK.lt_top
  set M : ℝ := (c.toReal + 1) * (K * ν univ).toReal
  have hlow : ∀ ω : ℕ → ℝ≥0∞ × E, mppProdAt (fun _ => c) K ω * ENNReal.ofReal (Real.exp (-M)) ≤
      mppProdAt (fun _ => c) K ω * ENNReal.ofReal (Real.exp (-∫ p in Ioc (seqTime 0 ω) K ×ˢ univ,
        (c.toReal - 1) ∂(ennvolume.prod ν))) := by
    intro ω
    gcongr
    have hAt : (ennvolume.prod ν) (Ioc (seqTime 0 ω) K ×ˢ univ) < ⊤ := by
      rw [ennvolume_prod_Ioc_prod_univ]
      exact ENNReal.mul_lt_top (tsub_le_self.trans_lt hK.lt_top) (measure_lt_top ν univ)
    have h := norm_setIntegral_le_of_norm_le_const (f := fun _ : ℝ≥0∞ × E => c.toReal - 1) hAt
      fun _ _ => norm_toReal_sub_one_le hc le_rfl
    rw [Real.norm_eq_abs, measureReal_def, ennvolume_prod_Ioc_prod_univ] at h
    have h' : ((K - seqTime 0 ω) * ν univ).toReal ≤ (K * ν univ).toReal := by
      gcongr
      · exact ENNReal.mul_ne_top hK (measure_ne_top ν univ)
      · exact tsub_le_self
    have hM : (c.toReal + 1) * ((K - seqTime 0 ω) * ν univ).toReal ≤ M := by
      have : 0 ≤ c.toReal + 1 := by positivity
      exact mul_le_mul_of_nonneg_left h' this
    linarith [le_abs_self (∫ p in Ioc (seqTime 0 ω) K ×ˢ univ, (c.toReal - 1)
      ∂(ennvolume.prod ν))]
  have hle := lintegral_mono hlow (μ := mppLaw (poissonMPPKernel ν z₀) μ₀)
  rw [h1, lintegral_mul_const _ (measurable_mppProdAt measurable_const K)] at hle
  intro htop
  rw [htop, ENNReal.top_mul (by simp [Real.exp_pos])] at hle
  exact absurd hle (by simp)

/-- **Girsanov's theorem for the Poisson process at a bounded stopping time**.
Let `τ ≤ K` be a bounded stopping time of the natural filtration. For every
`F ∈ 𝓕_τ`, `Pʸ(F) = ∫_F L_τ dP`, where `L_τ(ω) = poissonPredGirsanovDensityAt ν y (τ ω) ω`.
The proof approximates `τ` from above by the dyadic stopping times `τₙ`, uses the countable-range
case and passes to the limit by right continuity of `t ↦ L_t` and dominated convergence, with
the bound `L_t ≤ max(C, 1)^{N_{K+1}} exp((C + 1)(K + 1) ν(E))`. -/
theorem mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_le
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {τ : (ℕ → ℝ≥0∞ × E) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark) τ)
    {K : ℝ≥0} (hK : ∀ ω, τ ω ≤ K) {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[hτ.measurableSpace] F) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
        (fun q => hyC n (x, q)) (x (Fin.last n)).1
    mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ F =
      ∫⁻ ω in F, poissonPredGirsanovDensityAt ν y (τ ω) ω
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
      (fun q => hyC n (x, q)) (x (Fin.last n)).1
  set 𝓕 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀
  set L : ℝ≥0∞ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ := poissonPredGirsanovDensityAt ν y
  set σ : ℕ → (ℕ → ℝ≥0∞ × E) → WithTop ℝ≥0 := fun n ω => dyadicUpTime n (τ ω)
  have hσ : ∀ n, IsStoppingTime 𝓕 (σ n) := fun n => isStoppingTime_dyadicUpTime hτ n
  have hτt : ∀ ω, τ ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top WithTop.coe_ne_top (hK ω)
  have hσt : ∀ n ω, σ n ω ≠ ⊤ := fun n ω => (dyadicUpTime_eq_top_iff n (τ ω)).not.2 (hτt ω)
  -- the times as nonnegative reals
  choose τ' hτ' using fun ω => WithTop.ne_top_iff_exists.1 (hτt ω)
  set s : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0 := fun n ω => (⌈τ' ω * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n
  have hσs : ∀ n ω, σ n ω = (s n ω : WithTop ℝ≥0) := fun n ω => by
    simp only [σ, ← hτ' ω, dyadicUpTime_coe, s]
  have hτK : ∀ ω, τ' ω ≤ K := fun ω => by
    have := hK ω
    rw [← hτ' ω] at this
    exact WithTop.coe_le_coe.1 this
  have hs_ge : ∀ n ω, τ' ω ≤ s n ω := fun n ω => by
    have := le_dyadicUpTime n (τ ω)
    rw [← hτ' ω, dyadicUpTime_coe] at this
    exact WithTop.coe_le_coe.1 this
  have hs_lt : ∀ n ω, s n ω < τ' ω + ((2 : ℝ≥0) ^ n)⁻¹ := fun n ω => by
    have := dyadicUpTime_lt n (τ' ω)
    rw [dyadicUpTime_coe] at this
    exact WithTop.coe_lt_coe.1 this
  set K' : ℝ≥0 := K + 1
  have hsK : ∀ n ω, s n ω ≤ K' := fun n ω =>
    (hs_lt n ω).le.trans (add_le_add (hτK ω) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
  -- the densities at fixed finite times are measurable
  have hLm : ∀ t : ℝ≥0, Measurable (L t) := fun t => by
    have h := mppGirsanovDensityAt_poissonMPPKernel z₀ hy hε hC hyε hyC
      (ENNReal.coe_lt_top (r := t)) (ν := ν)
    simp only [L, ← h]
    exact measurable_mppGirsanovDensityAt hy _
  have hLσm : ∀ n, Measurable fun ω => L (s n ω) ω := by
    intro n
    have hc := countable_range_dyadicUpTime τ n
    have := hc.to_subtype
    have heq : (fun ω => L (s n ω) ω) = fun ω =>
        ∑' v : range (σ n), {ω | σ n ω = v}.indicator (L (v : WithTop ℝ≥0)) ω := by
      funext ω
      rw [tsum_eq_single ⟨σ n ω, ω, rfl⟩]
      · rw [indicator_of_mem (show σ n ω = σ n ω from rfl)]
        change L (s n ω) ω = L (σ n ω) ω
        rw [hσs]
        rfl
      · intro v hv
        exact indicator_of_notMem
          (fun (h : σ n ω = (v : WithTop ℝ≥0)) => hv (Subtype.ext h.symm)) _
    rw [heq]
    refine Measurable.tsum fun v => ?_
    obtain ⟨ω₀, hω₀⟩ := v.property
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (hσt n ω₀)
    have hv : (v : WithTop ℝ≥0) = i := hω₀.symm.trans hi.symm
    rw [hv]
    exact (hLm i).indicator (𝓕.le i _ ((hσ n).measurableSet_eq i))
  -- for each `n`, the countable-range case
  have heq : ∀ n, mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ F =
      ∫⁻ ω in F, L (s n ω) ω ∂P := fun n => by
    rw [mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_countable_range z₀ hy hε hC hyε
      hyC (hσ n) (countable_range_dyadicUpTime τ n) (hσt n)
      (hτ.measurableSpace_mono (hσ n) (fun ω => le_dyadicUpTime n (τ ω)) F hF)]
    refine lintegral_congr fun ω => ?_
    change L (σ n ω) ω = L (s n ω) ω
    rw [hσs]
    rfl
  -- the good outcomes
  have hinc : ∀ᵐ ω ∂P, ω ∈ mppIncreasing seqTime :=
    ae_mppLaw_lt_or_eq_top fun n x => ae_poissonMPPKernel_lt_or_eq_top z₀ n x
  have hexp : ∀ᵐ ω ∂P, ∃ n, ((K' : ℝ≥0) : ℝ≥0∞) < seqTime n ω :=
    ae_exists_lt_seqTime_mppLaw_poissonMPPKernel z₀ ENNReal.coe_ne_top
  have hstr : ∀ ω : ℕ → ℝ≥0∞ × E, ω ∈ mppIncreasing seqTime →
      (∃ n, ((K' : ℝ≥0) : ℝ≥0∞) < seqTime n ω) →
      ∀ t : ℝ≥0∞, t ≤ K' → ∃ n, ω ∈ mppStratum seqTime n t := by
    intro ω hω hN t ht
    obtain ⟨n, hn⟩ := hN
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
      (mem_iUnion_mppStratum_iff hω t).2 ⟨n, ht.trans_lt hn⟩
    exact ⟨m, hm⟩
  set c : ℝ≥0∞ := max C 1
  set B : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((C.toReal + 1) * (((K' : ℝ≥0) : ℝ≥0∞) *
    ν univ).toReal))
  set D : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ := fun ω => mppProdAt (fun _ => c) K' ω * B
  have hbound : ∀ n, ∀ᵐ ω ∂P.restrict F, L (s n ω) ω ≤ D ω := by
    intro n
    refine ae_restrict_of_ae ?_
    filter_upwards [hinc, hexp] with ω hω hN
    have hle : ((s n ω : ℝ≥0) : ℝ≥0∞) ≤ K' := ENNReal.coe_le_coe.2 (hsK n ω)
    obtain ⟨m, hm⟩ := hstr ω hω hN _ hle
    obtain ⟨N, hNm⟩ := hstr ω hω hN _ le_rfl
    refine (poissonPredGirsanovDensityAt_le hy hC hyC ENNReal.coe_ne_top hle hm hNm).trans
      (le_of_eq ?_)
    simp only [D, mppProdAt_of_mem hNm, Finset.prod_const, Finset.card_range, c, B]
  have hfin : ∫⁻ ω, D ω ∂P.restrict F ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral F D)
    rw [lintegral_mul_const _ (measurable_mppProdAt measurable_const _)]
    exact ENNReal.mul_ne_top (lintegral_mppProdAt_const_ne_top z₀ (le_max_right _ _)
      (max_ne_top hC ENNReal.one_ne_top) ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  have hmesh : Tendsto (fun n : ℕ => (((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
  -- right continuity along the dyadic times
  have hlim : ∀ᵐ ω ∂P.restrict F,
      Tendsto (fun n => L (s n ω) ω) atTop (𝓝 (L (τ' ω) ω)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hinc, hexp] with ω hω hN
    have ht₀K : ((τ' ω : ℝ≥0) : ℝ≥0∞) ≤ K' :=
      ENNReal.coe_le_coe.2 ((hτK ω).trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨m, hm⟩ := hstr ω hω hN _ ht₀K
    have hup : Tendsto (fun n : ℕ => ((τ' ω + ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop
        (𝓝 ((τ' ω : ℝ≥0) : ℝ≥0∞)) := by
      refine ENNReal.tendsto_coe.2 ?_
      simpa using tendsto_const_nhds.add hmesh
    have hev : ∀ᶠ n in atTop, ω ∈ mppStratum seqTime m ((s n ω : ℝ≥0) : ℝ≥0∞) := by
      filter_upwards [hup.eventually_lt_const hm.2.2] with n hn
      refine ⟨hω, ?_, (ENNReal.coe_lt_coe.2 (hs_lt n ω)).trans hn⟩
      rcases hm.2.1 with h | h
      · exact Or.inl h
      · exact Or.inr (h.trans (ENNReal.coe_le_coe.2 (hs_ge n ω)))
    set I : ℝ≥0∞ → ℝ := fun t => ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
      ((mppPredFactor y ω p).toReal - 1) ∂(ennvolume.prod ν)
    set Pm := ∏ k ∈ Finset.range m, y k (mppHist seqTime seqMark k ω, ω (k + 1))
    have hPm : Pm ≠ ⊤ := ENNReal.prod_ne_top fun k _ => ne_top_of_le_ne_top hC (hyC _ _)
    have hI : Tendsto (fun n => I (s n ω)) atTop (𝓝 (I (τ' ω))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hr : Tendsto (fun n : ℕ => (C.toReal + 1) *
          (((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) * ν univ).toReal) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ => (((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) * ν univ))
            atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 hmesh)
            (Or.inr (measure_ne_top ν univ))
        simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0).const_mul
          (C.toReal + 1)
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hr
      rw [Real.norm_eq_abs]
      refine (abs_setIntegral_mppPredFactor_sub_le hy hC hyC ω
        (ENNReal.coe_le_coe.2 (hs_ge n ω)) ENNReal.coe_ne_top).trans ?_
      gcongr
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν univ)
      · rw [tsub_le_iff_left, ← ENNReal.coe_add]
        exact ENNReal.coe_le_coe.2 (hs_lt n ω).le
    have hcont : Tendsto (fun n => Pm * ENNReal.ofReal (Real.exp (-I (s n ω)))) atTop
        (𝓝 (Pm * ENNReal.ofReal (Real.exp (-I (τ' ω))))) :=
      ENNReal.Tendsto.const_mul
        (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).tendsto _).comp
          hI) (Or.inr hPm)
    rw [show L (τ' ω) ω = Pm * ENNReal.ofReal (Real.exp (-I (τ' ω))) from
      poissonPredGirsanovDensityAt_of_mem hm]
    exact hcont.congr' (hev.mono fun n hn => (poissonPredGirsanovDensityAt_of_mem hn).symm)
  have hdct := tendsto_lintegral_of_dominated_convergence D hLσm hbound hfin hlim
  rw [show (fun n => ∫⁻ ω in F, L (s n ω) ω ∂P) = fun _ =>
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ F from
    funext fun n => (heq n).symm] at hdct
  rw [tendsto_nhds_unique tendsto_const_nhds hdct]
  refine lintegral_congr fun ω => ?_
  rw [← hτ' ω]
  rfl

end ProbabilityTheory.MarkedPointProcess
