/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMartingale
public import Mathlib.Probability.Process.LocalProperty

/-!
# The compensated counting process of a marked point process is a local martingale

Let `T₀ ≤ T₁ ≤ ⋯` be points in `[0, ∞]`, strictly increasing while finite, with marks `Zₙ` in a
standard Borel space, counting measure `ξ = ∑ₙ δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}`, natural filtration
`𝓕` and Jacod's compensator `ν`. For a measurable set of marks `A`, write
`M_t = ξ([0, t] × A) - ν([0, t] × A)`.

`martingale_mppCounting_sub_mppCompensator` needs `E ξ([0, t] × A) < ∞`. This file removes that
hypothesis by localisation (Jacod 1975, Theorem 2.1): each `Tₙ` is a stopping time, and the
process stopped at `Tₙ`, `ξ([0, t ∧ Tₙ] × A) - ν([0, t ∧ Tₙ] × A)`, is a martingale with no
integrability hypothesis, because `ξ([0, Tₙ] × E) < n + 1` and `E ν([0, t ∧ Tₙ] × A)` equals
`E ξ([0, t ∧ Tₙ] × A)` by the predictable compensator identity applied to the predictable
integrand `1{s < r ≤ u, r ≤ Tₙ} 1_F 1_A`. The compensator may take the value `∞` on a null set
only, so no finiteness hypothesis on `ν` is needed. If moreover `Tₙ → ∞` almost surely (no
explosion), `M` is a local martingale in the sense of Mathlib's `Locally`.

## Main results

* `isStoppingTime_mppTime`: each `Tₙ` is a stopping time of the natural filtration.
* `measurableSet_predictable_le_mppTime`: the stochastic interval `[[0, Tₙ]]` is predictable.
* `setLIntegral_mppCounting_Ioc_min_eq`: `E[1_F ξ((s ∧ Tₙ, u ∧ Tₙ] × A)] =
  E[1_F ν((s ∧ Tₙ, u ∧ Tₙ] × A)]` for `F ∈ 𝓕_s`.
* `martingale_mppCounting_sub_mppCompensator_min`: the stopped process is a martingale.
* `martingale_stoppedProcess_mppCounting_sub_mppCompensator`: the same with Mathlib's
  `stoppedProcess`.
* `locally_martingale_mppCounting_sub_mppCompensator`: without explosion, `M` is a local
  martingale with localising sequence `(Tₙ)`.
* `lintegral_eq_of_isCompensator`: two random measures with the compensator property for all
  non-negative predictable integrands have the same integrals against them.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Theorem 2.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-- `min t x`, computed in `WithTop ℝ≥0` and brought back to `ℝ≥0`, is `min t x`. -/
theorem coe_untopA_min (t : ℝ≥0) (x : ℝ≥0∞) :
    (((min (t : WithTop ℝ≥0) (x : WithTop ℝ≥0)).untopA : ℝ≥0) : ℝ≥0∞) = min (t : ℝ≥0∞) x := by
  have hne : min (t : WithTop ℝ≥0) (x : WithTop ℝ≥0) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← ha]
  exact ha

section MPP

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E}

/-- On increasing outcomes, `ξ([0, Tₙ] × E) < n + 1`. -/
theorem mppCounting_Iic_mppTime_lt {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ) :
    mppCounting T Z ω (Iic (T n ω) ×ˢ univ) < n + 1 := by
  refine lt_of_not_ge fun h => ?_
  obtain ⟨hle, hne⟩ := (natCast_add_one_le_mppCounting_iff (Z := Z) hω n (T n ω)).1 h
  exact absurd ((hω n).resolve_right hne) (not_lt.2 hle)

/-- On increasing outcomes, the stopped count `ξ([0, t ∧ Tₙ] × A)` is a finite sum of
indicators of `{Tₖ₊₁ ≤ t, Tₖ₊₁ < ∞, Zₖ₊₁ ∈ A}`, `k < n`. -/
theorem mppCounting_Iic_min_eq_sum {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ) (t : ℝ≥0∞)
    {A : Set E} (hA : MeasurableSet A) :
    mppCounting T Z ω (Iic (min t (T n ω)) ×ˢ A) = ∑ k ∈ Finset.range n,
      {ω | T (k + 1) ω ≤ t ∧ T (k + 1) ω ≠ ⊤ ∧ Z (k + 1) ω ∈ A}.indicator 1 ω := by
  have hm := monotone_of_mem_mppIncreasing hω
  rw [mppCounting_apply ω (measurableSet_Iic.prod hA), tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : T (k + 1) ω ≤ T n ω := hm (Finset.mem_range.1 hk)
    have hiff : mppNext T Z k ω ∈ (Iic (min t (T n ω)) ×ˢ A) ∩ (Iio ⊤ ×ˢ univ) ↔
        ω ∈ {ω | T (k + 1) ω ≤ t ∧ T (k + 1) ω ≠ ⊤ ∧ Z (k + 1) ω ∈ A} := by
      simp only [mppNext, mem_inter_iff, mem_prod, mem_Iic, mem_Iio, mem_univ, and_true,
        mem_ofPred_eq, le_min_iff, lt_top_iff_ne_top]
      exact ⟨fun h => ⟨h.1.1.1, h.2, h.1.2⟩, fun h => ⟨⟨⟨h.1, hkn⟩, h.2.2⟩, h.2.1⟩⟩
    by_cases h : ω ∈ {ω | T (k + 1) ω ≤ t ∧ T (k + 1) ω ≠ ⊤ ∧ Z (k + 1) ω ∈ A}
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    refine indicator_of_notMem (fun h => ?_) _
    have h1 : T (k + 1) ω ≤ T n ω := h.1.1.trans (min_le_right _ _)
    have h2 : T (k + 1) ω ≠ ⊤ := lt_top_iff_ne_top.1 h.2.1
    exact absurd ((hm hk).trans_lt ((hω k).resolve_right h2)) (not_lt.2 h1)

variable (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
  (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
include hT hZ hinc

/-- **The points are stopping times** of the natural filtration (indexed by finite times). -/
theorem isStoppingTime_mppTime (n : ℕ) :
    IsStoppingTime (mppFiltrationNNReal hT hZ) fun ω => (T n ω : WithTop ℝ≥0) := by
  intro i
  have h := measurableSet_mppFiltration_le_ne_top hT hZ hinc n (le_refl (i : ℝ≥0∞))
  have hs : {ω | (T n ω : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} =
      {ω | T n ω ≤ i ∧ T n ω ≠ ⊤} := by
    ext ω
    exact ⟨fun h => ⟨h, ne_top_of_le_ne_top ENNReal.coe_ne_top h⟩, fun h => h.1⟩
  change MeasurableSet[mppFiltration hT hZ i] {ω | (T n ω : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)}
  rw [hs]
  exact h

/-- **The stochastic interval `[[0, Tₙ]]` is predictable.** -/
theorem measurableSet_predictable_le_mppTime (n : ℕ) :
    MeasurableSet[(mppFiltration hT hZ).predictable] {x : ℝ≥0∞ × Ω | x.1 ≤ T n x.2} := by
  set q : ℚ → ℝ≥0∞ := fun p => ((Real.toNNReal p : ℝ≥0) : ℝ≥0∞) with hq
  have hc : {x : ℝ≥0∞ × Ω | x.1 ≤ T n x.2}ᶜ =
      ⋃ p : ℚ, Ioi (q p) ×ˢ {ω | T n ω ≤ q p ∧ T n ω ≠ ⊤} := by
    ext ⟨r, ω⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion, mem_prod, mem_Ioi]
    constructor
    · intro h
      obtain ⟨p, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
      exact ⟨p, h2, h1.le, ne_top_of_le_ne_top ENNReal.coe_ne_top h1.le⟩
    · rintro ⟨p, h1, h2, -⟩
      exact h2.trans_lt h1
  rw [← compl_compl {x : ℝ≥0∞ × Ω | x.1 ≤ T n x.2}, hc]
  refine @MeasurableSet.compl _ _ (mppFiltration hT hZ).predictable
    (@MeasurableSet.iUnion _ _ (mppFiltration hT hZ).predictable _ _ fun p => ?_)
  exact measurableSet_predictable_Ioi_prod
    (measurableSet_mppFiltration_le_ne_top hT hZ hinc n le_rfl)

/-- The stopped count `ξ([0, t ∧ Tₙ] × A)` is `𝓕_t`-measurable. -/
theorem measurable_mppCounting_Iic_min (n : ℕ) (t : ℝ≥0∞) {A : Set E} (hA : MeasurableSet A) :
    Measurable[mppFiltration hT hZ t] fun ω => mppCounting T Z ω (Iic (min t (T n ω)) ×ˢ A) := by
  have hfun : (fun ω => mppCounting T Z ω (Iic (min t (T n ω)) ×ˢ A)) = fun ω =>
      ∑ k ∈ Finset.range n,
        {ω | T (k + 1) ω ≤ t ∧ T (k + 1) ω ≠ ⊤ ∧ Z (k + 1) ω ∈ A}.indicator 1 ω :=
    funext fun ω => mppCounting_Iic_min_eq_sum (hinc ω) n t hA
  rw [hfun]
  let _ : MeasurableSpace Ω := mppFiltration hT hZ t
  refine Finset.measurable_sum _ fun k _ => measurable_const.indicator ?_
  have h := measurableSet_mppHist_mem hT hZ hinc (k + 1) t
    (C := (fun y : Fin (k + 1 + 1) → ℝ≥0∞ × E => (y (Fin.last (k + 1))).2) ⁻¹' A)
    (hA.preimage (measurable_snd.comp (measurable_pi_apply _)))
  exact h

/-- **The points form a localising sequence** when there is no explosion: `(Tₙ)` are stopping
times, monotone, and tend to `∞` almost surely as soon as `supₙ Tₙ = ∞` almost surely. -/
theorem isLocalizingSequence_mppTime {P : Measure Ω}
    (hexpl : ∀ᵐ ω ∂P, ⨆ n, T n ω = ⊤) :
    IsLocalizingSequence (mppFiltrationNNReal hT hZ)
      (fun n ω => (T n ω : WithTop ℝ≥0)) P where
  isStoppingTime n := isStoppingTime_mppTime hT hZ hinc n
  mono := ae_of_all _ fun ω => monotone_of_mem_mppIncreasing (hinc ω)
  tendsto_top := by
    filter_upwards [hexpl] with ω hω
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => absurd ha not_top_lt⟩
    have ha' : (a : ℝ≥0∞) < ⨆ n, T n ω := by rw [hω]; exact ha
    obtain ⟨m, hm⟩ := lt_iSup_iff.1 ha'
    exact eventually_atTop.2 ⟨m, fun k hk =>
      hm.trans_le (monotone_of_mem_mppIncreasing (hinc ω) hk)⟩

end MPP

section Compensator

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

/-- On increasing outcomes, the stopped compensator `ν([0, t ∧ Tₙ] × A)` is the finite sum
`∑_{k < n} L_{Gₖ(Yₖ)}((Tₖ, Tₖ₊₁ ∧ t] × A)`. -/
theorem mppCompensator_Iic_min_eq_sum (P : Measure Ω) [IsFiniteMeasure P] {ω : Ω}
    (hω : ω ∈ mppIncreasing T) (n : ℕ) (t : ℝ≥0∞) {A : Set E} (hA : MeasurableSet A) :
    mppCompensator T Z P ω (Iic (min t (T n ω)) ×ˢ A) = ∑ k ∈ Finset.range n,
      markedHazard (condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω))
        (Ioc (T k ω) (min (T (k + 1) ω) t) ×ˢ A) := by
  have hm := monotone_of_mem_mppIncreasing hω
  rw [mppCompensator_Iic_prod P ω _ hA, tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : T (k + 1) ω ≤ T n ω := hm (Finset.mem_range.1 hk)
    rw [min_left_comm, min_eq_left hkn, min_comm]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Ioc_eq_empty (not_lt.2 ((min_le_right _ _).trans ((min_le_right _ _).trans (hm hk)))),
      empty_prod, measure_empty]

/-- The process `M_t = ξ([0, t] × A) - ν([0, t] × A)` stopped at `Tₙ`, in the sense of
Mathlib's `stoppedProcess`, is `ξ([0, t ∧ Tₙ] × A) - ν([0, t ∧ Tₙ] × A)`. -/
theorem stoppedProcess_mppCounting_sub_mppCompensator (P : Measure Ω) [IsFiniteMeasure P]
    (n : ℕ) (A : Set E) :
    stoppedProcess (fun (t : ℝ≥0) ω => (mppCounting T Z ω (Iic (t : ℝ≥0∞) ×ˢ A)).toReal -
      (mppCompensator T Z P ω (Iic (t : ℝ≥0∞) ×ˢ A)).toReal) (fun ω => (T n ω : WithTop ℝ≥0)) =
    fun (t : ℝ≥0) ω => (mppCounting T Z ω (Iic (min (t : ℝ≥0∞) (T n ω)) ×ˢ A)).toReal -
      (mppCompensator T Z P ω (Iic (min (t : ℝ≥0∞) (T n ω)) ×ˢ A)).toReal := by
  funext t ω
  simp only [stoppedProcess, coe_untopA_min]

variable (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
  (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
include hT hZ hinc

/-- The hazard mass `L_{Gₖ(Yₖ)}((Tₖ, Tₖ₊₁ ∧ t] × A)` is `𝓕_t`-measurable. -/
theorem measurable_markedHazard_mppHist_Ioc_min (P : Measure Ω) [IsFiniteMeasure P] (k : ℕ)
    (t : ℝ≥0∞) {A : Set E} (hA : MeasurableSet A) :
    Measurable[mppFiltration hT hZ t] fun ω =>
      markedHazard (condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω))
        (Ioc (T k ω) (min (T (k + 1) ω) t) ×ˢ A) := by
  set D : Set Ω := {ω | T k ω ≤ t ∧ T k ω ≠ ⊤} with hD
  have hDm : MeasurableSet[mppFiltration hT hZ t] D :=
    measurableSet_mppFiltration_le_ne_top hT hZ hinc k le_rfl
  have hind : (fun ω => markedHazard (condDistrib (mppNext T Z k) (mppHist T Z k) P
      (mppHist T Z k ω)) (Ioc (T k ω) (min (T (k + 1) ω) t) ×ˢ A)) =
      D.indicator fun ω => markedHazard (condDistrib (mppNext T Z k) (mppHist T Z k) P
        (mppHist T Z k ω)) (Ioc (T k ω) (min (T (k + 1) ω) t) ×ˢ A) := by
    funext ω
    by_cases hω : ω ∈ D
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω, Ioc_eq_empty, empty_prod, measure_empty]
      intro hlt
      exact hω ⟨hlt.le.trans (min_le_right _ _),
        (hlt.trans_le ((min_le_right _ _).trans le_top)).ne⟩
  rw [hind]
  refine measurable_indicator_of_comapOn_id hDm ?_
  have hY := measurable_comapOn_mppFiltration_mppHist hT hZ hinc k t
  have hTk : Measurable[@comapOn Ω Ω (mppFiltration hT hZ t) id D] (T k) := by
    have h := (measurable_fst.comp (measurable_pi_apply (Fin.last k))).comp hY
    exact h
  have hmin := (measurable_min_mppFiltration hT hZ hinc (k + 1) t).mono
    (le_comapOn_id (mppFiltration hT hZ t) D) le_rfl
  have hG := measurable_markedHazard_Ioc_prod (condDistrib (mppNext T Z k) (mppHist T Z k) P) hA
  have hcomp := hG.comp ((hY.prodMk hTk).prodMk hmin)
  exact hcomp

/-- The stopped compensator `ν([0, t ∧ Tₙ] × A)` is `𝓕_t`-measurable. -/
theorem measurable_mppCompensator_Iic_min (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ)
    (t : ℝ≥0∞) {A : Set E} (hA : MeasurableSet A) :
    Measurable[mppFiltration hT hZ t] fun ω =>
      mppCompensator T Z P ω (Iic (min t (T n ω)) ×ˢ A) := by
  have hfun : (fun ω => mppCompensator T Z P ω (Iic (min t (T n ω)) ×ˢ A)) = fun ω =>
      ∑ k ∈ Finset.range n, markedHazard (condDistrib (mppNext T Z k) (mppHist T Z k) P
        (mppHist T Z k ω)) (Ioc (T k ω) (min (T (k + 1) ω) t) ×ˢ A) :=
    funext fun ω => mppCompensator_Iic_min_eq_sum P (hinc ω) n t hA
  rw [hfun]
  let _ : MeasurableSpace Ω := mppFiltration hT hZ t
  exact Finset.measurable_sum _ fun k _ =>
    measurable_markedHazard_mppHist_Ioc_min hT hZ hinc P k t hA

/-- **Martingale increments of the stopped process.** For `F ∈ 𝓕_s` and a measurable set of
marks `A`, `E[1_F ξ((s ∧ Tₙ, u ∧ Tₙ] × A)] = E[1_F ν((s ∧ Tₙ, u ∧ Tₙ] × A)]`. -/
theorem setLIntegral_mppCounting_Ioc_min_eq {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ)
    {s u : ℝ≥0∞} {F : Set Ω} (hF : MeasurableSet[mppFiltration hT hZ s] F) {A : Set E}
    (hA : MeasurableSet A) :
    ∫⁻ ω in F, mppCounting T Z ω (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A) ∂P =
      ∫⁻ ω in F, mppCompensator T Z P ω (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A) ∂P := by
  have hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤ := ae_of_all _ hinc
  set S : Set ((ℝ≥0∞ × Ω) × E) :=
    ((Ioc s u ×ˢ F) ∩ {x : ℝ≥0∞ × Ω | x.1 ≤ T n x.2}) ×ˢ A with hSdef
  have hS : MeasurableSet[(mppFiltration hT hZ).predictable.prod inferInstance] S :=
    @MeasurableSet.prod _ _ (mppFiltration hT hZ).predictable _ _ _
      (@MeasurableSet.inter _ (mppFiltration hT hZ).predictable _ _
        (measurableSet_predictable_Ioc_prod s u hF)
        (measurableSet_predictable_le_mppTime hT hZ hinc n)) hA
  have hHm : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      (S.indicator (1 : (ℝ≥0∞ × Ω) × E → ℝ≥0∞)) :=
    let _ : MeasurableSpace ((ℝ≥0∞ × Ω) × E) :=
      (mppFiltration hT hZ).predictable.prod inferInstance
    measurable_one.indicator hS
  have key := lintegral_mppCounting_eq_lintegral_mppCompensator_of_predictable hT hZ hmono hHm
  have hcalc : ∀ (M : Measure (ℝ≥0∞ × E)) (ω : Ω), ∫⁻ q, S.indicator 1 ((q.1, ω), q.2) ∂M =
      F.indicator 1 ω * M (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A) := by
    intro M ω
    have hm : MeasurableSet (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A) :=
      measurableSet_Ioc.prod hA
    have : (fun q : ℝ≥0∞ × E => S.indicator (1 : (ℝ≥0∞ × Ω) × E → ℝ≥0∞) ((q.1, ω), q.2)) =
        fun q => F.indicator 1 ω *
          (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A).indicator 1 q := by
      funext q
      rcases q with ⟨r, z⟩
      have hiff : (r ∈ Ioc s u ∧ r ≤ T n ω) ↔ r ∈ Ioc (min s (T n ω)) (min u (T n ω)) := by
        simp only [mem_Ioc, min_lt_iff, le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨Or.inl h1, h2, h3⟩
        · rintro ⟨h1 | h1, h2, h3⟩
          · exact ⟨⟨h1, h2⟩, h3⟩
          · exact absurd h1 (not_lt.2 h3)
      have hiff' : ((r, ω), z) ∈ S ↔
          ω ∈ F ∧ (r, z) ∈ Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A := by
        simp only [hSdef, mem_prod, mem_inter_iff, mem_ofPred_eq, ← hiff]
        tauto
      by_cases hω : ω ∈ F
      · by_cases hr : (r, z) ∈ Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A
        · rw [indicator_of_mem (hiff'.2 ⟨hω, hr⟩), indicator_of_mem hω, indicator_of_mem hr]
          simp
        · rw [indicator_of_notMem (fun h => hr (hiff'.1 h).2), indicator_of_notMem hr, mul_zero]
      · rw [indicator_of_notMem (fun h => hω (hiff'.1 h).1), indicator_of_notMem hω, zero_mul]
    rw [this, lintegral_const_mul _ (measurable_one.indicator hm), lintegral_indicator_one hm]
  simp_rw [hcalc] at key
  have hFm : MeasurableSet F := (mppFiltration hT hZ).le s F hF
  have hind : ∀ g : Ω → ℝ≥0∞, (fun ω => F.indicator 1 ω * g ω) = F.indicator g := by
    intro g
    funext ω
    by_cases hω : ω ∈ F <;> simp [hω]
  rw [← lintegral_indicator hFm, ← lintegral_indicator hFm,
    ← hind fun ω => mppCounting T Z ω (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A),
    ← hind fun ω => mppCompensator T Z P ω (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A)]
  exact key

/-- **The stopped compensated counting process is a martingale** (Jacod 1975, Theorem 2.1).
Let the points be increasing for every outcome, marks in a standard Borel space and `A` a
measurable set of marks. For every `n`, `t ↦ ξ([0, t ∧ Tₙ] × A) - ν([0, t ∧ Tₙ] × A)`,
`t ∈ [0, ∞)`, is a martingale with respect to the natural filtration. No integrability
hypothesis is needed: `ξ([0, Tₙ] × E) < n + 1`. -/
theorem martingale_mppCounting_sub_mppCompensator_min {P : Measure Ω} [IsFiniteMeasure P]
    (n : ℕ) {A : Set E} (hA : MeasurableSet A) :
    Martingale (fun (t : ℝ≥0) ω =>
      (mppCounting T Z ω (Iic (min (t : ℝ≥0∞) (T n ω)) ×ˢ A)).toReal -
        (mppCompensator T Z P ω (Iic (min (t : ℝ≥0∞) (T n ω)) ×ˢ A)).toReal)
      (mppFiltrationNNReal hT hZ) P := by
  set 𝓕 := mppFiltrationNNReal hT hZ with h𝓕
  set X : ℝ≥0∞ → Ω → ℝ≥0∞ := fun u ω => mppCounting T Z ω (Iic (min u (T n ω)) ×ˢ A) with hX
  set V : ℝ≥0∞ → Ω → ℝ≥0∞ := fun u ω =>
    mppCompensator T Z P ω (Iic (min u (T n ω)) ×ˢ A) with hV
  set dX : ℝ≥0∞ → ℝ≥0∞ → Ω → ℝ≥0∞ := fun s u ω =>
    mppCounting T Z ω (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A) with hdX
  set dV : ℝ≥0∞ → ℝ≥0∞ → Ω → ℝ≥0∞ := fun s u ω =>
    mppCompensator T Z P ω (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A) with hdV
  have hXm : ∀ u : ℝ≥0, Measurable[𝓕 u] (X u) :=
    fun u => measurable_mppCounting_Iic_min hT hZ hinc n u hA
  have hVm : ∀ u : ℝ≥0, Measurable[𝓕 u] (V u) :=
    fun u => measurable_mppCompensator_Iic_min hT hZ hinc P n u hA
  have hXm' : ∀ u : ℝ≥0, Measurable (X u) := fun u => (hXm u).mono (𝓕.le u) le_rfl
  have hVm' : ∀ u : ℝ≥0, Measurable (V u) := fun u => (hVm u).mono (𝓕.le u) le_rfl
  have hadd : ∀ (M : Ω → Measure (ℝ≥0∞ × E)) (s u : ℝ≥0∞) (ω : Ω), s ≤ u →
      M ω (Iic (min u (T n ω)) ×ˢ A) = M ω (Iic (min s (T n ω)) ×ˢ A) +
        M ω (Ioc (min s (T n ω)) (min u (T n ω)) ×ˢ A) :=
    fun M s u ω hsu => measure_Iic_prod_eq_add _ (min_le_min_right _ hsu) hA
  have hX0 : ∀ ω, X 0 ω = 0 := fun ω => by
    simp only [hX, zero_le, min_eq_left]
    exact mppCounting_Iic_zero (hinc ω) hA
  have hV0 : ∀ ω, V 0 ω = 0 := fun ω => by
    simp only [hV, zero_le, min_eq_left]
    exact mppCompensator_Iic_zero P ω hA
  have hXint : ∀ u : ℝ≥0, ∫⁻ ω, X u ω ∂P ≠ ∞ := by
    intro u
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩) (measure_ne_top P univ))
      ((lintegral_mono fun ω => ?_).trans_eq (lintegral_const _))
    exact ((measure_mono (Set.prod_mono (Iic_subset_Iic.2 (min_le_right _ _))
      (subset_univ A))).trans (mppCounting_Iic_mppTime_lt (hinc ω) n).le)
  have hVint : ∀ u : ℝ≥0, ∫⁻ ω, V u ω ∂P ≠ ∞ := by
    intro u
    have h := setLIntegral_mppCounting_Ioc_min_eq hT hZ hinc (P := P) n (s := 0) (u := u)
      MeasurableSet.univ hA
    rw [Measure.restrict_univ] at h
    have hXe : ∫⁻ ω, X u ω ∂P = ∫⁻ ω, dX 0 u ω ∂P := lintegral_congr fun ω => by
      have h0 : mppCounting T Z ω (Iic (min 0 (T n ω)) ×ˢ A) = 0 := hX0 ω
      have h1 := hadd (mppCounting T Z) 0 u ω zero_le
      rw [h0, zero_add] at h1
      exact h1
    have hVe : ∫⁻ ω, V u ω ∂P = ∫⁻ ω, dV 0 u ω ∂P := lintegral_congr fun ω => by
      have h0 : mppCompensator T Z P ω (Iic (min 0 (T n ω)) ×ˢ A) = 0 := hV0 ω
      have h1 := hadd (mppCompensator T Z P) 0 u ω zero_le
      rw [h0, zero_add] at h1
      exact h1
    rw [hVe, ← h, ← hXe]
    exact hXint u
  have hMint : ∀ u : ℝ≥0, Integrable (fun ω => (X u ω).toReal - (V u ω).toReal) P := fun u =>
    (integrable_toReal_of_lintegral_ne_top (hXm' u).aemeasurable (hXint u)).sub
      (integrable_toReal_of_lintegral_ne_top (hVm' u).aemeasurable (hVint u))
  have hXI : ∀ u : ℝ≥0, Integrable (fun ω => (X u ω).toReal) P := fun u =>
    integrable_toReal_of_lintegral_ne_top (hXm' u).aemeasurable (hXint u)
  have hVI : ∀ u : ℝ≥0, Integrable (fun ω => (V u ω).toReal) P := fun u =>
    integrable_toReal_of_lintegral_ne_top (hVm' u).aemeasurable (hVint u)
  have hMm : ∀ u : ℝ≥0, StronglyMeasurable[𝓕 u] fun ω => (X u ω).toReal - (V u ω).toReal :=
    fun u => ((hXm u).ennreal_toReal.sub (hVm u).ennreal_toReal).stronglyMeasurable
  have hset : ∀ (s : Set Ω) (f : Ω → ℝ≥0∞), Measurable f → ∫⁻ ω, f ω ∂P ≠ ∞ →
      ∫ ω in s, (f ω).toReal ∂P = (∫⁻ ω in s, f ω ∂P).toReal := by
    intro s f hf hfint
    exact integral_toReal hf.aemeasurable.restrict
      (ae_restrict_of_ae (ae_lt_top hf hfint))
  refine ⟨hMm, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le i) (hMint j)
    (fun s _ _ => (hMint i).integrableOn) (fun s hs _ => ?_) (hMm i).aestronglyMeasurable).symm
  have hij' : (i : ℝ≥0∞) ≤ j := ENNReal.coe_le_coe.2 hij
  rw [integral_sub (hXI i).integrableOn (hVI i).integrableOn,
    integral_sub (hXI j).integrableOn (hVI j).integrableOn, hset s _ (hXm' i) (hXint i),
    hset s _ (hVm' i) (hVint i), hset s _ (hXm' j) (hXint j), hset s _ (hVm' j) (hVint j)]
  have hXadd : ∫⁻ ω in s, X j ω ∂P = ∫⁻ ω in s, X i ω ∂P + ∫⁻ ω in s, dX i j ω ∂P := by
    rw [← lintegral_add_left (hXm' i)]
    exact lintegral_congr fun ω => hadd _ i j ω hij'
  have hVadd : ∫⁻ ω in s, V j ω ∂P = ∫⁻ ω in s, V i ω ∂P + ∫⁻ ω in s, dV i j ω ∂P := by
    rw [← lintegral_add_left (hVm' i)]
    exact lintegral_congr fun ω => hadd _ i j ω hij'
  have hfinX := ne_top_of_le_ne_top (hXint j) (setLIntegral_le_lintegral s (X j))
  have hfinV := ne_top_of_le_ne_top (hVint j) (setLIntegral_le_lintegral s (V j))
  rw [hXadd] at hfinX ⊢
  rw [hVadd] at hfinV ⊢
  have hinc' : ∫⁻ ω in s, dX i j ω ∂P = ∫⁻ ω in s, dV i j ω ∂P :=
    setLIntegral_mppCounting_Ioc_min_eq hT hZ hinc n hs hA
  rw [hinc'] at hfinX ⊢
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 hfinX).1 (ENNReal.add_ne_top.1 hfinX).2,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 hfinV).1 (ENNReal.add_ne_top.1 hfinV).2]
  ring

/-- **The compensated counting process stopped at `Tₙ` is a martingale**, in the form of
Mathlib's `stoppedProcess`, with no integrability hypothesis. -/
theorem martingale_stoppedProcess_mppCounting_sub_mppCompensator {P : Measure Ω}
    [IsFiniteMeasure P] (n : ℕ) {A : Set E} (hA : MeasurableSet A) :
    Martingale (stoppedProcess (fun (t : ℝ≥0) ω =>
      (mppCounting T Z ω (Iic (t : ℝ≥0∞) ×ˢ A)).toReal -
        (mppCompensator T Z P ω (Iic (t : ℝ≥0∞) ×ˢ A)).toReal) (fun ω => (T n ω : WithTop ℝ≥0)))
      (mppFiltrationNNReal hT hZ) P := by
  rw [stoppedProcess_mppCounting_sub_mppCompensator P n A]
  exact martingale_mppCounting_sub_mppCompensator_min hT hZ hinc n hA

/-- **The compensated counting process is a local martingale** (Jacod 1975, Theorem 2.1).
Let the points be increasing for every outcome, marks in a standard Borel space, `A` a
measurable set of marks, and assume no explosion: `supₙ Tₙ = ∞` almost surely. Then
`M_t = ξ([0, t] × A) - ν([0, t] × A)`, `t ∈ [0, ∞)`, is a local martingale of the natural
filtration, with localising sequence `(Tₙ)`. No integrability hypothesis is needed. -/
theorem locally_martingale_mppCounting_sub_mppCompensator {P : Measure Ω} [IsFiniteMeasure P]
    {A : Set E} (hA : MeasurableSet A) (hexpl : ∀ᵐ ω ∂P, ⨆ n, T n ω = ⊤) :
    Locally (fun Y => Martingale Y (mppFiltrationNNReal hT hZ) P) (mppFiltrationNNReal hT hZ)
      (fun (t : ℝ≥0) ω => (mppCounting T Z ω (Iic (t : ℝ≥0∞) ×ˢ A)).toReal -
        (mppCompensator T Z P ω (Iic (t : ℝ≥0∞) ×ˢ A)).toReal) P := by
  refine ⟨fun n ω => (T n ω : WithTop ℝ≥0), isLocalizingSequence_mppTime hT hZ hinc hexpl,
    fun n => ?_⟩
  have h := martingale_stoppedProcess_mppCounting_sub_mppCompensator hT hZ hinc (P := P) n hA
  convert h using 1
  funext t ω
  rw [stoppedProcess_mppCounting_sub_mppCompensator P n A]
  simp only [stoppedProcess]
  by_cases hω : ω ∈ {ω | (⊥ : WithTop ℝ≥0) < (T n ω : WithTop ℝ≥0)}
  · rw [indicator_of_mem hω, coe_untopA_min]
  · rw [indicator_of_notMem hω]
    have h1 : ¬(0 : ℝ≥0∞) < T n ω := hω
    have h0 : T n ω = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h1)
    simp only [h0, zero_le, min_eq_right, mppCounting_Iic_zero (hinc ω) hA,
      mppCompensator_Iic_zero P ω hA, ENNReal.toReal_zero, sub_zero]

end Compensator

/-! ### Uniqueness of the compensator in the integrated form -/

section Uniqueness

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E}

/-- **Uniqueness of the compensator, integrated form.** If two random measures `ν`, `ν'` both
satisfy `E ∫ H dξ = E ∫ H dν` for every non-negative predictable `H`, then
`E ∫ H dν = E ∫ H dν'` for every such `H`. -/
theorem lintegral_eq_of_isCompensator (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) {P : Measure Ω} {ν ν' : Ω → Measure (ℝ≥0∞ × E)}
    (hν : ∀ H : (ℝ≥0∞ × Ω) × E → ℝ≥0∞,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] H →
      ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(mppCounting T Z ω) ∂P =
        ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(ν ω) ∂P)
    (hν' : ∀ H : (ℝ≥0∞ × Ω) × E → ℝ≥0∞,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] H →
      ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(mppCounting T Z ω) ∂P =
        ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(ν' ω) ∂P)
    {H : (ℝ≥0∞ × Ω) × E → ℝ≥0∞}
    (hH : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] H) :
    ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(ν ω) ∂P = ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(ν' ω) ∂P :=
  (hν H hH).symm.trans (hν' H hH)

end Uniqueness

end ProbabilityTheory.MarkedPointProcess
