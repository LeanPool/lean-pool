/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessExistence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Girsanov's theorem for marked point processes (Jacod 1975)

Let `G` be the law of the next point `(T, Z)` on `[0, ∞] × E` and `L = L_G` its hazard measure.
For an admissible measurable factor `y ≥ 0`, this file constructs a tilted law, computes its
density with respect to `G`, and assembles those densities into the likelihood ratio on `σ(Yₙ)`.
Here `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}` and the factor on the `n`-th stratum is `yₙ(Yₙ, t, z)`.

Admissibility requires that the hazard have no time atoms, that `G` use a fixed mark at infinity,
and that the tilted hazard have infinite total mass whenever `G` has no mass at infinity.
Each finite time with finite cumulative tilted hazard must have a right neighbourhood of
finite cumulative tilted hazard.

With `Λ(t) = μ([0, t) × E)` and `S(t) = e^{-Λ(t)}` (`hazardSurvival`, with `e^{-∞} = 0`), the law
with hazard measure `μ` is `S(t) μ(dt, dz)` plus the mass `S(∞)` at `(∞, z₀)` (`hazardLaw`). The key
fact is the exponential formula `∫_{[0, t)} e^{-Λ} dΛ + e^{-Λ(t)} = 1` for an atomless time
measure, proved by pushing the measure forward by its distribution function onto Lebesgue measure.
The right-neighbourhood condition holds when `y` is bounded or when `y L` is finite on bounded
time intervals.

## Main results

* `lintegral_expNeg_measure_Iio_add`, `setLIntegral_Iio_expNeg_add`: the exponential formula
  (Volterra equation of `e^{-Λ}`) for an atomless measure on `[0, ∞]`.
* `hazardLaw_Ici_prod`, `isProbabilityMeasure_hazardLaw`, `markedHazard_hazardLaw`: `hazardLaw μ z₀`
  is a probability law with survival function `e^{-Λ}` and hazard measure `μ` where `Λ < ∞`
  (everywhere if `μ` is finite on bounded intervals, `markedHazard_hazardLaw_of_lt_top`).
* `markedSurvival_eq_expNeg`, `hazardLaw_markedHazard`: if `L_G` has no atoms,
  `G([t, ∞] × E) = e^{-L_G([0, t) × E)}`. With a fixed mark at infinity, `hazardLaw` recovers `G`.
* `hazardLaw_withDensity_eq_withDensity`, `lintegral_hazardLaw_withDensity`: **Girsanov's theorem
  for one point**: the admissible tilted law `Gʸ` is `G` with density
  `markedGirsanovDensity G y`, equal to `y(t, z) Sʸ(t) / S(t)` for `t < ∞` and `Sʸ(∞) / S(∞)` at
  `t = ∞`.
* `markedGirsanovDensity_eq_mul_exp`: Jacod's formula
  `dGʸ/dG (t, z) = y(t, z) exp(-∫_{[0, t) × E} (y - 1) dL_G)` where these masses are finite.
* `map_mppHist_mppLaw_girsanovKernel`, `lintegral_mppLaw_girsanovKernel`: **Girsanov's theorem for
  marked point processes**: on `σ(Yₙ)`, the law `Pʸ` built from the kernels `Gʸₙ` has density
  `Lₙ(Yₙ) = ∏_{k < n} dGʸₖ(Yₖ)/dGₖ(Yₖ) (Tₖ₊₁, Zₖ₊₁)` with respect to `P` (`mppGirsanovDensity`).
* `map_mppHist_mppLaw_girsanovKernel_absolutelyContinuous`: `Pʸ ≪ P` on `σ(Yₙ)`.
* `lintegral_mppCounting_eq_lintegral_girsanov`: for later-time kernels with tilted cumulative
  hazards finite at every finite time, the stratum integrands satisfy the compensator identity
  for `y ν`.
* `eq_mppLaw_girsanovKernel_iff`: with this finiteness hypothesis, the initial law and the
  tilted next-point hazards characterize `Pʸ` among laws with the fixed mark at infinity.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (§4–5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### The negative exponential as a Lebesgue integral -/

section ExpNeg

theorem coe_expNeg_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (ENNReal.expNeg x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x.toReal)) := by
  lift x to ℝ≥0 using hx
  rw [ENNReal.expNeg_coe]
  rfl

theorem lintegral_Ioi_ofReal_exp_neg (a : ℝ) :
    ∫⁻ r in Ioi a, ENNReal.ofReal (Real.exp (-r)) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi]

theorem lintegral_Ici_ofReal_exp_neg (a : ℝ) :
    ∫⁻ r in Ici a, ENNReal.ofReal (Real.exp (-r)) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, lintegral_Ioi_ofReal_exp_neg]

/-- `e^{-x} = ∫_{x < r} e^{-r} dr`, including `x = ∞`. -/
theorem coe_expNeg_eq_lintegral_lt (x : ℝ≥0∞) :
    (ENNReal.expNeg x : ℝ≥0∞) =
      ∫⁻ r, {r : ℝ | x < ENNReal.ofReal r}.indicator
        (fun r => ENNReal.ofReal (Real.exp (-r))) r := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  have hset : {r : ℝ | x < ENNReal.ofReal r} = Ioi x.toReal := by
    ext r
    exact ENNReal.lt_ofReal_iff_toReal_lt hx
  rw [hset, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_ofReal_exp_neg,
    coe_expNeg_of_ne_top hx]

/-- `e^{-x} = ∫_{r ≥ 0, x ≤ r} e^{-r} dr`, including `x = ∞`. -/
theorem coe_expNeg_eq_lintegral_le (x : ℝ≥0∞) :
    (ENNReal.expNeg x : ℝ≥0∞) = ∫⁻ r, {r : ℝ | 0 ≤ r ∧ x ≤ ENNReal.ofReal r}.indicator
      (fun r => ENNReal.ofReal (Real.exp (-r))) r := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  have hset : {r : ℝ | 0 ≤ r ∧ x ≤ ENNReal.ofReal r} = Ici x.toReal := by
    ext r
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hr, h⟩
      exact (ENNReal.le_ofReal_iff_toReal_le hx hr).1 h
    · intro h
      have hr : 0 ≤ r := ENNReal.toReal_nonneg.trans h
      exact ⟨hr, (ENNReal.le_ofReal_iff_toReal_le hx hr).2 h⟩
  rw [hset, lintegral_indicator measurableSet_Ici, lintegral_Ici_ofReal_exp_neg,
    coe_expNeg_of_ne_top hx]

end ExpNeg

/-! ### The exponential formula for an atomless time measure -/

section TimeMeasure

variable {ν : Measure ℝ≥0∞}

/-- **Level sets of a continuous distribution function.** If `ν` has no atoms and every time
of finite cumulative mass has a right neighbourhood of finite cumulative mass, then
`F(u) = ν([0, u))` pushes `ν` to Lebesgue measure on `[0, ν([0, ∞]))`:
`ν {u | F(u) < x} = min x (ν [0, ∞])`. -/
theorem measure_setOf_measure_Iio_lt (hatom : ∀ t, ν {t} = 0)
    (hopen : ∀ t < ⊤, ν (Iio t) < ⊤ → ∃ v, t < v ∧ ν (Iio v) < ⊤) (x : ℝ≥0∞) :
    ν {u | ν (Iio u) < x} = min x (ν univ) := by
  set F : ℝ≥0∞ → ℝ≥0∞ := fun u => ν (Iio u) with hFdef
  have hFmono : Monotone F := fun a b h => measure_mono (Iio_subset_Iio h)
  set A := {u | F u < x} with hAdef
  set c := sSup A with hcdef
  have hlow : ∀ u, u < c → u ∈ A := fun u hu => by
    obtain ⟨a, ha, hua⟩ := lt_sSup_iff.1 hu
    exact lt_of_le_of_lt (hFmono hua.le) ha
  have hIic : ∀ u, ν (Iic u) = F u := fun u => by
    rw [← Iio_union_right, measure_union (disjoint_left.2 fun _ h h' => (ne_of_lt h) h')
      (measurableSet_singleton u), hatom, add_zero]
  by_cases hc : c ∈ A
  · have hctop : c = ⊤ := by
      by_contra hne
      have hclt : c < ⊤ := lt_top_iff_ne_top.2 hne
      obtain ⟨v, hcv, hv⟩ := hopen c hclt (lt_of_lt_of_le hc le_top)
      obtain ⟨w, hw_anti, hw, hwlim⟩ := exists_seq_strictAnti_tendsto' hcv
      have hinter : ⋂ n, Iio (w n) = Iic c := by
        ext u
        simp only [mem_iInter, mem_Iio, mem_Iic]
        refine ⟨fun h => ge_of_tendsto' hwlim fun n => (h n).le, fun h n => ?_⟩
        exact lt_of_le_of_lt h (hw n).1
      have hlim := tendsto_measure_iInter_atTop (μ := ν)
        (fun n => measurableSet_Iio.nullMeasurableSet) (fun m n hmn => Iio_subset_Iio
          (hw_anti.antitone hmn)) ⟨0, (lt_of_le_of_lt (hFmono (hw 0).2.le) hv).ne⟩
      rw [hinter, hIic] at hlim
      have hge : ∀ n, x ≤ F (w n) := fun n => by
        by_contra h
        exact absurd (le_sSup (show w n ∈ A from not_le.1 h)) (not_le.2 (hw n).1)
      exact absurd (ge_of_tendsto' hlim hge) (not_le.2 hc)
    have hA : A = univ := eq_univ_of_forall fun u => by
      rcases (le_top : u ≤ ⊤).lt_or_eq with h | h
      · exact hlow u (hctop ▸ h)
      · exact (h.trans hctop.symm) ▸ hc
    have huniv : ν univ = F ⊤ := by rw [← hIic, Iic_top]
    have hc' : F ⊤ < x := hctop ▸ hc
    rw [hA, min_eq_right (huniv ▸ hc'.le)]
  · have hA : A = Iio c := by
      ext u
      refine ⟨fun hu => lt_of_le_of_ne (le_sSup hu) fun h => hc (by rw [hcdef, ← h]; exact hu),
        hlow u⟩
    have hle : F c ≤ x := by
      rcases eq_or_ne c 0 with h0 | h0
      · simp [hFdef, h0]
      obtain ⟨u, hu_mono, hu, hulim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
      have hunion : Iio c = ⋃ n, Iic (u n) := by
        ext v
        simp only [mem_iUnion, mem_Iic, mem_Iio]
        refine ⟨fun hv => ?_, fun ⟨n, hn⟩ => lt_of_le_of_lt hn (hu n).2⟩
        obtain ⟨n, hn⟩ := (hulim.eventually (lt_mem_nhds hv)).exists
        exact ⟨n, hn.le⟩
      rw [hFdef]
      dsimp only
      rw [hunion, Monotone.measure_iUnion fun m n hmn => Iic_subset_Iic.2 (hu_mono.monotone hmn)]
      exact iSup_le fun n => (hIic (u n)).trans_le (hlow _ (hu n).2).le
    have hxF : x ≤ F c := not_lt.1 hc
    rw [hA]
    change F c = min x (ν univ)
    rw [le_antisymm hle hxF, min_eq_left (hxF.trans (measure_mono (subset_univ _)))]

theorem volume_setOf_lt_min (r : ℝ) (M : ℝ≥0∞) :
    volume {s : ℝ | 0 ≤ s ∧ s < r ∧ ENNReal.ofReal s < M} = min (ENNReal.ofReal r) M := by
  rcases eq_or_ne M ⊤ with rfl | hM
  · have : {s : ℝ | 0 ≤ s ∧ s < r ∧ ENNReal.ofReal s < ⊤} = Ico 0 r := by
      ext s
      simp [ENNReal.ofReal_lt_top]
    rw [this, Real.volume_Ico, sub_zero, min_eq_left le_top]
  · have : {s : ℝ | 0 ≤ s ∧ s < r ∧ ENNReal.ofReal s < M} = Ico 0 (min r M.toReal) := by
      ext s
      simp only [mem_ofPred_eq, mem_Ico, lt_min_iff]
      constructor
      · rintro ⟨hs, hsr, hsM⟩
        exact ⟨hs, hsr, (ENNReal.ofReal_lt_iff_lt_toReal hs hM).1 hsM⟩
      · rintro ⟨hs, hsr, hsM⟩
        exact ⟨hs, hsr, (ENNReal.ofReal_lt_iff_lt_toReal hs hM).2 hsM⟩
    rw [this, Real.volume_Ico, sub_zero, ENNReal.ofReal_min, ENNReal.ofReal_toReal hM]

/-- `∫_ℝ e^{-r} min(r, M) dr + e^{-M} = 1` for `M ∈ [0, ∞]`. -/
theorem lintegral_exp_neg_mul_min_add (M : ℝ≥0∞) :
    (∫⁻ r, ENNReal.ofReal (Real.exp (-r)) * min (ENNReal.ofReal r) M) +
      ENNReal.expNeg M = 1 := by
  have hgm : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (-r)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)
  set S : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 < p.1 ∧ ENNReal.ofReal p.2 < M} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter ((measurableSet_lt measurable_snd
      measurable_fst).inter (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        measurable_const))
  have h1 : ∀ r, ENNReal.ofReal (Real.exp (-r)) * min (ENNReal.ofReal r) M =
      ∫⁻ s, S.indicator (fun p => ENNReal.ofReal (Real.exp (-p.1))) (r, s) := by
    intro r
    have hSr : MeasurableSet {s : ℝ | 0 ≤ s ∧ s < r ∧ ENNReal.ofReal s < M} :=
      measurable_prodMk_left (x := r) hS
    rw [← volume_setOf_lt_min, ← lintegral_indicator_const hSr]
    refine lintegral_congr fun s => ?_
    simp only [indicator_apply, hSdef, mem_ofPred_eq]
  have h2 : ∀ s, ∫⁻ r, S.indicator (fun p => ENNReal.ofReal (Real.exp (-p.1))) (r, s) =
      {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < M}.indicator
        (fun r => ENNReal.ofReal (Real.exp (-r))) s := by
    intro s
    by_cases hs : 0 ≤ s ∧ ENNReal.ofReal s < M
    · rw [indicator_of_mem hs, ← lintegral_Ioi_ofReal_exp_neg s,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r => ?_
      by_cases hr : s < r
      · rw [indicator_of_mem (show (r, s) ∈ S from ⟨hs.1, hr, hs.2⟩),
          indicator_of_mem (show r ∈ Ioi s from hr)]
      · rw [indicator_of_notMem (show (r, s) ∉ S from fun h => hr h.2.1),
          indicator_of_notMem (show r ∉ Ioi s from hr)]
    · rw [indicator_of_notMem hs]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun r => ?_)
      exact indicator_of_notMem (fun (h : (r, s) ∈ S) => hs ⟨h.1, h.2.2⟩) _
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun r s => S.indicator
    (fun p => ENNReal.ofReal (Real.exp (-p.1))) (r, s))
    ((hgm.comp measurable_fst).indicator hS).aemeasurable]
  simp_rw [h2]
  have h3 : ∫⁻ s in Ici 0, ENNReal.ofReal (Real.exp (-s)) = 1 := by
    rw [lintegral_Ici_ofReal_exp_neg 0, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  have hm : MeasurableSet {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < M} :=
    (measurableSet_le measurable_const measurable_id).inter (measurableSet_lt
      ENNReal.measurable_ofReal measurable_const)
  rw [coe_expNeg_eq_lintegral_le, ← lintegral_add_left (hgm.indicator hm), ← h3,
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun s => ?_
  by_cases h0 : 0 ≤ s
  · by_cases hM : ENNReal.ofReal s < M
    · simp [h0, hM, not_le.2 hM]
    · simp [h0, hM, not_lt.1 hM]
  · simp [h0]

/-- **Exponential formula for an atomless time measure.** If `ν` has no atoms and every time of
finite cumulative mass has a right neighbourhood of finite cumulative mass, then
`∫ e^{-ν([0, u))} ν(du) + e^{-ν([0, ∞])} = 1`. -/
theorem lintegral_expNeg_measure_Iio_add [SFinite ν] (hatom : ∀ t, ν {t} = 0)
    (hopen : ∀ t < ⊤, ν (Iio t) < ⊤ → ∃ v, t < v ∧ ν (Iio v) < ⊤) :
    ∫⁻ u, (ENNReal.expNeg (ν (Iio u)) : ℝ≥0∞) ∂ν + ENNReal.expNeg (ν univ) = 1 := by
  have hgm : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (-r)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)
  have hFm : Monotone fun u : ℝ≥0∞ => ν (Iio u) := fun a b h => measure_mono (Iio_subset_Iio h)
  have hF : Measurable fun u : ℝ≥0∞ => ν (Iio u) := hFm.measurable
  have hmeas : Measurable (Function.uncurry fun (u : ℝ≥0∞) (r : ℝ) =>
      {r : ℝ | ν (Iio u) < ENNReal.ofReal r}.indicator
        (fun r => ENNReal.ofReal (Real.exp (-r))) r) := by
    change Measurable fun p : ℝ≥0∞ × ℝ => {r : ℝ | ν (Iio p.1) < ENNReal.ofReal r}.indicator
      (fun r => ENNReal.ofReal (Real.exp (-r))) p.2
    simp only [indicator_apply, mem_ofPred_eq]
    exact Measurable.ite (measurableSet_lt (hF.comp measurable_fst)
      (ENNReal.measurable_ofReal.comp measurable_snd)) (hgm.comp measurable_snd) measurable_const
  have h1 : ∫⁻ u, (ENNReal.expNeg (ν (Iio u)) : ℝ≥0∞) ∂ν =
      ∫⁻ r, ENNReal.ofReal (Real.exp (-r)) * min (ENNReal.ofReal r) (ν univ) := by
    simp_rw [coe_expNeg_eq_lintegral_lt]
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    refine lintegral_congr fun r => ?_
    rw [← measure_setOf_measure_Iio_lt hatom hopen, ← lintegral_indicator_const
      (measurableSet_lt hF measurable_const)]
    refine lintegral_congr fun u => ?_
    simp only [indicator_apply, mem_ofPred_eq]
  rw [h1]
  exact lintegral_exp_neg_mul_min_add (ν univ)

/-- **Volterra equation of `t ↦ e^{-ν([0, t))}`**:
`∫_{[0, t)} e^{-ν([0, u))} ν(du) + e^{-ν([0, t))} = 1`. -/
theorem setLIntegral_Iio_expNeg_add [SFinite ν] (hatom : ∀ t, ν {t} = 0)
    (hopen : ∀ t < ⊤, ν (Iio t) < ⊤ → ∃ v, t < v ∧ ν (Iio v) < ⊤) (t : ℝ≥0∞) :
    ∫⁻ u in Iio t, (ENNReal.expNeg (ν (Iio u)) : ℝ≥0∞) ∂ν + ENNReal.expNeg (ν (Iio t)) = 1 := by
  have hR : ∀ u, ν.restrict (Iio t) (Iio u) = ν (Iio u ∩ Iio t) := fun u =>
    Measure.restrict_apply measurableSet_Iio
  have h := lintegral_expNeg_measure_Iio_add (ν := ν.restrict (Iio t)) (fun s => by
      rw [Measure.restrict_apply (measurableSet_singleton s)]
      exact measure_mono_null inter_subset_left (hatom s)) (fun s hs hfin => by
      rw [hR] at hfin
      by_cases hst : s < t
      · rw [inter_eq_left.2 (Iio_subset_Iio hst.le)] at hfin
        obtain ⟨v, hsv, hv⟩ := hopen s hs hfin
        exact ⟨v, hsv, by rw [hR]; exact lt_of_le_of_lt (measure_mono inter_subset_left) hv⟩
      · refine ⟨⊤, hs, ?_⟩
        rw [hR, inter_eq_right.2 (Iio_subset_Iio le_top)]
        rwa [inter_eq_right.2 (Iio_subset_Iio (not_lt.1 hst))] at hfin)
  rw [Measure.restrict_apply_univ] at h
  rw [← h]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Iio (fun u hu => ?_)
  rw [hR, inter_eq_left.2 (Iio_subset_Iio (le_of_lt hu))]

/-- `∫_{[t, ∞]} e^{-ν([0, u))} ν(du) + e^{-ν([0, ∞])} = e^{-ν([0, t))}`. -/
theorem setLIntegral_Ici_expNeg_add [SFinite ν] (hatom : ∀ t, ν {t} = 0)
    (hopen : ∀ t < ⊤, ν (Iio t) < ⊤ → ∃ v, t < v ∧ ν (Iio v) < ⊤) (t : ℝ≥0∞) :
    ∫⁻ u in Ici t, (ENNReal.expNeg (ν (Iio u)) : ℝ≥0∞) ∂ν + ENNReal.expNeg (ν univ) =
      ENNReal.expNeg (ν (Iio t)) := by
  have h1 := lintegral_expNeg_measure_Iio_add hatom hopen
  have h2 := setLIntegral_Iio_expNeg_add hatom hopen t
  rw [← lintegral_add_compl _ (measurableSet_Iio (a := t)), compl_Iio, add_assoc] at h1
  have hfin : ∫⁻ u in Iio t, (ENNReal.expNeg (ν (Iio u)) : ℝ≥0∞) ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (h2 ▸ le_self_add)
  exact (ENNReal.add_right_inj hfin).1 (h1.trans h2.symm)

end TimeMeasure

/-! ### The law with a given hazard measure -/

section HazardLaw

variable {E : Type*} [MeasurableSpace E]

/-- The survival function `t ↦ e^{-μ([0, t) × E)}` of the law with hazard measure `μ`. -/
noncomputable def hazardSurvival (μ : Measure (ℝ≥0∞ × E)) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.expNeg (μ (Iio t ×ˢ univ))

/-- **The law with hazard measure `μ`**: `S(t) μ(dt, dz)` on `[0, ∞) × E` with
`S(t) = e^{-μ([0, t) × E)}`, and the remaining mass `S(∞)` at the point `(∞, z₀)`. -/
noncomputable def hazardLaw (μ : Measure (ℝ≥0∞ × E)) (z₀ : E) : Measure (ℝ≥0∞ × E) :=
  μ.withDensity (fun q => hazardSurvival μ q.1) + hazardSurvival μ ⊤ • Measure.dirac (⊤, z₀)

variable {μ : Measure (ℝ≥0∞ × E)}

theorem antitone_hazardSurvival (μ : Measure (ℝ≥0∞ × E)) : Antitone (hazardSurvival μ) :=
  fun _ _ hst => ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg
    (measure_mono (prod_mono (Iio_subset_Iio hst) subset_rfl)))

theorem measurable_hazardSurvival (μ : Measure (ℝ≥0∞ × E)) : Measurable (hazardSurvival μ) :=
  (antitone_hazardSurvival μ).measurable

theorem hazardSurvival_le_one (μ : Measure (ℝ≥0∞ × E)) (t : ℝ≥0∞) : hazardSurvival μ t ≤ 1 :=
  ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)

theorem hazardSurvival_ne_top (μ : Measure (ℝ≥0∞ × E)) (t : ℝ≥0∞) : hazardSurvival μ t ≠ ⊤ :=
  ENNReal.coe_ne_top

theorem hazardSurvival_eq_zero_iff {t : ℝ≥0∞} :
    hazardSurvival μ t = 0 ↔ μ (Iio t ×ˢ univ) = ⊤ := by
  rw [hazardSurvival, ENNReal.coe_eq_zero, ENNReal.expNeg_eq_zero_iff]

theorem map_fst_apply_eq (μ : Measure (ℝ≥0∞ × E)) {s : Set ℝ≥0∞} (hs : MeasurableSet s) :
    μ.map Prod.fst s = μ (s ×ˢ univ) := by
  rw [Measure.map_apply measurable_fst hs, prod_univ]

/-- `S(t) = ∫_{[t, ∞) × E} S dμ + S(∞)`: the survival function of `hazardLaw μ z₀`. -/
theorem hazardLaw_Ici_prod [SFinite μ] (hatom : ∀ t, μ ({t} ×ˢ univ) = 0)
    (hopen : ∀ t < ⊤, μ (Iio t ×ˢ univ) < ⊤ → ∃ v, t < v ∧ μ (Iio v ×ˢ univ) < ⊤) (z₀ : E)
    (t : ℝ≥0∞) : hazardLaw μ z₀ (Ici t ×ˢ univ) = hazardSurvival μ t := by
  set ν := μ.map Prod.fst with hνdef
  have hν : ∀ s, MeasurableSet s → ν s = μ (s ×ˢ univ) := fun s hs => map_fst_apply_eq μ hs
  have h := setLIntegral_Ici_expNeg_add (ν := ν)
    (fun s => by rw [hν _ (measurableSet_singleton s)]; exact hatom s)
    (fun s hs hfin => by
      rw [hν _ measurableSet_Iio] at hfin
      obtain ⟨v, hsv, hv⟩ := hopen s hs hfin
      exact ⟨v, hsv, by rw [hν _ measurableSet_Iio]; exact hv⟩) t
  have hm : MeasurableSet (Ici t ×ˢ (univ : Set E)) := measurableSet_Ici.prod MeasurableSet.univ
  have hFm : Monotone fun u => ν (Iio u) := fun a b h => measure_mono (Iio_subset_Iio h)
  have huniv : ν univ = μ (Iio ⊤ ×ˢ univ) := by
    rw [hν _ MeasurableSet.univ, ← Iic_top, ← Iio_union_right, union_prod, measure_union
      (disjoint_left.2 fun q (h : q ∈ Iio ⊤ ×ˢ univ) (h' : q ∈ {⊤} ×ˢ univ) => ne_of_lt h.1 h'.1)
      ((measurableSet_singleton _).prod MeasurableSet.univ), hatom, add_zero]
  have hint : ∫⁻ u in Ici t, (ENNReal.expNeg (ν (Iio u)) : ℝ≥0∞) ∂ν =
      ∫⁻ q in Ici t ×ˢ univ, (ENNReal.expNeg (ν (Iio q.1)) : ℝ≥0∞) ∂μ := by
    have hfm : Measurable fun u => (ENNReal.expNeg (ν (Iio u)) : ℝ≥0∞) :=
      (measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg).comp hFm.measurable
    rw [prod_univ]
    exact setLIntegral_map measurableSet_Ici hfm measurable_fst
  rw [huniv, hν _ measurableSet_Iio, hint] at h
  rw [hazardLaw, add_apply, withDensity_apply _ hm, smul_apply,
    Measure.dirac_apply' _ hm, indicator_of_mem (show ((⊤ : ℝ≥0∞), z₀) ∈ Ici t ×ˢ univ from
      ⟨mem_Ici.2 le_top, mem_univ _⟩), smul_eq_mul, Pi.one_apply, mul_one]
  unfold hazardSurvival
  rw [← h]
  congr 1
  refine setLIntegral_congr_fun hm fun q _ => ?_
  rw [hν _ measurableSet_Iio]

/-- `hazardLaw μ z₀` is a probability measure. -/
theorem isProbabilityMeasure_hazardLaw [SFinite μ] (hatom : ∀ t, μ ({t} ×ˢ univ) = 0)
    (hopen : ∀ t < ⊤, μ (Iio t ×ˢ univ) < ⊤ → ∃ v, t < v ∧ μ (Iio v ×ˢ univ) < ⊤) (z₀ : E) :
    IsProbabilityMeasure (hazardLaw μ z₀) := by
  constructor
  have h := hazardLaw_Ici_prod hatom hopen z₀ 0
  rw [show Ici (0 : ℝ≥0∞) ×ˢ (univ : Set E) = univ by ext; simp] at h
  rw [h, hazardSurvival, show Iio (0 : ℝ≥0∞) = ∅ by ext; simp, empty_prod, measure_empty,
    ENNReal.expNeg_zero, ENNReal.coe_one]

/-- On `[0, ∞) × E`, `hazardLaw μ z₀` is `S(t) μ(dt, dz)`. -/
theorem restrict_hazardLaw (hatop : μ ({⊤} ×ˢ univ) = 0) (z₀ : E) :
    (hazardLaw μ z₀).restrict (Iio ⊤ ×ˢ univ) =
      μ.withDensity (fun q => hazardSurvival μ q.1) := by
  have hA : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have h0 : (Measure.dirac ((⊤ : ℝ≥0∞), z₀)).restrict (Iio ⊤ ×ˢ univ) = 0 :=
    Measure.restrict_eq_zero.2 (by rw [Measure.dirac_apply' _ hA, indicator_of_notMem (by simp)])
  rw [hazardLaw, Measure.restrict_add, Measure.restrict_smul, h0, smul_zero, add_zero]
  refine Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  have hsub : {q : ℝ≥0∞ × E | ¬ (q ∈ Iio ⊤ ×ˢ univ)} ⊆ {⊤} ×ˢ univ := fun q hq => by
    simpa [lt_top_iff_ne_top] using hq
  exact ae_iff.2 (measure_mono_null hsub hatop)

/-- **The hazard measure of `hazardLaw μ z₀` is `μ`**, on the set of times of finite cumulative
hazard `μ([0, t) × E) < ∞`. -/
theorem markedHazard_hazardLaw [SFinite μ] (hatom : ∀ t, μ ({t} ×ˢ univ) = 0)
    (hopen : ∀ t < ⊤, μ (Iio t ×ˢ univ) < ⊤ → ∃ v, t < v ∧ μ (Iio v ×ˢ univ) < ⊤) (z₀ : E) :
    markedHazard (hazardLaw μ z₀) = μ.restrict {q | μ (Iio q.1 ×ˢ univ) ≠ ⊤} := by
  have hA : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hSm : Measurable fun q : ℝ≥0∞ × E => hazardSurvival μ q.1 :=
    (measurable_hazardSurvival μ).comp measurable_fst
  have hΛ : Monotone fun t : ℝ≥0∞ => μ (Iio t ×ˢ univ) :=
    fun a b h => measure_mono (prod_mono (Iio_subset_Iio h) subset_rfl)
  have hΛm : Measurable fun q : ℝ≥0∞ × E => μ (Iio q.1 ×ˢ univ) :=
    hΛ.measurable.comp measurable_fst
  have hSinv : Measurable fun q : ℝ≥0∞ × E => (hazardSurvival μ q.1)⁻¹ :=
    hSm.inv
  have hB : MeasurableSet {q : ℝ≥0∞ × E | μ (Iio q.1 ×ˢ univ) ≠ ⊤} :=
    (measurableSet_singleton ⊤).compl.preimage hΛm
  have hD : markedHazardDensity (hazardLaw μ z₀) =
      (Iio ⊤ ×ˢ univ).indicator (fun q => (hazardSurvival μ q.1)⁻¹) := by
    funext q
    simp only [markedHazardDensity, hazardLaw_Ici_prod hatom hopen]
  rw [markedHazard, hD, withDensity_indicator hA, restrict_hazardLaw (hatom ⊤),
    ← withDensity_mul _ hSm hSinv, ← withDensity_indicator_one hB]
  congr 1
  funext q
  simp only [Pi.mul_apply, indicator_apply, mem_ofPred_eq, Pi.one_apply]
  by_cases h : μ (Iio q.1 ×ˢ univ) = ⊤
  · simp only [h, ne_eq, not_true_eq_false, ite_false, hazardSurvival_eq_zero_iff.2 h, zero_mul]
  · simp only [h, ne_eq, not_false_eq_true, ite_true]
    rw [ENNReal.mul_inv_cancel (fun h0 => h (hazardSurvival_eq_zero_iff.1 h0))
      (hazardSurvival_ne_top _ _)]

/-- Under `hazardLaw μ z₀`, the mark is `z₀` at `t = ∞`. -/
theorem ae_hazardLaw_mark [MeasurableSingletonClass E] (hatop : μ ({⊤} ×ˢ univ) = 0) (z₀ : E) :
    ∀ᵐ q ∂(hazardLaw μ z₀), q.1 = ⊤ → q.2 = z₀ := by
  rw [ae_iff]
  have hB : {q : ℝ≥0∞ × E | ¬ (q.1 = ⊤ → q.2 = z₀)} = {⊤} ×ˢ {z₀}ᶜ := by
    ext q
    simp
  have hm : MeasurableSet ({⊤} ×ˢ {z₀}ᶜ : Set (ℝ≥0∞ × E)) :=
    (measurableSet_singleton _).prod (measurableSet_singleton _).compl
  rw [hB, hazardLaw, add_apply, smul_apply, Measure.dirac_apply' _ hm,
    indicator_of_notMem (by simp), withDensity_apply _ hm,
    setLIntegral_measure_zero _ _ (measure_mono_null (prod_mono subset_rfl (subset_univ _))
      hatop), smul_zero, add_zero]

/-- If the cumulative hazard is finite at every finite time, `hazardLaw μ z₀` has hazard
measure `μ`. -/
theorem markedHazard_hazardLaw_of_lt_top [SFinite μ] (hatom : ∀ t, μ ({t} ×ˢ univ) = 0)
    (hfin : ∀ t < ⊤, μ (Iio t ×ˢ univ) < ⊤) (z₀ : E) :
    markedHazard (hazardLaw μ z₀) = μ := by
  rw [markedHazard_hazardLaw hatom (fun t ht _ => ⟨t + 1, ENNReal.lt_add_right ht.ne one_ne_zero,
    hfin _ (ENNReal.add_lt_top.2 ⟨ht, ENNReal.one_lt_top⟩)⟩) z₀]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have hsub : {q : ℝ≥0∞ × E | ¬ q ∈ {q : ℝ≥0∞ × E | μ (Iio q.1 ×ˢ univ) ≠ ⊤}} ⊆
      ({⊤} : Set ℝ≥0∞) ×ˢ univ := fun q hq => by
    refine ⟨?_, mem_univ _⟩
    by_contra h
    exact hq (hfin q.1 (lt_top_iff_ne_top.2 h)).ne
  exact ae_iff.2 (measure_mono_null hsub (hatom ⊤))

end HazardLaw

/-! ### Hazard measures without atoms -/

section MarkedHazard

variable {E : Type*} [MeasurableSpace E] {G : Measure (ℝ≥0∞ × E)}

instance (G : Measure (ℝ≥0∞ × E)) [SFinite G] : SFinite (markedHazard G) :=
  inferInstanceAs (SFinite (G.withDensity _))

/-- The hazard measure puts no mass at `t = ∞`. -/
theorem markedHazard_singleton_top_prod (G : Measure (ℝ≥0∞ × E)) :
    markedHazard G (({⊤} : Set ℝ≥0∞) ×ˢ univ) = 0 := by
  have hm : MeasurableSet (({⊤} : Set ℝ≥0∞) ×ˢ (univ : Set E)) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  rw [markedHazard, withDensity_apply _ hm, setLIntegral_congr_fun hm (g := fun _ => 0)
    (fun q hq => ?_), lintegral_zero]
  have hq1 : q.1 = ⊤ := hq.1
  simp [markedHazardDensity, hq1]

/-- Before a time `t` of positive survival `G([t, ∞] × E) > 0`, the cumulative hazard is
finite. -/
theorem markedHazard_Iio_prod_lt_top [IsFiniteMeasure G] {t : ℝ≥0∞}
    (ht : G (Ici t ×ˢ univ) ≠ 0) : markedHazard G (Iio t ×ˢ univ) < ⊤ := by
  have hm : MeasurableSet (Iio t ×ˢ (univ : Set E)) := measurableSet_Iio.prod MeasurableSet.univ
  rw [markedHazard, withDensity_apply _ hm]
  calc ∫⁻ q in Iio t ×ˢ univ, markedHazardDensity G q ∂G
      ≤ ∫⁻ _ in Iio t ×ˢ univ, (G (Ici t ×ˢ univ))⁻¹ ∂G := by
        refine setLIntegral_mono measurable_const fun q hq => ?_
        simp only [markedHazardDensity, indicator_apply]
        split_ifs
        · exact ENNReal.inv_le_inv.2 (antitone_markedSurvival G (le_of_lt hq.1))
        · exact zero_le
    _ = (G (Ici t ×ˢ univ))⁻¹ * G (Iio t ×ˢ univ) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 ht))
        (measure_lt_top _ _)

/-- Under `G`, almost every point has finite cumulative hazard before it. -/
theorem ae_markedHazard_Iio_prod_lt_top [IsFiniteMeasure G] :
    ∀ᵐ q ∂G, markedHazard G (Iio q.1 ×ˢ univ) < ⊤ := by
  filter_upwards [ae_markedSurvival_ne_zero G] with q hq
  exact markedHazard_Iio_prod_lt_top hq

/-- If the hazard measure has no atoms, then neither has `G` on `[0, ∞) × E`. -/
theorem measure_singleton_prod_eq_zero_of_markedHazard [IsFiniteMeasure G]
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) {t : ℝ≥0∞} (ht : t < ⊤) :
    G ({t} ×ˢ univ) = 0 := by
  have hm : MeasurableSet ({t} ×ˢ (univ : Set E)) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  have h := congrArg (fun M : Measure (ℝ≥0∞ × E) => M ({t} ×ˢ univ))
    (withDensity_markedSurvival_markedHazard G)
  simp only [Measure.restrict_apply hm] at h
  rw [inter_eq_left.2 (prod_mono (singleton_subset_iff.2 ht) subset_rfl)] at h
  rw [← h]
  exact withDensity_absolutelyContinuous _ _ (hL t)

/-- If the hazard measure has no atoms, every time of finite cumulative hazard has a right
neighbourhood of finite cumulative hazard. -/
theorem exists_markedHazard_Iio_prod_lt_top [IsFiniteMeasure G]
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) {t : ℝ≥0∞} (ht : t < ⊤)
    (hfin : markedHazard G (Iio t ×ˢ univ) < ⊤) :
    ∃ v, t < v ∧ markedHazard G (Iio v ×ˢ univ) < ⊤ := by
  by_cases hS : G (Ici t ×ˢ univ) = 0
  · refine ⟨⊤, ht, ?_⟩
    have h0 : markedHazard G (Ici t ×ˢ univ) = 0 := withDensity_absolutelyContinuous _ _ hS
    calc markedHazard G (Iio ⊤ ×ˢ univ)
        ≤ markedHazard G (Iio t ×ˢ univ ∪ Ici t ×ˢ univ) :=
          measure_mono fun q hq => by
            rcases lt_or_ge q.1 t with h | h
            · exact Or.inl ⟨h, mem_univ _⟩
            · exact Or.inr ⟨h, mem_univ _⟩
      _ ≤ markedHazard G (Iio t ×ˢ univ) + markedHazard G (Ici t ×ˢ univ) := measure_union_le _ _
      _ < ⊤ := by rw [h0, add_zero]; exact hfin
  · have hpos : G (Ioi t ×ˢ univ) ≠ 0 := by
      intro h0
      refine hS ?_
      rw [← Ioi_union_left, union_prod]
      exact measure_union_null h0 (measure_singleton_prod_eq_zero_of_markedHazard hL ht)
    obtain ⟨v, -, hv, hvlim⟩ := exists_seq_strictAnti_tendsto' ht
    have hsub : Ioi t ×ˢ (univ : Set E) ⊆ ⋃ n, Ici (v n) ×ˢ univ := by
      rintro ⟨s, z⟩ ⟨hs, -⟩
      obtain ⟨n, hn⟩ := (hvlim.eventually (gt_mem_nhds hs)).exists
      exact mem_iUnion.2 ⟨n, ⟨le_of_lt hn, mem_univ _⟩⟩
    have : ∃ n, G (Ici (v n) ×ˢ univ) ≠ 0 := by
      by_contra h
      push Not at h
      exact hpos (measure_mono_null hsub (measure_iUnion_null h))
    obtain ⟨n, hn⟩ := this
    exact ⟨v n, (hv n).1, markedHazard_Iio_prod_lt_top hn⟩

/-- If the hazard measure `L_G` has no atoms, then `hazardLaw L_G z₀` and `G` agree on
`[0, ∞) × E`. -/
theorem restrict_hazardLaw_markedHazard [IsProbabilityMeasure G]
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) (z₀ : E) :
    (hazardLaw (markedHazard G) z₀).restrict (Iio ⊤ ×ˢ univ) = G.restrict (Iio ⊤ ×ˢ univ) := by
  have hopen : ∀ t < ⊤, markedHazard G (Iio t ×ˢ univ) < ⊤ →
      ∃ v, t < v ∧ markedHazard G (Iio v ×ˢ univ) < ⊤ :=
    fun t ht hfin => exists_markedHazard_Iio_prod_lt_top hL ht hfin
  have := isProbabilityMeasure_hazardLaw hL hopen z₀
  have hHL : markedHazard (hazardLaw (markedHazard G) z₀) = markedHazard G := by
    rw [markedHazard_hazardLaw hL hopen]
    refine Measure.restrict_eq_self_of_ae_mem
      ((withDensity_absolutelyContinuous G (markedHazardDensity G)).ae_le ?_)
    filter_upwards [ae_markedHazard_Iio_prod_lt_top (G := G)] with q hq
    exact hq.ne
  exact restrict_eq_of_markedHazard_eq (by simp) hHL

/-- **The survival function is the exponential of the cumulative hazard** when the hazard
measure has no atoms: `G([t, ∞] × E) = e^{-L_G([0, t) × E)}`. -/
theorem markedSurvival_eq_expNeg [IsProbabilityMeasure G]
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) (t : ℝ≥0∞) :
    G (Ici t ×ˢ univ) = ENNReal.expNeg (markedHazard G (Iio t ×ˢ univ)) := by
  obtain ⟨q₀, -⟩ : (univ : Set (ℝ≥0∞ × E)).Nonempty :=
    nonempty_of_measure_ne_zero (μ := G) (by simp)
  have hopen : ∀ t < ⊤, markedHazard G (Iio t ×ˢ univ) < ⊤ →
      ∃ v, t < v ∧ markedHazard G (Iio v ×ˢ univ) < ⊤ :=
    fun t ht hfin => exists_markedHazard_Iio_prod_lt_top hL ht hfin
  have := isProbabilityMeasure_hazardLaw hL hopen q₀.2
  have hres := restrict_hazardLaw_markedHazard hL q₀.2
  have hA : MeasurableSet (Iio t ×ˢ (univ : Set E)) := measurableSet_Iio.prod MeasurableSet.univ
  have hIci : ∀ M : Measure (ℝ≥0∞ × E), IsFiniteMeasure M →
      M (Ici t ×ˢ univ) = M univ - M.restrict (Iio ⊤ ×ˢ univ) (Iio t ×ˢ univ) := by
    intro M _
    rw [Measure.restrict_apply hA, inter_eq_left.2 (prod_mono (Iio_subset_Iio le_top) subset_rfl),
      ← measure_compl hA (measure_ne_top _ _)]
    congr 1
    ext q
    simp
  have h1 := hIci G inferInstance
  have h2 := hIci (hazardLaw (markedHazard G) q₀.2) inferInstance
  rw [measure_univ] at h1 h2
  rw [h1, ← hres, ← h2, hazardLaw_Ici_prod hL hopen]
  rfl

/-- **A law is the law with its own hazard measure**: if `L_G` has no atoms and `G` puts the mark
`z₀` at `t = ∞`, then `hazardLaw L_G z₀ = G`. -/
theorem hazardLaw_markedHazard [IsProbabilityMeasure G] [MeasurableSingletonClass E]
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) (z₀ : E)
    (hGz : ∀ᵐ q ∂G, q.1 = ⊤ → q.2 = z₀) : hazardLaw (markedHazard G) z₀ = G := by
  have := isProbabilityMeasure_hazardLaw hL
    (fun t ht hfin => exists_markedHazard_Iio_prod_lt_top hL ht hfin) z₀
  exact eq_of_restrict_eq_of_ae_top z₀ (by simp) (restrict_hazardLaw_markedHazard hL z₀)
    (ae_hazardLaw_mark (hL ⊤) z₀) hGz

/-- If `L_G` has no atoms and `y` is bounded, the hazard measure `y L_G` satisfies the right
neighbourhood condition of `hazardLaw`. -/
theorem exists_withDensity_markedHazard_Iio_prod_lt_top [IsFiniteMeasure G]
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) {y : ℝ≥0∞ × E → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hyC : ∀ q, y q ≤ C) {t : ℝ≥0∞} (ht : t < ⊤)
    (hfin : (markedHazard G).withDensity y (Iio t ×ˢ univ) < ⊤) :
    ∃ v, t < v ∧ (markedHazard G).withDensity y (Iio v ×ˢ univ) < ⊤ := by
  by_cases hS : G (Ici t ×ˢ univ) = 0
  · refine ⟨⊤, ht, ?_⟩
    have h0 : (markedHazard G).withDensity y (Ici t ×ˢ univ) = 0 :=
      withDensity_absolutelyContinuous _ _ (withDensity_absolutelyContinuous _ _ hS)
    calc (markedHazard G).withDensity y (Iio ⊤ ×ˢ univ)
        ≤ (markedHazard G).withDensity y (Iio t ×ˢ univ ∪ Ici t ×ˢ univ) :=
          measure_mono fun q hq => by
            rcases lt_or_ge q.1 t with h | h
            · exact Or.inl ⟨h, mem_univ _⟩
            · exact Or.inr ⟨h, mem_univ _⟩
      _ ≤ (markedHazard G).withDensity y (Iio t ×ˢ univ) +
            (markedHazard G).withDensity y (Ici t ×ˢ univ) := measure_union_le _ _
      _ < ⊤ := by rw [h0, add_zero]; exact hfin
  · obtain ⟨v, htv, hv⟩ := exists_markedHazard_Iio_prod_lt_top hL ht
      (markedHazard_Iio_prod_lt_top hS)
    refine ⟨v, htv, ?_⟩
    have hm : MeasurableSet (Iio v ×ˢ (univ : Set E)) :=
      measurableSet_Iio.prod MeasurableSet.univ
    rw [withDensity_apply _ hm]
    calc ∫⁻ q in Iio v ×ˢ univ, y q ∂markedHazard G
        ≤ ∫⁻ _ in Iio v ×ˢ univ, C ∂markedHazard G := setLIntegral_mono measurable_const
          fun q _ => hyC q
      _ = C * markedHazard G (Iio v ×ˢ univ) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hC) hv

end MarkedHazard

/-! ### Girsanov's theorem for one point -/

section Girsanov

variable {E : Type*} [MeasurableSpace E] {G : Measure (ℝ≥0∞ × E)} {y : ℝ≥0∞ × E → ℝ≥0∞}

/-- **Jacod's density** of the law with hazard measure `y L_G` with respect to `G`:
`y(t, z) S^y(t) / S(t)` for `t < ∞` and `S^y(∞) / S(∞)` at `t = ∞`, where
`S(t) = e^{-L_G([0, t) × E)}` and `S^y(t) = e^{-(y L_G)([0, t) × E)}`. -/
noncomputable def markedGirsanovDensity (G : Measure (ℝ≥0∞ × E)) (y : ℝ≥0∞ × E → ℝ≥0∞)
    (q : ℝ≥0∞ × E) : ℝ≥0∞ :=
  (if q.1 < ⊤ then y q else 1) * hazardSurvival ((markedHazard G).withDensity y) q.1 /
    hazardSurvival (markedHazard G) q.1

theorem measurable_markedGirsanovDensity (G : Measure (ℝ≥0∞ × E)) (hy : Measurable y) :
    Measurable (markedGirsanovDensity G y) :=
  ((Measurable.ite (measurableSet_lt measurable_fst measurable_const) hy measurable_const).mul
    ((measurable_hazardSurvival _).comp measurable_fst)).div
      ((measurable_hazardSurvival _).comp measurable_fst)

/-- **Girsanov's theorem for one point** (Jacod 1975, §5). Let `G` be a probability law on
`[0, ∞] × E` whose hazard measure `L_G` has no atoms and which puts the mark `z₀` at `t = ∞`, and
let `y ≥ 0` be measurable such that `y L_G` satisfies the right neighbourhood condition and
`(y L_G)([0, ∞) × E) = ∞` whenever `G({∞} × E) = 0`. Then the law with hazard measure `y L_G`
is `G` with density `markedGirsanovDensity G y`. -/
theorem hazardLaw_withDensity_eq_withDensity [IsProbabilityMeasure G]
    [MeasurableSingletonClass E] (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0)
    (hy : Measurable y)
    (hopen : ∀ t < ⊤, (markedHazard G).withDensity y (Iio t ×ˢ univ) < ⊤ →
      ∃ v, t < v ∧ (markedHazard G).withDensity y (Iio v ×ˢ univ) < ⊤)
    (hmass : G ({⊤} ×ˢ univ) = 0 → (markedHazard G).withDensity y (Iio ⊤ ×ˢ univ) = ⊤)
    (z₀ : E) (hGz : ∀ᵐ q ∂G, q.1 = ⊤ → q.2 = z₀) :
    hazardLaw ((markedHazard G).withDensity y) z₀ = G.withDensity (markedGirsanovDensity G y) := by
  set L := markedHazard G with hLdef
  set μ := L.withDensity y with hμdef
  have hatom : ∀ t, μ ({t} ×ˢ univ) = 0 := fun t => withDensity_absolutelyContinuous _ _ (hL t)
  have := isProbabilityMeasure_hazardLaw hatom hopen z₀
  have hS : ∀ t, hazardSurvival L t = G (Ici t ×ˢ univ) := fun t =>
    (markedSurvival_eq_expNeg hL t).symm
  have hD := measurable_markedGirsanovDensity G hy
  have hSG : Measurable fun q : ℝ≥0∞ × E => G (Ici q.1 ×ˢ univ) := measurable_markedSurvival G
  have hSy : Measurable fun q : ℝ≥0∞ × E => hazardSurvival μ q.1 :=
    (measurable_hazardSurvival μ).comp measurable_fst
  have hA : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hT : MeasurableSet (Ici (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Ici.prod MeasurableSet.univ
  -- the two measures agree on `[0, ∞) × E`
  have hfin : (G.withDensity (markedGirsanovDensity G y)).restrict (Iio ⊤ ×ˢ univ) =
      (hazardLaw μ z₀).restrict (Iio ⊤ ×ˢ univ) := by
    rw [restrict_hazardLaw (hatom ⊤), restrict_withDensity hA,
      ← withDensity_markedSurvival_markedHazard G, ← withDensity_mul _ hSG hD, hμdef,
      ← withDensity_mul _ hy hSy]
    refine withDensity_congr_ae ?_
    have hG : ∀ᵐ q ∂G, G (Ici q.1 ×ˢ univ) ≠ 0 := ae_markedSurvival_ne_zero G
    have hLtop : ∀ᵐ q ∂L, q.1 < ⊤ := by
      have hsub : {q : ℝ≥0∞ × E | ¬ q.1 < ⊤} ⊆ ({⊤} : Set ℝ≥0∞) ×ˢ univ := fun q hq => by
        simpa using hq
      exact ae_iff.2 (measure_mono_null hsub (markedHazard_singleton_top_prod G))
    filter_upwards [(withDensity_absolutelyContinuous G (markedHazardDensity G)).ae_le hG,
      hLtop] with q hq hqt
    simp only [Pi.mul_apply, markedGirsanovDensity, hqt, ↓reduceIte]
    rw [← hLdef, ← hμdef, hS]
    exact ENNReal.mul_div_cancel hq (measure_ne_top _ _)
  -- the masses at `t = ∞`
  have hDtop : G.withDensity (markedGirsanovDensity G y) (Ici ⊤ ×ˢ univ) = hazardSurvival μ ⊤ := by
    rw [withDensity_apply _ hT, setLIntegral_congr_fun hT
      (g := fun _ => hazardSurvival μ ⊤ / G (Ici ⊤ ×ˢ univ)) (fun q hq => ?_),
      setLIntegral_const]
    · refine ENNReal.div_mul_cancel' (fun h0 => hazardSurvival_eq_zero_iff.2 (hmass ?_))
        (fun h => absurd h (measure_ne_top _ _))
      rwa [Ici_top] at h0
    · have hq1 : q.1 = ⊤ := top_le_iff.1 hq.1
      simp only [markedGirsanovDensity, hq1, lt_self_iff_false, ↓reduceIte, one_mul]
      rw [← hLdef, ← hμdef, hS]
  have hsplit : ∀ M : Measure (ℝ≥0∞ × E),
      M univ = M.restrict (Iio ⊤ ×ˢ univ) univ + M (Ici ⊤ ×ˢ univ) := by
    intro M
    rw [Measure.restrict_apply_univ, ← measure_union (disjoint_left.2
      fun q (h : q ∈ Iio ⊤ ×ˢ univ) (h' : q ∈ Ici ⊤ ×ˢ univ) => not_le.2 h.1 h'.1) hT]
    congr 1
    ext q
    simp only [mem_univ, mem_union, mem_prod, mem_Iio, mem_Ici, and_true, true_iff]
    exact lt_or_ge q.1 ⊤
  have hmassEq : hazardLaw μ z₀ univ = G.withDensity (markedGirsanovDensity G y) univ := by
    rw [hsplit, hsplit (G.withDensity _), hfin, hDtop, hazardLaw_Ici_prod hatom hopen]
  have : IsFiniteMeasure (G.withDensity (markedGirsanovDensity G y)) :=
    ⟨by rw [← hmassEq]; exact measure_lt_top _ _⟩
  exact eq_of_restrict_eq_of_ae_top z₀ hmassEq hfin.symm (ae_hazardLaw_mark (hatom ⊤) z₀)
    ((withDensity_absolutelyContinuous G _).ae_le hGz)

/-- **Girsanov's theorem for one point, integral form**:
`∫ f dG^y = ∫ f · (dG^y/dG) dG` for every measurable `f ≥ 0`, `G^y` the law with hazard measure
`y L_G`. -/
theorem lintegral_hazardLaw_withDensity [IsProbabilityMeasure G]
    [MeasurableSingletonClass E] (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0)
    (hy : Measurable y)
    (hopen : ∀ t < ⊤, (markedHazard G).withDensity y (Iio t ×ˢ univ) < ⊤ →
      ∃ v, t < v ∧ (markedHazard G).withDensity y (Iio v ×ˢ univ) < ⊤)
    (hmass : G ({⊤} ×ˢ univ) = 0 → (markedHazard G).withDensity y (Iio ⊤ ×ˢ univ) = ⊤)
    (z₀ : E) (hGz : ∀ᵐ q ∂G, q.1 = ⊤ → q.2 = z₀) {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(hazardLaw ((markedHazard G).withDensity y) z₀) =
      ∫⁻ q, markedGirsanovDensity G y q * f q ∂G := by
  rw [hazardLaw_withDensity_eq_withDensity hL hy hopen hmass z₀ hGz,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_markedGirsanovDensity G hy) hf]
  rfl

/-- **Jacod's exponential formula for the density.** At a finite time `t` before which
`L_G` and `y L_G` have finite mass,
`dG^y/dG (t, z) = y(t, z) exp(-∫_{[0, t) × E} (y - 1) dL_G)`. -/
theorem markedGirsanovDensity_eq_mul_exp (hy : Measurable y) {q : ℝ≥0∞ × E} (hq : q.1 < ⊤)
    (hLfin : markedHazard G (Iio q.1 ×ˢ univ) ≠ ⊤)
    (hyfin : ∫⁻ p in Iio q.1 ×ˢ univ, y p ∂markedHazard G ≠ ⊤) :
    markedGirsanovDensity G y q = y q * ENNReal.ofReal (Real.exp
      (-∫ p in Iio q.1 ×ˢ univ, ((y p).toReal - 1) ∂markedHazard G)) := by
  have hm : MeasurableSet (Iio q.1 ×ˢ (univ : Set E)) := measurableSet_Iio.prod MeasurableSet.univ
  have : IsFiniteMeasure ((markedHazard G).restrict (Iio q.1 ×ˢ univ)) :=
    isFiniteMeasure_restrict.2 hLfin
  have hint : ∫ p in Iio q.1 ×ˢ univ, ((y p).toReal - 1) ∂markedHazard G =
      (∫⁻ p in Iio q.1 ×ˢ univ, y p ∂markedHazard G).toReal -
        (markedHazard G (Iio q.1 ×ˢ univ)).toReal := by
    rw [integral_sub (integrable_toReal_of_lintegral_ne_top hy.aemeasurable hyfin)
      (integrable_const 1), integral_toReal hy.aemeasurable (ae_lt_top' hy.aemeasurable hyfin),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  simp only [markedGirsanovDensity, hq, ↓reduceIte, hazardSurvival]
  rw [withDensity_apply _ hm, coe_expNeg_of_ne_top hyfin, coe_expNeg_of_ne_top hLfin,
    mul_div_assoc, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub, hint]
  congr 3
  ring

/-- The hypotheses of Girsanov's theorem for one point (`hazardLaw_withDensity_eq_withDensity`):
`L_G` has no atoms, `y L_G` has the right neighbourhood property, `(y L_G)([0, ∞) × E) = ∞`
when `G` puts no mass at `t = ∞`, and `G` puts the mark `z₀` at `t = ∞`. -/
structure GirsanovAdmissible (G : Measure (ℝ≥0∞ × E)) (y : ℝ≥0∞ × E → ℝ≥0∞) (z₀ : E) :
    Prop where
  noAtom : ∀ t, markedHazard G ({t} ×ˢ univ) = 0
  exists_gt : ∀ t < ⊤, (markedHazard G).withDensity y (Iio t ×ˢ univ) < ⊤ →
    ∃ v, t < v ∧ (markedHazard G).withDensity y (Iio v ×ˢ univ) < ⊤
  mass_top : G ({⊤} ×ˢ univ) = 0 → (markedHazard G).withDensity y (Iio ⊤ ×ˢ univ) = ⊤
  mark_top : ∀ᵐ q ∂G, q.1 = ⊤ → q.2 = z₀

/-- If `L_G` has no atoms, `y` is bounded, `y L_G` has infinite total mass when `G({∞} × E) = 0`,
and `G` puts the mark `z₀` at `t = ∞`, the hypotheses of Girsanov's theorem hold. -/
theorem GirsanovAdmissible.of_le [IsFiniteMeasure G] {z₀ : E}
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hyC : ∀ q, y q ≤ C)
    (hmass : G ({⊤} ×ˢ univ) = 0 → (markedHazard G).withDensity y (Iio ⊤ ×ˢ univ) = ⊤)
    (hz : ∀ᵐ q ∂G, q.1 = ⊤ → q.2 = z₀) : GirsanovAdmissible G y z₀ :=
  ⟨hL, fun _ ht hfin => exists_withDensity_markedHazard_Iio_prod_lt_top hL hC hyC ht hfin,
    hmass, hz⟩

end Girsanov

/-! ### Girsanov kernels -/

section Kernel

variable {E : Type*} [MeasurableSpace E] {H : Type*} [MeasurableSpace H]

/-- For an s-finite kernel `κ`, `(x, t) ↦ (h(x, ·) L_{κ(x)})([0, t) × E)` is measurable. -/
theorem measurable_withDensity_markedHazard_Iio (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {h : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun x : H × ℝ≥0∞ =>
      (markedHazard (κ x.1)).withDensity (fun q => h (x.1, q)) (Iio x.2 ×ˢ univ) := by
  set κ' : Kernel ((H × ℝ≥0∞) × (ℝ≥0∞ × E)) (ℝ≥0∞ × E) :=
    κ.comap (fun z => z.1.1) (by fun_prop)
  have hS : Measurable fun z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) => κ z.1.1 (Ici z.2.1 ×ˢ univ) := by
    have hm := Kernel.measurable_kernel_prodMk_left (κ := κ')
      (t := {w : ((H × ℝ≥0∞) × (ℝ≥0∞ × E)) × (ℝ≥0∞ × E) | w.1.2.1 ≤ w.2.1})
      (measurableSet_le (by fun_prop) (by fun_prop))
    convert hm using 1
    funext z
    simp only [κ', Kernel.comap_apply]
    congr 1
    ext p
    simp [mem_prod]
  set f : (H × ℝ≥0∞) × (ℝ≥0∞ × E) → ℝ≥0∞ := fun z =>
    {z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) | z.2.1 < ⊤}.indicator
      (fun z => (κ z.1.1 (Ici z.2.1 ×ˢ univ))⁻¹) z *
    {z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) | z.2.1 < z.1.2}.indicator (fun z => h (z.1.1, z.2)) z
    with hfdef
  have h21 : Measurable fun z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) => z.2.1 :=
    measurable_fst.comp measurable_snd
  have h11 : Measurable fun z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) => z.1.1 :=
    measurable_fst.comp measurable_fst
  have h12 : Measurable fun z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) => z.1.2 :=
    measurable_snd.comp measurable_fst
  have hf : Measurable f :=
    (hS.inv.indicator (measurableSet_lt h21 measurable_const)).mul
      ((hh.comp (h11.prodMk measurable_snd)).indicator (measurableSet_lt h21 h12))
  have hm : ∀ t : ℝ≥0∞, MeasurableSet (Iio t ×ˢ (univ : Set E)) := fun t =>
    measurableSet_Iio.prod MeasurableSet.univ
  convert hf.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst) using 1
  funext x
  simp only [Kernel.comap_apply]
  rw [withDensity_apply _ (hm x.2), ← lintegral_indicator (hm x.2), markedHazard,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_markedHazardDensity _)
      ((show Measurable fun q => h (x.1, q) from hh.comp measurable_prodMk_left).indicator
        (hm x.2))]
  refine lintegral_congr fun q => ?_
  simp only [hfdef, Pi.mul_apply, markedHazardDensity, indicator_apply, mem_prod, mem_Iio,
    mem_univ, and_true, mem_ofPred_eq]

/-- The kernel `x ↦ G^{y(x, ·)}_{κ(x)}`: `κ(x)` with Jacod's density `markedGirsanovDensity`. -/
noncomputable def girsanovKernel (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    (y : H × (ℝ≥0∞ × E) → ℝ≥0∞) :
    Kernel H (ℝ≥0∞ × E) :=
  κ.withDensity fun x q => markedGirsanovDensity (κ x) (fun q => y (x, q)) q

theorem measurable_markedGirsanovDensity_uncurry (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {y : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hy : Measurable y) :
    Measurable (Function.uncurry fun x q => markedGirsanovDensity (κ x) (fun q => y (x, q)) q) := by
  have h1 := measurable_withDensity_markedHazard_Iio κ hy
  have h2 : Measurable fun x : H × ℝ≥0∞ => markedHazard (κ x.1) (Iio x.2 ×ˢ univ) := by
    have h := measurable_withDensity_markedHazard_Iio κ (h := fun _ => 1) measurable_const
    simp only [withDensity_const, one_smul] at h
    exact h
  have hc : Measurable fun p : H × (ℝ≥0∞ × E) => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have he := measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg
  have hite : Measurable fun p : H × (ℝ≥0∞ × E) => if p.2.1 < ⊤ then y p else 1 :=
    Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const)
      hy measurable_const
  have hn : Measurable fun p : H × (ℝ≥0∞ × E) =>
      hazardSurvival ((markedHazard (κ p.1)).withDensity fun q => y (p.1, q)) p.2.1 :=
    by simpa only [Function.comp_def, hazardSurvival] using he.comp (h1.comp hc)
  have hd : Measurable fun p : H × (ℝ≥0∞ × E) => hazardSurvival (markedHazard (κ p.1)) p.2.1 :=
    by simpa only [Function.comp_def, hazardSurvival] using he.comp (h2.comp hc)
  exact (hite.mul hn).div hd

theorem girsanovKernel_apply (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {y : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hy : Measurable y) (x : H) :
    girsanovKernel κ y x = (κ x).withDensity (markedGirsanovDensity (κ x) fun q => y (x, q)) :=
  Kernel.withDensity_apply κ (measurable_markedGirsanovDensity_uncurry κ hy) x

/-- Under the hypotheses of `hazardLaw_withDensity_eq_withDensity` at `x`, the Girsanov kernel
at `x` is the law with hazard measure `y(x, ·) L_{κ(x)}`. -/
theorem girsanovKernel_apply_eq_hazardLaw (κ : Kernel H (ℝ≥0∞ × E)) [IsMarkovKernel κ]
    [MeasurableSingletonClass E] {y : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hy : Measurable y) (x : H)
    (hL : ∀ t, markedHazard (κ x) ({t} ×ˢ univ) = 0)
    (hopen : ∀ t < ⊤, (markedHazard (κ x)).withDensity (fun q => y (x, q)) (Iio t ×ˢ univ) < ⊤ →
      ∃ v, t < v ∧ (markedHazard (κ x)).withDensity (fun q => y (x, q)) (Iio v ×ˢ univ) < ⊤)
    (hmass : κ x ({⊤} ×ˢ univ) = 0 →
      (markedHazard (κ x)).withDensity (fun q => y (x, q)) (Iio ⊤ ×ˢ univ) = ⊤)
    (z₀ : E) (hz : ∀ᵐ q ∂(κ x), q.1 = ⊤ → q.2 = z₀) :
    girsanovKernel κ y x = hazardLaw ((markedHazard (κ x)).withDensity fun q => y (x, q)) z₀ := by
  rw [girsanovKernel_apply κ hy, hazardLaw_withDensity_eq_withDensity hL
    (show Measurable fun q => y (x, q) from hy.comp measurable_prodMk_left) hopen hmass z₀ hz]

/-- Under the hypotheses of Girsanov's theorem at every `x`, the Girsanov kernel is Markov. -/
theorem isMarkovKernel_girsanovKernel (κ : Kernel H (ℝ≥0∞ × E)) [IsMarkovKernel κ]
    [MeasurableSingletonClass E] {y : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hy : Measurable y) {z₀ : E}
    (hadm : ∀ x, GirsanovAdmissible (κ x) (fun q => y (x, q)) z₀) :
    IsMarkovKernel (girsanovKernel κ y) := by
  refine ⟨fun x => ?_⟩
  rw [girsanovKernel_apply_eq_hazardLaw κ hy x (hadm x).noAtom (hadm x).exists_gt
    (hadm x).mass_top z₀ (hadm x).mark_top]
  exact isProbabilityMeasure_hazardLaw (fun t => withDensity_absolutelyContinuous _ _
    ((hadm x).noAtom t)) (hadm x).exists_gt z₀

/-- **The hazard measure of the Girsanov kernel is `y L`** when `y L` is finite on bounded time
intervals. -/
theorem markedHazard_girsanovKernel_apply (κ : Kernel H (ℝ≥0∞ × E)) [IsMarkovKernel κ]
    [MeasurableSingletonClass E] {y : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hy : Measurable y) {z₀ : E}
    {x : H} (hadm : GirsanovAdmissible (κ x) (fun q => y (x, q)) z₀)
    (hfin : ∀ t < ⊤, (markedHazard (κ x)).withDensity (fun q => y (x, q)) (Iio t ×ˢ univ) < ⊤) :
    markedHazard (girsanovKernel κ y x) = (markedHazard (κ x)).withDensity fun q => y (x, q) := by
  rw [girsanovKernel_apply_eq_hazardLaw κ hy x hadm.noAtom hadm.exists_gt hadm.mass_top z₀
    hadm.mark_top]
  exact markedHazard_hazardLaw_of_lt_top (fun t => withDensity_absolutelyContinuous _ _
    (hadm.noAtom t)) hfin z₀

/-- The Girsanov kernel is absolutely continuous with respect to `κ`. -/
theorem girsanovKernel_apply_absolutelyContinuous (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {y : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hy : Measurable y) (x : H) :
    girsanovKernel κ y x ≪ κ x := by
  rw [girsanovKernel_apply κ hy]
  exact withDensity_absolutelyContinuous _ _

end Kernel

/-! ### Girsanov's theorem for marked point processes -/

section MPP

variable {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- **The likelihood ratio on `σ(Yₙ)`**: the product over `k < n` of the one-point densities
`markedGirsanovDensity (Gₖ(Yₖ)) (yₖ(Yₖ, ·))` at the point `(Tₖ₊₁, Zₖ₊₁)`, read on histories
`Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`. -/
noncomputable def mppGirsanovDensity (G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E))
    (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) :
    (n : ℕ) → (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞
  | 0 => fun _ => 1
  | n + 1 => fun w => mppGirsanovDensity G y n (Fin.init w) *
      markedGirsanovDensity (G n (Fin.init w)) (fun q => y n (Fin.init w, q)) (w (Fin.last (n + 1)))

theorem measurable_mppGirsanovDensity [∀ n, IsSFiniteKernel (G n)] (hy : ∀ n, Measurable (y n))
    (n : ℕ) : Measurable (mppGirsanovDensity G y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hinit : Measurable fun w : Fin (n + 1 + 1) → ℝ≥0∞ × E => Fin.init w :=
      Measurable.of_eval fun i => measurable_pi_apply _
    exact (ih.comp hinit).mul ((measurable_markedGirsanovDensity_uncurry (G n) (hy n)).comp
      (hinit.prodMk (measurable_pi_apply _)))

/-- **Girsanov's theorem for marked point processes** (Jacod 1975, §5). Let `P = mppLaw G μ₀`
and `Pʸ = mppLaw Gʸ μ₀`, where `Gʸₙ = girsanovKernel (Gₙ) (yₙ)` has density
`markedGirsanovDensity (Gₙ(y)) (yₙ(y, ·))` with respect to `Gₙ(y)`. Then, on `σ(Yₙ)`,
`dPʸ/dP = Lₙ(Yₙ)` with `Lₙ = mppGirsanovDensity G y n` the product of the one-point densities. -/
theorem map_mppHist_mppLaw_girsanovKernel [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] (hy : ∀ n, Measurable (y n)) (n : ℕ) :
    (mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map (mppHist seqTime seqMark n) =
      ((mppLaw G μ₀).map (mppHist seqTime seqMark n)).withDensity (mppGirsanovDensity G y n) := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark
  induction n with
  | zero =>
    rw [map_mppHist_zero_seq, map_mppHist_zero_seq, map_apply_zero_mppLaw, map_apply_zero_mppLaw]
    exact withDensity_one.symm
  | succ n ih =>
    have hsucc : ∀ M : Measure (ℕ → ℝ≥0∞ × E), M.map (mppHist seqTime seqMark (n + 1)) =
        (M.map fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)).map
          fun x => Fin.snoc (α := fun _ => ℝ≥0∞ × E) x.1 x.2 := by
      intro M
      rw [Measure.map_map (measurable_snoc_prod n) ((hY n).prodMk (hW n))]
      congr 1
      funext ω
      exact mppHist_succ n ω
    have : IsSFiniteKernel ((G n).withDensity fun x q =>
        markedGirsanovDensity (G n x) (fun q => y n (x, q)) q) :=
      inferInstanceAs (IsSFiniteKernel (girsanovKernel (G n) (y n)))
    rw [hsucc, hsucc, map_mppHist_mppNext_mppLaw, map_mppHist_mppNext_mppLaw, ih, girsanovKernel,
      Measure.withDensity_compProd_withDensity (measurable_mppGirsanovDensity hy n)
        (measurable_markedGirsanovDensity_uncurry (G n) (hy n)),
      ← Measure.map_withDensity_comp (measurable_snoc_prod n)
        (measurable_mppGirsanovDensity hy (n + 1))]
    congr 2
    funext x
    simp [mppGirsanovDensity, Fin.init_snoc, Fin.snoc_last]

/-- **Absolute continuity on `σ(Yₙ)`**: the law of the history `Yₙ` under `Pʸ` is absolutely
continuous with respect to its law under `P`. -/
theorem map_mppHist_mppLaw_girsanovKernel_absolutelyContinuous [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] (hy : ∀ n, Measurable (y n)) (n : ℕ) :
    (mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map (mppHist seqTime seqMark n) ≪
      (mppLaw G μ₀).map (mppHist seqTime seqMark n) := by
  rw [map_mppHist_mppLaw_girsanovKernel hy n]
  exact withDensity_absolutelyContinuous _ _

/-- **Girsanov's theorem, integral form**: `Eʸ[f(Yₙ)] = E[f(Yₙ) Lₙ(Yₙ)]` for measurable
`f ≥ 0`. -/
theorem lintegral_mppLaw_girsanovKernel [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] (hy : ∀ n, Measurable (y n)) (n : ℕ)
    {f : (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (mppHist seqTime seqMark n ω) ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀) =
      ∫⁻ ω, mppGirsanovDensity G y n (mppHist seqTime seqMark n ω) *
        f (mppHist seqTime seqMark n ω) ∂(mppLaw G μ₀) := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
  rw [← lintegral_map hf hY, map_mppHist_mppLaw_girsanovKernel hy n,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_mppGirsanovDensity hy n) hf,
    lintegral_map ((measurable_mppGirsanovDensity hy n).mul hf) hY]
  rfl

/-- **The compensator of `Pʸ` is `y ν`**: if `y L` is finite on bounded time intervals, the
compensator of `Pʸ = mppLaw Gʸ μ₀`, written with the kernels `Gʸₙ`, is
`∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} yₙ(Yₙ, t, z) L_{Gₙ(Yₙ)}(dt, dz)`. -/
theorem mppKernelCompensator_girsanovKernel [∀ n, IsMarkovKernel (G n)]
    [MeasurableSingletonClass E] (hy : ∀ n, Measurable (y n)) {z₀ : E}
    (hadm : ∀ n x, GirsanovAdmissible (G n x) (fun q => y n (x, q)) z₀)
    (hfin : ∀ n x, ∀ t < ⊤,
      (markedHazard (G n x)).withDensity (fun q => y n (x, q)) (Iio t ×ˢ univ) < ⊤)
    (ω : ℕ → ℝ≥0∞ × E) :
    mppKernelCompensator seqTime seqMark (fun n => girsanovKernel (G n) (y n)) ω =
      Measure.sum fun n => ((markedHazard (G n (mppHist seqTime seqMark n ω))).withDensity
        fun q => y n (mppHist seqTime seqMark n ω, q)).restrict
          (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ) := by
  simp only [mppKernelCompensator]
  congr 1
  funext n
  rw [markedHazard_girsanovKernel_apply (G n) (hy n) (hadm n _) (hfin n _)]

/-- **Compensator identity under the Girsanov change.** Suppose the next-point kernels are
carried by later times or infinity and the admissible tilted hazards have finite cumulative
mass at every finite time. Then `Eʸ ∫ H dξ = Eʸ ∫ H y dν` for the stratum integrands
`H(ω, t, z) = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} hₙ(Yₙ(ω), t, z)`, where
`y dν = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} yₙ(Yₙ, t, z) L_{Gₙ(Yₙ)}(dt, dz)`. -/
theorem lintegral_mppCounting_eq_lintegral_girsanov [StandardBorelSpace E] [Nonempty E]
    [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n)) {z₀ : E}
    (hadm : ∀ n x, GirsanovAdmissible (G n x) (fun q => y n (x, q)) z₀)
    (hfin : ∀ n x, ∀ t < ⊤,
      (markedHazard (G n x)).withDensity (fun q => y n (x, q)) (Iio t ×ˢ univ) < ⊤)
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    {h : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : ∀ n, Measurable (h n)) :
    letI := fun n => isMarkovKernel_girsanovKernel (G n) (hy n) (hadm n)
    ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist seqTime seqMark n ω, q)) q ∂(mppCounting seqTime seqMark ω)
        ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀) =
      ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist seqTime seqMark n ω, q)) q
        ∂(Measure.sum fun n => ((markedHazard (G n (mppHist seqTime seqMark n ω))).withDensity
          fun q => y n (mppHist seqTime seqMark n ω, q)).restrict
            (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ))
        ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀) := by
  have _ : ∀ n, IsMarkovKernel (girsanovKernel (G n) (y n)) := fun n =>
    isMarkovKernel_girsanovKernel (G n) (hy n) (hadm n)
  have hGy : ∀ n x, ∀ᵐ q ∂(girsanovKernel (G n) (y n) x),
      (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤ := fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (G n) (hy n) x).ae_le (hG n x)
  rw [lintegral_mppCounting_eq_lintegral_mppKernelCompensator_mppLaw hGy hh]
  simp_rw [mppKernelCompensator_girsanovKernel hy hadm hfin]

/-- **Characterization by tilted next-point hazards.** Assume the tilted hazards are admissible
and have finite cumulative mass at every finite time. Among laws with `Zₙ₊₁ = z₀` whenever
`Tₙ₊₁ = ∞` almost surely, `mppLaw Gʸ μ₀` is uniquely characterized by its initial law `μ₀`
and by the tilted hazards `yₙ(x, ·) L_{Gₙ(x)}` of the conditional next-point laws for almost
every history `x`. -/
theorem eq_mppLaw_girsanovKernel_iff [StandardBorelSpace E] [Nonempty E]
    [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n)) {z₀ : E}
    (hadm : ∀ n x, GirsanovAdmissible (G n x) (fun q => y n (x, q)) z₀)
    (hfin : ∀ n x, ∀ t < ⊤,
      (markedHazard (G n x)).withDensity (fun q => y n (x, q)) (Iio t ×ˢ univ) < ⊤)
    {Q : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure Q]
    (hQz : ∀ n, ∀ᵐ ω ∂Q, seqTime (n + 1) ω = ⊤ → seqMark (n + 1) ω = z₀) :
    letI := fun n => isMarkovKernel_girsanovKernel (G n) (hy n) (hadm n)
    Q = mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ ↔ Q.map (fun ω => ω 0) = μ₀ ∧
      ∀ n, ∀ᵐ x ∂(Q.map (mppHist seqTime seqMark n)),
        markedHazard (condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) Q x) =
          (markedHazard (G n x)).withDensity fun q => y n (x, q) := by
  have _ : ∀ n, IsMarkovKernel (girsanovKernel (G n) (y n)) := fun n =>
    isMarkovKernel_girsanovKernel (G n) (hy n) (hadm n)
  have hGz : ∀ n x, ∀ᵐ q ∂(girsanovKernel (G n) (y n) x), q.1 = ⊤ → q.2 = z₀ := fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (G n) (hy n) x).ae_le (hadm n x).mark_top
  rw [eq_mppLaw_iff_markedHazard z₀ hGz hQz]
  simp_rw [markedHazard_girsanovKernel_apply (G _) (hy _) (hadm _ _) (hfin _ _)]

end MPP

end ProbabilityTheory.MarkedPointProcess
