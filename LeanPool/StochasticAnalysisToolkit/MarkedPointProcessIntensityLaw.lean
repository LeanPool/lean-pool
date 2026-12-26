/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityExistence
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessHellingerUnbounded

/-!
# Laws given by intensities: existence, uniqueness, non-explosion, Hawkes processes

For marked point processes of finite activity, with a time-dependent, unbounded predictable
intensity `ψ(t, ω, z) dt ν(dz)`, four facts on laws given by intensities.

1. **The Girsanov law has an intensity** (Jacod 1979, Theorem 7.31 with `a = 0`). For a locally
   integrable factor `y`, the law `Pʸ` built from Jacod's Girsanov kernels of the Poisson kernels
   (`girsanovKernel`) has, for its natural filtration and on every horizon, the predictable
   intensity `mppPredFactor y`: `hasPredictableIntensity_mppLaw_girsanovKernel`,
   `ae_mppPredIntensity_eq_mppPredFactor`. It is the case of
   `hasPredictableIntensity_mppLaw_of_markedHazard_eq`, where the kernels need only have the
   hazards `yₙ(x, ·) dt ν(dz)`, `y` finite almost everywhere, with no integrability.
2. **An intensity in `𝓕^Y` determines the law of `Y`** (Jacod 1975, Theorem 3.4):
   `map_eq_mppLaw_girsanovKernel_of_hasPredictableIntensity`, for points on any probability
   space. The locally integrable history factor gives an infinite tilted hazard whenever the
   reference hazard is infinite. With the mark `z₀` at `T = ∞`, the identified law is `Pʸ`
   with the input process's initial law.
3. **Non-explosion** (Jacod 1979, Corollary 8.37(a)). In any filtration, almost surely finitely
   many points fall in `[0, τ]` iff `∫_{(0, τ] × E} ψ dt ν(dz) < ∞` almost surely:
   `HasPredictableIntensity.ae_exists_count_iff`. For the Girsanov law, `E_P[L_τ] = 1` iff this
   integral is finite `Pʸ`-almost surely (with Jacod 1979, Proposition 8.1(a)):
   `lintegral_mppGirsanovDensityAt_eq_one_iff`. In finite activity the local Hellinger condition
   follows: `HasPredictableIntensity.ae_lintegral_hellinger_ne_top`.
4. **Existence with unbounded intensities, and linear Hawkes processes.** General case:
   `girsanovAdmissible_poissonNextKernel_of_lintegral` (in
   `MarkedPointProcessHellingerUnbounded`), `IsPoissonGirsanovFactor.isMarkovKernel` and item 1.
   Hawkes case, `ψ_t(z) = μ(z) + ∑_{i ≥ 1, Tᵢ < t} h(t - Tᵢ, z, Zᵢ)`, where the seed at
   time zero gives no excitation:
   `hawkesFactor`, `isPoissonGirsanovFactor_hawkesFactor`,
   `hasPredictableIntensity_mppLaw_hawkesFactor`, `mppPredIntensity_hawkesFactor_of_mem_Ioc`,
   `lintegral_count_mppLaw_hawkesFactor_le`
   (`E N_τ ≤ τ ∫ μ dν / (1 - c)`), `ae_exists_count_mppLaw_hawkesFactor` (non-explosion) and
   `lintegral_mppGirsanovDensityAt_hawkesFactor_eq_one` (`E_P[L_τ] = 1`), from the general bound
   `HasPredictableIntensity.lintegral_count_le_of_le_hawkes` for any intensity below a linear
   Hawkes intensity.

Tools: `HasPredictableIntensity.mono_horizon` (smaller horizons),
`HasPredictableIntensity.congr_ae` (versions of an intensity), `isPoissonGirsanovFactor_of_le`
(bounded factors), `isPoissonGirsanovFactor_one` and `girsanovKernel_poissonMPPKernel_one` (the
factor `1` gives the Poisson kernel), `mppLaw_congr` (equal kernels give equal laws, whatever
the Markov instances), `exists_mem_Ioc_of_lt_of_le` (strata) and
`lintegral_ennvolume_prod_shift` (time shifts preserve `dt ν(dz)`).

## Hypotheses

* `IsPoissonGirsanovFactor ν y`: `y` is measurable, locally finite in the sense of
  `IsMPPLocallyFinite` (`MarkedPointProcessHellingerUnbounded`: integrable on bounded time
  intervals after every history), and of infinite total mass against the Poisson hazard
  `1{Tₙ < t} dt ν(dz)` when this hazard has infinite total mass. No bound on `y`.
* Hawkes: `μ` and `h ≥ 0` measurable, `0 < ∫ μ dν < ∞`, and the branching ratio
  `∫ h(s, z, z') ds ν(dz) ≤ c < 1` for every parent mark `z'`. The ratio `c < ∞` alone gives the
  existence (`isPoissonGirsanovFactor_hawkesFactor`); `c < 1` gives non-explosion.
* Uniqueness: the mark is `z₀` at `T = ∞`, the intensity is given on each stratum by a locally
  integrable factor, and it holds on every horizon.

## Conventions

* lean-pool's canonical space `ℕ → [0, ∞] × E`, with coordinates `seqTime` and `seqMark`. The
  first point `(T₀, Z₀)`, at time `0`, does not count; the points are the `Tₙ₊₁`. The coordinates
  increase only almost surely, so the intensity and the natural filtration are read through
  lean-pool's `cutTime`. It increases on every path and is `seqTime` almost surely.
* Time is indexed by `[0, ∞]`. The horizon `τ` is real (`HasPredictableIntensity`).
* The intensity of `HasPredictableIntensity` takes values in `[0, ∞)`. Factors take values in
  `[0, ∞]` and are made finite by `ENNReal.toNNReal`. This changes nothing, since a locally
  integrable factor is finite almost everywhere (`IsMPPLocallyFinite.ae_ne_top`).
* `ν` is finite (finite activity).

## Remarks

* Item 1 uses `mppPredIntensity y`: it is `mppPredFactor y` on the strata and `0` after an
  explosion, where `mppPredFactor y` reads `y₀`. No non-explosion is assumed.
* Item 2 needs the convention on the mark at `T = ∞`; otherwise the marks of absent points are
  free and the law is not determined. Every `𝓕^Y`-predictable intensity is a factor of the
  history on each stratum (lean-pool's `exists_measurable_eq_of_measurable_predictable`), so what
  item 2 adds is local integrability and infinite total mass.
* Item 3 is for absolutely continuous compensators. Time atoms are not treated.
* Hawkes: a Girsanov transform of the Poisson law puts no mass at `T = ∞`, so the tilted hazard
  must have infinite total mass, which for the Hawkes factor is `∫ μ dν > 0`. A Hawkes process
  with zero baseline is not covered. `E Λ = 1` is proved on finite horizons only; on `ℝ₊` it
  fails for every non-trivial Hawkes factor (`MarkedPointProcessHawkesHalfLineGeneral`).

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Theorem 3.4).
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer (1979), doi:10.1007/BFb0064907 (Theorem 7.31, Proposition 8.1, Corollary 8.37).
* A. G. Hawkes and D. Oakes, *A cluster process representation of a self-exciting process*,
  J. Appl. Probab. 11 (1974), 493–503, doi:10.2307/3212693.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### An exponential bound for atomless time measures -/

section ExpBound

variable {m : Measure ℝ≥0∞}

/-- For an atomless measure `m` on `[0, ∞]`, `m {u | m [0, u) < x} ≤ x`. -/
theorem measure_setOf_measure_Iio_lt_le (hatom : ∀ t, m {t} = 0) (x : ℝ≥0∞) :
    m {u | m (Iio u) < x} ≤ x := by
  set F : ℝ≥0∞ → ℝ≥0∞ := fun u => m (Iio u) with hFdef
  have hFmono : Monotone F := fun a b h => measure_mono (Iio_subset_Iio h)
  set A := {u | F u < x} with hAdef
  set c := sSup A with hcdef
  have hlow : ∀ u, u < c → u ∈ A := fun u hu => by
    obtain ⟨a, ha, hua⟩ := lt_sSup_iff.1 hu
    exact lt_of_le_of_lt (hFmono hua.le) ha
  have hIic : ∀ u, m (Iic u) = F u := fun u => by
    rw [← Iio_union_right, measure_union (disjoint_left.2 fun _ h h' => (ne_of_lt h) h')
      (measurableSet_singleton u), hatom, add_zero]
  by_cases hc : c ∈ A
  · have hA : A = Iic c := by
      ext u
      exact ⟨fun hu => le_sSup hu, fun hu => lt_of_le_of_lt (hFmono hu) hc⟩
    rw [hA, hIic]
    exact hc.le
  · have hA : A = Iio c := by
      ext u
      refine ⟨fun hu => lt_of_le_of_ne (le_sSup hu) fun h => hc (by rw [hcdef, ← h]; exact hu),
        hlow u⟩
    rw [hA]
    change F c ≤ x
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
    rw [hunion, Monotone.measure_iUnion fun i j hij => Iic_subset_Iic.2 (hu_mono.monotone hij)]
    exact iSup_le fun n => (hIic (u n)).trans_le (hlow _ (hu n).2).le

/-- **The exponential bound.** For an atomless s-finite measure `m` on `[0, ∞]`,
`∫ e^{-m [0, u)} m(du) ≤ 1`. No finiteness of `m` is assumed. -/
theorem lintegral_expNeg_measure_Iio_le_one [SFinite m] (hatom : ∀ t, m {t} = 0) :
    ∫⁻ u, (ENNReal.expNeg (m (Iio u)) : ℝ≥0∞) ∂m ≤ 1 := by
  have hgm : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (-r)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)
  have hFm : Monotone fun u : ℝ≥0∞ => m (Iio u) := fun a b h => measure_mono (Iio_subset_Iio h)
  have hF : Measurable fun u : ℝ≥0∞ => m (Iio u) := hFm.measurable
  have hmeas : Measurable (Function.uncurry fun (u : ℝ≥0∞) (r : ℝ) =>
      {r : ℝ | m (Iio u) < ENNReal.ofReal r}.indicator
        (fun r => ENNReal.ofReal (Real.exp (-r))) r) := by
    change Measurable fun p : ℝ≥0∞ × ℝ => {r : ℝ | m (Iio p.1) < ENNReal.ofReal r}.indicator
      (fun r => ENNReal.ofReal (Real.exp (-r))) p.2
    simp only [indicator_apply, mem_ofPred_eq]
    exact Measurable.ite (measurableSet_lt (hF.comp measurable_fst)
      (ENNReal.measurable_ofReal.comp measurable_snd)) (hgm.comp measurable_snd) measurable_const
  have h1 : ∫⁻ u, (ENNReal.expNeg (m (Iio u)) : ℝ≥0∞) ∂m =
      ∫⁻ r, ENNReal.ofReal (Real.exp (-r)) * m {u | m (Iio u) < ENNReal.ofReal r} := by
    simp_rw [coe_expNeg_eq_lintegral_lt]
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    refine lintegral_congr fun r => ?_
    rw [← lintegral_indicator_const (measurableSet_lt hF measurable_const)]
    refine lintegral_congr fun u => ?_
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 := lintegral_exp_neg_mul_min_add (⊤ : ℝ≥0∞)
  simp only [min_top_right, ENNReal.expNeg_top, ENNReal.coe_zero, add_zero] at h2
  rw [h1]
  calc ∫⁻ r, ENNReal.ofReal (Real.exp (-r)) * m {u | m (Iio u) < ENNReal.ofReal r}
      ≤ ∫⁻ r, ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal r :=
        lintegral_mono fun r => mul_le_mul_right (measure_setOf_measure_Iio_lt_le hatom _) _
    _ = 1 := h2

end ExpBound

/-! ### Non-explosion: Jacod's Corollary 8.37(a) for intensities -/

section NonExplosion

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-- **The cumulative intensity is predictable**: for a predictable `g ≥ 0`,
`(t, ω) ↦ ∫ 1{s < t} g(s, ω, z) ρ(ds, dz)` is predictable, for an s-finite `ρ`. -/
theorem measurable_lintegral_predictable (𝓕 : Filtration ℝ≥0∞ mΩ)
    {g : (ℝ≥0∞ × Ω) × E → ℝ≥0∞} (hg : Measurable[predictableMark 𝓕] g) (ρ : Measure (ℝ × E))
    [SFinite ρ] :
    Measurable[𝓕.predictable] fun p : ℝ≥0∞ × Ω =>
      ∫⁻ q, (if ENNReal.ofReal q.1 < p.1 then g ((ENNReal.ofReal q.1, p.2), q.2) else 0) ∂ρ := by
  have h := measurable_indicator_lt_predictable 𝓕 hg
  let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
  have h2 : Measurable fun r : (ℝ≥0∞ × Ω) × (ℝ × E) =>
      ((ENNReal.ofReal r.2.1, r.1), r.2.2) :=
    ((ENNReal.measurable_ofReal.comp measurable_snd.fst).prodMk measurable_fst).prodMk
      measurable_snd.snd
  have h3 := (h.comp h2).lintegral_prod_right' (ν := ρ)
  have e : (fun p : ℝ≥0∞ × Ω =>
      ∫⁻ q, (if ENNReal.ofReal q.1 < p.1 then g ((ENNReal.ofReal q.1, p.2), q.2) else 0) ∂ρ) =
      fun p => ∫⁻ q, ({q : (ℝ≥0∞ × (ℝ≥0∞ × Ω)) × E | q.1.1 < q.1.2.1}.indicator
        (fun q => g ((q.1.1, q.1.2.2), q.2)) ∘ fun r : (ℝ≥0∞ × Ω) × (ℝ × E) =>
          ((ENNReal.ofReal r.2.1, r.1), r.2.2)) (p, q) ∂ρ := by
    funext p
    refine lintegral_congr fun q => ?_
    simp [indicator]
  rw [e]
  exact h3

namespace HasPredictableIntensity

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {ν : Measure E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}

/-- **A smaller horizon.** An intensity on `[0, τ']` is an intensity on `[0, τ]`, `0 ≤ τ ≤ τ'`:
the integrand `H` is cut at `τ` by the predictable time set `[0, τ]`. -/
theorem mono_horizon [SFinite ν] {τ' : ℝ}
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ') (hτ : 0 ≤ τ) (hττ' : τ ≤ τ') :
    HasPredictableIntensity P 𝓕 T Z ν lam τ := by
  refine ⟨H.pos, H.increasing, H.measurableSet_le, H.measurableSet_mark, H.measurable_intensity,
    fun G hG => ?_⟩
  set c := ENNReal.ofReal τ
  have hI : Measurable[predictableMark 𝓕] fun x : (ℝ≥0∞ × Ω) × E =>
      (Iic c).indicator (fun _ => (1 : ℝ≥0∞)) x.1.1 := by
    let _ : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
    exact (measurable_const.indicator measurableSet_Iic).comp
      ((measurable_fst_predictable 𝓕).comp measurable_fst)
  have h := H.lintegral_tsum _ (hI.mul hG)
  have hcc : c ≤ ENNReal.ofReal τ' := ENNReal.ofReal_le_ofReal hττ'
  calc ∫⁻ ω, ∑' n, (if T n ω ≤ c then G ((T n ω, ω), Z n ω) else 0) ∂P
      = ∫⁻ ω, ∑' n, (if T n ω ≤ ENNReal.ofReal τ' then
          (Iic c).indicator (fun _ => (1 : ℝ≥0∞)) (T n ω) * G ((T n ω, ω), Z n ω) else 0) ∂P := by
        refine lintegral_congr fun ω => tsum_congr fun n => ?_
        by_cases h1 : T n ω ≤ c
        · simp [h1, h1.trans hcc]
        · simp [h1]
    _ = _ := h
    _ = _ := by
      refine lintegral_congr fun ω => ?_
      have hae : ∀ᵐ q ∂((volume.restrict (Ioc 0 τ')).prod ν), q.1 ∈ Ioc 0 τ' :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      have hres : (volume.restrict (Ioc 0 τ)).prod ν =
          ((volume.restrict (Ioc 0 τ')).prod ν).restrict (Ioc 0 τ ×ˢ univ) := by
        rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 (Ioc_subset_Ioc_right hττ')]
      rw [hres, ← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
      refine lintegral_congr_ae (hae.mono fun q hq => ?_)
      by_cases h1 : q.1 ≤ τ
      · have hm : q ∈ Ioc 0 τ ×ˢ (univ : Set E) := ⟨⟨hq.1, h1⟩, mem_univ _⟩
        simp [indicator_of_mem hm, c, ENNReal.ofReal_le_ofReal h1]
      · have hm : q ∉ Ioc 0 τ ×ˢ (univ : Set E) := fun h' => h1 h'.1.2
        simp [indicator_of_notMem hm, c, (ENNReal.ofReal_le_ofReal_iff hτ).not.2 h1]

/-- **A version of the intensity.** An intensity may be changed on a `P ⊗ dt ⊗ ν`-null set, to
any predictable function. -/
theorem congr_ae (H : HasPredictableIntensity P 𝓕 T Z ν lam τ)
    {lam' : (ℝ≥0∞ × Ω) × E → ℝ≥0} (hlam' : Measurable[predictableMark 𝓕] lam')
    (h : ∀ᵐ ω ∂P, ∀ᵐ q ∂((volume.restrict (Ioc 0 τ)).prod ν),
      lam ((ENNReal.ofReal q.1, ω), q.2) = lam' ((ENNReal.ofReal q.1, ω), q.2)) :
    HasPredictableIntensity P 𝓕 T Z ν lam' τ :=
  ⟨H.pos, H.increasing, H.measurableSet_le, H.measurableSet_mark, hlam', fun G hG =>
    (H.lintegral_tsum G hG).trans (lintegral_congr_ae (h.mono fun _ hω =>
      lintegral_congr_ae (hω.mono fun _ hq => by simp only [hq])))⟩

/-- Finitely many points in `[0, τ]` are the first `N`. -/
theorem exists_count_of_tsum_ne_top (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) {ω : Ω}
    (hω : ∑' n, (if T n ω ≤ ENNReal.ofReal τ then (1 : ℝ≥0∞) else 0) ≠ ⊤) :
    ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N := by
  have hf : {n | T n ω ≤ ENNReal.ofReal τ}.Finite := by
    refine (ENNReal.finite_const_le_of_tsum_ne_top hω one_ne_zero).subset fun n hn => ?_
    have : T n ω ≤ ENNReal.ofReal τ := hn
    simp [this]
  classical
  have hex : ∃ n, ¬ T n ω ≤ ENNReal.ofReal τ := by
    by_contra hcon
    push Not at hcon
    exact Set.infinite_univ (hf.subset fun n _ => hcon n)
  refine ⟨Nat.find hex, fun n => ⟨fun h => ?_, fun h => not_not.1 (Nat.find_min hex h)⟩⟩
  by_contra hn
  exact Nat.find_spec hex ((H.monotone_time ω (not_lt.1 hn)).trans h)

/-- **Finite cumulative intensity implies finitely many points** (Jacod 1979, Corollary 8.37(a),
"if" direction, for an intensity in any filtration). If `∫_{(0, τ] × E} λ dt ν(dz) < ∞` almost
surely, then almost surely only finitely many points fall in `[0, τ]`. The proof tests the
compensator identity with the predictable integrand `e^{-A_t}`, `A_t = ∫_{(0, t) × E} λ`, and uses
`∫ e^{-A} dA ≤ 1` (`lintegral_expNeg_measure_Iio_le_one`): `E[N_τ e^{-A_τ}] ≤ 1`. -/
theorem ae_exists_count_of_ae_lintegral_ne_top [IsFiniteMeasure P] [SFinite ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ)
    (hfin : ∀ᵐ ω ∂P, ∫⁻ q, (lam ((ENNReal.ofReal q.1, ω), q.2) : ℝ≥0∞)
      ∂((volume.restrict (Ioc 0 τ)).prod ν) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N := by
  set ρ := (volume.restrict (Ioc 0 τ)).prod ν with hρ
  set A : ℝ≥0∞ × Ω → ℝ≥0∞ := fun p => ∫⁻ q, (if ENNReal.ofReal q.1 < p.1 then
    (lam ((ENNReal.ofReal q.1, p.2), q.2) : ℝ≥0∞) else 0) ∂ρ with hA
  have hAm : Measurable[𝓕.predictable] A :=
    measurable_lintegral_predictable 𝓕 H.measurable_intensity.coe_nnreal_ennreal ρ
  set G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞ := fun x => ENNReal.expNeg (A x.1) with hG
  have hGm : Measurable[predictableMark 𝓕] G := by
    let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
    exact measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (hAm.comp measurable_fst))
  have hlm : Measurable fun x : (ℝ≥0∞ × Ω) × E => (lam x : ℝ≥0∞) :=
    (H.measurable_intensity.mono (predictableMark_le 𝓕) le_rfl).coe_nnreal_ennreal
  -- the right side of the compensator identity is at most `1`, path by path
  have hR : ∀ ω, ∫⁻ q, G ((ENNReal.ofReal q.1, ω), q.2) *
      lam ((ENNReal.ofReal q.1, ω), q.2) ∂ρ ≤ 1 := by
    intro ω
    set f : ℝ × E → ℝ≥0∞ := fun q => lam ((ENNReal.ofReal q.1, ω), q.2) with hf
    have hfm : Measurable f := hlm.comp
      ((ENNReal.measurable_ofReal.comp measurable_fst |>.prodMk measurable_const).prodMk
        measurable_snd)
    have hφ : Measurable fun q : ℝ × E => ENNReal.ofReal q.1 :=
      ENNReal.measurable_ofReal.comp measurable_fst
    set M : Measure ℝ≥0∞ := (ρ.withDensity f).map fun q => ENNReal.ofReal q.1 with hM
    have hMA : ∀ u, M (Iio u) = A (u, ω) := by
      intro u
      rw [hM, Measure.map_apply hφ measurableSet_Iio, withDensity_apply _ (hφ measurableSet_Iio),
        ← lintegral_indicator (hφ measurableSet_Iio)]
      refine lintegral_congr fun q => ?_
      by_cases h : ENNReal.ofReal q.1 < u <;> simp [h, hf]
    have hatom : ∀ t, M {t} = 0 := by
      intro t
      rw [hM, Measure.map_apply hφ (measurableSet_singleton t)]
      refine withDensity_absolutelyContinuous _ _ ?_
      have hsub : (fun q : ℝ × E => ENNReal.ofReal q.1) ⁻¹' {t} =
          (ENNReal.ofReal ⁻¹' {t}) ×ˢ (univ : Set E) := by
        ext q
        simp
      rw [hsub, hρ, Measure.prod_prod,
        Measure.restrict_apply (ENNReal.measurable_ofReal (measurableSet_singleton t))]
      have h0 : volume (ENNReal.ofReal ⁻¹' {t} ∩ Ioc 0 τ) = 0 := by
        refine Set.Subsingleton.measure_zero (fun a ha b hb => ?_) _
        exact (ENNReal.ofReal_eq_ofReal_iff ha.2.1.le hb.2.1.le).1 (ha.1.trans hb.1.symm)
      rw [h0, zero_mul]
    have hFm : Measurable fun u : ℝ≥0∞ => (ENNReal.expNeg (M (Iio u)) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (show Monotone fun u => M (Iio u) from
          fun a b h => measure_mono (Iio_subset_Iio h)).measurable)
    calc ∫⁻ q, G ((ENNReal.ofReal q.1, ω), q.2) * lam ((ENNReal.ofReal q.1, ω), q.2) ∂ρ
        = ∫⁻ q, (f * ((fun u => (ENNReal.expNeg (M (Iio u)) : ℝ≥0∞)) ∘
            fun q : ℝ × E => ENNReal.ofReal q.1)) q ∂ρ := by
          refine lintegral_congr fun q => ?_
          simp only [Pi.mul_apply, Function.comp_apply, hMA, hG, hf]
          ring
      _ = ∫⁻ q, ((fun u => (ENNReal.expNeg (M (Iio u)) : ℝ≥0∞)) ∘
            fun q : ℝ × E => ENNReal.ofReal q.1) q ∂(ρ.withDensity f) :=
          (lintegral_withDensity_eq_lintegral_mul _ hfm (hFm.comp hφ)).symm
      _ = ∫⁻ u, (ENNReal.expNeg (M (Iio u)) : ℝ≥0∞) ∂M := (lintegral_map hFm hφ).symm
      _ ≤ 1 := lintegral_expNeg_measure_Iio_le_one hatom
  have key := H.lintegral_tsum G hGm
  have hLm : Measurable fun ω => ∑' n, (if T n ω ≤ ENNReal.ofReal τ then
      G ((T n ω, ω), Z n ω) else 0) :=
    Measurable.tsum fun n => H.measurable_term hGm n ENNReal.ofReal_ne_top
  have hLfin : ∫⁻ ω, ∑' n, (if T n ω ≤ ENNReal.ofReal τ then G ((T n ω, ω), Z n ω) else 0) ∂P ≠
      ⊤ := by
    rw [key]
    refine ne_top_of_le_ne_top (measure_ne_top P univ) ?_
    calc _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono hR
      _ = P univ := by rw [lintegral_const, one_mul]
  filter_upwards [ae_lt_top hLm hLfin, hfin] with ω h1 h2
  refine H.exists_count_of_tsum_ne_top fun hcount => ?_
  have hAtop : A (⊤, ω) = ∫⁻ q, (lam ((ENNReal.ofReal q.1, ω), q.2) : ℝ≥0∞) ∂ρ := by
    simp [hA, ENNReal.ofReal_lt_top]
  have he : (ENNReal.expNeg (A (⊤, ω)) : ℝ≥0∞) ≠ 0 := by
    rw [hAtop, ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]
    exact h2
  have hle : (∑' n, (if T n ω ≤ ENNReal.ofReal τ then (1 : ℝ≥0∞) else 0)) *
      ENNReal.expNeg (A (⊤, ω)) ≤
      ∑' n, (if T n ω ≤ ENNReal.ofReal τ then G ((T n ω, ω), Z n ω) else 0) := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun n => ?_
    split_ifs
    · rw [one_mul, hG]
      refine ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
      exact lintegral_mono fun q => by
        split_ifs with h3 h4
        · exact le_rfl
        · exact absurd ENNReal.ofReal_lt_top h4
        · exact zero_le
        · exact le_rfl
    · rw [zero_mul]
  rw [hcount, ENNReal.top_mul he] at hle
  exact (lt_of_le_of_lt hle h1).ne rfl

/-- The integrand `1{t ≤ Tₖ}` is predictable. -/
theorem measurable_indicator_le_time (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) (k : ℕ) :
    Measurable[predictableMark 𝓕]
      ({x : (ℝ≥0∞ × Ω) × E | T k x.1.2 < x.1.1}ᶜ.indicator (1 : (ℝ≥0∞ × Ω) × E → ℝ≥0∞)) := by
  let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
  have hJ := H.measurable_jump (j := fun _ => (1 : ℝ≥0∞)) measurable_const k
  have hS : MeasurableSet[𝓕.predictable] {p : ℝ≥0∞ × Ω | T k p.2 < p.1} := by
    convert hJ (measurableSet_singleton 1) using 1
    ext p
    by_cases h : T k p.2 < p.1 <;> simp [h]
  exact measurable_one.indicator (measurable_fst hS).compl

/-- At most `k + 1` points of `[0, τ]` lie in `[0, Tₖ]`. -/
theorem tsum_indicator_le_time_le (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) (k : ℕ)
    (ω : Ω) :
    ∑' n, (if T n ω ≤ ENNReal.ofReal τ then
      {x : (ℝ≥0∞ × Ω) × E | T k x.1.2 < x.1.1}ᶜ.indicator 1 ((T n ω, ω), Z n ω) else 0) ≤
      ((k + 1 : ℕ) : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := Finset.range (k + 1)) fun n hn => ?_]
  · calc _ ≤ ∑ _ ∈ Finset.range (k + 1), (1 : ℝ≥0∞) := Finset.sum_le_sum fun n _ => by
          split_ifs
          · exact indicator_le_self' (fun _ _ => zero_le) _
          · exact zero_le
      _ = _ := by simp
  · rw [Finset.mem_range, not_lt] at hn
    split_ifs with h
    · have hlt : T k ω < T n ω :=
        H.time_lt (Nat.lt_of_succ_le hn) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
      have hmem : ((T n ω, ω), Z n ω) ∉ {x : (ℝ≥0∞ × Ω) × E | T k x.1.2 < x.1.1}ᶜ :=
        fun h' => h' hlt
      exact indicator_of_notMem hmem _
    · rfl

/-- **Finitely many points imply a finite cumulative intensity** (Jacod 1979, Corollary 8.37(a),
"only if" direction, for an intensity in any filtration). The proof tests the compensator identity
with the predictable integrands `1{t ≤ Tₖ}`: `E ∫_{(0, τ ∧ Tₖ]} λ ≤ k + 1`. -/
theorem ae_lintegral_ne_top_of_ae_exists_count [IsFiniteMeasure P] [SFinite ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ)
    (hcount : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N) :
    ∀ᵐ ω ∂P, ∫⁻ q, (lam ((ENNReal.ofReal q.1, ω), q.2) : ℝ≥0∞)
      ∂((volume.restrict (Ioc 0 τ)).prod ν) ≠ ⊤ := by
  set ρ := (volume.restrict (Ioc 0 τ)).prod ν with hρ
  have hρ' : ρ = (volume.prod ν).restrict (Ioc 0 τ ×ˢ univ) := by
    rw [hρ, ← Measure.prod_restrict, Measure.restrict_univ]
  have mq : Measurable fun r : Ω × (ℝ × E) => ((ENNReal.ofReal r.2.1, r.1), r.2.2) :=
    ((ENNReal.measurable_ofReal.comp measurable_snd.fst).prodMk measurable_fst).prodMk
      measurable_snd.snd
  have hlm : Measurable fun x : (ℝ≥0∞ × Ω) × E => (lam x : ℝ≥0∞) :=
    (H.measurable_intensity.mono (predictableMark_le 𝓕) le_rfl).coe_nnreal_ennreal
  -- the test integrands `1{t ≤ Tₖ}`
  set G : ℕ → (ℝ≥0∞ × Ω) × E → ℝ≥0∞ := fun k =>
    {x | T k x.1.2 < x.1.1}ᶜ.indicator 1 with hG
  have hGm : ∀ k, Measurable[predictableMark 𝓕] (G k) := H.measurable_indicator_le_time
  have hk : ∀ k, ∀ᵐ ω ∂P, ∫⁻ q, G k ((ENNReal.ofReal q.1, ω), q.2) *
      lam ((ENNReal.ofReal q.1, ω), q.2) ∂ρ ≠ ⊤ := by
    intro k
    have key := H.lintegral_tsum (G k) (hGm k)
    have hjoint : Measurable fun r : Ω × (ℝ × E) => G k ((ENNReal.ofReal r.2.1, r.1), r.2.2) *
        lam ((ENNReal.ofReal r.2.1, r.1), r.2.2) :=
      (((hGm k).mono (predictableMark_le 𝓕) le_rfl).comp mq).mul (hlm.comp mq)
    refine ae_lt_top hjoint.lintegral_prod_right' ?_ |>.mono fun ω h => h.ne
    rw [← key]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (k + 1))
      (measure_ne_top P univ)) ?_
    calc _ ≤ ∫⁻ _, ((k + 1 : ℕ) : ℝ≥0∞) ∂P := lintegral_mono (H.tsum_indicator_le_time_le k)
      _ = _ := lintegral_const _
  filter_upwards [hcount, ae_all_iff.2 hk] with ω ⟨N, hN⟩ h
  have hTN : ENNReal.ofReal τ < T N ω := not_le.1 fun h' => lt_irrefl N ((hN N).1 h')
  refine ne_of_eq_of_ne (lintegral_congr_ae ?_) (h N)
  rw [hρ']
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
  have : ¬ T N ω < ENNReal.ofReal q.1 :=
    not_lt.2 ((ENNReal.ofReal_le_ofReal hq.1.2).trans hTN.le)
  simp [hG, this]

/-- **Jacod's Corollary 8.37(a) for intensities.** For points with a predictable intensity `λ`
on `[0, τ]` in any filtration, almost surely only finitely many points fall in `[0, τ]` if and
only if `∫_{(0, τ] × E} λ dt ν(dz) < ∞` almost surely. -/
theorem ae_exists_count_iff [IsFiniteMeasure P] [SFinite ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) :
    (∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N) ↔
      ∀ᵐ ω ∂P, ∫⁻ q, (lam ((ENNReal.ofReal q.1, ω), q.2) : ℝ≥0∞)
        ∂((volume.restrict (Ioc 0 τ)).prod ν) ≠ ⊤ :=
  ⟨H.ae_lintegral_ne_top_of_ae_exists_count, H.ae_exists_count_of_ae_lintegral_ne_top⟩

/-- **The local Hellinger condition is automatic in finite activity** (through Jacod 1979,
Corollary 8.37(a)). If `ν` is finite and almost
surely only finitely many points fall in `[0, τ]`, then `∫_{(0, τ] × E} (1 - √λ)² dt ν(dz) < ∞`
almost surely, since `(1 - √λ)² ≤ 1 + λ`. -/
theorem ae_lintegral_hellinger_ne_top [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ)
    (hcount : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N) :
    ∀ᵐ ω ∂P, ∫⁻ q, ENNReal.ofReal ((1 - Real.sqrt (lam ((ENNReal.ofReal q.1, ω), q.2))) ^ 2)
      ∂((volume.restrict (Ioc 0 τ)).prod ν) ≠ ⊤ := by
  filter_upwards [H.ae_lintegral_ne_top_of_ae_exists_count hcount] with ω hω
  set ρ := (volume.restrict (Ioc 0 τ)).prod ν with hρ
  have hle : ∀ q : ℝ × E, ENNReal.ofReal ((1 - Real.sqrt (lam ((ENNReal.ofReal q.1, ω), q.2))) ^ 2)
      ≤ 1 + (lam ((ENNReal.ofReal q.1, ω), q.2) : ℝ≥0∞) := fun q => by
    set x : ℝ≥0 := lam ((ENNReal.ofReal q.1, ω), q.2)
    have hx : (1 - Real.sqrt x) ^ 2 ≤ 1 + x := by
      have h1 := Real.sq_sqrt x.coe_nonneg
      have h2 := Real.sqrt_nonneg (x : ℝ)
      nlinarith
    calc ENNReal.ofReal ((1 - Real.sqrt x) ^ 2) ≤ ENNReal.ofReal (1 + x) :=
          ENNReal.ofReal_le_ofReal hx
      _ = 1 + (x : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add zero_le_one x.coe_nonneg, ENNReal.ofReal_one,
            ENNReal.ofReal_coe_nnreal]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
  exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hω⟩

end HasPredictableIntensity

end NonExplosion

/-! ### Non-explosion of Hawkes processes -/

section Hawkes

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- **A shift in time preserves Lebesgue integrals on `[0, ∞]`**: for `a < ∞`,
`∫ 1{a < t} g(t - a) dt = ∫ g(t) dt`. -/
theorem lintegral_ennvolume_shift {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) {a : ℝ≥0∞}
    (ha : a ≠ ⊤) :
    ∫⁻ t, (if a < t then g (t - a) else 0) ∂ennvolume = ∫⁻ t, g t ∂ennvolume := by
  have hα : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hF : Measurable fun t : ℝ≥0∞ => if a < t then g (t - a) else 0 :=
    Measurable.ite measurableSet_Ioi (hg.comp (measurable_id.sub_const a)) measurable_const
  rw [ennvolume, lintegral_map hF ENNReal.measurable_ofReal,
    lintegral_map hg ENNReal.measurable_ofReal]
  set k : ℝ → ℝ≥0∞ := fun u => if 0 < u then g (ENNReal.ofReal u) else 0 with hk
  calc ∫⁻ r in Ici 0, (if a < ENNReal.ofReal r then g (ENNReal.ofReal r - a) else 0)
      = ∫⁻ r, k (r - a.toReal) := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun r => ?_
        by_cases hr : 0 ≤ r
        · rw [indicator_of_mem (mem_Ici.2 hr)]
          by_cases h : a < ENNReal.ofReal r
          · have h' : a.toReal < r := (ENNReal.lt_ofReal_iff_toReal_lt ha).1 h
            simp only [hk, h, sub_pos.2 h', ↓reduceIte]
            rw [ENNReal.ofReal_sub r hα, ENNReal.ofReal_toReal ha]
          · have h' : ¬ 0 < r - a.toReal := fun h' =>
              h ((ENNReal.lt_ofReal_iff_toReal_lt ha).2 (sub_pos.1 h'))
            simp [hk, h, h']
        · rw [indicator_of_notMem (fun h => hr (mem_Ici.1 h))]
          have h' : ¬ 0 < r - a.toReal := by linarith [not_le.1 hr]
          simp [hk, h']
    _ = ∫⁻ r, k r := lintegral_sub_right_eq_self k a.toReal
    _ = ∫⁻ r in Ioi 0, g (ENNReal.ofReal r) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun r => ?_
        by_cases h : 0 < r <;> simp [hk, h]
    _ = ∫⁻ r in Ici 0, g (ENNReal.ofReal r) := by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]

/-- **A shift in time preserves Lebesgue integrals on `[0, ∞] × E`**: for `a < ∞`,
`∫ 1{a < t} f(t - a, z) dt ν(dz) = ∫ f dt ν(dz)`. -/
theorem lintegral_ennvolume_prod_shift [SFinite ν] {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    ∫⁻ q, (if a < q.1 then f (q.1 - a, q.2) else 0) ∂(ennvolume.prod ν) =
      ∫⁻ q, f q ∂(ennvolume.prod ν) := by
  have hF : Measurable fun q : ℝ≥0∞ × E => if a < q.1 then f (q.1 - a, q.2) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (hf.comp ((measurable_fst.sub_const a).prodMk measurable_snd)) measurable_const
  rw [lintegral_prod_symm _ hF.aemeasurable, lintegral_prod_symm _ hf.aemeasurable]
  exact lintegral_congr fun z =>
    lintegral_ennvolume_shift (hf.comp (measurable_id.prodMk measurable_const)) ha

namespace HasPredictableIntensity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ}
  {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}

/-- **The mean number of points of a subcritical Hawkes process.** Suppose the intensity is at
most the linear Hawkes intensity `μ(z) + ∑_{Tₙ < t} h(t - Tₙ, z, Zₙ)` on `(0, τ]`, with baseline
`μ` and kernel `h ≥ 0` of branching ratio `∫ h(s, z, z') ds ν(dz) ≤ c < 1` for every parent mark
`z'`. Then `E N_τ ≤ τ ∫ μ dν / (1 - c)`. The proof localises at the points: with
`Nᵏ = #{n : Tₙ ≤ τ, Tₙ ≤ Tₖ} ≤ k + 1`, the compensator identity gives
`E Nᵏ ≤ τ ∫ μ dν + c E Nᵏ`. -/
theorem lintegral_count_le_of_le_hawkes [IsProbabilityMeasure P] [SFinite ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) (hτ : 0 ≤ τ) {μ : E → ℝ≥0∞}
    {h : ℝ≥0∞ × E × E → ℝ≥0∞} (hμ : Measurable μ) (hh : Measurable h) {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hlam : ∀ ω t z, 0 < t → t ≤ ENNReal.ofReal τ → (lam ((t, ω), z) : ℝ≥0∞) ≤
      μ z + ∑' n, if T n ω < t then h (t - T n ω, z, Z n ω) else 0) :
    ∫⁻ ω, ∑' n, (if T n ω ≤ ENNReal.ofReal τ then (1 : ℝ≥0∞) else 0) ∂P ≤
      ENNReal.ofReal τ * (∫⁻ z, μ z ∂ν) / (1 - c) := by
  set ρ := (volume.restrict (Ioc 0 τ)).prod ν with hρ
  have hρ' : ρ = (volume.prod ν).restrict (Ioc 0 τ ×ˢ univ) := by
    rw [hρ, ← Measure.prod_restrict, Measure.restrict_univ]
  set B := ENNReal.ofReal τ * ∫⁻ z, μ z ∂ν with hB
  set G : ℕ → (ℝ≥0∞ × Ω) × E → ℝ≥0∞ := fun k =>
    {x | T k x.1.2 < x.1.1}ᶜ.indicator 1 with hG
  set N : ℕ → Ω → ℝ≥0∞ := fun k ω => ∑' n, (if T n ω ≤ ENNReal.ofReal τ then
    G k ((T n ω, ω), Z n ω) else 0) with hN
  have hc1 : (1 - c) ≠ 0 := (tsub_pos_of_lt hc).ne'
  have hctop : c ≠ ⊤ := (hc.trans ENNReal.one_lt_top).ne
  -- the bound of the compensator integral, path by path
  have hpath : ∀ k ω, ∫⁻ q, G k ((ENNReal.ofReal q.1, ω), q.2) *
      lam ((ENNReal.ofReal q.1, ω), q.2) ∂ρ ≤ B + N k ω * c := by
    intro k ω
    set Gq : ℝ × E → ℝ≥0∞ := fun q => G k ((ENNReal.ofReal q.1, ω), q.2) with hGq
    have hGqm : Measurable Gq := ((H.measurable_indicator_le_time k).mono
      (predictableMark_le 𝓕) le_rfl).comp
      (((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_const).prodMk
        measurable_snd)
    have hGq1 : ∀ q, Gq q ≤ 1 := fun q => indicator_le_self' (fun _ _ => zero_le) _
    set hn : ℕ → ℝ × E → ℝ≥0∞ := fun n q => if T n ω < ENNReal.ofReal q.1 then
      h (ENNReal.ofReal q.1 - T n ω, q.2, Z n ω) else 0 with hhn
    have hhnm : ∀ n, Measurable (hn n) := fun n =>
      Measurable.ite (measurableSet_lt measurable_const
        (ENNReal.measurable_ofReal.comp measurable_fst))
        (hh.comp ((((ENNReal.measurable_ofReal.comp measurable_fst).sub_const _)).prodMk
          (measurable_snd.prodMk measurable_const))) measurable_const
    calc ∫⁻ q, Gq q * lam ((ENNReal.ofReal q.1, ω), q.2) ∂ρ
        ≤ ∫⁻ q, Gq q * (μ q.2 + ∑' n, hn n q) ∂ρ := by
          rw [hρ']
          refine setLIntegral_mono_ae ((hGqm.mul ((hμ.comp measurable_snd).add
            (Measurable.tsum hhnm))).aemeasurable) (ae_of_all _ fun q hq => ?_)
          gcongr
          exact hlam ω _ q.2 (ENNReal.ofReal_pos.2 hq.1.1) (ENNReal.ofReal_le_ofReal hq.1.2)
      _ = ∫⁻ q, Gq q * μ q.2 ∂ρ + ∑' n, ∫⁻ q, Gq q * hn n q ∂ρ := by
          simp_rw [mul_add]
          rw [lintegral_add_left (f := fun q => Gq q * μ q.2) (hGqm.mul (hμ.comp measurable_snd))]
          simp_rw [← ENNReal.tsum_mul_left]
          rw [MeasureTheory.lintegral_tsum (f := fun n q => Gq q * hn n q)
            fun n => (hGqm.mul (hhnm n)).aemeasurable]
      _ ≤ B + ∑' n, (if T n ω ≤ ENNReal.ofReal τ then G k ((T n ω, ω), Z n ω) else 0) * c := by
          gcongr with n
          · calc ∫⁻ q, Gq q * μ q.2 ∂ρ ≤ ∫⁻ q, μ q.2 ∂ρ :=
                  lintegral_mono fun q => by
                    calc Gq q * μ q.2 ≤ 1 * μ q.2 := by gcongr; exact hGq1 q
                      _ = μ q.2 := one_mul _
              _ = B := by
                  rw [hρ, lintegral_prod (f := fun q : ℝ × E => μ q.2)
                    (hμ.comp measurable_snd).aemeasurable]
                  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
                    sub_zero, hB]
                  rw [mul_comm]
          · by_cases hcase : T n ω ≤ ENNReal.ofReal τ ∧ ¬ T k ω < T n ω
            · have h1 : G k ((T n ω, ω), Z n ω) = 1 := by
                simp [hG, hcase.2]
              simp only [hcase.1, ↓reduceIte, h1, one_mul]
              have hTn : T n ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcase.1
              calc ∫⁻ q, Gq q * hn n q ∂ρ ≤ ∫⁻ q, hn n q ∂ρ := lintegral_mono fun q => by
                    calc Gq q * hn n q ≤ 1 * hn n q := by gcongr; exact hGq1 q
                      _ = hn n q := one_mul _
                _ = ∫⁻ q in Ioc 0 (ENNReal.ofReal τ) ×ˢ univ,
                      (if T n ω < q.1 then h (q.1 - T n ω, q.2, Z n ω) else 0)
                      ∂(ennvolume.prod ν) := lintegral_ofReal_prod hτ (g := fun q =>
                        if T n ω < q.1 then h (q.1 - T n ω, q.2, Z n ω) else 0)
                        (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
                          (hh.comp ((measurable_fst.sub_const _).prodMk
                            (measurable_snd.prodMk measurable_const))) measurable_const)
                _ ≤ ∫⁻ q, (if T n ω < q.1 then h (q.1 - T n ω, q.2, Z n ω) else 0)
                      ∂(ennvolume.prod ν) := setLIntegral_le_lintegral _ _
                _ ≤ ∫⁻ q, h (q.1, q.2, Z n ω) ∂(ennvolume.prod ν) :=
                    (lintegral_ennvolume_prod_shift (f := fun q => h (q.1, q.2, Z n ω))
                      (hh.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
                      hTn).le
                _ ≤ c := hhc _
            · have h0 : ∫⁻ q, Gq q * hn n q ∂ρ = 0 := by
                rw [hρ', setLIntegral_congr_fun (g := fun _ => 0)
                  (measurableSet_Ioc.prod MeasurableSet.univ) fun q hq => ?_, lintegral_zero]
                by_cases h2 : T n ω < ENNReal.ofReal q.1
                · by_cases h3 : T k ω < ENNReal.ofReal q.1
                  · simp [hGq, hG, indicator_apply, h3]
                  · exfalso
                    exact hcase ⟨h2.le.trans (ENNReal.ofReal_le_ofReal hq.1.2),
                      not_lt.2 (h2.le.trans (not_lt.1 h3))⟩
                · simp [hhn, h2]
              rw [h0]
              exact zero_le
      _ = B + N k ω * c := by rw [hN, ENNReal.tsum_mul_right]
  -- the mean of `Nᵏ`
  have hX : ∀ k, ∫⁻ ω, N k ω ∂P ≤ B / (1 - c) := by
    intro k
    have hfin : ∫⁻ ω, N k ω ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top (k + 1)) ?_
      calc _ ≤ ∫⁻ _, ((k + 1 : ℕ) : ℝ≥0∞) ∂P :=
            lintegral_mono fun ω => H.tsum_indicator_le_time_le k ω
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    have hle : ∫⁻ ω, N k ω ∂P ≤ B + c * ∫⁻ ω, N k ω ∂P := by
      calc ∫⁻ ω, N k ω ∂P = ∫⁻ ω, ∫⁻ q, G k ((ENNReal.ofReal q.1, ω), q.2) *
            lam ((ENNReal.ofReal q.1, ω), q.2) ∂ρ ∂P :=
            H.lintegral_tsum (G k) (H.measurable_indicator_le_time k)
        _ ≤ ∫⁻ ω, (B + c * N k ω) ∂P := lintegral_mono fun ω => by
            rw [mul_comm c]; exact hpath k ω
        _ = B + c * ∫⁻ ω, N k ω ∂P := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ hctop]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc1) (Or.inl (ENNReal.sub_ne_top ENNReal.one_ne_top)),
      mul_comm, ENNReal.sub_mul (fun _ _ => hfin), one_mul]
    exact tsub_le_iff_left.2 (by rw [add_comm]; exact hle)
  -- the partial sums of the number of points
  set S : ℕ → Ω → ℝ≥0∞ := fun m ω => ∑ n ∈ Finset.range m,
    (if T n ω ≤ ENNReal.ofReal τ then (1 : ℝ≥0∞) else 0) with hS
  have hSm : ∀ m, Measurable (S m) := fun m => Finset.measurable_sum _ fun n _ =>
    Measurable.ite (_root_.measurableSet_le (H.measurable_time n) measurable_const) measurable_const
      measurable_const
  have hSmono : Monotone S := fun a b hab ω =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hSN : ∀ m ω, S m ω ≤ N m ω := by
    intro m ω
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)) (sum_le_tsum _)
    split_ifs with h1
    · have : ¬ T m ω < T n ω :=
        not_lt.2 (H.monotone_time ω (Finset.mem_range.1 hn).le)
      simp [hG, this]
    · rfl
  calc ∫⁻ ω, ∑' n, (if T n ω ≤ ENNReal.ofReal τ then (1 : ℝ≥0∞) else 0) ∂P
      = ∫⁻ ω, ⨆ m, S m ω ∂P := lintegral_congr fun ω => ENNReal.tsum_eq_iSup_nat
    _ = ⨆ m, ∫⁻ ω, S m ω ∂P := lintegral_iSup hSm hSmono
    _ ≤ B / (1 - c) := iSup_le fun m => (lintegral_mono (hSN m)).trans (hX m)

/-- **A subcritical Hawkes process does not explode**: under the hypotheses of
`lintegral_count_le_of_le_hawkes` with `∫ μ dν < ∞`, almost surely only finitely many points fall
in `[0, τ]`. -/
theorem ae_exists_count_of_le_hawkes [IsProbabilityMeasure P] [SFinite ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) (hτ : 0 ≤ τ) {μ : E → ℝ≥0∞}
    {h : ℝ≥0∞ × E × E → ℝ≥0∞} (hμ : Measurable μ) (hh : Measurable h)
    (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hlam : ∀ ω t z, 0 < t → t ≤ ENNReal.ofReal τ → (lam ((t, ω), z) : ℝ≥0∞) ≤
      μ z + ∑' n, if T n ω < t then h (t - T n ω, z, Z n ω) else 0) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N := by
  have hm : Measurable fun ω => ∑' n, (if T n ω ≤ ENNReal.ofReal τ then (1 : ℝ≥0∞) else 0) :=
    Measurable.tsum fun n => Measurable.ite
      (_root_.measurableSet_le (H.measurable_time n) measurable_const) measurable_const
      measurable_const
  have hfin := (H.lintegral_count_le_of_le_hawkes hτ hμ hh hc hhc hlam).trans_lt
    (ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)
      (tsub_pos_of_lt hc).ne')
  filter_upwards [ae_lt_top hm hfin.ne] with ω hω
  exact H.exists_count_of_tsum_ne_top hω.ne

end HasPredictableIntensity

end Hawkes


/-! ### Locally integrable factors and their Girsanov laws -/

section GirsanovFactor

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

variable (ν y) in
/-- **A locally integrable factor for the Poisson process.** The factors `yₙ(Yₙ, t, z) ∈ [0, ∞]`
of the histories `Yₙ` are measurable, locally finite (`IsMPPLocallyFinite`: integrable on bounded
time intervals after every history), and of infinite total mass against the Poisson hazard
`1{Tₙ < t} dt ν(dz)` whenever this hazard has infinite total mass. No bound on `y` is assumed.
These are the conditions under which Jacod's Girsanov kernels (`girsanovKernel`) of the Poisson
kernels are Markov (`IsPoissonGirsanovFactor.isMarkovKernel`) and have hazard
`yₙ(Yₙ, ·) dt ν(dz)` (`IsPoissonGirsanovFactor.markedHazard_girsanovKernel`). The last condition
is needed because a Girsanov transform of the Poisson law puts no mass at `T = ∞` when the
Poisson law puts none. -/
structure IsPoissonGirsanovFactor : Prop where
  /-- the factors are measurable -/
  measurable : ∀ n, Measurable (y n)
  /-- the factors are integrable on bounded time intervals -/
  isMPPLocallyFinite : IsMPPLocallyFinite ν y
  /-- the tilted hazard has infinite total mass when the Poisson hazard does -/
  lintegral_eq_top : ∀ n x, poissonHazard ν (x (Fin.last n)).1 (Iio ⊤ ×ˢ univ) = ⊤ →
    ∫⁻ q in Iio ⊤ ×ˢ univ, y n (x, q) ∂(poissonHazard ν (x (Fin.last n)).1) = ⊤

namespace IsPoissonGirsanovFactor

variable (hy : IsPoissonGirsanovFactor ν y)
include hy

/-- A locally integrable factor is admissible for Girsanov's theorem on every stratum. -/
private theorem girsanovAdmissible [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (n : ℕ) (x : Fin (n + 1) → ℝ≥0∞ × E) :
    GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀ := by
  rw [poissonMPPKernel_apply]
  exact girsanovAdmissible_poissonNextKernel_of_lintegral z₀ (fun t ht =>
    (setLIntegral_Iio_prod_poissonHazard_le _ _ _).trans_lt
      (hy.isMPPLocallyFinite n x t ht).lt_top) (hy.lintegral_eq_top n x)

/-- The Girsanov kernels of a locally integrable factor are Markov. -/
theorem isMarkovKernel [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E) (n : ℕ) :
    IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) :=
  isMarkovKernel_girsanovKernel _ (hy.measurable n) (hy.girsanovAdmissible z₀ n)

/-- **The hazard of the Girsanov kernel** is `yₙ(x, t, z) 1{tₙ(x) < t} dt ν(dz)`. -/
theorem markedHazard_girsanovKernel [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (n : ℕ) (x : Fin (n + 1) → ℝ≥0∞ × E) :
    markedHazard (girsanovKernel (poissonMPPKernel ν z₀ n) (y n) x) =
      (poissonHazard ν (x (Fin.last n)).1).withDensity fun q => y n (x, q) := by
  have h := markedHazard_girsanovKernel_apply (poissonMPPKernel ν z₀ n) (hy.measurable n)
    (hy.girsanovAdmissible z₀ n x) fun _ ht =>
      hy.isMPPLocallyFinite.withDensity_markedHazard_lt_top z₀ n x ht
  rwa [poissonMPPKernel_apply, markedHazard_poissonNextKernel] at h

/-- The tilted Poisson hazard does not change when the factor is made finite. -/
theorem withDensity_coe_toNNReal [SFinite ν] (n : ℕ) (x : Fin (n + 1) → ℝ≥0∞ × E) :
    (poissonHazard ν (x (Fin.last n)).1).withDensity
        (fun q => ((y n (x, q)).toNNReal : ℝ≥0∞)) =
      (poissonHazard ν (x (Fin.last n)).1).withDensity fun q => y n (x, q) :=
  withDensity_congr_ae ((hy.isMPPLocallyFinite.ae_ne_top hy.measurable n x).mono
    fun _ hq => ENNReal.coe_toNNReal hq)

end IsPoissonGirsanovFactor

/-- **A bounded factor is locally integrable**: `ε ≤ y ≤ C` with `0 < ε` and `C < ∞` gives
`IsPoissonGirsanovFactor` for a finite mark intensity. -/
theorem isPoissonGirsanovFactor_of_le [IsFiniteMeasure ν] (hy : ∀ n, Measurable (y n))
    {ε C : ℝ≥0} (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C) :
    IsPoissonGirsanovFactor ν y := by
  refine ⟨hy, fun n x t ht => ne_top_of_le_ne_top ?_ (setLIntegral_mono'
    (measurableSet_Ioc.prod MeasurableSet.univ) fun q _ => hyC n (x, q)), fun n x hx => ?_⟩
  · rw [setLIntegral_const, Measure.prod_prod]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top
      (by rw [ennvolume_Iic]; exact ht.ne) (measure_mono Ioc_subset_Iic_self)) (measure_ne_top _ _))
  · refine eq_top_iff.2 (le_trans ?_ (setLIntegral_mono'
      (measurableSet_Iio.prod MeasurableSet.univ) fun q _ => hyε n (x, q)))
    rw [setLIntegral_const, hx, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hε)]

/-- The factor `1` is locally integrable. -/
theorem isPoissonGirsanovFactor_one [IsFiniteMeasure ν] :
    IsPoissonGirsanovFactor ν (fun _ _ => 1) :=
  isPoissonGirsanovFactor_of_le (ε := 1) (C := 1) (fun _ => measurable_const) one_ne_zero
    (fun _ _ => by simp) fun _ _ => by simp

/-- **Equal kernels give equal laws** (the Markov instances may differ). -/
theorem mppLaw_congr {G G' : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
    [∀ n, IsMarkovKernel (G n)] [∀ n, IsMarkovKernel (G' n)] (hG : G = G')
    (μ₀ : Measure (ℝ≥0∞ × E)) : mppLaw G μ₀ = mppLaw G' μ₀ := by
  subst hG
  rfl

/-- **The Girsanov kernel of the factor `1` is the Poisson kernel.** -/
theorem girsanovKernel_poissonMPPKernel_one [MeasurableSingletonClass E] (ν : Measure E)
    [IsFiniteMeasure ν] (z₀ : E) (n : ℕ) :
    girsanovKernel (poissonMPPKernel ν z₀ n) (fun _ => 1) = poissonMPPKernel ν z₀ n := by
  ext1 x
  have hadm : GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun _ => 1) z₀ := by
    rw [poissonMPPKernel_apply]
    exact girsanovAdmissible_poissonNextKernel z₀ one_ne_zero ENNReal.one_ne_top
      (fun _ => le_rfl) (fun _ => le_rfl) _
  rw [girsanovKernel_apply_eq_hazardLaw (poissonMPPKernel ν z₀ n) (y := fun _ => (1 : ℝ≥0∞))
    measurable_const x hadm.noAtom hadm.exists_gt hadm.mass_top z₀ hadm.mark_top,
    show (fun _ : ℝ≥0∞ × E => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one, poissonMPPKernel_apply,
    markedHazard_poissonNextKernel, poissonNextKernel_apply]

/-! ### The Girsanov law has an intensity -/

variable (y) in
/-- **The predictable intensity of the Girsanov law** on the canonical space, read through the
points `cutTime` (which increase on every path): `yₙ(Yₙ, t, z)` on the stratum `(Tₙ, Tₙ₊₁]`,
`0` off the strata (at `t = 0` and after an explosion), and the value `∞` sent to `0`, since an
intensity takes values in `[0, ∞)`. Almost surely, on the strata, it is `mppPredFactor y` made
finite (`ae_mppPredIntensity_eq_mppPredFactor`). -/
noncomputable def mppPredIntensity (x : (ℝ≥0∞ × (ℕ → ℝ≥0∞ × E)) × E) : ℝ≥0 :=
  (∑' n, (Ioc (cutTime n x.1.2) (cutTime (n + 1) x.1.2) ×ˢ univ).indicator
    (fun q => y n (mppHist cutTime seqMark n x.1.2, q)) (x.1.1, x.2)).toNNReal

omit [MeasurableSpace E] in
/-- A point `t` with `T₀ < t ≤ Tₘ` lies in a stratum `(Tₙ, Tₙ₊₁]`. -/
theorem exists_mem_Ioc_of_lt_of_le {T : ℕ → ℝ≥0∞} {t : ℝ≥0∞} (h0 : T 0 < t)
    (hm : ∃ m, t ≤ T m) : ∃ n, T n < t ∧ t ≤ T (n + 1) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hm = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => (Nat.find_spec hm).not_gt (h ▸ h0)
  exact ⟨n, not_le.1 (Nat.find_min hm (by omega)), hn ▸ Nat.find_spec hm⟩

omit [MeasurableSpace E] in
/-- On the stratum `(Tₙ, Tₙ₊₁]` the intensity is `yₙ(Yₙ, ·)`. -/
theorem mppPredIntensity_of_mem_Ioc {ω : ℕ → ℝ≥0∞ × E} {n : ℕ} {t : ℝ≥0∞} (z : E)
    (h1 : cutTime n ω < t) (h2 : t ≤ cutTime (n + 1) ω) :
    mppPredIntensity y ((t, ω), z) = (y n (mppHist cutTime seqMark n ω, (t, z))).toNNReal := by
  have hm := monotone_of_mem_mppIncreasing (T := cutTime) (ω := ω) fun k => cutTime_increasing ω k
  rw [mppPredIntensity]
  congr 1
  rw [tsum_eq_single n fun k hk => indicator_of_notMem (fun h => hk
      (eq_of_mem_Ioc_of_mem_Ioc hm (mem_Ioc.2 ⟨h1, h2⟩) (mem_prod.1 h).1)) _,
    indicator_of_mem (mk_mem_prod (mem_Ioc.2 ⟨h1, h2⟩) (mem_univ _))]

omit [MeasurableSpace E] in
/-- Off the strata the intensity is `0`. -/
theorem mppPredIntensity_eq_zero {ω : ℕ → ℝ≥0∞ × E} {t : ℝ≥0∞} (z : E)
    (h : ∀ n, t ∉ Ioc (cutTime n ω) (cutTime (n + 1) ω)) : mppPredIntensity y ((t, ω), z) = 0 := by
  rw [mppPredIntensity]
  simp only
  rw [tsum_eq_zero_iff.2 fun n => indicator_of_notMem (fun hq => h n (mem_prod.1 hq).1) _,
    ENNReal.toNNReal_zero]

/-- The intensity is predictable for the natural filtration. -/
theorem measurable_mppPredIntensity (hy : ∀ n, Measurable (y n)) :
    Measurable[predictableMark (mppFiltration (measurable_cutTime (E := E)) measurable_seqMark)]
      (mppPredIntensity y) := by
  let mp : MeasurableSpace (ℝ≥0∞ × (ℕ → ℝ≥0∞ × E)) :=
    (mppFiltration (measurable_cutTime (E := E)) measurable_seqMark).predictable
  exact (Measurable.tsum fun n => measurable_predictable_indicator_mppHist measurable_cutTime
    measurable_seqMark cutTime_increasing n (hy n)).ennreal_toNNReal

omit [MeasurableSpace E] in
/-- On an increasing path started at `0`, the intensity is `mppPredFactor y` (made finite) on
every stratum. -/
theorem mppPredIntensity_eq_mppPredFactor {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime)
    (h0 : seqTime 0 ω = 0) {n : ℕ} {p : ℝ≥0∞ × E} (h1 : seqTime n ω < p.1)
    (h2 : p.1 ≤ seqTime (n + 1) ω) :
    mppPredIntensity y ((p.1, ω), p.2) = (mppPredFactor y ω p).toNNReal := by
  have hc := cutTime_eq hω h0
  have hh : mppHist cutTime seqMark n ω = mppHist seqTime seqMark n ω := by
    funext i
    simp only [mppHist, hc]
  rw [mppPredIntensity_of_mem_Ioc p.2 (by rw [hc]; exact h1) (by rw [hc]; exact h2),
    mppPredFactor_of_mem_Ioc hω h1 h2, hh]

section Law

variable [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure ν]

/-- **A law given by its hazards has an intensity** (Jacod 1975, Proposition 3.1).
Let the hazard of each kernel `Gₙ(x)` be `yₙ(x, ·) dt ν(dz)`
after the last time of the history `x`, with `yₙ(x, ·)` finite almost everywhere there, and let
the coordinates of `mppLaw G μ₀` increase almost surely, from `T₀ = 0`. Then on every horizon
`τ ≥ 0`, the points `Tₙ₊₁` have the predictable intensity `mppPredIntensity y` for their natural
filtration. No integrability of `y` is assumed; `hasPredictableIntensity_mppLaw_girsanovKernel`
is the case of a locally integrable factor. -/
theorem hasPredictableIntensity_mppLaw_of_markedHazard_eq
    {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} [∀ n, IsMarkovKernel (G n)]
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, markedHazard (G n x) =
      (poissonHazard ν (x (Fin.last n)).1).withDensity fun q => y n (x, q))
    (hfin : ∀ n x, ∀ᵐ q ∂(poissonHazard ν (x (Fin.last n)).1), y n (x, q) ≠ ⊤)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = 0)
    (hinc : ∀ᵐ ω ∂(mppLaw G μ₀), ω ∈ mppIncreasing seqTime) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasPredictableIntensity (mppLaw G μ₀)
      (mppFiltration (measurable_cutTime (E := E)) measurable_seqMark) (fun n => cutTime (n + 1))
      (fun n => seqMark (n + 1)) ν (mppPredIntensity y) τ := by
  classical
  set P := mppLaw G μ₀
  have hTm := measurable_cutTime (E := E)
  have hZm := measurable_seqMark (E := E)
  have hinc' := cutTime_increasing (E := E)
  have acut : ∀ᵐ ω ∂P, ∀ n, cutTime n ω = seqTime n ω := by
    filter_upwards [hinc, ae_seqTime_zero_eq_zero_mppLaw hμ₀] with ω h1 h2 using cutTime_eq h1 h2
  refine hasPredictableIntensity_of_mppCompensator hTm hZm hinc' hτ
    (measurable_mppPredIntensity hy) ?_
  have hcd : ∀ n, condDistrib (mppNext cutTime seqMark n) (mppHist cutTime seqMark n) P
      =ᵐ[P.map (mppHist cutTime seqMark n)] G n := fun n => by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (measurable_mppHist hTm hZm n)
      (measurable_mppNext hTm hZm n) ?_
    have e1 : mppHist cutTime seqMark n =ᵐ[P] mppHist seqTime seqMark n := by
      filter_upwards [acut] with ω h
      funext i
      simp only [mppHist, h]
    have e2 : (fun ω => (mppHist cutTime seqMark n ω, mppNext cutTime seqMark n ω)) =ᵐ[P]
        fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) := by
      filter_upwards [e1, acut] with ω h1 h
      simp only [h1, mppNext, h]
    rw [Measure.map_congr e1, Measure.map_congr e2]
    exact map_mppHist_mppNext_mppLaw n
  filter_upwards [ae_mppCompensator_eq_mppKernelCompensator hTm hZm hcd] with ω h1
  intro g hg
  have hm := monotone_of_mem_mppIncreasing (T := cutTime) (ω := ω) fun k => hinc' ω k
  have hI : MeasurableSet (Iic (ENNReal.ofReal τ) ×ˢ (univ : Set E)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  have hJ : MeasurableSet (Ioc 0 (ENNReal.ofReal τ) ×ˢ (univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  set S : ℕ → Set (ℝ≥0∞ × E) := fun n =>
    (Ioc (cutTime n ω) (cutTime (n + 1) ω) ∩ Iic (ENNReal.ofReal τ)) ×ˢ univ with hS
  have hms : ∀ n, MeasurableSet (S n) :=
    fun n => (measurableSet_Ioc.inter measurableSet_Iic).prod MeasurableSet.univ
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun i k hik => disjoint_left.2
    fun q h h' => hik (eq_of_mem_Ioc_of_mem_Ioc hm h'.1.1 h.1.1)
  have hU : ⋃ n, S n ⊆ Ioc 0 (ENNReal.ofReal τ) ×ˢ univ := by
    refine iUnion_subset fun n q hq => ⟨⟨?_, hq.1.2⟩, mem_univ _⟩
    exact zero_le.trans_lt hq.1.1.1
  -- the intensity vanishes off the strata
  have hoff : ∫⁻ q in (Ioc 0 (ENNReal.ofReal τ) ×ˢ univ) \ ⋃ n, S n,
      g q * mppPredIntensity y ((q.1, ω), q.2) ∂(ennvolume.prod ν) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) (hJ.diff (MeasurableSet.iUnion hms))
      fun q hq => ?_, lintegral_zero]
    rw [mppPredIntensity_eq_zero q.2 fun n hn => hq.2 (mem_iUnion.2 ⟨n, ⟨hn, hq.1.1.2⟩,
      mem_univ _⟩), ENNReal.coe_zero, mul_zero]
  rw [← lintegral_inter_add_sdiff (μ := ennvolume.prod ν) _ (Ioc 0 (ENNReal.ofReal τ) ×ˢ univ)
    (MeasurableSet.iUnion hms), hoff, add_zero,
    inter_eq_right.2 hU, lintegral_iUnion hms hdisj, h1, mppKernelCompensator,
    Measure.restrict_sum _ hI, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  -- one stratum
  have hz : markedHazard (G n (mppHist cutTime seqMark n ω)) =
      (poissonHazard ν (cutTime n ω)).withDensity
        fun q => ((y n (mppHist cutTime seqMark n ω, q)).toNNReal : ℝ≥0∞) := by
    rw [hG n, withDensity_congr_ae ((hfin n _).mono fun q hq => (ENNReal.coe_toNNReal hq).symm)]
    rfl
  have hYn : Measurable fun q => ((y n (mppHist cutTime seqMark n ω, q)).toNNReal : ℝ≥0∞) :=
    ((hy n).comp measurable_prodMk_left).ennreal_toNNReal.coe_nnreal_ennreal
  rw [hz, Measure.restrict_restrict hI, prod_inter_prod, univ_inter, inter_comm (Iic _),
    restrict_withDensity (hms n), lintegral_withDensity_eq_lintegral_mul _ hYn hg, poissonHazard,
    Measure.restrict_restrict (hms n), prod_inter_prod, univ_inter,
    inter_eq_left.2 (inter_subset_left.trans Ioc_subset_Ioi_self)]
  refine setLIntegral_congr_fun (hms n) fun q hq => ?_
  simp only [Pi.mul_apply]
  rw [mppPredIntensity_of_mem_Ioc q.2 hq.1.1.1 hq.1.1.2, mul_comm]

/-- **The Girsanov law has the intensity `mppPredFactor y`** (Jacod 1979, Theorem 7.31 with
`a = 0`, for the Poisson reference measure). Let `Pʸ` be the law on the canonical space built from
the Girsanov kernels of the Poisson kernels with a locally integrable factor `y` (no bound on
`y`), started at time `0`. On every horizon `τ ≥ 0` its points `Tₙ₊₁` have, for their natural
filtration, the predictable intensity `mppPredIntensity y` with respect to `dt ν(dz)`. No
non-explosion is assumed: the intensity vanishes after an explosion. The case of
`hasPredictableIntensity_mppLaw_of_markedHazard_eq` where `y` is locally integrable. -/
theorem hasPredictableIntensity_mppLaw_girsanovKernel (z₀ : E) (hy : IsPoissonGirsanovFactor ν y)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = 0) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    letI := hy.isMarkovKernel z₀
    HasPredictableIntensity (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀)
      (mppFiltration (measurable_cutTime (E := E)) measurable_seqMark) (fun n => cutTime (n + 1))
      (fun n => seqMark (n + 1)) ν (mppPredIntensity y) τ := by
  have _ := hy.isMarkovKernel z₀
  exact hasPredictableIntensity_mppLaw_of_markedHazard_eq hy.measurable
    (hy.markedHazard_girsanovKernel z₀) (hy.isMPPLocallyFinite.ae_ne_top hy.measurable) hμ₀
    (ae_mem_mppIncreasing_mppLaw_girsanovKernel z₀ hy.measurable) hτ

omit [Nonempty E] in
/-- **On the strata, the intensity of the Girsanov law is `mppPredFactor y`**: almost surely, for
`Tₙ < t ≤ Tₙ₊₁`, `mppPredIntensity y` is `mppPredFactor y` made finite. -/
theorem ae_mppPredIntensity_eq_mppPredFactor (z₀ : E) (hy : IsPoissonGirsanovFactor ν y)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = 0) :
    letI := hy.isMarkovKernel z₀
    ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∀ n (p : ℝ≥0∞ × E), seqTime n ω < p.1 → p.1 ≤ seqTime (n + 1) ω →
        mppPredIntensity y ((p.1, ω), p.2) = (mppPredFactor y ω p).toNNReal := by
  have _ := hy.isMarkovKernel z₀
  filter_upwards [ae_mem_mppIncreasing_mppLaw_girsanovKernel z₀ hy.measurable,
    ae_seqTime_zero_eq_zero_mppLaw hμ₀] with ω h1 h2 n p
    using mppPredIntensity_eq_mppPredFactor h1 h2

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure ν] in
/-- For a monotone sequence, some term exceeds `x` iff only the first `N` terms with index
`n + 1` are at most `x`. -/
theorem exists_lt_iff_exists_count {a : ℕ → ℝ≥0∞} (ha : Monotone a) (x : ℝ≥0∞) :
    (∃ n, x < a n) ↔ ∃ N : ℕ, ∀ n, a (n + 1) ≤ x ↔ n < N := by
  classical
  constructor
  · rintro ⟨n₀, hn₀⟩
    have hex : ∃ n, ¬ a (n + 1) ≤ x := ⟨n₀, not_le.2 (hn₀.trans_le (ha (Nat.le_succ n₀)))⟩
    refine ⟨Nat.find hex, fun n => ⟨fun h => ?_, fun h => not_not.1 (Nat.find_min hex h)⟩⟩
    by_contra hn
    exact Nat.find_spec hex ((ha (Nat.succ_le_succ (not_lt.1 hn))).trans h)
  · rintro ⟨N, hN⟩
    exact ⟨N + 1, not_le.1 fun h => lt_irrefl N ((hN N).1 h)⟩

/-- **Non-explosion of the Girsanov law and the mean of the density** (Jacod 1979,
Corollary 8.37(a) with Proposition 8.1(a), for the Poisson reference and a locally integrable
factor). Let `P` be the Poisson process and `Pʸ` its Girsanov law, both started at time `0`, and
`L_τ` the density of `Pʸ` with respect to `P` on `𝓕_τ` (`mppGirsanovDensityAt`). Then
`E_P[L_τ] = 1` iff `∫_{(0, τ] × E} λ dt ν(dz) < ∞` `Pʸ`-almost surely, `λ = mppPredIntensity y`
the intensity of `Pʸ`. -/
theorem lintegral_mppGirsanovDensityAt_eq_one_iff (z₀ : E) (hy : IsPoissonGirsanovFactor ν y)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = 0) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    letI := hy.isMarkovKernel z₀
    ∫⁻ ω, mppGirsanovDensityAt (poissonMPPKernel ν z₀) y (ENNReal.ofReal τ) ω
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) = 1 ↔
      ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
        ∫⁻ q, (mppPredIntensity y ((ENNReal.ofReal q.1, ω), q.2) : ℝ≥0∞)
          ∂((volume.restrict (Ioc 0 τ)).prod ν) ≠ ⊤ := by
  have _ := hy.isMarkovKernel z₀
  set Py := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hPy
  have H := hasPredictableIntensity_mppLaw_girsanovKernel z₀ hy hμ₀ hτ
  rw [lintegral_mppGirsanovDensityAt hy.measurable (ae_poissonMPPKernel_lt_or_eq_top z₀),
    ← H.ae_exists_count_iff]
  have hm : MeasurableSet {ω : ℕ → ℝ≥0∞ × E | ∃ n, ENNReal.ofReal τ < seqTime n ω} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (measurable_seqTime n)
  rw [← hPy, ← measure_univ (μ := Py), ← ae_iff_measure_eq hm.nullMeasurableSet]
  have a1 := ae_mem_mppIncreasing_mppLaw_girsanovKernel (ν := ν) (μ₀ := μ₀) z₀ hy.measurable
  have a2 := ae_seqTime_zero_eq_zero_mppLaw (G := fun n =>
    girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) hμ₀
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, a1, a2] with ω hω h1 h2
    rw [← exists_lt_iff_exists_count (monotone_of_mem_mppIncreasing
      (T := cutTime) fun k => cutTime_increasing ω k)]
    simpa [cutTime_eq h1 h2] using hω
  · filter_upwards [h, a1, a2] with ω hω h1 h2
    have := (exists_lt_iff_exists_count (monotone_of_mem_mppIncreasing
      (T := cutTime) fun k => cutTime_increasing ω k) (ENNReal.ofReal τ)).2 hω
    simpa [cutTime_eq h1 h2] using this

end Law

end GirsanovFactor

/-! ### An intensity in the natural filtration determines the law -/

section OnePoint

variable {E Ω H : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} [MeasurableSpace H]
  {P : Measure Ω}

/-- **A law solving the survival equation has the given hazard.** Let `G` be a probability law on
`[0, ∞] × E` and `κ` a measure without atoms in time and finite on `[0, t) × E` for every finite
`t`. If `G = G([t, ∞] × E) κ(dt, dz)` on `[0, ∞) × E`, then the hazard measure of `G` is `κ`. -/
theorem markedHazard_eq_of_restrict_eq_withDensity {G κ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure G] (hatom : ∀ t, κ ({t} ×ˢ univ) = 0)
    (hfin : ∀ t < ⊤, κ (Iio t ×ˢ univ) < ⊤)
    (hG : G.restrict (Iio ⊤ ×ˢ univ) = κ.withDensity fun q => G (Ici q.1 ×ˢ univ)) :
    markedHazard G = κ := by
  have hU : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  set F : ℝ≥0∞ × E → ℝ≥0∞ := fun q => G (Ici q.1 ×ˢ univ) with hF
  have hFm : Measurable F := measurable_markedSurvival G
  have hd : markedHazardDensity G = (Iio ⊤ ×ˢ univ).indicator fun q => (F q)⁻¹ := rfl
  have hS : MeasurableSet {q | F q ≠ 0} := hFm (measurableSet_singleton 0).compl
  -- the hazard is `κ` where the survival function is positive
  have h1 : markedHazard G = κ.restrict {q | F q ≠ 0} := by
    rw [markedHazard, hd, withDensity_indicator hU, hG,
      ← withDensity_mul κ hFm (g := fun q => (F q)⁻¹) hFm.inv,
      ← withDensity_indicator_one hS]
    congr 1
    funext q
    by_cases h : F q = 0
    · simp [h]
    · simp [h, ENNReal.mul_inv_cancel h (measure_ne_top G _)]
  have hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0 := fun t => by
    rw [h1]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hatom t).le) zero_le
  -- the survival function is positive at finite times
  have hpos : ∀ t < ⊤, G (Ici t ×ˢ univ) ≠ 0 := fun t ht => by
    rw [markedSurvival_eq_expNeg hL t, ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]
    refine ne_top_of_le_ne_top (hfin t ht).ne ?_
    rw [h1]
    exact Measure.restrict_apply_le _ _
  rw [h1]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  refine measure_mono_null (fun q hq => ?_) (hatom ⊤)
  have : q.1 = ⊤ := by
    by_contra h
    exact hq (hpos q.1 (lt_top_iff_ne_top.2 h))
  exact ⟨this, mem_univ _⟩

variable [StandardBorelSpace E] [Nonempty E]

/-- **The survival equation of the next point.** Let `Y` be the history, `W = (S, Z)` the next
point, `G = condDistrib W Y P` and `κ'` an s-finite kernel such that, for every measurable
`h ≥ 0`, `E[h(Y, W) 1{S < ∞}] = E ∫_{(τ(Y), S] × E} h(Y, ·) dκ'(Y)`. Then, for almost every
history `y`, `G(y) = 1{t > τ(y)} G(y)([t, ∞] × E) κ'(y)(dt, dz)` on `[0, ∞) × E`. This is the
first half of lean-pool's `ae_restrict_eq_markedHazard_of_lintegral_eq`, whose conclusion only
compares the hazards on `(τ(Y), S]`. -/
theorem ae_withDensity_eq_restrict_condDistrib [IsFiniteMeasure P] {Y : Ω → H}
    {W : Ω → ℝ≥0∞ × E} (hY : Measurable Y) (hW : Measurable W) {τ : H → ℝ≥0∞}
    (hτ : Measurable τ) (κ' : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ']
    (hκ' : ∀ h : H × (ℝ≥0∞ × E) → ℝ≥0∞, Measurable h →
      ∫⁻ ω, (Iio ⊤ ×ˢ univ).indicator (fun q => h (Y ω, q)) (W ω) ∂P =
        ∫⁻ ω, ∫⁻ q, (Ioc (τ (Y ω)) (W ω).1 ×ˢ univ).indicator (fun q => h (Y ω, q)) q
          ∂(κ' (Y ω)) ∂P) :
    ∀ᵐ y ∂(P.map Y), (κ' y).withDensity (fun q => (Ioi (τ y) ×ˢ univ).indicator
        (fun q => condDistrib W Y P y (Ici q.1 ×ˢ univ)) q) =
      (condDistrib W Y P y).restrict (Iio ⊤ ×ˢ univ) := by
  set G := condDistrib W Y P with hGdef
  set μY := P.map Y with hμY
  have hYW : Measurable fun ω => (Y ω, W ω) := hY.prodMk hW
  have hcompG : μY ⊗ₘ G = P.map (fun ω => (Y ω, W ω)) :=
    compProd_map_condDistrib hY.aemeasurable hW.aemeasurable
  have hS : MeasurableSet (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  set g : H → ℝ≥0∞ × E → ℝ≥0∞ := fun y q =>
    (Ioi (τ y) ×ˢ univ).indicator (fun q => G y (Ici q.1 ×ˢ univ)) q with hgdef
  have hg : Measurable (Function.uncurry g) := by
    have : Function.uncurry g = {x : H × (ℝ≥0∞ × E) | τ x.1 < x.2.1}.indicator
        (fun x => G x.1 (Ici x.2.1 ×ˢ univ)) := by
      funext x
      simp [hgdef, Function.uncurry, indicator_apply, mem_prod]
    rw [this]
    exact ((measurable_kernel_markedSurvival G).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).indicator
      (measurableSet_lt (hτ.comp measurable_fst) (measurable_fst.comp measurable_snd))
  have hg_top : ∀ y q, g y q ≠ ∞ := fun y q => by
    simp only [hgdef, indicator_apply]
    split_ifs
    · exact measure_ne_top _ _
    · exact ENNReal.zero_ne_top
  set K := Kernel.withDensity κ' g with hKdef
  have hKs : IsSFiniteKernel K := Kernel.IsSFiniteKernel.withDensity κ' hg_top
  set G'' := G.restrict hS with hG''def
  have hcomp : μY ⊗ₘ K = μY ⊗ₘ G'' := by
    ext s hs
    set f₁ : H × (ℝ≥0∞ × E) → ℝ≥0∞ := s.indicator 1 with hf₁
    have hsm : Measurable f₁ := measurable_one.indicator hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, ← hf₁,
      Measure.lintegral_compProd hsm, Measure.lintegral_compProd hsm]
    have key := hκ' _ hsm
    have hf : Measurable fun x : H × (ℝ≥0∞ × E) =>
        (Iio ⊤ ×ˢ univ).indicator (fun q => f₁ (x.1, q)) x.2 := by
      have : (fun x : H × (ℝ≥0∞ × E) =>
          (Iio ⊤ ×ˢ univ).indicator (fun q => f₁ (x.1, q)) x.2) =
          {x : H × (ℝ≥0∞ × E) | x.2.1 < ⊤}.indicator f₁ := by
        funext x
        simp [indicator_apply, mem_prod]
      rw [this]
      exact hsm.indicator (measurableSet_lt (measurable_fst.comp measurable_snd)
        measurable_const)
    have hL : ∫⁻ ω, (Iio ⊤ ×ˢ univ).indicator (fun q => f₁ (Y ω, q)) (W ω) ∂P =
        ∫⁻ y, ∫⁻ p, f₁ (y, p) ∂G'' y ∂μY := by
      rw [← lintegral_map (f := fun x : H × (ℝ≥0∞ × E) =>
          (Iio ⊤ ×ˢ univ).indicator (fun q => f₁ (x.1, q)) x.2) hf hYW,
        ← hcompG, Measure.lintegral_compProd hf]
      refine lintegral_congr fun y => ?_
      rw [hG''def, Kernel.restrict_apply]
      exact lintegral_indicator hS _
    have hφ := measurable_lintegral_kernel_Ioc κ' hτ hsm
    have hR : ∫⁻ ω, ∫⁻ q, (Ioc (τ (Y ω)) (W ω).1 ×ˢ univ).indicator
        (fun q => f₁ (Y ω, q)) q ∂(κ' (Y ω)) ∂P =
        ∫⁻ y, ∫⁻ q, f₁ (y, q) ∂K y ∂μY := by
      rw [← lintegral_map (f := fun x : H × (ℝ≥0∞ × E) =>
          ∫⁻ q, (Ioc (τ x.1) x.2.1 ×ˢ univ).indicator (fun q => f₁ (x.1, q)) q ∂(κ' x.1)) hφ hYW,
        ← hcompG, Measure.lintegral_compProd hφ]
      refine lintegral_congr fun y => ?_
      refine (lintegral_lintegral_Ioc_eq (G y) (κ' y) (τ y)
        (f := fun q => f₁ (y, q))
        (hsm.comp measurable_prodMk_left)).trans ?_
      rw [hKdef, Kernel.lintegral_withDensity κ' hg y
        (g := fun q => f₁ (y, q))
        (hsm.comp measurable_prodMk_left)]
    rw [hL, hR] at key
    exact key.symm
  have hmass : ∀ᵐ y ∂μY, K y univ = G'' y univ := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe K
      MeasurableSet.univ) (Kernel.measurable_coe G'' MeasurableSet.univ) fun C hC _ => ?_
    rw [← Measure.compProd_apply_prod hC MeasurableSet.univ,
      ← Measure.compProd_apply_prod hC MeasurableSet.univ, hcomp]
  have hG''1 : ∀ y, G'' y univ ≤ 1 := fun y => by
    rw [hG''def, Kernel.restrict_apply, Measure.restrict_apply_univ]
    exact prob_le_one
  have hB : MeasurableSet {y | K y univ ≤ 1} :=
    measurableSet_le (Kernel.measurable_coe K MeasurableSet.univ) measurable_const
  set K₁ := Kernel.piecewise hB K 0 with hK₁def
  have hK₁ : IsFiniteKernel K₁ := ⟨⟨1, ENNReal.one_lt_top, fun y => by
    rw [hK₁def, Kernel.piecewise_apply]
    split_ifs with h
    · exact h
    · simp⟩⟩
  have hK₁K : K₁ =ᵐ[μY] K := by
    filter_upwards [hmass] with y hy
    have hy1 : y ∈ {y | K y univ ≤ 1} := show K y univ ≤ 1 from hy ▸ hG''1 y
    rw [hK₁def, Kernel.piecewise_apply, ite_eq_left_iff.2 fun h => absurd hy1 h]
  have hKG : K =ᵐ[μY] G'' := by
    have h1 : K₁ =ᵐ[μY] G'' :=
      Kernel.ae_eq_of_compProd_eq ((Measure.compProd_congr hK₁K).trans hcomp)
    filter_upwards [hK₁K, h1] with y hy1 hy2
    rw [← hy1, hy2]
  filter_upwards [hKG] with y hy
  calc (κ' y).withDensity _ = K y := (Kernel.withDensity_apply κ' hg y).symm
    _ = _ := by rw [hy, hG''def, Kernel.restrict_apply]

end OnePoint

section Uniqueness

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {ν : Measure E}
  {P : Measure Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

/-- **The one-point compensator identity from an intensity.** If the points `Tₙ₊₁` have the
predictable intensity `λ` for their natural filtration on every horizon `N ∈ ℕ`, and `λ` is
`k(Yₙ, t, z)` on the stratum `(Tₙ, Tₙ₊₁]`, then for every measurable `h ≥ 0`,
`E[h(Yₙ, Wₙ) 1{Tₙ₊₁ < ∞}] = E ∫_{(Tₙ, Tₙ₊₁] × E} h(Yₙ, ·) k(Yₙ, ·) dt ν(dz)`. -/
theorem lintegral_indicator_mppNext_eq_of_hasPredictableIntensity [SFinite ν]
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0}
    (hI : ∀ N : ℕ, HasPredictableIntensity P (mppFiltration hT hZ) (fun n => T (n + 1))
      (fun n => Z (n + 1)) ν lam N) {n : ℕ}
    {k : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hk : Measurable k)
    (hlam : ∀ᵐ ω ∂P, ∀ t z, T n ω < t → t ≤ T (n + 1) ω →
      (lam ((t, ω), z) : ℝ≥0∞) = k (mppHist T Z n ω, (t, z)))
    {h : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (Iio ⊤ ×ˢ univ).indicator (fun q => h (mppHist T Z n ω, q)) (mppNext T Z n ω) ∂P =
      ∫⁻ ω, ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
        (fun q => h (mppHist T Z n ω, q) * k (mppHist T Z n ω, q)) q ∂(ennvolume.prod ν)
        ∂P := by
  have hY := measurable_mppHist hT hZ n
  have hm : ∀ ω, Monotone fun j => T j ω := fun ω => monotone_of_mem_mppIncreasing (hinc ω)
  set F : Ω → ℝ≥0∞ × E → ℝ≥0∞ := fun ω q => (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
    (fun q => h (mppHist T Z n ω, q) * k (mppHist T Z n ω, q)) q with hF
  have hFm : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = fun p : Ω × (ℝ≥0∞ × E) =>
        if T n p.1 < p.2.1 ∧ p.2.1 ≤ T (n + 1) p.1 then
          h (mppHist T Z n p.1, p.2) * k (mppHist T Z n p.1, p.2) else 0 := by
      funext p
      simp [hF, Function.uncurry, indicator_apply, mem_prod]
    rw [this]
    exact Measurable.ite ((measurableSet_lt ((hT n).comp measurable_fst) measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst ((hT (n + 1)).comp measurable_fst)))
      ((hh.comp ((hY.comp measurable_fst).prodMk measurable_snd)).mul
        (hk.comp ((hY.comp measurable_fst).prodMk measurable_snd))) measurable_const
  set A : ℕ → Set (ℝ≥0∞ × E) := fun N => Ioc 0 (N : ℝ≥0∞) ×ˢ univ with hA
  have hAm : ∀ N, MeasurableSet (A N) := fun N => measurableSet_Ioc.prod MeasurableSet.univ
  -- the identity on the horizon `N`
  have hN : ∀ N : ℕ, ∫⁻ ω, (if T (n + 1) ω ≤ N then
      h (mppHist T Z n ω, mppNext T Z n ω) else 0) ∂P =
      ∫⁻ ω, ∫⁻ q in A N, F ω q ∂(ennvolume.prod ν) ∂P := by
    intro N
    set hN' : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞ :=
      fun p => if p.2.1 ≤ N then h p else 0 with hhN'
    have hhN : Measurable hN' :=
      Measurable.ite (measurableSet_le measurable_snd.fst measurable_const) hh measurable_const
    have hH := measurable_predictable_indicator_mppHist hT hZ hinc n hhN
    have key := (hI N).lintegral_tsum _ hH
    simp only [ENNReal.ofReal_natCast] at key
    convert key using 1
    · refine lintegral_congr fun ω => ?_
      rw [tsum_eq_single n fun j hj => ?_]
      · by_cases hTN : T (n + 1) ω ≤ N
        · have hlt : T n ω < T (n + 1) ω :=
            (hinc ω n).resolve_right (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) hTN)
          have hmem : (T (n + 1) ω, Z (n + 1) ω) ∈ Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E) :=
            ⟨⟨hlt, le_rfl⟩, mem_univ _⟩
          simp only [hTN, ↓reduceIte, indicator_of_mem hmem, hhN', mppNext]
        · simp only [hTN, ↓reduceIte]
      · split_ifs with hTj
        · refine indicator_of_notMem (fun hmem => hj ?_) _
          have hfin : T (j + 1) ω ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) hTj
          exact (eq_of_mem_Ioc_of_mem_Ioc (hm ω) (show T (j + 1) ω ∈ Ioc (T j ω) (T (j + 1) ω)
            from ⟨(hinc ω j).resolve_right hfin, le_rfl⟩) (mem_prod.1 hmem).1).symm
        · rfl
    · refine lintegral_congr_ae ?_
      filter_upwards [hlam] with ω hω
      have hpt : Measurable fun q : ℝ≥0∞ × E => ((q.1, ω), q.2) :=
        (measurable_fst.prodMk measurable_const).prodMk measurable_snd
      have hg1 : Measurable fun q : ℝ≥0∞ × E => (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
          (fun q => hN' (mppHist T Z n ω, q)) (q.1, q.2) :=
        (hH.mono (predictableMark_le _) le_rfl).comp hpt
      have hg2 : Measurable fun q : ℝ≥0∞ × E => (lam ((q.1, ω), q.2) : ℝ≥0∞) :=
        measurable_coe_nnreal_ennreal.comp
          (((hI N).measurable_intensity.mono (predictableMark_le _) le_rfl).comp hpt)
      have e := lintegral_ofReal_prod (ν := ν) (Nat.cast_nonneg N)
        (g := fun q => (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
          (fun q => hN' (mppHist T Z n ω, q)) (q.1, q.2) * (lam ((q.1, ω), q.2) : ℝ≥0∞))
        (hg1.mul hg2)
      simp only [ENNReal.ofReal_natCast] at e
      refine Eq.trans ?_ e.symm
      refine setLIntegral_congr_fun (hAm N) fun q hq => ?_
      by_cases hs : q.1 ∈ Ioc (T n ω) (T (n + 1) ω)
      · have hq1 : q.1 ≤ N := hq.1.2
        simp only [hF, indicator_apply, mem_prod, hs, mem_univ, and_true,
          ↓reduceIte, hhN', hq1, hω q.1 q.2 hs.1 hs.2, Prod.mk.eta]
      · simp only [hF, indicator_apply, mem_prod, hs, false_and, ↓reduceIte,
          zero_mul]
  -- letting the horizon grow
  have hL : ∀ ω, (Iio ⊤ ×ˢ univ).indicator (fun q => h (mppHist T Z n ω, q)) (mppNext T Z n ω) =
      ⨆ N : ℕ, (if T (n + 1) ω ≤ N then h (mppHist T Z n ω, mppNext T Z n ω) else 0) := by
    intro ω
    by_cases hT1 : T (n + 1) ω < ⊤
    · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hT1.ne
      rw [indicator_of_mem (show mppNext T Z n ω ∈ (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) from
        ⟨hT1, mem_univ _⟩)]
      refine le_antisymm (le_iSup_of_le N ?_) (iSup_le fun M => ?_)
      · simp only [hN.le, ↓reduceIte, le_refl]
      · split_ifs
        · exact le_rfl
        · exact zero_le
    · rw [indicator_of_notMem (show mppNext T Z n ω ∉ (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) from
        fun h' => hT1 h'.1)]
      have hM : ∀ M : ℕ, ¬ T (n + 1) ω ≤ M := fun M h' =>
        hT1 (h'.trans_lt (ENNReal.natCast_lt_top M))
      simp [hM]
  have hR : ∀ ω, ∫⁻ q, F ω q ∂(ennvolume.prod ν) =
      ⨆ N : ℕ, ∫⁻ q in A N, F ω q ∂(ennvolume.prod ν) := by
    intro ω
    have hFω : Measurable (F ω) := hFm.comp (measurable_const.prodMk measurable_id)
    have hae : ∀ᵐ q ∂(ennvolume.prod ν), q.1 ≠ ⊤ := by
      rw [ae_iff]
      refine measure_mono_null (t := ({⊤} : Set ℝ≥0∞) ×ˢ (univ : Set E))
        (fun q hq => ⟨not_not.1 hq, mem_univ _⟩) ?_
      rw [Measure.prod_prod, ennvolume_singleton, zero_mul]
    simp_rw [← lintegral_indicator (hAm _)]
    rw [← lintegral_iSup (fun N => hFω.indicator (hAm N)) fun a b hab =>
      indicator_le_indicator_of_subset (prod_mono (Ioc_subset_Ioc_right
        (Nat.cast_le.2 hab)) subset_rfl) (fun _ => zero_le)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with q hq
    refine le_antisymm ?_ (iSup_le fun N => indicator_le_self (A N) (F ω) q)
    by_cases h0 : q.1 = 0
    · have : F ω q = 0 := indicator_of_notMem (fun h' => by
        have := (mem_prod.1 h').1.1
        rw [h0] at this
        exact not_lt_zero this) _
      rw [this]
      exact zero_le
    · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hq
      have hqA : q ∈ A N := mk_mem_prod (show q.1 ∈ Ioc 0 (N : ℝ≥0∞) from
        ⟨pos_iff_ne_zero.2 h0, hN.le⟩) (mem_univ _)
      exact le_iSup_of_le N (indicator_of_mem hqA _).ge
  have hLm : ∀ N : ℕ, Measurable fun ω => (if T (n + 1) ω ≤ N then
      h (mppHist T Z n ω, mppNext T Z n ω) else 0) := fun N =>
    Measurable.ite (measurableSet_le (hT (n + 1)) measurable_const)
      (hh.comp (hY.prodMk (measurable_mppNext hT hZ n))) measurable_const
  have hRm : ∀ N : ℕ, Measurable fun ω => ∫⁻ q in A N, F ω q ∂(ennvolume.prod ν) := by
    intro N
    simp_rw [← lintegral_indicator (hAm N)]
    have : Measurable fun p : Ω × (ℝ≥0∞ × E) => (A N).indicator (F p.1) p.2 := by
      have e : (fun p : Ω × (ℝ≥0∞ × E) => (A N).indicator (F p.1) p.2) =
          {p : Ω × (ℝ≥0∞ × E) | p.2 ∈ A N}.indicator (Function.uncurry F) := by
        funext p
        simp [indicator_apply, Function.uncurry]
      rw [e]
      exact hFm.indicator (measurable_snd (hAm N))
    exact this.lintegral_prod_right'
  rw [lintegral_congr hL, lintegral_iSup hLm fun a b hab ω => by
      simp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans (Nat.cast_le.2 hab)) h2
      · exact zero_le
      · exact le_rfl,
    lintegral_congr hR, lintegral_iSup hRm fun a b hab ω =>
      lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right (Nat.cast_le.2 hab)) subset_rfl)]
  exact iSup_congr hN

variable [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure ν]
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- **An intensity in the natural filtration determines the law** (Jacod 1975, Theorem 3.4, for
intensities). Let the points `Tₙ`, increasing while finite, and the marks `Zₙ` live on any
probability space, and suppose the points `Tₙ₊₁` have, for their natural filtration and on every
horizon `τ ≥ 0`, a predictable intensity `λ` which on each stratum `(Tₙ, Tₙ₊₁]` is
`yₙ(Yₙ, t, z)` (made finite) for a locally integrable factor `y` whose tilted hazard has infinite
mass whenever the reference hazard does. If the mark is `z₀` at `T = ∞`, the law of `(Tₙ, Zₙ)ₙ`
is the Girsanov law `Pʸ` with the initial law of `(T₀, Z₀)`.
By `hasPredictableIntensity_mppLaw_girsanovKernel`, `Pʸ` itself satisfies these hypotheses. -/
theorem map_eq_mppLaw_girsanovKernel_of_hasPredictableIntensity (z₀ : E)
    (hy : IsPoissonGirsanovFactor ν y) [IsProbabilityMeasure P] (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0}
    (hI : ∀ τ : ℝ, 0 ≤ τ → HasPredictableIntensity P (mppFiltration hT hZ) (fun n => T (n + 1))
      (fun n => Z (n + 1)) ν lam τ)
    (hlam : ∀ᵐ ω ∂P, ∀ n t z, T n ω < t → t ≤ T (n + 1) ω →
      lam ((t, ω), z) = (y n (mppHist T Z n ω, (t, z))).toNNReal)
    (hz : ∀ n, ∀ᵐ ω ∂P, T (n + 1) ω = ⊤ → Z (n + 1) ω = z₀) :
    letI := hy.isMarkovKernel z₀
    P.map (fun ω n => (T n ω, Z n ω)) =
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
        (P.map fun ω => (T 0 ω, Z 0 ω)) := by
  have _ := hy.isMarkovKernel z₀
  set G := fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n) with hGdef
  -- the conditional laws of the next points are the Girsanov kernels
  have hcd : ∀ n, condDistrib (mppNext T Z n) (mppHist T Z n) P
      =ᵐ[P.map (mppHist T Z n)] G n := by
    intro n
    have hY := measurable_mppHist hT hZ n
    have hW := measurable_mppNext hT hZ n
    have hτ : Measurable fun x : Fin (n + 1) → ℝ≥0∞ × E => (x (Fin.last n)).1 :=
      (measurable_pi_apply _).fst
    have hyn : Measurable (y n) := hy.measurable n
    have hk : Measurable fun p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
        ((y n p).toNNReal : ℝ≥0∞) := hyn.ennreal_toNNReal.coe_nnreal_ennreal
    set κ' : Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E) :=
      Kernel.withDensity ((poissonHazardKernel ν).comap _ hτ)
        (fun x q => ((y n (x, q)).toNNReal : ℝ≥0∞)) with hκ'def
    have hκ'app : ∀ x, κ' x = (poissonHazard ν (x (Fin.last n)).1).withDensity
        fun q => ((y n (x, q)).toNNReal : ℝ≥0∞) := fun x => by
      rw [hκ'def, Kernel.withDensity_apply _ hk, Kernel.comap_apply, poissonHazardKernel_apply]
    -- the one-point compensator identity
    have hκ' : ∀ h : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞, Measurable h →
        ∫⁻ ω, (Iio ⊤ ×ˢ univ).indicator (fun q => h (mppHist T Z n ω, q)) (mppNext T Z n ω) ∂P =
          ∫⁻ ω, ∫⁻ q, (Ioc ((mppHist T Z n ω) (Fin.last n)).1 (mppNext T Z n ω).1 ×ˢ
            univ).indicator (fun q => h (mppHist T Z n ω, q)) q
            ∂(κ' (mppHist T Z n ω)) ∂P := by
      intro h hh
      rw [lintegral_indicator_mppNext_eq_of_hasPredictableIntensity hT hZ hinc
        (fun N => hI N (Nat.cast_nonneg N)) hk (hlam.mono fun ω hω t z h1 h2 => by
          rw [hω n t z h1 h2]) hh]
      refine lintegral_congr fun ω => ?_
      have hS : MeasurableSet (Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E)) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      change _ = ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
        (fun q => h (mppHist T Z n ω, q)) q ∂(κ' (mppHist T Z n ω))
      rw [hκ'app, lintegral_withDensity_eq_lintegral_mul _
        (f := fun q => ((y n (mppHist T Z n ω, q)).toNNReal : ℝ≥0∞))
        (hk.comp measurable_prodMk_left)
        (g := (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator (fun q => h (mppHist T Z n ω, q)))
        ((hh.comp measurable_prodMk_left).indicator hS),
        poissonHazard, ← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
      refine lintegral_congr fun q => ?_
      change _ = (Ioi (T n ω) ×ˢ univ).indicator _ q
      by_cases hq : q ∈ Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E)
      · rw [indicator_of_mem hq, indicator_of_mem (show q ∈ Ioi (T n ω) ×ˢ (univ : Set E) from
          ⟨hq.1.1, mem_univ _⟩)]
        simp only [Pi.mul_apply, indicator_of_mem hq]
        ring
      · rw [indicator_of_notMem hq]
        by_cases hq' : q ∈ Ioi (T n ω) ×ˢ (univ : Set E)
        · rw [indicator_of_mem hq']
          simp [indicator_of_notMem hq]
        · rw [indicator_of_notMem hq']
    have hsurv := ae_withDensity_eq_restrict_condDistrib hY hW hτ κ' hκ'
    -- the marks at `T = ∞`
    have hmeas : MeasurableSet {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) |
        x.2.1 = ⊤ → x.2.2 = z₀} := by
      have : {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.2.1 = ⊤ → x.2.2 = z₀} =
          {x | x.2.1 = ⊤}ᶜ ∪ (fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => x.2.2) ⁻¹'
            {z₀} := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff]
        tauto
      rw [this]
      exact (measurableSet_eq_fun measurable_snd.fst measurable_const).compl.union
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton z₀))
    have hzQ : ∀ᵐ x ∂(P.map (mppHist T Z n)), ∀ᵐ q ∂(condDistrib (mppNext T Z n)
        (mppHist T Z n) P x), q.1 = ⊤ → q.2 = z₀ := by
      refine Measure.ae_ae_of_ae_compProd
        (p := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => x.2.1 = ⊤ → x.2.2 = z₀) ?_
      rw [compProd_map_condDistrib hY.aemeasurable hW.aemeasurable]
      exact (ae_map_iff (hY.prodMk hW).aemeasurable hmeas).2 (hz n)
    filter_upwards [hsurv, hzQ] with x hx hxz
    set Gx := condDistrib (mppNext T Z n) (mppHist T Z n) P x with hGx
    -- the survival equation without the indicator
    have hres : (κ' x).restrict (Ioi (x (Fin.last n)).1 ×ˢ univ) = κ' x := by
      rw [hκ'app, restrict_withDensity (measurableSet_Ioi.prod MeasurableSet.univ), poissonHazard,
        Measure.restrict_restrict (measurableSet_Ioi.prod MeasurableSet.univ), inter_self]
    rw [withDensity_indicator (measurableSet_Ioi.prod MeasurableSet.univ), hres] at hx
    -- the hazard of the conditional law
    have hatom : ∀ t, κ' x ({t} ×ˢ univ) = 0 := fun t => by
      rw [hκ'app]
      exact withDensity_absolutelyContinuous _ _ (poissonHazard_singleton_prod _ t)
    have hfin : ∀ t < ⊤, κ' x (Iio t ×ˢ univ) < ⊤ := fun t ht => by
      rw [hκ'app, withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)]
      exact (lintegral_mono fun q => ENNReal.coe_toNNReal_le_self).trans_lt
        ((setLIntegral_Iio_prod_poissonHazard_le _ _ _).trans_lt
          (hy.isMPPLocallyFinite n x t ht).lt_top)
    have hL : markedHazard Gx = markedHazard (G n x) := by
      rw [markedHazard_eq_of_restrict_eq_withDensity hatom hfin hx.symm, hκ'app,
        hy.withDensity_coe_toNNReal n x, hGdef, hy.markedHazard_girsanovKernel z₀ n x]
    have hGn : ∀ᵐ q ∂(G n x), q.1 = ⊤ → q.2 = z₀ :=
      (girsanovKernel_apply_absolutelyContinuous _ (hy.measurable n) x).ae_le
        (ae_poissonNextKernel_mark z₀ _)
    exact eq_of_restrict_eq_of_ae_top z₀ (by simp) (restrict_eq_of_markedHazard_eq (by simp) hL)
      hxz hGn
  -- the law of the whole process
  have hX : Measurable fun ω n => (T n ω, Z n ω) :=
    Measurable.of_eval fun n => (hT n).prodMk (hZ n)
  refine eq_mppLaw_of_map_eq_compProd ?_ fun n => ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hX]
    rfl
  · rw [Measure.map_map ((measurable_mppHist measurable_seqTime measurable_seqMark n).prodMk
      (measurable_mppNext measurable_seqTime measurable_seqMark n)) hX,
      Measure.map_map (measurable_mppHist measurable_seqTime measurable_seqMark n) hX]
    change P.map (fun ω => (mppHist T Z n ω, mppNext T Z n ω)) = P.map (mppHist T Z n) ⊗ₘ G n
    rw [← compProd_map_condDistrib (measurable_mppHist hT hZ n).aemeasurable
      (measurable_mppNext hT hZ n).aemeasurable]
    exact Measure.compProd_congr (hcd n)

end Uniqueness

/-! ### Existence of linear Hawkes processes -/

section HawkesExistence

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

variable (μ : E → ℝ≥0∞) (h : ℝ≥0∞ × E × E → ℝ≥0∞) in
/-- **The linear Hawkes factor**: after the history `x = ((t₀, z₀), …, (tₙ, zₙ))`, the intensity at
`(t, z)` is `μ(z) + ∑_{1 ≤ i ≤ n, tᵢ < t} h(t - tᵢ, z, zᵢ)`, that is
`ψ_t(z) = μ(z) + ∑_{i ≥ 1, Tᵢ < t} h(t - Tᵢ, z, Zᵢ)`, with baseline `μ` and kernel `h ≥ 0`
(lag, new mark, parent mark). The initial point `(t₀, z₀)` does not excite. -/
noncomputable def hawkesFactor (n : ℕ) (p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) : ℝ≥0∞ :=
  μ p.2.2 + ∑ i : Fin n,
    if (p.1 i.succ).1 < p.2.1 then h (p.2.1 - (p.1 i.succ).1, p.2.2, (p.1 i.succ).2) else 0

variable {μ : E → ℝ≥0∞} {h : ℝ≥0∞ × E × E → ℝ≥0∞}

theorem measurable_hawkesFactor (hμ : Measurable μ) (hh : Measurable h) (n : ℕ) :
    Measurable (hawkesFactor μ h n) := by
  refine (hμ.comp measurable_snd.snd).add (Finset.measurable_sum _ fun i _ => ?_)
  have hi : Measurable fun p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => p.1 i.succ :=
    (measurable_pi_apply _).comp measurable_fst
  exact Measurable.ite (measurableSet_lt hi.fst measurable_snd.fst)
    (hh.comp ((measurable_snd.fst.sub hi.fst).prodMk (measurable_snd.snd.prodMk hi.snd)))
    measurable_const

/-- `∫_{A × E} f(z) 1{s < t} dt ν(dz) = |A ∩ (s, ∞)| ∫ f dν`. -/
theorem setLIntegral_poissonHazard_prod_snd [SFinite ν] (s : ℝ≥0∞) {A : Set ℝ≥0∞}
    (hA : MeasurableSet A) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q in A ×ˢ univ, f q.2 ∂(poissonHazard ν s) = ennvolume (A ∩ Ioi s) * ∫⁻ z, f z ∂ν := by
  rw [poissonHazard, Measure.restrict_restrict (hA.prod MeasurableSet.univ), prod_inter_prod,
    inter_univ, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod (fun q : ℝ≥0∞ × E => f q.2) (hf.comp measurable_snd).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [mul_comm]

/-- **The Hawkes factor is locally integrable**: for a baseline with `0 < ∫ μ dν < ∞` and a kernel
with `∫ h(s, z, z') ds ν(dz) < ∞` for every parent mark `z'`, the Hawkes factor satisfies the
conditions of `IsPoissonGirsanovFactor`, so its Girsanov law exists. The condition
`∫ μ dν > 0` gives the infinite total mass of the tilted hazard. -/
theorem isPoissonGirsanovFactor_hawkesFactor [IsFiniteMeasure ν] (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0)
    (hhfin : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≠ ⊤) :
    IsPoissonGirsanovFactor ν (hawkesFactor μ h) := by
  refine ⟨measurable_hawkesFactor hμ hh, fun n x t ht => ?_, fun n x hx => ?_⟩
  · set s := (x (Fin.last n)).1
    have hterm : ∀ i : Fin n, Measurable fun q : ℝ≥0∞ × E => if (x i.succ).1 < q.1 then
        h (q.1 - (x i.succ).1, q.2, (x i.succ).2) else 0 := fun i =>
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        (hh.comp ((measurable_fst.sub_const _).prodMk (measurable_snd.prodMk measurable_const)))
        measurable_const
    rw [← lt_top_iff_ne_top, show ∫⁻ p in Ioc s t ×ˢ univ, hawkesFactor μ h n (x, p)
        ∂(ennvolume.prod ν) = ∫⁻ q in Iic t ×ˢ univ, hawkesFactor μ h n (x, q)
          ∂(poissonHazard ν s) by
      rw [poissonHazard, Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ),
        prod_inter_prod, univ_inter, Iic_inter_Ioi]]
    simp only [hawkesFactor]
    rw [lintegral_add_left (f := fun q : ℝ≥0∞ × E => μ q.2) (hμ.comp measurable_snd),
      lintegral_finsetSum _ fun i _ => hterm i,
      setLIntegral_poissonHazard_prod_snd s measurableSet_Iic hμ]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ((measure_mono inter_subset_left).trans_lt
      (by rw [ennvolume_Iic]; exact ht)) (lt_top_iff_ne_top.2 hμfin),
      ENNReal.sum_lt_top.2 fun i _ => ?_⟩
    by_cases hti : (x i.succ).1 = ⊤
    · simp [hti]
    calc ∫⁻ q in Iic t ×ˢ univ, (if (x i.succ).1 < q.1 then
          h (q.1 - (x i.succ).1, q.2, (x i.succ).2) else 0) ∂(poissonHazard ν s)
        ≤ ∫⁻ q, (if (x i.succ).1 < q.1 then
          h (q.1 - (x i.succ).1, q.2, (x i.succ).2) else 0) ∂(ennvolume.prod ν) :=
          lintegral_mono' (Measure.restrict_le_self.trans Measure.restrict_le_self) le_rfl
      _ ≤ ∫⁻ q, h (q.1, q.2, (x i.succ).2) ∂(ennvolume.prod ν) :=
          (lintegral_ennvolume_prod_shift (f := fun q => h (q.1, q.2, (x i.succ).2))
            (hh.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) hti).le
      _ < ⊤ := lt_top_iff_ne_top.2 (hhfin _)
  · set s := (x (Fin.last n)).1
    rw [poissonHazard_Iio_prod] at hx
    have hs : ⊤ - s = ⊤ := by
      by_contra hne
      exact ENNReal.mul_ne_top hne (measure_ne_top ν univ) hx
    refine eq_top_iff.2 (le_trans ?_ (setLIntegral_mono'
      (measurableSet_Iio.prod MeasurableSet.univ) fun q _ => le_self_add))
    rw [setLIntegral_poissonHazard_prod_snd s measurableSet_Iio hμ, Iio_inter_Ioi, ennvolume_Ioo,
      hs, ENNReal.top_mul hμpos]

omit [MeasurableSpace E] in
/-- **The intensity of the Hawkes law is the Hawkes intensity**: on every stratum, the
predictable intensity of the Girsanov law of the Hawkes factor is
`μ(z) + ∑_{i ≥ 1, Tᵢ < t} h(t - Tᵢ, z, Zᵢ)` (made finite). -/
theorem mppPredIntensity_hawkesFactor_of_mem_Ioc {ω : ℕ → ℝ≥0∞ × E} {n : ℕ} {t : ℝ≥0∞} (z : E)
    (h1 : cutTime n ω < t) (h2 : t ≤ cutTime (n + 1) ω) :
    mppPredIntensity (hawkesFactor μ h) ((t, ω), z) = (μ z + ∑' i, if cutTime (i + 1) ω < t then
      h (t - cutTime (i + 1) ω, z, seqMark (i + 1) ω) else 0).toNNReal := by
  have hm := monotone_of_mem_mppIncreasing (T := cutTime) (ω := ω) fun k => cutTime_increasing ω k
  rw [mppPredIntensity_of_mem_Ioc z h1 h2]
  congr 1
  simp only [hawkesFactor, mppHist, Fin.val_succ]
  congr 1
  have hz : ∀ i ∉ Finset.range n, (if cutTime (i + 1) ω < t then
      h (t - cutTime (i + 1) ω, z, seqMark (i + 1) ω) else 0) = 0 := by
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    simp only [not_lt.2 (h2.trans (hm (Nat.succ_le_succ hi))), ↓reduceIte]
  rw [tsum_eq_sum hz, Finset.sum_range]
  rfl

omit [MeasurableSpace E] in
/-- The intensity of the Hawkes law is at most the Hawkes intensity, at every time. -/
theorem coe_mppPredIntensity_hawkesFactor_le (ω : ℕ → ℝ≥0∞ × E) (t : ℝ≥0∞) (z : E) :
    (mppPredIntensity (hawkesFactor μ h) ((t, ω), z) : ℝ≥0∞) ≤
      μ z + ∑' i, if cutTime (i + 1) ω < t then
        h (t - cutTime (i + 1) ω, z, seqMark (i + 1) ω) else 0 := by
  by_cases hS : ∃ n, cutTime n ω < t ∧ t ≤ cutTime (n + 1) ω
  · obtain ⟨n, h1, h2⟩ := hS
    rw [mppPredIntensity_hawkesFactor_of_mem_Ioc z h1 h2]
    exact ENNReal.coe_toNNReal_le_self
  · push Not at hS
    rw [mppPredIntensity_eq_zero z fun n hn => not_le.2 (hS n hn.1) hn.2, ENNReal.coe_zero]
    exact zero_le

variable [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure ν]

/-- **Existence of the linear Hawkes process.** For a baseline with `0 < ∫ μ dν < ∞` and a
kernel with `∫ h(s, z, z') ds ν(dz) < ∞` for every parent mark `z'`, the Girsanov law `Pᴴ` of the
Hawkes factor, started at `(0, z₀)`, has on every horizon `τ ≥ 0` the predictable intensity
`mppPredIntensity (hawkesFactor μ h)`. On the strata this intensity is
`μ(z) + ∑_{i ≥ 1, Tᵢ < t} h(t - Tᵢ, z, Zᵢ)` (`mppPredIntensity_hawkesFactor_of_mem_Ioc`),
for finite mark
intensity. No subcriticality is needed here. -/
theorem hasPredictableIntensity_mppLaw_hawkesFactor (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0)
    (hhfin : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≠ ⊤) {τ : ℝ} (hτ : 0 ≤ τ) :
    letI := (isPoissonGirsanovFactor_hawkesFactor hμ hh hμfin hμpos hhfin).isMarkovKernel z₀
    HasPredictableIntensity
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀)))
      (mppFiltration (measurable_cutTime (E := E)) measurable_seqMark) (fun n => cutTime (n + 1))
      (fun n => seqMark (n + 1)) ν (mppPredIntensity (hawkesFactor μ h)) τ :=
  hasPredictableIntensity_mppLaw_girsanovKernel z₀
    (isPoissonGirsanovFactor_hawkesFactor hμ hh hμfin hμpos hhfin)
    ((ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)).2 rfl) hτ

/-- **The mean number of points of the subcritical Hawkes process.** If moreover the branching
ratio is `∫ h(s, z, z') ds ν(dz) ≤ c < 1` for every parent mark `z'`, then
`E N_τ ≤ τ ∫ μ dν / (1 - c)` under the Hawkes law. In particular it does not explode
(`ae_exists_count_mppLaw_hawkesFactor`). -/
theorem lintegral_count_mppLaw_hawkesFactor_le (z₀ : E) (hμ : Measurable μ) (hh : Measurable h)
    (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c) {τ : ℝ} (hτ : 0 ≤ τ) :
    letI := (isPoissonGirsanovFactor_hawkesFactor hμ hh hμfin hμpos fun z' =>
      ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne).isMarkovKernel z₀
    ∫⁻ ω, ∑' n, (if cutTime (n + 1) ω ≤ ENNReal.ofReal τ then (1 : ℝ≥0∞) else 0)
      ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))) ≤ ENNReal.ofReal τ * (∫⁻ z, μ z ∂ν) / (1 - c) := by
  exact (hasPredictableIntensity_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos
    (fun z' => ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne)
      hτ).lintegral_count_le_of_le_hawkes hτ hμ hh hc hhc fun ω t z _ _ =>
    coe_mppPredIntensity_hawkesFactor_le ω t z

/-- **The subcritical Hawkes process does not explode**: under the hypotheses of
`lintegral_count_mppLaw_hawkesFactor_le`, almost surely only finitely many points fall in
`[0, τ]`. -/
theorem ae_exists_count_mppLaw_hawkesFactor (z₀ : E) (hμ : Measurable μ) (hh : Measurable h)
    (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c) {τ : ℝ} (hτ : 0 ≤ τ) :
    letI := (isPoissonGirsanovFactor_hawkesFactor hμ hh hμfin hμpos fun z' =>
      ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne).isMarkovKernel z₀
    ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))), ∃ N : ℕ, ∀ n, cutTime (n + 1) ω ≤ ENNReal.ofReal τ ↔ n < N := by
  exact (hasPredictableIntensity_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos
    (fun z' => ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne)
      hτ).ae_exists_count_of_le_hawkes hτ hμ hh hμfin hc hhc fun ω t z _ _ =>
    coe_mppPredIntensity_hawkesFactor_le ω t z

/-- **The density of the Hawkes law has mean one on every finite horizon**: under the hypotheses
of `lintegral_count_mppLaw_hawkesFactor_le`, the density `L_τ` of the Hawkes law with respect to
the Poisson process on `𝓕_τ` has `E_P[L_τ] = 1`, for every `τ ≥ 0`. On `ℝ₊` it fails for every
non-trivial Hawkes factor (`MarkedPointProcessHawkesHalfLineGeneral`). -/
theorem lintegral_mppGirsanovDensityAt_hawkesFactor_eq_one (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ∫⁻ ω, mppGirsanovDensityAt (poissonMPPKernel ν z₀) (hawkesFactor μ h) (ENNReal.ofReal τ) ω
      ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))) = 1 := by
  have hhfin z' := ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne
  rw [lintegral_mppGirsanovDensityAt_eq_one_iff z₀
    (isPoissonGirsanovFactor_hawkesFactor hμ hh hμfin hμpos hhfin)
    ((ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)).2 rfl) hτ]
  exact (hasPredictableIntensity_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos hhfin
    hτ).ae_lintegral_ne_top_of_ae_exists_count
    (ae_exists_count_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos hc hhc hτ)

end HawkesExistence

end ProbabilityTheory.MarkedPointProcess
