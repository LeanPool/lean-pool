/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessHellingerDichotomy

/-!
# Hellinger criteria for the Poisson process with an unbounded predictable factor

The Hellinger criteria of Kabanov–Liptser–Shiryaev (1980) and Jacod (1979, Theorems 8.32, 8.35
and Corollary 8.37) for the law `Pʸ` of a marked point process with compensator
`φ(t, z) dt ν(dz)`, `φ` a random predictable factor with values in `[0, ∞]` and **no bound**,
against the Poisson law `P`: singularity, absolute continuity and equivalence on `𝓕_∞` according
to the Hellinger integral `H_∞ = ∫ (√φ - 1)² dt ν(dz)`. Only compensators without time atoms are
needed (the terms `a, a'` of 8.32–8.35 vanish), and Jacod's Chapter VIII machinery (8.5–8.30) is
replaced by explicit densities.

## Setting and conventions

The setting is lean-pool's canonical space of `MarkedPointProcessHellingerDichotomy`: `P` is the
Poisson process with finite mark intensity `ν` (finite activity), `Pʸ` the law whose compensator
is `φ(t, z) dt ν(dz)`, `φ = mppPredFactor y`, the factor `yₙ(Yₙ, ·)` being read on the stratum
`(Tₙ, Tₙ₊₁]` of the history `Yₙ`; time lives in `[0, ∞]`, and `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. The
factor takes values in `[0, ∞]` and is **not bounded**: lean-pool's
`girsanovKernel_poissonMPPKernel_equivalent_iff` assumes `ε ≤ y ≤ C`; nothing of the kind is
assumed here. The hypotheses that remain are:

* `IsMPPLocallyFinite ν y`: on each stratum `∫_{(tₙ, t] × E} yₙ(h, ·) ds ν(dz) < ∞` for `t < ∞`
  (the compensator is locally finite); this is what makes the density explicit;
* the Girsanov kernels of `y` are Markov (`IsMarkovKernel`), as in lean-pool; with local
  finiteness this is equivalent to admissibility (`IsMPPLocallyFinite.girsanovAdmissible`, and
  `girsanovAdmissible_poissonNextKernel_of_lintegral` for the converse);
* `Pʸ` **does not explode** (`∀ t, Pʸ`-a.s. `t < Tₙ` for some `n`); this is the non-explosion of
  Jacod's 8.37(a), proved for bounded factors in lean-pool and assumed here;
* for the sufficient halves (`Pʸ ≪ P`, `P ≪ Pʸ`), `E` is standard Borel and nonempty (the
  compensator identity of lean-pool goes through conditional distributions);
* for `P ≪ Pʸ` and for the equivalence, `y > 0`.

## Main results

* `IsMPPLocallyFinite.mppGirsanovDensityAt_poissonMPPKernel`: Jacod's density on `𝓕_t` is the
  explicit `L_t = ∏ φ(Tₖ, Zₖ) exp(-∫ (φ - 1))`;
  `IsMPPLocallyFinite.lintegral_poissonPredGirsanovDensityAt_le_one`: `E_P[L_t] ≤ 1` with no
  Markov or non-explosion hypothesis.
* `IsMPPLocallyFinite.poissonPredGirsanovDensityAt_rpow_half`: `√(L^y_t) = L^{√y}_t e^{-H_t/2}`
  for every `y ≥ 0`.
* `IsMPPLocallyFinite.trim_iSup_mppLaw_girsanovKernel_mutuallySingular`: **`Pʸ ⟂ P` on `𝓕_∞`
  when the Hellinger integral `H_∞` is infinite almost surely under `P` or under `Pʸ`**.
* `IsMPPLocallyFinite.isMPPHellingerFinite_girsanovKernel_of_absolutelyContinuous`,
  `IsMPPLocallyFinite.isMPPHellingerFinite_poissonMPPKernel_of_absolutelyContinuous`: necessity.
* `IsMPPLocallyFinite.trim_iSup_mppLaw_girsanovKernel_absolutelyContinuous`: **`Pʸ ≪ P` on `𝓕_∞`
  when `H_∞ < ∞` `Pʸ`-a.s.** (the criterion on the side of the new law);
  `IsMPPLocallyFinite.girsanovKernel_poissonMPPKernel_absolutelyContinuous_iff`:
  `Pʸ ≪ P` on `𝓕_∞` iff `H_∞ < ∞` `Pʸ`-almost surely.
* `IsMPPLocallyFinite.trim_iSup_poissonMPPKernel_absolutelyContinuous` and
  `IsMPPLocallyFinite.girsanovKernel_poissonMPPKernel_equivalent_iff`: **for `y > 0`, `Pʸ ~ P`
  on `𝓕_∞` iff `H_∞ < ∞` almost surely under both laws**, the unbounded version of lean-pool's
  `girsanovKernel_poissonMPPKernel_equivalent_iff`.
* `IsMPPLocallyFinite.trim_poissonMPPKernel_absolutelyContinuous_of_pos`: at a finite horizon
  `t`, `P ≪ Pʸ` on `𝓕_t` for `y > 0` (with lean-pool's `Pʸ ≪ P` on `𝓕_t`, equivalence), with no
  Hellinger condition.
* `IsMPPLocallyFinite.girsanovKernel_poissonMPPKernel_equivalent_of_lintegral_abs`: `Pʸ ~ P`
  on `𝓕_∞` when `∫ |φ - 1| < ∞` almost surely under both laws.
* Tools: `ae_mem_mppIncreasing_mppLaw_girsanovKernel` (the points of `Pʸ` increase almost
  surely) and `ae_seqTime_zero_eq_zero_mppLaw` (a law started at time `0`).

## Proofs

**Singularity.** `√L_t = L^{√y}_t e^{-H_t/2}` holds pathwise for every `y ≥ 0`, and
`E_P[L^{√y}_t] ≤ 1` (the factor is replaced by `1` after `t`, `mppFactorUpTo`); the rest is
lean-pool's Borel–Cantelli argument.

**Absolute continuity.** The density martingale is shown uniformly integrable. The event
`{H_t > K}` has small `Pʸ`-probability. A point before `t` with `φ > c` while `H ≤ K` has
`Pʸ`-probability at most `4 Eʸ ∫ 1{φ > c, H ≤ K} (√φ - 1)²` (`hellingerTail`), since the
compensator of `Pʸ` is `φ dt ν(dz)`; this tends to `0` as `c → ∞` by dominated convergence. On
the remaining event, `L_t ≤ e^{4K} L^{y'}_t` for the factor `y'` stopped at `H = K` and clamped to
`[c⁻¹, c]` (`hellingerClamp`), which lean-pool's bounded results control in `L²`. Only the
compensator identity is needed, not the `L²` convergence of compensated integrals.
`P ≪ Pʸ` is the mirror argument with the small values `φ < c⁻¹`, under `P`.

## Remarks

* Finite activity (`ν` finite) on lean-pool's canonical space, with the natural filtration.
* "`Pʸ ≪ P` on `𝓕_∞` iff `E Λ = 1`" is lean-pool's
  `uniformIntegrable_iff_girsanovKernel_absolutelyContinuous`, not restated here.
* **The `L¹` criterion needs its integrability under `Pʸ` too.** For a random factor,
  `φ - 1 ∈ L¹(P ⊗ λ)` does not give `Pʸ ≪ P` (an example, not formalised: `φ = 2` until
  `σ = inf {t : N_t ≤ 3t/2 - 1}`, `1` after; `E_P σ = 2`, while `Pʸ(σ = ∞) > 0` and `H_∞ = ∞`
  there). It is stated here with the integrability under both laws.
* **The equivalence needs `φ > 0`**: a factor vanishing on `(0, 1] × E` has a finite Hellinger
  integral, yet `P` charges `{T₁ ≤ 1}` and `Pʸ` does not. Only `Pʸ ≪ P` holds without it.
* At a finite horizon `𝓕_T` and in finite activity, equivalence holds without any Hellinger
  condition (`trim_poissonMPPKernel_absolutelyContinuous_of_pos`); the Hellinger criterion bites
  at `𝓕_∞`.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer (1979), doi:10.1007/BFb0064907, Theorems 8.32, 8.35 and Corollary 8.37.
* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
* Yu. M. Kabanov, R. Sh. Liptser, A. N. Shiryaev, *Absolute continuity and singularity of
  locally absolutely continuous probability distributions. II*, Math. USSR-Sb. 36 (1980),
  31–58, doi:10.1070/SM1980v036n01ABEH001760.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-! ### Locally finite factors -/

section LocallyFinite

variable (ν y) in
/-- **A locally finite random predictable factor**: on every stratum the tilted Poisson hazard
`yₙ(h, s, z) ds ν(dz)` is finite on bounded time intervals,
`∫_{(tₙ, t] × E} yₙ(h, ·) ds ν(dz) < ∞` for `t < ∞`, where `tₙ` is the last time of the history
`h`. No bound on `yₙ` is assumed. -/
def IsMPPLocallyFinite : Prop :=
  ∀ n (x : Fin (n + 1) → ℝ≥0∞ × E) (t : ℝ≥0∞), t < ⊤ →
    ∫⁻ p in Ioc (x (Fin.last n)).1 t ×ˢ univ, y n (x, p) ∂(ennvolume.prod ν) ≠ ⊤

/-- Integrating against the Poisson hazard after `s` over `[0, t) × E` is at most integrating over
`(s, t] × E`. -/
theorem setLIntegral_Iio_prod_poissonHazard_le (f : ℝ≥0∞ × E → ℝ≥0∞)
    (s t : ℝ≥0∞) :
    ∫⁻ p in Iio t ×ˢ univ, f p ∂poissonHazard ν s ≤
      ∫⁻ p in Ioc s t ×ˢ univ, f p ∂(ennvolume.prod ν) := by
  rw [poissonHazard, Measure.restrict_restrict (measurableSet_Iio.prod MeasurableSet.univ),
    prod_inter_prod, univ_inter, Iio_inter_Ioi]
  exact lintegral_mono_set (prod_mono Ioo_subset_Ioc_self subset_rfl)

/-- A locally finite factor has tilted hazards of finite mass at every finite time, in the form
used by `MarkedPointProcessGirsanov`. -/
theorem IsMPPLocallyFinite.withDensity_markedHazard_lt_top [IsFiniteMeasure ν]
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (n : ℕ) (x : Fin (n + 1) → ℝ≥0∞ × E)
    {t : ℝ≥0∞} (ht : t < ⊤) :
    (markedHazard (poissonMPPKernel ν z₀ n x)).withDensity (fun q => y n (x, q))
      (Iio t ×ˢ univ) < ⊤ := by
  rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel,
    withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)]
  exact (setLIntegral_Iio_prod_poissonHazard_le _ _ _).trans_lt
    (lt_top_iff_ne_top.2 (hloc n x t ht))

/-- On a locally finite factor, `yₙ(h, ·) < ∞` almost everywhere after the last time of `h`. -/
theorem IsMPPLocallyFinite.ae_ne_top [SFinite ν] (hloc : IsMPPLocallyFinite ν y)
    (hy : ∀ n, Measurable (y n)) (n : ℕ) (x : Fin (n + 1) → ℝ≥0∞ × E) :
    ∀ᵐ q ∂((ennvolume.prod ν).restrict (Ioi (x (Fin.last n)).1 ×ˢ univ)), y n (x, q) ≠ ⊤ := by
  set a := (x (Fin.last n)).1
  have hcover : Ioi a ×ˢ (univ : Set E) ⊆
      (⋃ k : ℕ, Ioc a k ×ˢ univ) ∪ ({⊤} ×ˢ univ) := fun q hq => by
    rcases eq_or_ne q.1 ⊤ with h | h
    · exact Or.inr ⟨h, mem_univ _⟩
    · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt h
      exact Or.inl (mem_iUnion.2 ⟨k, ⟨hq.1, hk.le⟩, mem_univ _⟩)
  refine ae_restrict_of_ae_restrict_of_subset hcover ?_
  rw [ae_restrict_union_iff, ae_restrict_iUnion_iff]
  refine ⟨fun k => ?_, ?_⟩
  · exact (ae_lt_top ((hy n).comp measurable_prodMk_left)
      (hloc n x k (ENNReal.natCast_lt_top k))).mono fun _ h => h.ne
  · have h0 : (ennvolume.prod ν) ({⊤} ×ˢ univ) = 0 := by
      rw [Measure.prod_prod, ennvolume_singleton, zero_mul]
    rw [Measure.restrict_eq_zero.2 h0, ae_zero]
    exact Filter.eventually_bot

/-- **Girsanov admissibility for unbounded factors.** A factor `φ`, integrable on bounded time
intervals against the Poisson hazard after `s` and of infinite total mass when this hazard is,
satisfies the hypotheses of Girsanov's theorem for one point. This removes the bounds
`ε ≤ φ ≤ C` of `girsanovAdmissible_poissonNextKernel`. -/
theorem girsanovAdmissible_poissonNextKernel_of_lintegral [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) {φ : ℝ≥0∞ × E → ℝ≥0∞} {s : ℝ≥0∞}
    (hfin : ∀ t < ⊤, ∫⁻ q in Iio t ×ˢ univ, φ q ∂(poissonHazard ν s) < ⊤)
    (hmass : poissonHazard ν s (Iio ⊤ ×ˢ univ) = ⊤ →
      ∫⁻ q in Iio ⊤ ×ˢ univ, φ q ∂(poissonHazard ν s) = ⊤) :
    GirsanovAdmissible (poissonNextKernel ν z₀ s) φ z₀ where
  noAtom t := by
    rw [markedHazard_poissonNextKernel]
    exact poissonHazard_singleton_prod s t
  exists_gt t ht _ := ⟨t + 1, ENNReal.lt_add_right ht.ne one_ne_zero, by
    rw [markedHazard_poissonNextKernel,
      withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)]
    exact hfin _ (ENNReal.add_lt_top.2 ⟨ht, ENNReal.one_lt_top⟩)⟩
  mass_top h0 := by
    rw [markedHazard_poissonNextKernel,
      withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)]
    refine hmass ?_
    rw [← Ici_top, poissonNextKernel_Ici_prod, ENNReal.coe_eq_zero,
      ENNReal.expNeg_eq_zero_iff] at h0
    rw [poissonHazard_Iio_prod]
    exact h0
  mark_top := ae_poissonNextKernel_mark z₀ s

/-- **Mass at infinity of a Markov Girsanov kernel.** If `G` has no mass at `t = ∞` and the
tilted law `G` with density `markedGirsanovDensity G y` is a probability, then the tilted hazard
`y L_G` has infinite total mass. -/
theorem withDensity_markedHazard_Iio_top_eq_top {G : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure G] {y : ℝ≥0∞ × E → ℝ≥0∞} (hy : Measurable y)
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0)
    (hopen : ∀ t < ⊤, (markedHazard G).withDensity y (Iio t ×ˢ univ) < ⊤ →
      ∃ v, t < v ∧ (markedHazard G).withDensity y (Iio v ×ˢ univ) < ⊤) (z₀ : E)
    (h0 : G ({⊤} ×ˢ univ) = 0)
    (hprob : G.withDensity (markedGirsanovDensity G y) univ = 1) :
    (markedHazard G).withDensity y (Iio ⊤ ×ˢ univ) = ⊤ := by
  by_contra hne
  set L := markedHazard G with hLdef
  set μ := L.withDensity y with hμdef
  have hatom : ∀ t, μ ({t} ×ˢ univ) = 0 := fun t => withDensity_absolutelyContinuous _ _ (hL t)
  have hS : ∀ t, hazardSurvival L t = G (Ici t ×ˢ univ) := fun t =>
    (markedSurvival_eq_expNeg hL t).symm
  have hD := measurable_markedGirsanovDensity G hy
  have hSG : Measurable fun q : ℝ≥0∞ × E => G (Ici q.1 ×ˢ univ) := measurable_markedSurvival G
  have hSy : Measurable fun q : ℝ≥0∞ × E => hazardSurvival μ q.1 :=
    (measurable_hazardSurvival μ).comp measurable_fst
  have hA : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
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
  have hprobμ := isProbabilityMeasure_hazardLaw hatom hopen z₀
  have hcompl : (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E))ᶜ = Ici ⊤ ×ˢ univ := by
    ext q
    simp
  have htopG : G.withDensity (markedGirsanovDensity G y) (Ici ⊤ ×ˢ univ) = 0 := by
    rw [Ici_top]
    exact withDensity_absolutelyContinuous _ _ h0
  have h1 := measure_add_measure_compl (μ := G.withDensity (markedGirsanovDensity G y)) hA
  have h2 := measure_add_measure_compl (μ := hazardLaw μ z₀) hA
  rw [hcompl, htopG, add_zero, hprob, ← Measure.restrict_apply_univ, hfin,
    Measure.restrict_apply_univ] at h1
  rw [hcompl, hazardLaw_Ici_prod hatom hopen z₀, measure_univ, h1] at h2
  have h3 : hazardSurvival μ ⊤ = 0 :=
    (ENNReal.add_right_inj ENNReal.one_ne_top).1 (h2.trans (add_zero 1).symm)
  exact hne (hazardSurvival_eq_zero_iff.1 h3)

/-- **A locally finite factor with Markov Girsanov kernels is admissible.** -/
theorem IsMPPLocallyFinite.girsanovAdmissible [IsFiniteMeasure ν] [MeasurableSingletonClass E]
    (hloc : IsMPPLocallyFinite ν y) (hy : ∀ n, Measurable (y n)) (z₀ : E)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] (n : ℕ)
    (x : Fin (n + 1) → ℝ≥0∞ × E) :
    GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀ := by
  have hL : ∀ t, markedHazard (poissonMPPKernel ν z₀ n x) ({t} ×ˢ univ) = 0 := fun t => by
    rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
    exact poissonHazard_singleton_prod _ t
  have hopen : ∀ t < ⊤, (markedHazard (poissonMPPKernel ν z₀ n x)).withDensity
      (fun q => y n (x, q)) (Iio t ×ˢ univ) < ⊤ → ∃ v, t < v ∧
        (markedHazard (poissonMPPKernel ν z₀ n x)).withDensity (fun q => y n (x, q))
          (Iio v ×ˢ univ) < ⊤ :=
    fun t ht _ => ⟨t + 1, ENNReal.lt_add_right ht.ne one_ne_zero,
      hloc.withDensity_markedHazard_lt_top z₀ n x (ENNReal.add_lt_top.2 ⟨ht, ENNReal.one_lt_top⟩)⟩
  refine ⟨hL, hopen, fun h0 => ?_, by
    rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_mark z₀ _⟩
  refine withDensity_markedHazard_Iio_top_eq_top ((hy n).comp measurable_prodMk_left) hL hopen z₀
    h0 ?_
  rw [← girsanovKernel_apply _ (hy n)]
  exact measure_univ

end LocallyFinite

/-! ### The explicit density for a locally finite factor -/

section Density

/-- `t ↦ φ(t, z) - 1` is integrable on `(a, b] × E` for `b < ∞` when `∫_{(a, b] × E} φ < ∞`. -/
theorem integrableOn_toReal_sub_one_of_lintegral_ne_top [IsFiniteMeasure ν]
    {φ : ℝ≥0∞ × E → ℝ≥0∞} (hφ : Measurable φ) {a b : ℝ≥0∞} (hb : b < ⊤)
    (hfin : ∫⁻ p in Ioc a b ×ˢ univ, φ p ∂(ennvolume.prod ν) ≠ ⊤) :
    IntegrableOn (fun p => (φ p).toReal - 1) (Ioc a b ×ˢ univ) (ennvolume.prod ν) := by
  have hμ : (ennvolume.prod ν) (Ioc a b ×ˢ univ) < ⊤ := by
    rw [Measure.prod_prod]
    refine ENNReal.mul_lt_top ((measure_mono Ioc_subset_Iic_self).trans_lt ?_) (measure_lt_top _ _)
    rwa [ennvolume_Iic]
  exact (integrable_toReal_of_lintegral_ne_top hφ.aemeasurable hfin).sub
    (integrableOn_const hμ.ne)

omit [MeasurableSpace E] in
/-- Additivity of the integral over `(a, s] ∪ (s, t]`, for an integrand integrable on `(a, t]`. -/
theorem setIntegral_Ioc_prod_add_of_integrableOn {mE : MeasurableSpace E}
    {μ : Measure (ℝ≥0∞ × E)} {f : ℝ≥0∞ × E → ℝ} {a s t : ℝ≥0∞} (has : a ≤ s) (hst : s ≤ t)
    (hf : IntegrableOn f (Ioc a t ×ˢ univ) μ) :
    ∫ p in Ioc a s ×ˢ univ, f p ∂μ + ∫ p in Ioc s t ×ˢ univ, f p ∂μ =
      ∫ p in Ioc a t ×ˢ univ, f p ∂μ := by
  rw [← Ioc_union_Ioc_eq_Ioc has hst, union_prod] at hf ⊢
  rw [setIntegral_union (disjoint_prod.2 (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl)))
    (measurableSet_Ioc.prod MeasurableSet.univ) (hf.mono_set subset_union_left)
    (hf.mono_set subset_union_right)]

/-- **The factor process is locally integrable along the paths**: for increasing points and a
finite time `s` with `Tₙ ≤ s ≤ Tₙ₊₁` (no lower bound when `n = 0`),
`∫_{(T₀, s] × E} φ ds ν(dz) < ∞`, `φ = mppPredFactor y`. -/
theorem IsMPPLocallyFinite.setLIntegral_mppPredFactor_ne_top (hloc : IsMPPLocallyFinite ν y)
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) (n : ℕ) {s : ℝ≥0∞} (hs : s < ⊤)
    (hn : n = 0 ∨ seqTime n ω ≤ s) (hs' : s ≤ seqTime (n + 1) ω) :
    ∫⁻ p in Ioc (seqTime 0 ω) s ×ˢ univ, mppPredFactor y ω p ∂(ennvolume.prod ν) ≠ ⊤ := by
  have hm := monotone_of_mem_mppIncreasing hω
  have hlast :
      ∫⁻ p in Ioc (seqTime n ω) s ×ˢ univ, mppPredFactor y ω p ∂(ennvolume.prod ν) ≠ ⊤ := by
    rw [setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ)
      (g := fun p => y n (mppHist seqTime seqMark n ω, p))
      fun p hp => mppPredFactor_of_mem_Ioc hω hp.1.1 (hp.1.2.trans hs')]
    exact hloc n (mppHist seqTime seqMark n ω) s hs
  rcases hn with rfl | hn
  · exact hlast
  have h0 : seqTime 0 ω ≤ seqTime n ω := hm (Nat.zero_le n)
  have hsum := setLIntegral_mppPredFactor_eq_sum (y := y) (ennvolume.prod ν) (fun x => x) hω n
  rw [← Ioc_union_Ioc_eq_Ioc h0 hn, union_prod,
    lintegral_union (measurableSet_Ioc.prod MeasurableSet.univ)
      (disjoint_prod.2 (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl))), hsum]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k hk => ?_, hlast⟩
  exact hloc k (mppHist seqTime seqMark k ω) (seqTime (k + 1) ω)
    (((hm (Finset.mem_range.1 hk)).trans hn).trans_lt hs)

/-- **The exponent along the strata** for a locally finite factor: for `Tₙ ≤ s ≤ Tₙ₊₁` (no lower
bound when `n = 0`) and `s < ∞`, `∫_{(T₀, s] × E} (φ - 1) = ∑_{k < n} ∫_{(Tₖ, Tₖ₊₁] × E}
(yₖ(Yₖ, ·) - 1) + ∫_{(Tₙ, s] × E} (yₙ(Yₙ, ·) - 1)`. -/
theorem IsMPPLocallyFinite.setIntegral_mppPredFactor_eq_sum [IsFiniteMeasure ν]
    (hloc : IsMPPLocallyFinite ν y) (hy : ∀ n, Measurable (y n)) {ω : ℕ → ℝ≥0∞ × E}
    (hω : ω ∈ mppIncreasing seqTime) (n : ℕ) {s : ℝ≥0∞} (hs : s < ⊤)
    (hn : n = 0 ∨ seqTime n ω ≤ s) (hs' : s ≤ seqTime (n + 1) ω) :
    ∫ p in Ioc (seqTime 0 ω) s ×ˢ univ, ((mppPredFactor y ω p).toReal - 1) ∂(ennvolume.prod ν) =
      ∑ k ∈ Finset.range n, ∫ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
          ((y k (mppHist seqTime seqMark k ω, p)).toReal - 1) ∂(ennvolume.prod ν) +
        ∫ p in Ioc (seqTime n ω) s ×ˢ univ,
          ((y n (mppHist seqTime seqMark n ω, p)).toReal - 1) ∂(ennvolume.prod ν) := by
  have hm := monotone_of_mem_mppIncreasing hω
  induction n generalizing s with
  | zero =>
    rw [Finset.sum_range_zero, zero_add]
    refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
    rw [mppPredFactor_of_mem_Ioc hω hp.1.1 (hp.1.2.trans hs')]
  | succ n ih =>
    have h1 : seqTime (n + 1) ω ≤ s := hn.resolve_left (Nat.succ_ne_zero n)
    rw [← setIntegral_Ioc_prod_add_of_integrableOn (hm (Nat.zero_le (n + 1))) h1
      (integrableOn_toReal_sub_one_of_lintegral_ne_top (measurable_mppPredFactor hy ω) hs
        (hloc.setLIntegral_mppPredFactor_ne_top hω (n + 1) hs hn hs')),
      ih (h1.trans_lt hs) (Or.inr (hm (Nat.le_succ n))) le_rfl, Finset.sum_range_succ]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
    rw [mppPredFactor_of_mem_Ioc hω hp.1.1 (hp.1.2.trans hs')]

/-- **The survival ratio for the Poisson process and a locally finite factor**:
`Sʸₙ(h, t) / Sₙ(h, t) = exp(-∫_{(Tₙ, t] × E} (yₙ(h, ·) - 1) ds ν(dz))` at every finite `t`. -/
theorem IsMPPLocallyFinite.mppGirsanovSurvivalRatio_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (hloc : IsMPPLocallyFinite ν y) (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] (n : ℕ)
    (h : Fin (n + 1) → ℝ≥0∞ × E) {t : ℝ≥0∞} (ht : t < ⊤) :
    mppGirsanovSurvivalRatio (poissonMPPKernel ν z₀) y n t h = ENNReal.ofReal (Real.exp
      (-∫ p in Ioc (h (Fin.last n)).1 t ×ˢ univ, ((y n (h, p)).toReal - 1)
        ∂(ennvolume.prod ν))) := by
  have hLfin : markedHazard (poissonMPPKernel ν z₀ n h) (Iio t ×ˢ univ) ≠ ⊤ := by
    rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
    exact (poissonHazard_Iio_prod_lt_top _ ht).ne
  have hyfin : ∫⁻ p in Iio t ×ˢ univ, y n (h, p) ∂markedHazard (poissonMPPKernel ν z₀ n h) ≠ ⊤ := by
    rw [← withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)]
    exact (hloc.withDensity_markedHazard_lt_top z₀ n h ht).ne
  rw [mppGirsanovSurvivalRatio_eq_exp (G := poissonMPPKernel ν z₀) hy
    (hloc.girsanovAdmissible hy z₀ n h) ht hLfin hyfin, poissonMPPKernel_apply,
    markedHazard_poissonNextKernel, setIntegral_poissonHazard_Iio_prod]

/-- **Jacod's formula on `σ(Yₙ)` for a locally finite factor.** On a history with finite times,
the likelihood ratio `mppGirsanovDensity` of the Poisson process with factor `y` is
`poissonPredGirsanovDensity ν y n`. -/
theorem IsMPPLocallyFinite.mppGirsanovDensity_poissonMPPKernel [IsFiniteMeasure ν]
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n)) (n : ℕ)
    (w : Fin (n + 1) → ℝ≥0∞ × E) (hw : ∀ i, (w i).1 < ⊤) :
    mppGirsanovDensity (poissonMPPKernel ν z₀) y n w = poissonPredGirsanovDensity ν y n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    set x := Fin.init w with hxdef
    have hlt : (w (Fin.last (n + 1))).1 < ⊤ := hw _
    have hLfin : markedHazard (poissonMPPKernel ν z₀ n x)
        (Iio (w (Fin.last (n + 1))).1 ×ˢ univ) ≠ ⊤ := by
      rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
      exact (poissonHazard_Iio_prod_lt_top _ hlt).ne
    have hyfin : ∫⁻ p in Iio (w (Fin.last (n + 1))).1 ×ˢ univ, y n (x, p)
        ∂markedHazard (poissonMPPKernel ν z₀ n x) ≠ ⊤ := by
      rw [← withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)]
      exact (hloc.withDensity_markedHazard_lt_top z₀ n x hlt).ne
    change mppGirsanovDensity (poissonMPPKernel ν z₀) y n x *
      markedGirsanovDensity (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q))
        (w (Fin.last (n + 1))) = poissonPredGirsanovDensity ν y n x * _
    have hyx : Measurable fun q => y n (x, q) := (hy n).comp measurable_prodMk_left
    rw [ih x (fun i => hw _), markedGirsanovDensity_eq_mul_exp hyx hlt hLfin hyfin,
      poissonMPPKernel_apply, markedHazard_poissonNextKernel, setIntegral_poissonHazard_Iio_prod]

/-- **The Girsanov density on `𝓕_t` for a locally finite factor.** On the stratum
`{Tₙ ≤ t < Tₙ₊₁}` and for `t < ∞`,
`L_t = ∏_{k < n} yₖ(Yₖ, Tₖ₊₁, Zₖ₊₁) · exp(-∫_{(T₀, t] × E} (φ - 1) ds ν(dz))`. -/
theorem IsMPPLocallyFinite.mppGirsanovDensityAt_poissonMPPKernel_of_mem [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (hloc : IsMPPLocallyFinite ν y) (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] {t : ℝ≥0∞}
    (ht : t < ⊤) {n : ℕ} {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime n t) :
    mppGirsanovDensityAt (poissonMPPKernel ν z₀) y t ω =
      (∏ k ∈ Finset.range n, y k (mppHist seqTime seqMark k ω, ω (k + 1))) *
        ENNReal.ofReal (Real.exp (-∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
          ((mppPredFactor y ω p).toReal - 1) ∂(ennvolume.prod ν))) := by
  have hm := monotone_of_mem_mppIncreasing hω.1
  have hfin : mppGirsanovDensity (poissonMPPKernel ν z₀) y n (mppHist seqTime seqMark n ω) =
      poissonPredGirsanovDensity ν y n (mppHist seqTime seqMark n ω) := by
    rcases n with _ | n
    · rfl
    · refine hloc.mppGirsanovDensity_poissonMPPKernel z₀ hy _ _ fun i => ?_
      exact ((hm i.is_le).trans (hω.2.1.resolve_left (Nat.succ_ne_zero n))).trans_lt ht
  rw [mppGirsanovDensityAt_of_mem hω, hfin,
    hloc.mppGirsanovSurvivalRatio_poissonMPPKernel z₀ hy n _ ht,
    hloc.setIntegral_mppPredFactor_eq_sum hy hω.1 n ht hω.2.1 hω.2.2.le,
    poissonPredGirsanovDensity_mppHist, neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  rfl

/-- For `t < ∞` and a locally finite factor with Markov Girsanov kernels, Jacod's density
`mppGirsanovDensityAt` is the explicit density `poissonPredGirsanovDensityAt`, at every
outcome. -/
theorem IsMPPLocallyFinite.mppGirsanovDensityAt_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (hloc : IsMPPLocallyFinite ν y) (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] {t : ℝ≥0∞}
    (ht : t < ⊤) :
    mppGirsanovDensityAt (poissonMPPKernel ν z₀) y t = poissonPredGirsanovDensityAt ν y t := by
  funext ω
  by_cases h : ω ∈ ⋃ n, mppStratum seqTime n t
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    rw [hloc.mppGirsanovDensityAt_poissonMPPKernel_of_mem z₀ hy ht hn,
      poissonPredGirsanovDensityAt, tsum_eq_single n, indicator_of_mem hn]
    intro m hm
    exact indicator_of_notMem (disjoint_left.1 (pairwise_disjoint_mppStratum t hm.symm) hn) _
  · rw [mppGirsanovDensityAt_of_notMem h]
    exact (tsum_eq_zero_iff.2 fun n => indicator_of_notMem
      (fun h' => h (mem_iUnion.2 ⟨n, h'⟩)) _).symm

end Density

/-! ### Girsanov's theorem on `𝓕_t` -/

section Filtration

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

/-- **Girsanov's theorem on `𝓕_t` for an unbounded factor.** Let `P` be the Poisson process with
finite mark intensity `ν` and `Pʸ` the law with compensator `φ(t, z) dt ν(dz)`,
`φ = mppPredFactor y`, for a locally finite factor `y ≥ 0` with Markov Girsanov kernels. If `Pʸ`
does not explode before `t < ∞`, then `Pʸ(F) = ∫_F L_t dP` for every `F ∈ 𝓕_t`, with the
explicit density `L_t = poissonPredGirsanovDensityAt ν y t`. -/
theorem IsMPPLocallyFinite.mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] {t : ℝ≥0∞}
    (ht : t < ⊤)
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∃ n, t < seqTime n ω)
    {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] F) :
    mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ F =
      ∫⁻ ω in F, poissonPredGirsanovDensityAt ν y t ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  rw [← hloc.mppGirsanovDensityAt_poissonMPPKernel z₀ hy ht]
  exact mppLaw_girsanovKernel_eq_setLIntegral hy (ae_poissonMPPKernel_lt_or_eq_top z₀) hexpl hF

/-- **`E_P[L_t] = 1`** for a locally finite factor whose law does not explode before `t`. -/
theorem IsMPPLocallyFinite.lintegral_poissonPredGirsanovDensityAt
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] {t : ℝ≥0∞}
    (ht : t < ⊤)
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∃ n, t < seqTime n ω) :
    ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) = 1 := by
  have h := hloc.mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral (μ₀ := μ₀) z₀ hy ht
    hexpl (@MeasurableSet.univ _
      (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t))
  rw [Measure.restrict_univ, measure_univ] at h
  exact h.symm

variable (t : ℝ≥0∞) in
/-- The factor `y` up to time `t`, and `1` afterwards. -/
noncomputable def mppFactorUpTo (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) (n : ℕ)
    (p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) : ℝ≥0∞ :=
  if p.2.1 ≤ t then y n p else 1

omit [IsFiniteMeasure ν] [MeasurableSingletonClass E] in
/-- The explicit density at `t` only depends on the factor up to time `t`. -/
theorem poissonPredGirsanovDensityAt_mppFactorUpTo (t : ℝ≥0∞) :
    poissonPredGirsanovDensityAt ν (mppFactorUpTo t y) t = poissonPredGirsanovDensityAt ν y t := by
  funext ω
  refine tsum_congr fun n => ?_
  by_cases hω : ω ∈ mppStratum seqTime n t
  · rw [indicator_of_mem hω, indicator_of_mem hω]
    have hm := monotone_of_mem_mppIncreasing hω.1
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have hT : seqTime (k + 1) ω ≤ t :=
        (hm (show k + 1 ≤ n by omega)).trans (hω.2.1.resolve_left (by omega))
      exact ite_eq_left hT
    · congr 3
      refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
      exact congrArg (fun a : ℝ≥0∞ => a.toReal - 1) (ite_eq_left hp.1.2)
  · rw [indicator_of_notMem hω, indicator_of_notMem hω]

omit [MeasurableSingletonClass E] in
/-- `mppFactorUpTo t y` is locally finite when `y` is. -/
theorem isMPPLocallyFinite_mppFactorUpTo (hloc : IsMPPLocallyFinite ν y) (t : ℝ≥0∞) :
    IsMPPLocallyFinite ν (mppFactorUpTo t y) := fun n x s hs => by
  have hμ : (ennvolume.prod ν) (Ioc (x (Fin.last n)).1 s ×ˢ univ) ≠ ⊤ := by
    rw [Measure.prod_prod]
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ?_ (measure_mono Ioc_subset_Iic_self))
      (measure_ne_top _ _)
    rw [ennvolume_Iic]
    exact hs.ne
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hloc n x s hs, hμ⟩) ?_
  rw [← setLIntegral_one, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun p => ?_
  unfold mppFactorUpTo
  split_ifs
  · exact le_self_add
  · exact le_add_self

/-- **`E_P[L_t] ≤ 1`** for every locally finite factor and `t < ∞`, with no Markov or
non-explosion hypothesis: the factor is replaced by `1` after `t` (`mppFactorUpTo`), which does not
change `L_t` and makes the Girsanov kernels Markov. -/
theorem IsMPPLocallyFinite.lintegral_poissonPredGirsanovDensityAt_le_one
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n)) {t : ℝ≥0∞}
    (ht : t < ⊤) :
    ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) ≤ 1 := by
  have hy' : ∀ n, Measurable (mppFactorUpTo t y n) := fun n =>
    Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
      (hy n) measurable_const
  have hloc' := isMPPLocallyFinite_mppFactorUpTo hloc t
  have hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x)
      (fun q => mppFactorUpTo t y n (x, q)) z₀ := fun n x => by
    rw [poissonMPPKernel_apply]
    refine girsanovAdmissible_poissonNextKernel_of_lintegral z₀ (fun u hu =>
      (setLIntegral_Iio_prod_poissonHazard_le _ _ _).trans_lt (hloc' n x u hu).lt_top) fun h0 => ?_
    set s := (x (Fin.last n)).1
    rw [poissonHazard_Iio_prod] at h0
    have hν : ν univ ≠ 0 := fun h => by simp [h] at h0
    have hs : s ≠ ⊤ := fun h => by simp [h] at h0
    have hsub : Ioo (max s t) ⊤ ×ˢ (univ : Set E) ⊆ Ioo s ⊤ ×ˢ univ :=
      prod_mono (Ioo_subset_Ioo_left (le_max_left _ _)) subset_rfl
    have hvol : (ennvolume.prod ν) (Ioo (max s t) ⊤ ×ˢ univ) = ⊤ := by
      rw [Measure.prod_prod, ennvolume_Ioo,
        ENNReal.top_sub (max_lt (lt_top_iff_ne_top.2 hs) ht).ne, ENNReal.top_mul hν]
    rw [poissonHazard, Measure.restrict_restrict (measurableSet_Iio.prod MeasurableSet.univ),
      prod_inter_prod, univ_inter, Iio_inter_Ioi, eq_top_iff]
    refine hvol.symm.le.trans ?_
    rw [← setLIntegral_one]
    refine (setLIntegral_mono' (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => ?_).trans
      (lintegral_mono_set hsub)
    unfold mppFactorUpTo
    rw [ite_eq_right (not_le.2 (lt_of_le_of_lt (le_max_right _ _) hp.1.1))]
  have _ : ∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (mppFactorUpTo t y n)) :=
    fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy' n) (hadm n)
  rw [← poissonPredGirsanovDensityAt_mppFactorUpTo t,
    ← hloc'.mppGirsanovDensityAt_poissonMPPKernel z₀ hy' ht,
    lintegral_mppGirsanovDensityAt hy' (ae_poissonMPPKernel_lt_or_eq_top z₀)]
  exact prob_le_one

end Filtration

/-! ### The Hellinger affinity and the singular half -/

section Affinity

/-- `φ^{1/2} ≤ φ + 1` in `[0, ∞]`. -/
theorem rpow_half_le_add_one (a : ℝ≥0∞) : a ^ (1 / 2 : ℝ) ≤ a + 1 := by
  rcases le_total a 1 with h | h
  · exact (ENNReal.rpow_le_one h (by norm_num)).trans le_add_self
  · calc a ^ (1 / 2 : ℝ) ≤ a ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h (by norm_num)
      _ = a := ENNReal.rpow_one a
      _ ≤ a + 1 := le_self_add

/-- The Lebesgue measure of `(a, b] × E` is finite for `b < ∞`. -/
theorem ennvolume_prod_Ioc_prod_ne_top [IsFiniteMeasure ν] (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b < ⊤) :
    (ennvolume.prod ν) (Ioc a b ×ˢ univ) ≠ ⊤ := by
  rw [Measure.prod_prod]
  refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ?_ (measure_mono Ioc_subset_Iic_self))
    (measure_ne_top _ _)
  rw [ennvolume_Iic]
  exact hb.ne

/-- If `∫_{(a, b] × E} φ < ∞` with `b < ∞`, then `∫_{(a, b] × E} φ^{1/2} < ∞`. -/
theorem setLIntegral_rpow_half_ne_top [IsFiniteMeasure ν] {φ : ℝ≥0∞ × E → ℝ≥0∞} {a b : ℝ≥0∞}
    (hb : b < ⊤) (hfin : ∫⁻ p in Ioc a b ×ˢ univ, φ p ∂(ennvolume.prod ν) ≠ ⊤) :
    ∫⁻ p in Ioc a b ×ˢ univ, φ p ^ (1 / 2 : ℝ) ∂(ennvolume.prod ν) ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hfin, ennvolume_prod_Ioc_prod_ne_top (ν := ν) a hb⟩) ?_
  rw [← setLIntegral_one, ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun p => rpow_half_le_add_one _

/-- The square root of a locally finite factor is locally finite. -/
theorem IsMPPLocallyFinite.rpow_half [IsFiniteMeasure ν] (hloc : IsMPPLocallyFinite ν y) :
    IsMPPLocallyFinite ν (fun n p => y n p ^ (1 / 2 : ℝ)) := fun n x s hs =>
  setLIntegral_rpow_half_ne_top hs (hloc n x s hs)

/-- `t ↦ (√φ(t, z) - 1)²` is integrable on `(a, b] × E` for `b < ∞` when
`∫_{(a, b] × E} φ < ∞`, with integral `∫ (φ - 1) - 2 ∫ (√φ - 1)`. -/
theorem integrableOn_sqrt_toReal_sub_one_sq_of_lintegral_ne_top [IsFiniteMeasure ν]
    {φ : ℝ≥0∞ × E → ℝ≥0∞} (hφ : Measurable φ) {a b : ℝ≥0∞} (hb : b < ⊤)
    (hfin : ∫⁻ p in Ioc a b ×ˢ univ, φ p ∂(ennvolume.prod ν) ≠ ⊤) :
    IntegrableOn (fun p => (√(φ p).toReal - 1) ^ 2) (Ioc a b ×ˢ univ) (ennvolume.prod ν) ∧
      ∫ p in Ioc a b ×ˢ univ, (√(φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν) =
        ∫ p in Ioc a b ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) -
          2 * ∫ p in Ioc a b ×ˢ univ, ((φ p ^ (1 / 2 : ℝ)).toReal - 1) ∂(ennvolume.prod ν) := by
  have h1 := integrableOn_toReal_sub_one_of_lintegral_ne_top hφ hb hfin
  have h2 := integrableOn_toReal_sub_one_of_lintegral_ne_top (hφ.pow_const (1 / 2 : ℝ)) hb
    (setLIntegral_rpow_half_ne_top hb hfin)
  have hpt : ∀ p, (√(φ p).toReal - 1) ^ 2 =
      ((φ p).toReal - 1) - 2 * ((φ p ^ (1 / 2 : ℝ)).toReal - 1) := fun p => by
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    exact sqrt_sub_one_sq_eq ENNReal.toReal_nonneg
  have hfun : (fun p => (√(φ p).toReal - 1) ^ 2) =
      fun p => ((φ p).toReal - 1) - 2 * ((φ p ^ (1 / 2 : ℝ)).toReal - 1) := funext hpt
  rw [hfun]
  exact ⟨h1.sub (h2.const_mul 2), by rw [integral_sub h1 (h2.const_mul 2), integral_const_mul]⟩

/-- **The square root of the density for an unbounded factor**: on the stratum
`{Tₘ ≤ t < Tₘ₊₁}`, `t < ∞`, `√(L^y_t) = L^{√y}_t · exp(-½ H_t)`, with
`H_t = ∫_{(T₀, t] × E} (√φ - 1)² ds ν(dz)`. This holds for every locally finite `y ≥ 0`. -/
theorem IsMPPLocallyFinite.poissonPredGirsanovDensityAt_rpow_half [IsFiniteMeasure ν]
    (hloc : IsMPPLocallyFinite ν y) (hy : ∀ n, Measurable (y n)) {t : ℝ≥0∞} (ht : t < ⊤)
    {m : ℕ} {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t) :
    poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ) =
      poissonPredGirsanovDensityAt ν (fun n p => y n p ^ (1 / 2 : ℝ)) t ω *
        ENNReal.ofReal (Real.exp (-(1 / 2) * ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
          (√(mppPredFactor y ω p).toReal - 1) ^ 2 ∂(ennvolume.prod ν))) := by
  rw [poissonPredGirsanovDensityAt_of_mem hω, poissonPredGirsanovDensityAt_of_mem hω]
  have hφ : Measurable (mppPredFactor y ω) := measurable_mppPredFactor hy ω
  obtain ⟨-, hJ⟩ := integrableOn_sqrt_toReal_sub_one_sq_of_lintegral_ne_top (ν := ν) hφ ht
    (hloc.setLIntegral_mppPredFactor_ne_top hω.1 m ht hω.2.1 hω.2.2.le)
  have hs : mppPredFactor (fun n p => y n p ^ (1 / 2 : ℝ)) ω =
      fun p => mppPredFactor y ω p ^ (1 / 2 : ℝ) := rfl
  rw [hs, hJ, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.prod_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul, mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

/-- On the strata at a finite time, the Hellinger process of a locally finite factor is the real
integral of the square. -/
theorem IsMPPLocallyFinite.mppHellingerAt_eq_ofReal [IsFiniteMeasure ν]
    (hloc : IsMPPLocallyFinite ν y) (hy : ∀ n, Measurable (y n)) {t : ℝ≥0∞} (ht : t < ⊤)
    {m : ℕ} {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t) :
    mppHellingerAt ν y ω t = ENNReal.ofReal (∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
      (√(mppPredFactor y ω p).toReal - 1) ^ 2 ∂(ennvolume.prod ν)) :=
  (ofReal_integral_eq_lintegral_ofReal (integrableOn_sqrt_toReal_sub_one_sq_of_lintegral_ne_top
    (ν := ν) (measurable_mppPredFactor hy ω) ht
      (hloc.setLIntegral_mppPredFactor_ne_top hω.1 m ht hω.2.1 hω.2.2.le)).1
    (ae_of_all _ fun _ => sq_nonneg _)).symm

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

/-- **The Hellinger affinity where the Hellinger process is large, for an unbounded factor.**
For `t < ∞` and a measurable `T` on which `H_t ≥ K` almost surely, `E_P[√L_t 1_T] ≤ e^{-K/2}`,
by `√L_t = L^{√y}_t e^{-H_t / 2}` and `E_P[L^{√y}_t] ≤ 1`. -/
theorem IsMPPLocallyFinite.setLIntegral_rpow_half_poissonPredGirsanovDensityAt_le
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n)) {t : ℝ≥0∞}
    (ht : t < ⊤) {T : Set (ℕ → ℝ≥0∞ × E)} (hT : MeasurableSet T)
    {K : ℝ≥0∞} (hTK : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∈ T →
      K ≤ mppHellingerAt ν y ω t) :
    ∫⁻ ω in T, poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) ≤
      ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set L := poissonPredGirsanovDensityAt ν y t with hLdef
  calc ∫⁻ ω in T, L ω ^ (1 / 2 : ℝ) ∂P
      ≤ ∫⁻ ω in T, poissonPredGirsanovDensityAt ν (fun n p => y n p ^ (1 / 2 : ℝ)) t ω *
          ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) ∂P := by
        refine lintegral_mono_ae ((ae_restrict_iff' hT).2 ?_)
        filter_upwards [hTK, ae_mem_iUnion_mppStratum_poissonMPPKernel (μ₀ := μ₀) z₀ ht.ne]
          with ω hK hω hωT
        obtain ⟨m, hm⟩ := mem_iUnion.1 hω
        rw [hloc.poissonPredGirsanovDensityAt_rpow_half hy ht hm]
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        have h1 := hK hωT
        rw [hloc.mppHellingerAt_eq_ofReal hy ht hm] at h1
        have h2 := ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => sq_nonneg _) h1
        linarith
    _ ≤ ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun n p => y n p ^ (1 / 2 : ℝ)) t ω *
          ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) ∂P := setLIntegral_le_lintegral _ _
    _ ≤ 1 * ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' (hloc.rpow_half.lintegral_poissonPredGirsanovDensityAt_le_one z₀
          (fun n => (hy n).pow_const _) ht) le_rfl
    _ = _ := one_mul _

/-- **Bound on the Hellinger affinity at a fixed time, for an unbounded factor.** For `t < ∞`
before which `Pʸ` does not explode, `S ∈ 𝓕_t` and `K < ∞` with `H_t ≥ K` almost surely off
`S`, `E_P[√L_t] ≤ √(P(S)) √(Pʸ(S)) + e^{-K/2}`. -/
theorem IsMPPLocallyFinite.lintegral_rpow_half_poissonPredGirsanovDensityAt_le
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] {t : ℝ≥0∞}
    (ht : t < ⊤)
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∃ n, t < seqTime n ω) {S : Set (ℕ → ℝ≥0∞ × E)}
    (hS : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] S)
    {K : ℝ≥0∞} (hSK : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∉ S →
      K ≤ mppHellingerAt ν y ω t)
    (hmeas : AEMeasurable (poissonPredGirsanovDensityAt ν y t)
      (mppLaw (poissonMPPKernel ν z₀) μ₀)) :
    ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) ≤
      mppLaw (poissonMPPKernel ν z₀) μ₀ S ^ (1 / 2 : ℝ) *
        mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ S ^ (1 / 2 : ℝ) +
      ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set L := poissonPredGirsanovDensityAt ν y t with hLdef
  have hSm : MeasurableSet S := (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le
    t S hS
  rw [← lintegral_add_compl _ hSm]
  refine add_le_add ?_ ?_
  · have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.restrict S) Real.HolderConjugate.two_two
      (f := fun _ => 1) (g := fun ω => L ω ^ (1 / 2 : ℝ)) aemeasurable_const
      (hmeas.restrict.pow_const _)
    have hg : ∀ ω, (L ω ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = L ω := fun ω => by
      rw [← ENNReal.rpow_mul]
      norm_num
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, hg] at h
    rw [← hloc.mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀ hy ht hexpl hS] at h
    exact h
  · exact hloc.setLIntegral_rpow_half_poissonPredGirsanovDensityAt_le z₀ hy ht hSm.compl hSK

/-- The explicit density of a locally finite factor with Markov Girsanov kernels is measurable. -/
theorem IsMPPLocallyFinite.measurable_poissonPredGirsanovDensityAt
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] {t : ℝ≥0∞}
    (ht : t < ⊤) : Measurable (poissonPredGirsanovDensityAt ν y t) := by
  rw [← hloc.mppGirsanovDensityAt_poissonMPPKernel z₀ hy ht]
  exact measurable_mppGirsanovDensityAt hy t

omit [MeasurableSingletonClass E] in
/-- The points of a Girsanov transform of the Poisson law increase almost surely. -/
theorem ae_mem_mppIncreasing_mppLaw_girsanovKernel (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] :
    ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ω ∈ mppIncreasing seqTime :=
  ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (poissonMPPKernel ν z₀ n) (hy n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)

omit [IsFiniteMeasure ν] [MeasurableSingletonClass E] [IsProbabilityMeasure μ₀] in
/-- Under a law started at time `0`, the first point is at time `0` almost surely. -/
theorem ae_seqTime_zero_eq_zero_mppLaw {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
    [∀ n, IsMarkovKernel (G n)] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = 0) :
    ∀ᵐ ω ∂(mppLaw G μ₀), seqTime 0 ω = 0 :=
  ae_of_ae_map (p := fun q : ℝ≥0∞ × E => q.1 = 0) (measurable_pi_apply 0).aemeasurable
    (by rwa [map_apply_zero_mppLaw (G := G)])

/-- The bound `e^{-K/2}` of the Hellinger affinity tends to `0` along the integers. -/
private theorem tendsto_ofReal_exp_neg_half_natCast :
    Tendsto (fun K : ℕ => ENNReal.ofReal (Real.exp (-(1 / 2) * (K : ℝ≥0∞).toReal)))
      atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
  simp only [ENNReal.toReal_natCast]
  exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num)

omit [MeasurableSingletonClass E] in
/-- Under a non-explosive Girsanov transform of the Poisson law, the outcome is, at each integer
time, in a stratum. -/
theorem ae_forall_mem_iUnion_mppStratum_girsanovKernel (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) := by
  refine ae_all_iff.2 fun n => ?_
  filter_upwards [ae_mem_mppIncreasing_mppLaw_girsanovKernel z₀ hy, hexpl n] with ω h1 h2
  exact (mem_iUnion_mppStratum_iff h1 _).2 h2

/-- **The Hellinger affinity tends to `0` for an unbounded factor** when the Hellinger integral
is infinite almost surely, under `P` or under a non-explosive `Pʸ`: `E_P[√Lₙ] → 0`. -/
theorem IsMPPLocallyFinite.tendsto_lintegral_rpow_half_poissonPredGirsanovDensityAt
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    (htop : (∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), mppHellinger ν y ω = ⊤) ∨
      ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
        mppHellinger ν y ω = ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ ω, poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞) ω ^
      (1 / 2 : ℝ) ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)) atTop (𝓝 0) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  obtain ⟨g, hg, -, hgeq⟩ := exists_measurable_mppFiltration_eq_mppHellingerAt (ν := ν) hy
  have hgm : ∀ n, Measurable (g n) := fun n => (hg n).mono (𝒢.le _) le_rfl
  have hstrP : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_all_iff.2 fun n => ae_mem_iUnion_mppStratum_poissonMPPKernel z₀ ENNReal.coe_ne_top
  have hstrQ : ∀ᵐ ω ∂Q, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_forall_mem_iUnion_mppStratum_girsanovKernel z₀ hy hexpl
  have hprod : ∀ K : ℝ≥0∞, K ≠ ⊤ → Tendsto (fun n => P {ω | g n ω < K} ^ (1 / 2 : ℝ) *
      Q {ω | g n ω < K} ^ (1 / 2 : ℝ)) atTop (𝓝 0) := fun K hK => by
    have hsq : ∀ (μ : Measure (ℕ → ℝ≥0∞ × E)) [IsProbabilityMeasure μ],
        (∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞)) →
        (∀ᵐ ω ∂μ, mppHellinger ν y ω = ⊤) →
        Tendsto (fun n => μ {ω | g n ω < K} ^ (1 / 2 : ℝ)) atTop (𝓝 0) := fun μ _ h1 h2 => by
      have := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp
        (tendsto_measure_lt_of_ae_mppHellinger_eq_top hgm hgeq h1 h2 K hK)
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    have hle1 : ∀ (μ : Measure (ℕ → ℝ≥0∞ × E)) [IsProbabilityMeasure μ] (n : ℕ),
        μ {ω | g n ω < K} ^ (1 / 2 : ℝ) ≤ 1 := fun μ _ n =>
      ENNReal.rpow_le_one prob_le_one (by norm_num)
    rcases htop with h | h
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsq P hstrP h)
        (fun n => zero_le) fun n => ?_
      calc _ ≤ P {ω | g n ω < K} ^ (1 / 2 : ℝ) * 1 := mul_le_mul' le_rfl (hle1 Q n)
        _ = _ := mul_one _
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsq Q hstrQ h)
        (fun n => zero_le) fun n => ?_
      calc _ ≤ 1 * Q {ω | g n ω < K} ^ (1 / 2 : ℝ) := mul_le_mul' (hle1 P n) le_rfl
        _ = _ := one_mul _
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨K, hK⟩ :=
    (ENNReal.tendsto_nhds_zero.1 tendsto_ofReal_exp_neg_half_natCast _ hδ2).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hprod (K : ℝ≥0∞) (ENNReal.natCast_ne_top K)) _ hδ2]
    with n hn
  have hb := hloc.lintegral_rpow_half_poissonPredGirsanovDensityAt_le z₀ hy
    (t := ((n : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_lt_top (hexpl n) (S := {ω | g n ω < K})
    (measurableSet_lt (hg n) measurable_const) (K := (K : ℝ≥0∞)) (by
      filter_upwards [hstrP] with ω h hω
      obtain ⟨m, hm⟩ := mem_iUnion.1 (h n)
      rw [← hgeq n m ω hm]
      exact not_lt.1 hω)
    (hloc.measurable_poissonPredGirsanovDensityAt z₀ hy ENNReal.coe_lt_top).aemeasurable
  calc _ ≤ _ := hb
    _ ≤ δ / 2 + δ / 2 := add_le_add hn hK
    _ = δ := ENNReal.add_halves δ

/-- On a finite-time test set, the Hellinger affinity bounds the tilted probability where
the density is at most one and the original probability on its complement. -/
private theorem measure_density_le_one_inter_le (hloc : IsMPPLocallyFinite ν y) (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    {t : ℝ≥0}
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∃ n, (t : ℝ≥0∞) < seqTime n ω) {f : (ℕ → ℝ≥0∞ × E) → ℝ}
    (hf : Measurable[mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark t] f)
    (hL : f =ᵐ[mppLaw (poissonMPPKernel ν z₀) μ₀]
      fun ω => (poissonPredGirsanovDensityAt ν y t ω).toReal)
    {S : Set (ℕ → ℝ≥0∞ × E)}
    (hS : MeasurableSet[mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark t] S) :
    mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ ({ω | f ω ≤ 1} ∩ S) ≤
        ∫⁻ ω in S, poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ)
          ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) ∧
      mppLaw (poissonMPPKernel ν z₀) μ₀ ({ω | f ω ≤ 1}ᶜ ∩ S) ≤
        ∫⁻ ω in S, poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ)
          ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  let 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark
  let L := poissonPredGirsanovDensityAt ν y t
  let B := {ω | f ω ≤ 1}
  have hB : MeasurableSet[𝒢 t] B := measurableSet_le hf measurable_const
  have hLm := hloc.measurable_poissonPredGirsanovDensityAt z₀ hy (ENNReal.coe_lt_top (r := t))
  have hfin : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), L ω ≠ ⊤ :=
    (ae_lt_top hLm (ne_top_of_le_ne_top ENNReal.one_ne_top
      (hloc.lintegral_poissonPredGirsanovDensityAt_le_one z₀ hy ENNReal.coe_lt_top))).mono
      fun _ h => h.ne
  constructor
  · rw [hloc.mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀ hy ENNReal.coe_lt_top
      hexpl (hB.inter hS)]
    refine le_trans ?_ (lintegral_mono_set (inter_subset_right (s := B)))
    refine lintegral_mono_ae ((ae_restrict_iff' (𝒢.le t _ (hB.inter hS))).2 ?_)
    filter_upwards [hL, hfin] with ω h hfin' hω
    have h1 : L ω ≤ 1 := by
      have h2 : (L ω).toReal ≤ 1 := h ▸ hω.1
      rw [← ENNReal.ofReal_toReal hfin']
      exact ENNReal.ofReal_le_one.2 h2
    calc L ω = L ω ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ L ω ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge h1 (by norm_num)
  · rw [← setLIntegral_one]
    refine le_trans ?_ (lintegral_mono_set (inter_subset_right (s := Bᶜ)))
    refine lintegral_mono_ae ((ae_restrict_iff' (𝒢.le t _ (hB.compl.inter hS))).2 ?_)
    filter_upwards [hL, hfin] with ω h hfin' hω
    have h2 : 1 < (L ω).toReal := h ▸ not_le.1 hω.1
    have h3 : 1 ≤ L ω := by
      rw [← ENNReal.ofReal_toReal hfin', ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h2.le
    exact ENNReal.one_le_rpow h3 (by norm_num)

end Affinity

/-! ### Mutual singularity -/

section Singular

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

/-- **A martingale version of the explicit density.** For a locally finite factor with Markov
Girsanov kernels and a non-explosive `Pʸ`, there is a real `P`-martingale `L'` for the natural
filtration with `L'_t = L_t = poissonPredGirsanovDensityAt ν y t` `P`-almost surely. -/
theorem IsMPPLocallyFinite.exists_martingale_poissonPredGirsanovDensityAt
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    ∃ L : ℝ≥0 → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
      (∀ t : ℝ≥0, L t =ᵐ[mppLaw (poissonMPPKernel ν z₀) μ₀]
        poissonPredGirsanovDensityAt ν y t) ∧
      Martingale (fun t ω => (L t ω).toReal)
        (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark)
        (mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  obtain ⟨L, hL, hmart⟩ := exists_martingale_mppGirsanovDensityAt (G := poissonMPPKernel ν z₀)
    (y := y) (μ₀ := μ₀) hy (ae_poissonMPPKernel_lt_or_eq_top z₀) hexpl
  refine ⟨L, fun t => ?_, hmart⟩
  rw [← hloc.mppGirsanovDensityAt_poissonMPPKernel z₀ hy (ENNReal.coe_lt_top (r := t))]
  exact hL t

/-- **Mutual singularity on `𝓕_∞` for an unbounded factor.** Let `P` be the Poisson process with
finite mark intensity `ν` and `Pʸ` the law with compensator `φ(t, z) dt ν(dz)`,
`φ = mppPredFactor y`, for a locally finite factor `y ≥ 0` with Markov Girsanov kernels and a
non-explosive `Pʸ`. If the Hellinger integral `H_∞ = ∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)` is
infinite `P`-almost surely, or `Pʸ`-almost surely, then `Pʸ ⟂ P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. No
bound on `y` is assumed: `√L_t = L^{√y}_t e^{-H_t / 2}` holds for every `y ≥ 0`, and
`E_P[L^{√y}_t] ≤ 1`. -/
theorem IsMPPLocallyFinite.trim_iSup_mppLaw_girsanovKernel_mutuallySingular
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    (htop : (∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), mppHellinger ν y ω = ⊤) ∨
      ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
        mppHellinger ν y ω = ⊤) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ⟂ₘ
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set L : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ :=
    fun n => poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞) with hLdef
  obtain ⟨L', hLL', hmart⟩ := hloc.exists_martingale_poissonPredGirsanovDensityAt z₀ hy hexpl
  have hmL' : ∀ n : ℕ, Measurable[𝒢 (n : ℝ≥0)] fun ω => (L' n ω).toReal := fun n =>
    (hmart.stronglyAdapted n).measurable
  have hlim := hloc.tendsto_lintegral_rpow_half_poissonPredGirsanovDensityAt z₀ hy hexpl htop
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k
  choose nk hnk using fun k : ℕ => (ENNReal.tendsto_nhds_zero.1 hlim _ (hpos k)).exists
  set B : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k => {ω | (L' (nk k) ω).toReal ≤ 1} with hB
  have hBm : ∀ k, MeasurableSet[𝒢 (nk k : ℝ≥0)] (B k) := fun k =>
    measurableSet_le (hmL' (nk k)) measurable_const
  have hbounds (k : ℕ) :
      Q (B k) ≤ ∫⁻ ω, L (nk k) ω ^ (1 / 2 : ℝ) ∂P ∧
        P (B k)ᶜ ≤ ∫⁻ ω, L (nk k) ω ^ (1 / 2 : ℝ) ∂P := by
    simpa only [inter_univ, setLIntegral_univ] using
      measure_density_le_one_inter_le hloc z₀ hy (hexpl (nk k)) (hmL' (nk k))
        ((hLL' (nk k)).mono fun _ h => congrArg ENNReal.toReal h) (S := univ) MeasurableSet.univ
  have hQB : ∀ k, Q (B k) ≤ 2⁻¹ ^ k := fun k => (hbounds k).1.trans (hnk k)
  have hPB : ∀ k, P (B k)ᶜ ≤ 2⁻¹ ^ k := fun k => (hbounds k).2.trans (hnk k)
  have hsum : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := by
    rw [ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_ne_top
  have hA : MeasurableSet[⨆ t, 𝒢 t] (limsup B atTop) :=
    @MeasurableSet.measurableSet_limsup _ (⨆ t, 𝒢 t) B fun k =>
      le_iSup (fun t => (𝒢 t : MeasurableSpace _)) _ _ (hBm k)
  have hQA : Q (limsup B atTop) = 0 :=
    measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum hQB))
  have hPA : P (limsup B atTop)ᶜ = 0 := by
    refine measure_mono_null ?_ (measure_limsup_atTop_eq_zero (s := fun k => (B k)ᶜ)
      (ne_top_of_le_ne_top hsum (tsum_le_tsum hPB)))
    rw [limsup_compl]
    exact liminf_le_limsup
  exact ⟨limsup B atTop, hA, by rw [trim_measurableSet_eq _ hA]; exact hQA,
    by rw [trim_measurableSet_eq _ hA.compl]; exact hPA⟩

/-- **Local singularity on the event of an infinite Hellinger integral, for an unbounded
factor.** If `A` is a measurable set on which the Hellinger integral is infinite almost surely
under `P` and under a non-explosive `Pʸ`, there is `S ∈ 𝓕_∞` with `Pʸ(S ∩ A) = 0` and
`P(Sᶜ ∩ A) = 0`. -/
theorem IsMPPLocallyFinite.exists_measurableSet_iSup_mppLaw_girsanovKernel_inter_eq_zero
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    {A : Set (ℕ → ℝ≥0∞ × E)} (hA : MeasurableSet A)
    (hAP : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∈ A → mppHellinger ν y ω = ⊤)
    (hAQ : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ω ∈ A → mppHellinger ν y ω = ⊤) :
    ∃ S, MeasurableSet[⨆ t, mppFiltrationNNReal (measurable_seqTime (E := E))
        measurable_seqMark t] S ∧
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ (S ∩ A) = 0 ∧
      mppLaw (poissonMPPKernel ν z₀) μ₀ (Sᶜ ∩ A) = 0 := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set L : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ :=
    fun n => poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞) with hLdef
  obtain ⟨g, hg, -, hgeq⟩ := exists_measurable_mppFiltration_eq_mppHellingerAt (ν := ν) hy
  have hgm : ∀ n, Measurable (g n) := fun n => (hg n).mono (𝒢.le _) le_rfl
  have hstrP : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_all_iff.2 fun n => ae_mem_iUnion_mppStratum_poissonMPPKernel z₀ ENNReal.coe_ne_top
  have hstrQ : ∀ᵐ ω ∂Q, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_forall_mem_iUnion_mppStratum_girsanovKernel z₀ hy hexpl
  obtain ⟨L', hLL', hmart⟩ := hloc.exists_martingale_poissonPredGirsanovDensityAt z₀ hy hexpl
  have hmL' : ∀ n : ℕ, Measurable[𝒢 (n : ℝ≥0)] fun ω => (L' n ω).toReal := fun n =>
    (hmart.stronglyAdapted n).measurable
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k
  choose K hK using fun k : ℕ =>
    (ENNReal.tendsto_nhds_zero.1 tendsto_ofReal_exp_neg_half_natCast _ (hpos k)).exists
  choose nk hnk using fun k : ℕ =>
    ((ENNReal.tendsto_nhds_zero.1 (tendsto_measure_inter_lt_of_ae_mppHellinger_eq_top (μ := P)
      hgm hgeq hstrP hA hAP (K k : ℝ≥0∞) (ENNReal.natCast_ne_top _)) _ (hpos k)).and
    (ENNReal.tendsto_nhds_zero.1 (tendsto_measure_inter_lt_of_ae_mppHellinger_eq_top (μ := Q)
      hgm hgeq hstrQ hA hAQ (K k : ℝ≥0∞) (ENNReal.natCast_ne_top _)) _ (hpos k))).exists
  set B : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k => {ω | (L' (nk k) ω).toReal ≤ 1} with hB
  set G : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k => {ω | (K k : ℝ≥0∞) ≤ g (nk k) ω} with hG
  set R : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k => A ∩ {ω | g (nk k) ω < K k} with hR
  have hBm : ∀ k, MeasurableSet[𝒢 (nk k : ℝ≥0)] (B k) := fun k =>
    measurableSet_le (hmL' (nk k)) measurable_const
  have hGm : ∀ k, MeasurableSet[𝒢 (nk k : ℝ≥0)] (G k) := fun k =>
    measurableSet_le measurable_const (hg (nk k))
  have hGm' : ∀ k, MeasurableSet (G k) := fun k => (𝒢.le _) _ (hGm k)
  have htail : ∀ k, ∫⁻ ω in G k, L (nk k) ω ^ (1 / 2 : ℝ) ∂P ≤ 2⁻¹ ^ k := fun k =>
    (hloc.setLIntegral_rpow_half_poissonPredGirsanovDensityAt_le z₀ hy
      ENNReal.coe_lt_top (hGm' k) (K := (K k : ℝ≥0∞)) (by
        filter_upwards [hstrP] with ω h hω
        obtain ⟨m, hm⟩ := mem_iUnion.1 (h (nk k))
        rw [← hgeq (nk k) m ω hm]
        exact hω)).trans (hK k)
  have hbounds (k : ℕ) :=
    measure_density_le_one_inter_le hloc z₀ hy (hexpl (nk k)) (hmL' (nk k))
      ((hLL' (nk k)).mono fun _ h => congrArg ENNReal.toReal h) (hGm k)
  have hQ1 : ∀ k, Q (B k ∩ G k) ≤ 2⁻¹ ^ k := fun k => (hbounds k).1.trans (htail k)
  have hP1 : ∀ k, P ((B k)ᶜ ∩ G k) ≤ 2⁻¹ ^ k := fun k => (hbounds k).2.trans (htail k)
  have hsum : ∑' k : ℕ, ((2⁻¹ : ℝ≥0∞) ^ k + 2⁻¹ ^ k) ≠ ⊤ := by
    rw [tsum_add, ENNReal.tsum_geometric_two]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofNat_ne_top, ENNReal.ofNat_ne_top⟩
  have hsplit : ∀ k ω, ω ∈ A → ω ∈ G k ∨ ω ∈ R k := fun k ω hω => by
    by_cases h : (K k : ℝ≥0∞) ≤ g (nk k) ω
    · exact Or.inl h
    · exact Or.inr ⟨hω, not_le.1 h⟩
  refine ⟨limsup B atTop, @MeasurableSet.measurableSet_limsup _ (⨆ t, 𝒢 t) B fun k =>
    le_iSup (fun t => (𝒢 t : MeasurableSpace _)) _ _ (hBm k), ?_, ?_⟩
  · refine measure_mono_null (t := limsup (fun k => B k ∩ G k ∪ R k) atTop) (fun ω hω => ?_)
      (measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum fun k =>
        (measure_union_le _ _).trans (add_le_add (hQ1 k) (hnk k).2))))
    have h1 := hω.1
    rw [mem_limsup_iff_frequently_mem] at h1 ⊢
    refine h1.mono fun k hk => ?_
    rcases hsplit k ω hω.2 with h | h
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr h
  · refine measure_mono_null (t := limsup (fun k => (B k)ᶜ ∩ G k ∪ R k) atTop) (fun ω hω => ?_)
      (measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum fun k =>
        (measure_union_le _ _).trans (add_le_add (hP1 k) (hnk k).1))))
    have h1 : ∀ᶠ k in atTop, ω ∉ B k := by
      have := hω.1
      rw [mem_compl_iff, mem_limsup_iff_frequently_mem, not_frequently] at this
      exact this
    rw [mem_limsup_iff_frequently_mem]
    refine h1.frequently.mono fun k hk => ?_
    rcases hsplit k ω hω.2 with h | h
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr h

omit [MeasurableSingletonClass E] in
/-- The event `{H_∞ = ∞}`, up to null sets for `P` and for a non-explosive `Pʸ`, as an element of
`𝓕_∞`: there is `A ∈ 𝓕_∞` with `ω ∈ A ↔ H_∞(ω) = ∞` almost surely under both laws. -/
theorem exists_measurableSet_iSup_iff_mppHellinger_eq_top (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    ∃ A, MeasurableSet[⨆ t, mppFiltrationNNReal (measurable_seqTime (E := E))
        measurable_seqMark t] A ∧
      (∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∈ A ↔ mppHellinger ν y ω = ⊤) ∧
      ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
        ω ∈ A ↔ mppHellinger ν y ω = ⊤ := by
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  obtain ⟨g, hg, -, hgeq⟩ := exists_measurable_mppFiltration_eq_mppHellingerAt (ν := ν) hy
  set A : Set (ℕ → ℝ≥0∞ × E) := ⋂ K : ℕ, ⋃ n : ℕ, {ω | (K : ℝ≥0∞) ≤ g n ω} with hAdef
  have hAm : MeasurableSet[⨆ t, 𝒢 t] A := MeasurableSet.iInter fun K =>
    MeasurableSet.iUnion fun n => le_iSup (fun t => (𝒢 t : MeasurableSpace _)) _ _
      (measurableSet_le measurable_const (hg n))
  have hiff : ∀ ω, (∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞)) →
      (ω ∈ A ↔ mppHellinger ν y ω = ⊤) := fun ω h => by
    constructor
    · intro hω
      by_contra hne
      obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hne
      obtain ⟨n, hn⟩ := mem_iUnion.1 (mem_iInter.1 hω K)
      obtain ⟨m, hm⟩ := mem_iUnion.1 (h n)
      have h1 : (K : ℝ≥0∞) ≤ g n ω := hn
      rw [hgeq n m ω hm] at h1
      exact absurd (h1.trans (mppHellingerAt_le_mppHellinger ω _)) (not_le.2 hK)
    · intro hω
      refine mem_iInter.2 fun K => ?_
      have h3 := tendsto_mppHellingerAt_mppHellinger (ν := ν) (y := y) ω
      rw [hω] at h3
      obtain ⟨n, hn⟩ := (h3.eventually (lt_mem_nhds (ENNReal.natCast_lt_top K))).exists
      obtain ⟨m, hm⟩ := mem_iUnion.1 (h n)
      refine mem_iUnion.2 ⟨n, ?_⟩
      change (K : ℝ≥0∞) ≤ g n ω
      rw [hgeq n m ω hm]
      exact hn.le
  refine ⟨A, hAm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 fun n : ℕ => ae_mem_iUnion_mppStratum_poissonMPPKernel (μ₀ := μ₀)
      (ν := ν) z₀ (ENNReal.coe_ne_top (r := (n : ℝ≥0)))] with ω h using hiff ω h
  · filter_upwards [ae_forall_mem_iUnion_mppStratum_girsanovKernel z₀ hy hexpl] with ω h
      using hiff ω h

/-- **Necessity of the Hellinger condition under `Pʸ`, for an unbounded factor.** If `Pʸ ≪ P` on
`𝓕_∞`, then the Hellinger integral is finite `Pʸ`-almost surely. -/
theorem IsMPPLocallyFinite.isMPPHellingerFinite_girsanovKernel_of_absolutelyContinuous
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    (hQP : (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) :
    IsMPPHellingerFinite ν y (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  have hle := iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le
  obtain ⟨A, hAm, hAP, hAQ⟩ := exists_measurableSet_iSup_iff_mppHellinger_eq_top (ν := ν)
    (μ₀ := μ₀) z₀ hy hexpl
  obtain ⟨S, hSm, hQS, hPS⟩ := hloc.exists_measurableSet_iSup_mppLaw_girsanovKernel_inter_eq_zero
    z₀ hy hexpl (hle A hAm) (by filter_upwards [hAP] with ω h using h.1)
    (by filter_upwards [hAQ] with ω h using h.1)
  have hQA : Q A = 0 := by
    have h1 : Q (Sᶜ ∩ A) = 0 := by
      have h := hQP (show P.trim hle (Sᶜ ∩ A) = 0 by
        rw [trim_measurableSet_eq _ (hSm.compl.inter hAm)]; exact hPS)
      rwa [trim_measurableSet_eq _ (hSm.compl.inter hAm)] at h
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null hQS h1)
    by_cases h : ω ∈ S
    · exact Or.inl ⟨h, hω⟩
    · exact Or.inr ⟨h, hω⟩
  filter_upwards [hAQ, measure_eq_zero_iff_ae_notMem.1 hQA] with ω h1 h2
  exact lt_top_iff_ne_top.2 fun h => h2 (h1.2 h)

/-- **Necessity of the Hellinger condition under `P`, for an unbounded factor.** If `P ≪ Pʸ` on
`𝓕_∞`, then the Hellinger integral is finite `P`-almost surely. -/
theorem IsMPPLocallyFinite.isMPPHellingerFinite_poissonMPPKernel_of_absolutelyContinuous
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    (hPQ : (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) :
    IsMPPHellingerFinite ν y (mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  have hle := iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le
  obtain ⟨A, hAm, hAP, hAQ⟩ := exists_measurableSet_iSup_iff_mppHellinger_eq_top (ν := ν)
    (μ₀ := μ₀) z₀ hy hexpl
  obtain ⟨S, hSm, hQS, hPS⟩ := hloc.exists_measurableSet_iSup_mppLaw_girsanovKernel_inter_eq_zero
    z₀ hy hexpl (hle A hAm) (by filter_upwards [hAP] with ω h using h.1)
    (by filter_upwards [hAQ] with ω h using h.1)
  have hPA : P A = 0 := by
    have h1 : P (S ∩ A) = 0 := by
      have h := hPQ (show Q.trim hle (S ∩ A) = 0 by
        rw [trim_measurableSet_eq _ (hSm.inter hAm)]; exact hQS)
      rwa [trim_measurableSet_eq _ (hSm.inter hAm)] at h
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null h1 hPS)
    by_cases h : ω ∈ S
    · exact Or.inl ⟨h, hω⟩
    · exact Or.inr ⟨h, hω⟩
  filter_upwards [hAP, measure_eq_zero_iff_ae_notMem.1 hPA] with ω h1 h2
  exact lt_top_iff_ne_top.2 fun h => h2 (h1.2 h)

end Singular

/-! ### Comparison with a bounded factor -/

section Clamp

/-- `x ≤ 4 (√x - 1)²` for `x ≥ 4`. -/
theorem le_four_mul_sqrt_sub_one_sq {x : ℝ} (hx : 4 ≤ x) : x ≤ 4 * (√x - 1) ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ x by linarith)
  have h2 : 2 ≤ √x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  nlinarith

/-- `1 ≤ 4 (√x - 1)²` for `0 ≤ x ≤ 1/4`. -/
theorem one_le_four_mul_sqrt_sub_one_sq {x : ℝ} (hx : x ≤ 1 / 4) : 1 ≤ 4 * (√x - 1) ^ 2 := by
  have hs : √x ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num; linarith)
  nlinarith [Real.sqrt_nonneg x]

/-- Clamping to `[c⁻¹, c]`, `c ≥ 4`, raises a value `x ≥ 0` by at most `4 (√x - 1)²`. -/
theorem clamp_sub_le_four_mul_sqrt_sub_one_sq {c x : ℝ} (hc : 4 ≤ c) (hx : 0 ≤ x) :
    max (min x c) c⁻¹ - x ≤ 4 * (√x - 1) ^ 2 := by
  have hci : c⁻¹ ≤ 1 / 4 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hc
  by_cases h : c⁻¹ ≤ x
  · rw [max_eq_left (le_min h (by linarith))]
    nlinarith [min_le_left x c, sq_nonneg (√x - 1)]
  · rw [not_le] at h
    rw [min_eq_left (by linarith), max_eq_right h.le]
    linarith [one_le_four_mul_sqrt_sub_one_sq (x := x) (by linarith)]

/-- Clamping to `[c⁻¹, c]`, `c ≥ 4`, lowers a value `x ≥ 0` by at most `4 (√x - 1)²`. -/
theorem sub_clamp_le_four_mul_sqrt_sub_one_sq {c x : ℝ} (hc : 4 ≤ c) (_hx : 0 ≤ x) :
    x - max (min x c) c⁻¹ ≤ 4 * (√x - 1) ^ 2 := by
  by_cases h : x ≤ c
  · rw [min_eq_left h]
    nlinarith [le_max_left x c⁻¹, sq_nonneg (√x - 1)]
  · rw [not_le] at h
    have hm : c ≤ max (min x c) c⁻¹ := by rw [min_eq_right h.le]; exact le_max_left _ _
    linarith [le_four_mul_sqrt_sub_one_sq (x := x) (by linarith)]

/-- Clamping to `[c⁻¹, c]`, `c ≥ 1`, does not increase `(√x - 1)²`. -/
theorem sqrt_clamp_sub_one_sq_le {c x : ℝ} (hc : 1 ≤ c) :
    (√(max (min x c) c⁻¹) - 1) ^ 2 ≤ (√x - 1) ^ 2 := by
  have hc0 : 0 < c := by linarith
  have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have hcc : c⁻¹ ≤ c := hci.trans hc
  rcases le_or_gt x c⁻¹ with h | h
  · rw [min_eq_left (h.trans hcc), max_eq_right h]
    have h1 : √x ≤ √c⁻¹ := Real.sqrt_le_sqrt h
    have h2 : √c⁻¹ ≤ 1 := Real.sqrt_le_one.2 hci
    nlinarith [Real.sqrt_nonneg x]
  rcases le_or_gt x c with h' | h'
  · rw [min_eq_left h', max_eq_left h.le]
  · rw [min_eq_right h'.le, max_eq_left hcc]
    have h1 : √c ≤ √x := Real.sqrt_le_sqrt h'.le
    have h2 : 1 ≤ √c := Real.one_le_sqrt.2 hc
    nlinarith

variable (ν y) in
/-- **The stopped and clamped factor**: the factor `y^K` stopped when the Hellinger process
exceeds `K` (`hellingerStop`), clamped to `[c⁻¹, c]` (the value `∞` is read as `0`). -/
noncomputable def hellingerClamp (K : ℝ≥0∞) (c : ℝ) (n : ℕ)
    (p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) : ℝ≥0∞ :=
  ENNReal.ofReal (max (min (hellingerStop ν y K n p).toReal c) c⁻¹)

theorem measurable_hellingerClamp [SFinite ν] (hy : ∀ n, Measurable (y n)) (K : ℝ≥0∞) (c : ℝ)
    (n : ℕ) : Measurable (hellingerClamp ν y K c n) :=
  ENNReal.measurable_ofReal.comp
    (((measurable_hellingerStop hy K n).ennreal_toReal.min measurable_const).max measurable_const)

theorem ofReal_inv_le_hellingerClamp (K : ℝ≥0∞) (c : ℝ) (n : ℕ) (p) :
    ENNReal.ofReal c⁻¹ ≤ hellingerClamp ν y K c n p :=
  ENNReal.ofReal_le_ofReal (le_max_right _ _)

theorem hellingerClamp_le_ofReal {c : ℝ} (hc : 1 ≤ c) (K : ℝ≥0∞) (n : ℕ) (p) :
    hellingerClamp ν y K c n p ≤ ENNReal.ofReal c :=
  ENNReal.ofReal_le_ofReal (max_le (min_le_right _ _) ((inv_le_one_of_one_le₀ hc).trans hc))

theorem ofReal_inv_ne_zero {c : ℝ} (hc : 1 ≤ c) : ENNReal.ofReal c⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.2 (inv_pos.2 (by linarith))).ne'

/-- The Girsanov kernels of the stopped and clamped factor are Markov. -/
theorem isMarkovKernel_girsanovKernel_hellingerClamp [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (K : ℝ≥0∞) {c : ℝ}
    (hc : 1 ≤ c) (n : ℕ) :
    IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hellingerClamp ν y K c n)) :=
  isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (measurable_hellingerClamp hy K c n)
    fun x => girsanovAdmissible_poissonNextKernel z₀ (ofReal_inv_ne_zero hc) ENNReal.ofReal_ne_top
      (fun q => ofReal_inv_le_hellingerClamp K c n (x, q))
      (fun q => hellingerClamp_le_ofReal hc K n (x, q)) (x (Fin.last n)).1

/-- **The stopped and clamped factor has Hellinger integral at most `K`** on increasing paths
without explosion. -/
theorem mppHellinger_hellingerClamp_le [SFinite ν] {ω : ℕ → ℝ≥0∞ × E}
    (hω : ω ∈ mppIncreasing seqTime) (hexpl : ∀ k : ℕ, ∃ n, (k : ℝ≥0∞) < seqTime n ω)
    (K : ℝ≥0∞) {c : ℝ} (hc : 1 ≤ c) :
    mppHellinger ν (hellingerClamp ν y K c) ω ≤ K := by
  refine le_trans (lintegral_mono fun q => ?_) (mppHellinger_hellingerStop_le (y := y) hω hexpl K)
  refine ENNReal.ofReal_le_ofReal ?_
  change (√(ENNReal.ofReal (max (min (mppPredFactor (hellingerStop ν y K) ω q).toReal c)
    c⁻¹)).toReal - 1) ^ 2 ≤ _
  rw [ENNReal.toReal_ofReal (le_max_of_le_right (inv_nonneg.2 (by linarith)))]
  exact sqrt_clamp_sub_one_sq_le hc

/-- The `L²` integral of the stopped and clamped factor is at most `(√c + 1)² K`. -/
theorem setLIntegral_hellingerClamp_sub_one_sq_le [SFinite ν] (hy : ∀ n, Measurable (y n))
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime)
    (hexpl : ∀ k : ℕ, ∃ n, (k : ℝ≥0∞) < seqTime n ω) (K : ℝ≥0∞) {c : ℝ} (hc : 1 ≤ c) :
    ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
        ENNReal.ofReal (((mppPredFactor (hellingerClamp ν y K c) ω q).toReal - 1) ^ 2)
          ∂(ennvolume.prod ν) ≤
      ENNReal.ofReal ((√(ENNReal.ofReal c).toReal + 1) ^ 2) * K :=
  (setLIntegral_sq_le_of_hellinger (measurable_mppPredFactor (measurable_hellingerClamp hy K c) ω)
    (fun _ => hellingerClamp_le_ofReal hc K _ _) ENNReal.ofReal_ne_top _).trans
    (mul_le_mul' le_rfl (mppHellinger_hellingerClamp_le hω hexpl K hc))

/-- Along the stratum `(T₀, t]` with `H_t ≤ K`, the stopped and clamped factor is the clamp of
the factor. -/
theorem toReal_mppPredFactor_hellingerClamp {ω : ℕ → ℝ≥0∞ × E} {m : ℕ} {t : ℝ≥0∞}
    (hω : ω ∈ mppStratum seqTime m t) {K : ℝ≥0∞} (hH : mppHellingerAt ν y ω t ≤ K) {c : ℝ}
    (hc : 1 ≤ c) {p : ℝ≥0∞ × E} (hp : p.1 ≤ t) :
    (mppPredFactor (hellingerClamp ν y K c) ω p).toReal =
      max (min (mppPredFactor y ω p).toReal c) c⁻¹ := by
  change (ENNReal.ofReal (max (min (mppPredFactor (hellingerStop ν y K) ω p).toReal c)
    c⁻¹)).toReal = _
  rw [ENNReal.toReal_ofReal (le_max_of_le_right (inv_nonneg.2 (by linarith))),
    mppPredFactor_hellingerStop hω.1 K ⟨m, hp.trans hω.2.2.le⟩,
    ite_eq_left ((mppHellingerAt_mono ω hp).trans hH)]

/-- At the points `Tₖ₊₁ ≤ t` of the stratum, with `H_t ≤ K`, the stopped and clamped factor is
the clamp of the factor. -/
theorem hellingerClamp_mppHist_of_mem {ω : ℕ → ℝ≥0∞ × E} {m : ℕ} {t : ℝ≥0∞}
    (hω : ω ∈ mppStratum seqTime m t) {K : ℝ≥0∞} (hH : mppHellingerAt ν y ω t ≤ K) (c : ℝ)
    {k : ℕ} (hk : k < m) :
    hellingerClamp ν y K c k (mppHist seqTime seqMark k ω, ω (k + 1)) =
      ENNReal.ofReal (max (min (y k (mppHist seqTime seqMark k ω, ω (k + 1))).toReal c) c⁻¹) := by
  have hm := monotone_of_mem_mppIncreasing hω.1
  have hT : seqTime (k + 1) ω ≤ t :=
    (hm (show k + 1 ≤ m by omega)).trans (hω.2.1.resolve_left (by omega))
  have hH' := hellingerHist_mppHist (ν := ν) (y := y) hω.1 (Or.inr (hm (Nat.le_succ k))) le_rfl
  have hK' : hellingerHist ν y k (mppHist seqTime seqMark k ω) (ω (k + 1)).1 ≤ K :=
    (hH'.trans_le (mppHellingerAt_mono ω hT)).trans hH
  simp only [hellingerClamp, hellingerStop, hK', ↓reduceIte]

/-- **Exponential comparison**: `∏ a · e^{-I} ≤ e^{b} ∏ a' · e^{-I'}` when `a ≤ a'` termwise and
`I' - I ≤ b`. -/
theorem prod_mul_ofReal_exp_le {m : ℕ} {a a' : ℕ → ℝ≥0∞} (ha : ∀ k < m, a k ≤ a' k)
    {I I' b : ℝ} (hI : I' - I ≤ b) :
    (∏ k ∈ Finset.range m, a k) * ENNReal.ofReal (Real.exp (-I)) ≤
      ENNReal.ofReal (Real.exp b) * ((∏ k ∈ Finset.range m, a' k) *
        ENNReal.ofReal (Real.exp (-I'))) := by
  have hp : (∏ k ∈ Finset.range m, a k) ≤ ∏ k ∈ Finset.range m, a' k :=
    Finset.prod_le_prod fun k hk => ha k (Finset.mem_range.1 hk)
  have he : ENNReal.ofReal (Real.exp (-I)) ≤
      ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (Real.exp (-I')) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  calc _ ≤ (∏ k ∈ Finset.range m, a' k) *
        (ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (Real.exp (-I'))) := mul_le_mul' hp he
    _ = _ := mul_left_comm _ _ _

variable [IsFiniteMeasure ν]

/-- The integrals of `φ - 1` and of `φ' - 1` over `(T₀, t]`, for the factor and its stopped and
clamped version, as an integral of the difference. -/
theorem setIntegral_hellingerClamp_sub {ω : ℕ → ℝ≥0∞ × E} {m : ℕ} {t : ℝ≥0∞} (ht : t < ⊤)
    (hloc : IsMPPLocallyFinite ν y) (hy : ∀ n, Measurable (y n))
    (hω : ω ∈ mppStratum seqTime m t) (K : ℝ≥0∞) {c : ℝ} (hc : 1 ≤ c) :
    ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
        ((mppPredFactor (hellingerClamp ν y K c) ω p).toReal - 1) ∂(ennvolume.prod ν) -
      ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((mppPredFactor y ω p).toReal - 1)
        ∂(ennvolume.prod ν) =
      ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((mppPredFactor (hellingerClamp ν y K c) ω p).toReal -
        (mppPredFactor y ω p).toReal) ∂(ennvolume.prod ν) := by
  rw [← integral_sub (integrableOn_toReal_sub_one (measurable_mppPredFactor
      (measurable_hellingerClamp hy K c) ω) ENNReal.ofReal_ne_top
      (fun q => hellingerClamp_le_ofReal hc K _ _) _ ht)
    (integrableOn_toReal_sub_one_of_lintegral_ne_top (measurable_mppPredFactor hy ω) ht
      (hloc.setLIntegral_mppPredFactor_ne_top hω.1 m ht hω.2.1 hω.2.2.le))]
  congr 1
  funext p
  ring

/-- The difference of the stopped and clamped factor and the factor is integrable on `(T₀, t]`. -/
theorem integrableOn_hellingerClamp_sub {ω : ℕ → ℝ≥0∞ × E} {m : ℕ} {t : ℝ≥0∞} (ht : t < ⊤)
    (hloc : IsMPPLocallyFinite ν y) (hy : ∀ n, Measurable (y n))
    (hω : ω ∈ mppStratum seqTime m t) (K : ℝ≥0∞) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun p => (mppPredFactor (hellingerClamp ν y K c) ω p).toReal -
      (mppPredFactor y ω p).toReal) (Ioc (seqTime 0 ω) t ×ˢ univ) (ennvolume.prod ν) := by
  have h1 := integrableOn_toReal_sub_one (ν := ν) (measurable_mppPredFactor
    (measurable_hellingerClamp (ν := ν) hy K c) ω) ENNReal.ofReal_ne_top
    (fun q => hellingerClamp_le_ofReal hc K _ _) (seqTime 0 ω) ht
  have h2 := integrableOn_toReal_sub_one_of_lintegral_ne_top (measurable_mppPredFactor hy ω) ht
    (hloc.setLIntegral_mppPredFactor_ne_top hω.1 m ht hω.2.1 hω.2.2.le)
  convert h1.sub h2 using 1
  funext p
  simp only [Pi.sub_apply]
  ring

/-- **Clamping changes the exponent by at most `4K`**: on the stratum `{Tₘ ≤ t < Tₘ₊₁}`, `t < ∞`,
if `H_t ≤ K < ∞` and `c ≥ 4`, then `|∫_{(T₀, t] × E} (φ' - φ)| ≤ 4K`, `φ'` the stopped and clamped
factor. -/
private theorem abs_setIntegral_hellingerClamp_sub_le (hloc : IsMPPLocallyFinite ν y)
    (hy : ∀ n, Measurable (y n)) {K : ℝ≥0∞} (hK : K ≠ ⊤) {c : ℝ} (hc : 4 ≤ c) {t : ℝ≥0∞}
    (ht : t < ⊤) {m : ℕ} {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t)
    (hH : mppHellingerAt ν y ω t ≤ K) :
    |∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((mppPredFactor (hellingerClamp ν y K c) ω p).toReal -
      (mppPredFactor y ω p).toReal) ∂(ennvolume.prod ν)| ≤ 4 * K.toReal := by
  have hc1 : 1 ≤ c := by linarith
  have hJ := (integrableOn_sqrt_toReal_sub_one_sq_of_lintegral_ne_top (ν := ν)
    (measurable_mppPredFactor hy ω) ht
    (hloc.setLIntegral_mppPredFactor_ne_top hω.1 m ht hω.2.1 hω.2.2.le)).1
  have hHt := (ENNReal.ofReal_le_iff_le_toReal hK).1
    ((hloc.mppHellingerAt_eq_ofReal hy ht hω).symm.trans_le hH)
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae
    (integrableOn_hellingerClamp_sub ht hloc hy hω K hc1).abs (hJ.const_mul 4) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
    rw [toReal_mppPredFactor_hellingerClamp hω hH hc1 hp.1.2, abs_le]
    constructor <;> linarith [clamp_sub_le_four_mul_sqrt_sub_one_sq hc
      (ENNReal.toReal_nonneg (a := mppPredFactor y ω p)),
      sub_clamp_le_four_mul_sqrt_sub_one_sq hc (ENNReal.toReal_nonneg (a := mppPredFactor y ω p))]
  · rw [integral_const_mul]
    linarith

/-- **Upper comparison with the stopped and clamped factor.** On the stratum `{Tₘ ≤ t < Tₘ₊₁}`,
`t < ∞`, if `H_t ≤ K < ∞` and no point `Tₖ ≤ t` has `φ(Tₖ, Zₖ) > c`, `c ≥ 4`, then
`L^y_t ≤ e^{4K} L^{y'}_t`, `y' = hellingerClamp ν y K c`. -/
theorem poissonPredGirsanovDensityAt_le_hellingerClamp (hloc : IsMPPLocallyFinite ν y)
    (hy : ∀ n, Measurable (y n)) {K : ℝ≥0∞} (hK : K ≠ ⊤) {c : ℝ} (hc : 4 ≤ c) {t : ℝ≥0∞}
    (ht : t < ⊤) {m : ℕ} {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t)
    (hH : mppHellingerAt ν y ω t ≤ K)
    (hbig : ∀ k < m, y k (mppHist seqTime seqMark k ω, ω (k + 1)) ≤ ENNReal.ofReal c) :
    poissonPredGirsanovDensityAt ν y t ω ≤ ENNReal.ofReal (Real.exp (4 * K.toReal)) *
      poissonPredGirsanovDensityAt ν (hellingerClamp ν y K c) t ω := by
  have hc1 : 1 ≤ c := by linarith
  rw [poissonPredGirsanovDensityAt_of_mem hω, poissonPredGirsanovDensityAt_of_mem hω]
  refine prod_mul_ofReal_exp_le (fun k hk => ?_) ?_
  · rw [hellingerClamp_mppHist_of_mem hω hH c hk]
    have h1 := hbig k hk
    have h2 : y k (mppHist seqTime seqMark k ω, ω (k + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    rw [← ENNReal.ofReal_toReal h2, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [min_eq_left ((ENNReal.toReal_le_toReal h2 ENNReal.ofReal_ne_top).2 h1 |>.trans
      (ENNReal.toReal_ofReal (by linarith)).le)]
    exact le_max_left _ _
  · rw [setIntegral_hellingerClamp_sub ht hloc hy hω K hc1]
    exact (le_abs_self _).trans (abs_setIntegral_hellingerClamp_sub_le hloc hy hK hc ht hω hH)

/-- **Lower comparison with the stopped and clamped factor.** On the stratum `{Tₘ ≤ t < Tₘ₊₁}`,
`t < ∞`, if `H_t ≤ K < ∞` and no point `Tₖ ≤ t` has `φ(Tₖ, Zₖ) < c⁻¹`, `c ≥ 4`, then
`L^{y'}_t ≤ e^{4K} L^y_t`, `y' = hellingerClamp ν y K c`. -/
theorem hellingerClamp_le_poissonPredGirsanovDensityAt (hloc : IsMPPLocallyFinite ν y)
    (hy : ∀ n, Measurable (y n)) {K : ℝ≥0∞} (hK : K ≠ ⊤) {c : ℝ} (hc : 4 ≤ c) {t : ℝ≥0∞}
    (ht : t < ⊤) {m : ℕ} {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t)
    (hH : mppHellingerAt ν y ω t ≤ K)
    (hsmall : ∀ k < m, ENNReal.ofReal c⁻¹ ≤ y k (mppHist seqTime seqMark k ω, ω (k + 1))) :
    poissonPredGirsanovDensityAt ν (hellingerClamp ν y K c) t ω ≤
      ENNReal.ofReal (Real.exp (4 * K.toReal)) * poissonPredGirsanovDensityAt ν y t ω := by
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  rw [poissonPredGirsanovDensityAt_of_mem hω, poissonPredGirsanovDensityAt_of_mem hω]
  refine prod_mul_ofReal_exp_le (fun k hk => ?_) ?_
  · rw [hellingerClamp_mppHist_of_mem hω hH c hk]
    set a := y k (mppHist seqTime seqMark k ω, ω (k + 1))
    rcases eq_or_ne a ⊤ with h | h
    · rw [h]
      exact le_top
    have h1 : c⁻¹ ≤ a.toReal := (ENNReal.ofReal_le_iff_le_toReal h).1 (hsmall k hk)
    rw [max_eq_left (le_min h1 ((inv_le_one_of_one_le₀ hc1).trans hc1))]
    calc ENNReal.ofReal (min a.toReal c) ≤ ENNReal.ofReal a.toReal :=
          ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = a := ENNReal.ofReal_toReal h
  · linarith [setIntegral_hellingerClamp_sub ht hloc hy hω K hc1,
      (abs_le.1 (abs_setIntegral_hellingerClamp_sub_le hloc hy hK hc ht hω hH)).1]

end Clamp

/-! ### Functions on the strata and counting of points -/

section Counting

/-- A function of the history on each stratum at time `t`:
`∑ₙ 1{Tₙ ≤ t < Tₙ₊₁} fₙ(Yₙ)`. -/
noncomputable def mppStratumSum (t : ℝ≥0∞) (f : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞)
    (ω : ℕ → ℝ≥0∞ × E) : ℝ≥0∞ :=
  ∑' n, (mppStratum seqTime n t).indicator (fun ω => f n (mppHist seqTime seqMark n ω)) ω

omit [MeasurableSpace E] in
theorem mppStratumSum_of_mem {t : ℝ≥0∞} {f : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞} {m : ℕ}
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t) :
    mppStratumSum t f ω = f m (mppHist seqTime seqMark m ω) := by
  rw [mppStratumSum, tsum_eq_single m, indicator_of_mem hω]
  intro n hn
  exact indicator_of_notMem (disjoint_left.1 (pairwise_disjoint_mppStratum t hn.symm) hω) _

theorem measurable_mppStratumSum {t : ℝ≥0∞} {f : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : Measurable (mppStratumSum t f) :=
  Measurable.tsum fun n => ((hf n).comp (measurable_mppHist
    (measurable_seqTime (E := E)) measurable_seqMark n)).indicator
    (measurableSet_mppStratum_of_measurable measurable_seqTime n t)

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

/-- **Integrals of functions on the strata under `Pʸ`**: for a locally finite factor and a
non-explosive `Pʸ` before `t`, `Eʸ[F] = E_P[L_t F]` for `F = ∑ₙ 1{Tₙ ≤ t < Tₙ₊₁} fₙ(Yₙ)`. -/
theorem IsMPPLocallyFinite.lintegral_mppStratumSum_girsanovKernel (hloc : IsMPPLocallyFinite ν y)
    (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] {t : ℝ≥0∞}
    (ht : t < ⊤)
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∃ n, t < seqTime n ω)
    {f : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    ∫⁻ ω, mppStratumSum t f ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀) = ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω * mppStratumSum t f ω
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  set 𝓕 := mppFiltration (measurable_seqTime (E := E)) measurable_seqMark with h𝓕
  obtain ⟨g, hg, hgeq⟩ := exists_measurable_mppFiltration_eq_tsum_indicator hf t
  have hincP : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∈ mppIncreasing seqTime :=
    ae_mppLaw_lt_or_eq_top (ae_poissonMPPKernel_lt_or_eq_top z₀)
  have hg' : Measurable g := hg.mono (𝓕.le t) le_rfl
  have htrim := trim_mppLaw_girsanovKernel (μ₀ := μ₀) hy (ae_poissonMPPKernel_lt_or_eq_top z₀)
    hexpl
  rw [hloc.mppGirsanovDensityAt_poissonMPPKernel z₀ hy ht] at htrim
  calc ∫⁻ ω, mppStratumSum t f ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
        (y n)) μ₀) = ∫⁻ ω, g ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
          (y n)) μ₀) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mem_mppIncreasing_mppLaw_girsanovKernel z₀ hy] with ω hω
        exact (hgeq ω hω).symm
    _ = ∫⁻ ω, g ω ∂((mppLaw (poissonMPPKernel ν z₀) μ₀).withDensity
          (poissonPredGirsanovDensityAt ν y t)) := by
        rw [← lintegral_trim (𝓕.le t) hg, htrim, lintegral_trim (𝓕.le t) hg]
    _ = ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω * g ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) :=
        lintegral_withDensity_eq_lintegral_mul _
          (hloc.measurable_poissonPredGirsanovDensityAt z₀ hy ht) hg'
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hincP] with ω hω
        rw [hgeq ω hω]
        rfl

omit [IsFiniteMeasure ν] [MeasurableSingletonClass E] [IsProbabilityMeasure μ₀] in
/-- On increasing paths, integrating a stratum integrand against a sum of restrictions to the
strata. -/
theorem lintegral_tsum_indicator_sum_restrict {ω : ℕ → ℝ≥0∞ × E}
    (hω : ω ∈ mppIncreasing seqTime) (M : ℕ → Measure (ℝ≥0∞ × E))
    (h : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) :
    ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist seqTime seqMark n ω, q)) q
        ∂(Measure.sum fun n => (M n).restrict (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ)) =
      ∑' n, ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
        h n (mppHist seqTime seqMark n ω, q) ∂(M n) := by
  rw [lintegral_sum_measure]
  refine tsum_congr fun n => setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ)
    fun q hq => ?_
  rw [tsum_eq_single n, indicator_of_mem hq]
  intro m hm
  exact indicator_of_notMem (fun (h' : q ∈ Ioc (seqTime m ω) (seqTime (m + 1) ω) ×ˢ
    (univ : Set E)) => hm (eq_of_mem_Ioc_of_mem_Ioc (monotone_of_mem_mppIncreasing hω) hq.1 h'.1)) _

/-- **The compensator identity under `Pʸ` for a locally finite factor**:
`Eʸ ∫ H dξ = Eʸ ∑ₙ ∫_{(Tₙ, Tₙ₊₁] × E} yₙ(Yₙ, ·) hₙ(Yₙ, ·) ds ν(dz)` for the stratum integrands
`H = ∑ₙ 1{Tₙ < s ≤ Tₙ₊₁} hₙ(Yₙ, s, z)`. -/
theorem IsMPPLocallyFinite.lintegral_mppCounting_girsanovKernel [StandardBorelSpace E] [Nonempty E]
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    {h : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : ∀ n, Measurable (h n)) :
    ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist seqTime seqMark n ω, q)) q ∂(mppCounting seqTime seqMark ω)
        ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀) =
      ∫⁻ ω, ∑' n, ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
        y n (mppHist seqTime seqMark n ω, q) * h n (mppHist seqTime seqMark n ω, q)
          ∂(ennvolume.prod ν)
        ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀) := by
  have h1 := lintegral_mppCounting_eq_lintegral_girsanov (G := poissonMPPKernel ν z₀) (μ₀ := μ₀)
    hy (hloc.girsanovAdmissible hy z₀)
    (fun n x t ht => hloc.withDensity_markedHazard_lt_top z₀ n x ht)
    (ae_poissonMPPKernel_lt_or_eq_top z₀) hh
  refine h1.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_mem_mppIncreasing_mppLaw_girsanovKernel z₀ hy] with ω hω
  rw [lintegral_tsum_indicator_sum_restrict hω]
  refine tsum_congr fun n => ?_
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _
    (f := fun q => y n (mppHist seqTime seqMark n ω, q))
    (g := fun q => h n (mppHist seqTime seqMark n ω, q)) ((hy n).comp measurable_prodMk_left)
    ((hh n).comp measurable_prodMk_left) (measurableSet_Ioc.prod MeasurableSet.univ),
    poissonMPPKernel_apply, markedHazard_poissonNextKernel]
  exact setLIntegral_poissonHazard_Ioc_prod _ _ _

omit [MeasurableSingletonClass E] in
/-- **The compensator identity under the Poisson law**:
`E ∫ H dξ = E ∑ₙ ∫_{(Tₙ, Tₙ₊₁] × E} hₙ(Yₙ, ·) ds ν(dz)`. -/
theorem lintegral_mppCounting_poissonMPPKernel [StandardBorelSpace E] [Nonempty E] (z₀ : E)
    {h : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : ∀ n, Measurable (h n)) :
    ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist seqTime seqMark n ω, q)) q ∂(mppCounting seqTime seqMark ω)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ∫⁻ ω, ∑' n, ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
        h n (mppHist seqTime seqMark n ω, q) ∂(ennvolume.prod ν)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  have hincP : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∈ mppIncreasing seqTime :=
    ae_mppLaw_lt_or_eq_top (ae_poissonMPPKernel_lt_or_eq_top z₀)
  rw [lintegral_mppCounting_eq_lintegral_mppKernelCompensator_mppLaw
    (ae_poissonMPPKernel_lt_or_eq_top z₀) hh]
  refine lintegral_congr_ae ?_
  filter_upwards [hincP] with ω hω
  rw [mppKernelCompensator, lintegral_tsum_indicator_sum_restrict hω]
  refine tsum_congr fun n => ?_
  rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
  exact setLIntegral_poissonHazard_Ioc_prod _ _ _

end Counting

/-! ### The Hellinger tail -/

section Tail

variable (ν y) in
/-- The indicator that the factor takes a value in `A` while the Hellinger process of the history
is at most `K`. -/
noncomputable def hellingerCount (K : ℝ≥0∞) (A : Set ℝ≥0∞) (n : ℕ)
    (p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) : ℝ≥0∞ :=
  {p | y n p ∈ A ∧ hellingerHist ν y n p.1 p.2.1 ≤ K}.indicator 1 p

theorem measurable_hellingerCount [SFinite ν] (hy : ∀ n, Measurable (y n)) (K : ℝ≥0∞)
    {A : Set ℝ≥0∞} (hA : MeasurableSet A) (n : ℕ) : Measurable (hellingerCount ν y K A n) :=
  measurable_one.indicator ((hy n hA).inter (measurableSet_le ((measurable_hellingerHist hy n).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) measurable_const))

variable (ν y) in
/-- On a history `h` of length `m + 1`, the number of the points `k + 1 ≤ m` counted by
`hellingerCount`. -/
noncomputable def hellingerCountHist (K : ℝ≥0∞) (A : Set ℝ≥0∞) (m : ℕ)
    (h : Fin (m + 1) → ℝ≥0∞ × E) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range m,
    hellingerCount ν y K A k (histTrunc h k, histTrunc h (k + 1) (Fin.last (k + 1)))

theorem measurable_hellingerCountHist [SFinite ν] (hy : ∀ n, Measurable (y n)) (K : ℝ≥0∞)
    {A : Set ℝ≥0∞} (hA : MeasurableSet A) (m : ℕ) :
    Measurable (hellingerCountHist ν y K A m) :=
  Finset.measurable_sum _ fun k _ => (measurable_hellingerCount hy K hA k).comp
    ((measurable_histTrunc m k).prodMk (show Measurable fun h : Fin (m + 1) → ℝ≥0∞ × E =>
      histTrunc h (k + 1) (Fin.last (k + 1)) from measurable_pi_apply _))

theorem hellingerCountHist_mppHist (K : ℝ≥0∞) (A : Set ℝ≥0∞) (m : ℕ) (ω : ℕ → ℝ≥0∞ × E) :
    hellingerCountHist ν y K A m (mppHist seqTime seqMark m ω) =
      ∑ k ∈ Finset.range m, hellingerCount ν y K A k (mppHist seqTime seqMark k ω, ω (k + 1)) := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [histTrunc_mppHist hk'.le, histTrunc_mppHist (show k + 1 ≤ m by omega)]
  rfl

/-- **Counting the marked points**: on the stratum `{Tₘ ≤ t < Tₘ₊₁}`, `t < ∞`, the number of
the points `Tₖ₊₁ ≤ t` counted by `hellingerCount` is at most the integral against the counting
measure of the corresponding stratum integrand. -/
theorem hellingerCountHist_le_lintegral_mppCounting [SFinite ν] (hy : ∀ n, Measurable (y n))
    (K : ℝ≥0∞) {A : Set ℝ≥0∞} (hA : MeasurableSet A) {t : ℝ≥0∞} (ht : t < ⊤) {m : ℕ}
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t) :
    hellingerCountHist ν y K A m (mppHist seqTime seqMark m ω) ≤
      ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
        (fun q => hellingerCount ν y K A n (mppHist seqTime seqMark n ω, q)) q
        ∂(mppCounting seqTime seqMark ω) := by
  have hm := monotone_of_mem_mppIncreasing hω.1
  have hf : Measurable fun q : ℝ≥0∞ × E => ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ
      univ).indicator (fun q => hellingerCount ν y K A n (mppHist seqTime seqMark n ω, q)) q :=
    Measurable.tsum fun n => ((measurable_hellingerCount hy K hA n).comp
      measurable_prodMk_left).indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  rw [hellingerCountHist_mppHist, mppCounting, lintegral_sum_measure]
  refine le_trans (le_of_eq ?_) (sum_le_tsum (Finset.range m))
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hT : seqTime (k + 1) ω < ⊤ :=
    ((hm (show k + 1 ≤ m by omega)).trans (hω.2.1.resolve_left (by omega))).trans_lt ht
  have hlt : seqTime k ω < seqTime (k + 1) ω := (hω.1 k).resolve_right hT.ne
  have hmem : mppNext seqTime seqMark k ω ∈ Iio ⊤ ×ˢ (univ : Set E) := ⟨hT, mem_univ _⟩
  classical
  rw [restrict_dirac' (measurableSet_Iio.prod MeasurableSet.univ), ite_eq_left hmem,
    lintegral_dirac' _ hf, tsum_eq_single k]
  · rw [indicator_of_mem (show mppNext seqTime seqMark k ω ∈
      Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ from ⟨⟨hlt, le_rfl⟩, mem_univ _⟩)]
    rfl
  · intro n hn
    exact indicator_of_notMem (fun (h' : mppNext seqTime seqMark k ω ∈
      Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ (univ : Set E)) => hn (eq_of_mem_Ioc_of_mem_Ioc hm
      (show seqTime (k + 1) ω ∈ Ioc (seqTime k ω) (seqTime (k + 1) ω) from ⟨hlt, le_rfl⟩)
      h'.1)) _

variable (ν y) in
/-- **The Hellinger tail on the set `A`**: the Hellinger integral of the factor restricted to
its values in `A`, before the Hellinger process exceeds `K`,
`∑ₙ ∫_{(Tₙ, Tₙ₊₁] × E} 1{yₙ ∈ A, Hₛ ≤ K} (√yₙ - 1)² ds ν(dz)`. -/
noncomputable def hellingerTail (K : ℝ≥0∞) (A : Set ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) : ℝ≥0∞ :=
  ∑' n, ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
    hellingerCount ν y K A n (mppHist seqTime seqMark n ω, q) *
      ENNReal.ofReal ((√(y n (mppHist seqTime seqMark n ω, q)).toReal - 1) ^ 2)
        ∂(ennvolume.prod ν)

theorem measurable_hellingerTail [SFinite ν] (hy : ∀ n, Measurable (y n)) (K : ℝ≥0∞)
    {A : Set ℝ≥0∞} (hA : MeasurableSet A) : Measurable (hellingerTail ν y K A) :=
  Measurable.tsum fun n => measurable_setLIntegral_Ioc_seqTime (ennvolume.prod ν) n
    ((measurable_hellingerCount hy K hA n).mul
      (((hy n).ennreal_toReal.sqrt.sub_const 1).pow_const 2).ennreal_ofReal)

/-- **The Hellinger tail is at most `K`** on increasing paths without explosion. -/
theorem hellingerTail_le [SFinite ν] {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime)
    (hexpl : ∀ k : ℕ, ∃ n, (k : ℝ≥0∞) < seqTime n ω) (K : ℝ≥0∞) (A : Set ℝ≥0∞) :
    hellingerTail ν y K A ω ≤ K := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have h := setLIntegral_mppPredFactor_eq_sum (y := hellingerStop ν y K) (ennvolume.prod ν)
    (fun x => ENNReal.ofReal ((√x.toReal - 1) ^ 2)) hω N
  have h2 : ∫⁻ p in Ioc (seqTime 0 ω) (seqTime N ω) ×ˢ univ,
      ENNReal.ofReal ((√(mppPredFactor (hellingerStop ν y K) ω p).toReal - 1) ^ 2)
        ∂(ennvolume.prod ν) ≤ mppHellinger ν (hellingerStop ν y K) ω :=
    lintegral_mono_set (prod_mono Ioc_subset_Ioi_self subset_rfl)
  refine le_trans ?_ (h2.trans (mppHellinger_hellingerStop_le (ν := ν) (y := y) hω hexpl K))
  refine le_trans (Finset.sum_le_sum fun n _ => lintegral_mono fun q => ?_) (le_of_eq h.symm)
  simp only [hellingerCount, hellingerStop]
  by_cases hq : y n (mppHist seqTime seqMark n ω, q) ∈ A ∧
      hellingerHist ν y n (mppHist seqTime seqMark n ω) q.1 ≤ K
  · rw [indicator_of_mem hq, Pi.one_apply, one_mul, ite_eq_left hq.2]
  · rw [indicator_of_notMem hq, zero_mul]
    exact zero_le

end Tail

/-! ### Bounds on the Hellinger tail -/

section TailBounds

theorem hellingerCount_le_one (K : ℝ≥0∞) (A : Set ℝ≥0∞) (n : ℕ) (p) :
    hellingerCount ν y K A n p ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le) p |>.trans (by simp)

theorem hellingerCount_mono (K : ℝ≥0∞) {A B : Set ℝ≥0∞} (hAB : A ⊆ B) (n : ℕ) (p) :
    hellingerCount ν y K A n p ≤ hellingerCount ν y K B n p :=
  indicator_le_indicator_of_subset (fun q (hq : q ∈ {p | y n p ∈ A ∧
    hellingerHist ν y n p.1 p.2.1 ≤ K}) => (⟨hAB hq.1, hq.2⟩ : q ∈ {p | y n p ∈ B ∧
      hellingerHist ν y n p.1 p.2.1 ≤ K})) (fun _ => zero_le) p

/-- **The compensator of the large values is bounded by the Hellinger tail**: for `c ≥ 4`,
`∑ₙ ∫ yₙ 1{yₙ > c, H ≤ K} ≤ 4 ∑ₙ ∫ 1{yₙ > c, H ≤ K} (√yₙ - 1)²`. -/
theorem IsMPPLocallyFinite.tsum_setLIntegral_mul_hellingerCount_le [IsFiniteMeasure ν]
    (hloc : IsMPPLocallyFinite ν y) (hy : ∀ n, Measurable (y n)) (K : ℝ≥0∞) {c : ℝ}
    (hc : 4 ≤ c) (ω : ℕ → ℝ≥0∞ × E) :
    ∑' n, ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
        y n (mppHist seqTime seqMark n ω, q) *
          hellingerCount ν y K (Ioi (ENNReal.ofReal c)) n (mppHist seqTime seqMark n ω, q)
        ∂(ennvolume.prod ν) ≤ 4 * hellingerTail ν y K (Ioi (ENNReal.ofReal c)) ω := by
  rw [hellingerTail, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono_ae ?_
  have hsub : Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ (univ : Set E) ⊆
      Ioi (mppHist seqTime seqMark n ω (Fin.last n)).1 ×ˢ univ :=
    prod_mono Ioc_subset_Ioi_self subset_rfl
  have h := ae_restrict_of_ae_restrict_of_subset hsub
    (hloc.ae_ne_top hy n (mppHist seqTime seqMark n ω))
  filter_upwards [h] with q hq
  by_cases hm : (mppHist seqTime seqMark n ω, q) ∈ {p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) |
      y n p ∈ Ioi (ENNReal.ofReal c) ∧ hellingerHist ν y n p.1 p.2.1 ≤ K}
  · simp only [hellingerCount, indicator_of_mem hm, Pi.one_apply, mul_one, one_mul]
    have h1 : ENNReal.ofReal c < y n (mppHist seqTime seqMark n ω, q) := hm.1
    have h2 : c ≤ (y n (mppHist seqTime seqMark n ω, q)).toReal :=
      ((ENNReal.ofReal_le_iff_le_toReal hq).1 h1.le)
    calc y n (mppHist seqTime seqMark n ω, q)
        = ENNReal.ofReal (y n (mppHist seqTime seqMark n ω, q)).toReal :=
          (ENNReal.ofReal_toReal hq).symm
      _ ≤ ENNReal.ofReal (4 * (√(y n (mppHist seqTime seqMark n ω, q)).toReal - 1) ^ 2) :=
          ENNReal.ofReal_le_ofReal (le_four_mul_sqrt_sub_one_sq (by linarith))
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  · simp only [hellingerCount, indicator_of_notMem hm, mul_zero, zero_mul]
    exact le_rfl

/-- **The mass of the small values is bounded by the Hellinger tail**: for `c ≥ 4`,
`∑ₙ ∫ 1{yₙ < c⁻¹, H ≤ K} ≤ 4 ∑ₙ ∫ 1{yₙ < c⁻¹, H ≤ K} (√yₙ - 1)²`. -/
theorem tsum_setLIntegral_hellingerCount_le (K : ℝ≥0∞) {c : ℝ}
    (hc : 4 ≤ c) (ω : ℕ → ℝ≥0∞ × E) :
    ∑' n, ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
        hellingerCount ν y K (Iio (ENNReal.ofReal c⁻¹)) n (mppHist seqTime seqMark n ω, q)
        ∂(ennvolume.prod ν) ≤ 4 * hellingerTail ν y K (Iio (ENNReal.ofReal c⁻¹)) ω := by
  rw [hellingerTail, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun q => ?_
  by_cases hm : (mppHist seqTime seqMark n ω, q) ∈ {p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) |
      y n p ∈ Iio (ENNReal.ofReal c⁻¹) ∧ hellingerHist ν y n p.1 p.2.1 ≤ K}
  · simp only [hellingerCount, indicator_of_mem hm, Pi.one_apply, one_mul]
    have h1 : y n (mppHist seqTime seqMark n ω, q) < ENNReal.ofReal c⁻¹ := hm.1
    have hci : c⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hc
    have h2 : (y n (mppHist seqTime seqMark n ω, q)).toReal ≤ 1 / 4 :=
      (ENNReal.toReal_le_of_le_ofReal (inv_nonneg.2 (by linarith)) h1.le).trans hci
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_four_mul_sqrt_sub_one_sq h2)
  · simp only [hellingerCount, indicator_of_notMem hm]
    exact zero_le

/-- **The Hellinger tail vanishes in the limit.** Let `μ` be a finite measure under which the
paths are increasing and without explosion, and `A j` measurable sets such that, almost surely,
on each stratum almost every value of the factor is eventually outside `A j`. Then
`E_μ[hellingerTail K (A j)] → 0` for `K < ∞`. -/
theorem tendsto_lintegral_hellingerTail [SFinite ν] {μ : Measure (ℕ → ℝ≥0∞ × E)}
    [IsFiniteMeasure μ] (hy : ∀ n, Measurable (y n)) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    {A : ℕ → Set ℝ≥0∞} (hA : ∀ j, MeasurableSet (A j))
    (hinc : ∀ᵐ ω ∂μ, ω ∈ mppIncreasing seqTime)
    (hexpl : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ n, (k : ℝ≥0∞) < seqTime n ω)
    (hlim : ∀ᵐ ω ∂μ, ∀ n, ∀ᵐ q ∂((ennvolume.prod ν).restrict
      (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ)),
        ∀ᶠ j in atTop, y n (mppHist seqTime seqMark n ω, q) ∉ A j) :
    Tendsto (fun j => ∫⁻ ω, hellingerTail ν y K (A j) ω ∂μ) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0) (fun _ => K)
    (fun j => measurable_hellingerTail (ν := ν) hy K (hA j)) (fun j => by
      filter_upwards [hinc, hexpl] with ω h1 h2 using hellingerTail_le h1 h2 K _)
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top hK (measure_ne_top _ _)) ?_
  · simpa using h
  filter_upwards [hinc, hexpl, hlim] with ω h1 h2 h3
  set a : ℕ → ℕ → ℝ≥0∞ := fun j n => ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
    hellingerCount ν y K (A j) n (mppHist seqTime seqMark n ω, q) *
      ENNReal.ofReal ((√(y n (mppHist seqTime seqMark n ω, q)).toReal - 1) ^ 2)
        ∂(ennvolume.prod ν) with ha
  set b : ℕ → ℝ≥0∞ := fun n => ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
    hellingerCount ν y K univ n (mppHist seqTime seqMark n ω, q) *
      ENNReal.ofReal ((√(y n (mppHist seqTime seqMark n ω, q)).toReal - 1) ^ 2)
        ∂(ennvolume.prod ν) with hb
  have hab : ∀ j n, a j n ≤ b n := fun j n => lintegral_mono fun q =>
    mul_le_mul' (hellingerCount_mono K (subset_univ _) n _) le_rfl
  have hbK : ∑' n, b n ≤ K := hellingerTail_le h1 h2 K univ
  have hb_ne : ∀ n, b n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top hK ((le_tsum b n).trans hbK)
  have hlim_n : ∀ n, Tendsto (fun j => a j n) atTop (𝓝 0) := fun n => by
    have hm : ∀ j, Measurable fun q => hellingerCount ν y K (A j) n
        (mppHist seqTime seqMark n ω, q) *
          ENNReal.ofReal ((√(y n (mppHist seqTime seqMark n ω, q)).toReal - 1) ^ 2) := fun j =>
      ((measurable_hellingerCount hy K (hA j) n).comp measurable_prodMk_left).mul
        ((((hy n).comp measurable_prodMk_left).ennreal_toReal.sqrt.sub_const 1).pow_const
          2).ennreal_ofReal
    have h4 := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
      (μ := (ennvolume.prod ν).restrict (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ))
      (fun q => hellingerCount ν y K univ n (mppHist seqTime seqMark n ω, q) *
        ENNReal.ofReal ((√(y n (mppHist seqTime seqMark n ω, q)).toReal - 1) ^ 2)) hm
      (fun j => ae_of_all _ fun q =>
        mul_le_mul' (hellingerCount_mono K (subset_univ _) n _) le_rfl) (hb_ne n) (by
        filter_upwards [h3 n] with q hq
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hq] with j hj
        simp only [hellingerCount]
        rw [indicator_of_notMem (fun (h : (mppHist seqTime seqMark n ω, q) ∈
          {p | y n p ∈ A j ∧ hellingerHist ν y n p.1 p.2.1 ≤ K}) => hj h.1), zero_mul])
    simpa using h4
  have h5 := tendsto_lintegral_of_dominated_convergence (μ := Measure.count) (f := fun _ => 0)
    (F := fun j n => a j n) b (fun j => measurable_of_countable _)
    (fun j => ae_of_all _ fun n => hab j n) (by
      rw [lintegral_count]; exact ne_top_of_le_ne_top hK hbK) (ae_of_all _ fun n => hlim_n n)
  simp only [lintegral_count, tsum_zero] at h5
  exact h5

/-- **The events `D_K = ⋂ₙ {gₙ ≤ K}`**, with `g` an adapted version of the Hellinger process at
the integer times, have probability tending to `1` under a law with increasing paths and an
almost surely finite Hellinger integral. -/
theorem tendsto_measure_compl_iInter_le {μ : Measure (ℕ → ℝ≥0∞ × E)}
    [IsFiniteMeasure μ] {g : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞} (hg : ∀ n, Measurable (g n))
    (hgle : ∀ n : ℕ, ∀ ω ∈ mppIncreasing seqTime, g n ω ≤ mppHellingerAt ν y ω (n : ℝ≥0))
    (hinc : ∀ᵐ ω ∂μ, ω ∈ mppIncreasing seqTime) (hH : IsMPPHellingerFinite ν y μ) :
    Tendsto (fun K : ℕ => μ (⋂ n, {ω | g n ω ≤ (K : ℝ≥0∞)})ᶜ) atTop (𝓝 0) := by
  have hm : ∀ K : ℕ, MeasurableSet (⋂ n, {ω | g n ω ≤ (K : ℝ≥0∞)})ᶜ := fun K =>
    (MeasurableSet.iInter fun n => measurableSet_le (hg n) measurable_const).compl
  have hanti : Antitone fun K : ℕ => (⋂ n, {ω | g n ω ≤ (K : ℝ≥0∞)})ᶜ := fun K K' hKK' =>
    compl_subset_compl.2 (iInter_mono fun n ω (hω : g n ω ≤ (K : ℝ≥0∞)) =>
      (hω.trans (Nat.cast_le.2 hKK') : g n ω ≤ (K' : ℝ≥0∞)))
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun K => (hm K).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ K : ℕ, (⋂ n, {ω | g n ω ≤ (K : ℝ≥0∞)})ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hinc.and hH))
    intro ⟨h1, h2⟩
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt h2.ne
    exact mem_iInter.1 hω K (mem_iInter.2 fun n => ((hgle n ω h1).trans
      (mppHellingerAt_le_mppHellinger ω _)).trans hK.le)
  rw [h0] at h
  exact h

end TailBounds

/-! ### Absolute continuity from the Hellinger condition under `Pʸ` -/

section AbsCont

/-- The indicator `1{H_t > K}` read on the history. -/
theorem measurable_indicator_lt_hellingerHist [SFinite ν] (hy : ∀ n, Measurable (y n))
    (K t : ℝ≥0∞) (n : ℕ) :
    Measurable fun h : Fin (n + 1) → ℝ≥0∞ × E =>
      ({h | K < hellingerHist ν y n h t}.indicator 1 h : ℝ≥0∞) := by
  have hm : Measurable fun h : Fin (n + 1) → ℝ≥0∞ × E => hellingerHist ν y n h t :=
    (measurable_hellingerHist hy n).comp (f := fun h : Fin (n + 1) → ℝ≥0∞ × E => (h, t))
      (by fun_prop)
  have hs : MeasurableSet {h : Fin (n + 1) → ℝ≥0∞ × E | K < hellingerHist ν y n h t} :=
    measurableSet_lt measurable_const hm
  exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hs

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

omit [MeasurableSingletonClass E] [IsProbabilityMeasure μ₀] in
/-- **The pointwise split for uniform integrability.** On the stratum `{Tₘ ≤ t < Tₘ₊₁}`,
`t < ∞`, for `K < ∞`, `c ≥ 4` and `0 < M < ∞`, with `L = L^y_t` and `L' = L^{y'}_t`,
`y' = hellingerClamp ν y K c`:
`1{M ≤ L} L ≤ L 1{H_t > K} + L Nₜ + e^{8K} L'² / M`, where `Nₜ` counts the points `Tₖ ≤ t` with
`φ(Tₖ, Zₖ) > c` and `H_{Tₖ} ≤ K`. -/
theorem IsMPPLocallyFinite.indicator_le_add (hloc : IsMPPLocallyFinite ν y)
    (hy : ∀ n, Measurable (y n)) {K : ℝ≥0∞} (hK : K ≠ ⊤) {c : ℝ} (hc : 4 ≤ c) {t : ℝ≥0∞}
    (ht : t < ⊤) {M : ℝ≥0∞} (hM : M ≠ 0) (hMtop : M ≠ ⊤) {m : ℕ} {ω : ℕ → ℝ≥0∞ × E}
    (hω : ω ∈ mppStratum seqTime m t) :
    {ω | M ≤ poissonPredGirsanovDensityAt ν y t ω}.indicator
        (poissonPredGirsanovDensityAt ν y t) ω ≤
      poissonPredGirsanovDensityAt ν y t ω *
          mppStratumSum t (fun n h => {h | K < hellingerHist ν y n h t}.indicator 1 h) ω +
        poissonPredGirsanovDensityAt ν y t ω *
          mppStratumSum t (hellingerCountHist ν y K (Ioi (ENNReal.ofReal c))) ω +
        ENNReal.ofReal (Real.exp (8 * K.toReal)) / M *
          poissonPredGirsanovDensityAt ν (hellingerClamp ν y K c) t ω ^ 2 := by
  set L := poissonPredGirsanovDensityAt ν y t ω with hLdef
  set L' := poissonPredGirsanovDensityAt ν (hellingerClamp ν y K c) t ω with hL'def
  have hind : {ω | M ≤ poissonPredGirsanovDensityAt ν y t ω}.indicator
      (poissonPredGirsanovDensityAt ν y t) ω ≤ L := indicator_le_self _ _ _
  rw [mppStratumSum_of_mem hω, mppStratumSum_of_mem hω, hellingerCountHist_mppHist]
  have hHt := hellingerHist_mppHist (ν := ν) (y := y) hω.1 hω.2.1 hω.2.2.le
  have hm := monotone_of_mem_mppIncreasing hω.1
  by_cases hH : K < mppHellingerAt ν y ω t
  · rw [indicator_of_mem (show mppHist seqTime seqMark m ω ∈
      {h | K < hellingerHist ν y m h t} by rw [mem_ofPred_eq, hHt]; exact hH), Pi.one_apply,
      mul_one]
    exact hind.trans (le_self_add.trans le_self_add)
  rw [not_lt] at hH
  by_cases hb : ∃ k ∈ Finset.range m,
      hellingerCount ν y K (Ioi (ENNReal.ofReal c)) k (mppHist seqTime seqMark k ω, ω (k + 1)) ≠ 0
  · obtain ⟨k, hk, hne⟩ := hb
    have h1 : hellingerCount ν y K (Ioi (ENNReal.ofReal c)) k
        (mppHist seqTime seqMark k ω, ω (k + 1)) = 1 := by
      unfold hellingerCount at hne ⊢
      by_cases hmem : (mppHist seqTime seqMark k ω, ω (k + 1)) ∈
          {p | y k p ∈ Ioi (ENNReal.ofReal c) ∧ hellingerHist ν y k p.1 p.2.1 ≤ K}
      · rw [indicator_of_mem hmem, Pi.one_apply]
      · exact absurd (indicator_of_notMem hmem _) hne
    have hsum : 1 ≤ ∑ k ∈ Finset.range m, hellingerCount ν y K (Ioi (ENNReal.ofReal c)) k
        (mppHist seqTime seqMark k ω, ω (k + 1)) :=
      h1 ▸ Finset.single_le_sum (f := fun k => hellingerCount ν y K (Ioi (ENNReal.ofReal c)) k
        (mppHist seqTime seqMark k ω, ω (k + 1))) (fun _ _ => zero_le) hk
    calc _ ≤ L := hind
      _ = L * 1 := (mul_one _).symm
      _ ≤ L * _ := mul_le_mul' le_rfl hsum
      _ ≤ _ := le_add_self.trans le_self_add
  · push Not at hb
    have hbig : ∀ k < m, y k (mppHist seqTime seqMark k ω, ω (k + 1)) ≤ ENNReal.ofReal c := by
      intro k hk
      have h0 := hb k (Finset.mem_range.2 hk)
      by_contra hgt
      rw [not_le] at hgt
      have hT : seqTime (k + 1) ω ≤ t :=
        (hm (show k + 1 ≤ m by omega)).trans (hω.2.1.resolve_left (by omega))
      have hH' := hellingerHist_mppHist (ν := ν) (y := y) hω.1 (Or.inr (hm (Nat.le_succ k)))
        le_rfl
      have hmem : (mppHist seqTime seqMark k ω, ω (k + 1)) ∈
          {p | y k p ∈ Ioi (ENNReal.ofReal c) ∧ hellingerHist ν y k p.1 p.2.1 ≤ K} :=
        ⟨hgt, (hH'.trans_le (mppHellingerAt_mono ω hT)).trans hH⟩
      rw [hellingerCount, indicator_of_mem hmem, Pi.one_apply] at h0
      exact one_ne_zero h0
    have hcomp := poissonPredGirsanovDensityAt_le_hellingerClamp hloc hy hK hc ht hω hH hbig
    refine le_trans ?_ le_add_self
    by_cases hML : M ≤ L
    · rw [indicator_of_mem (show ω ∈ {ω | M ≤ poissonPredGirsanovDensityAt ν y t ω} from hML)]
      set a := ENNReal.ofReal (Real.exp (4 * K.toReal)) with ha
      have h8 : ENNReal.ofReal (Real.exp (8 * K.toReal)) = a * a := by
        rw [ha, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf
      have hkey : L * M ≤ (a * L') * (a * L') := mul_le_mul' hcomp (hML.trans hcomp)
      have h2 : L ≤ (a * L') * (a * L') / M :=
        (ENNReal.le_div_iff_mul_le (Or.inl hM) (Or.inl hMtop)).2 hkey
      calc _ ≤ (a * L') * (a * L') / M := h2
        _ = _ := by rw [h8, div_eq_mul_inv, div_eq_mul_inv, sq]; ring
    · rw [indicator_of_notMem (show ω ∉ {ω | M ≤ poissonPredGirsanovDensityAt ν y t ω} from hML)]
      exact zero_le

/-- **Absolute continuity on `𝓕_∞` from the Hellinger condition under `Pʸ`, for an unbounded
factor** (the sufficient half of Jacod 1979, Theorem 8.35(b), with no time atoms). Let `P` be the
Poisson process with finite mark intensity `ν` and `Pʸ` the law with compensator
`φ(t, z) dt ν(dz)`, `φ = mppPredFactor y`, for a locally finite factor `y ≥ 0` with Markov
Girsanov kernels and a non-explosive `Pʸ`. If the Hellinger integral is finite `Pʸ`-almost
surely, then `Pʸ ≪ P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`.

The density martingale `L_t` is shown uniformly integrable: `E_P[L_t 1{L_t ≥ M}]` is split
into the event `{H_t > K}`, whose `Pʸ`-probability is small for large `K`, the event that a point
before `t` has `φ > c` while `H ≤ K`, whose `Pʸ`-probability is at most
`4 Eʸ ∫ 1{φ > c, H ≤ K} (√φ - 1)²` (the compensator of `Pʸ` is `φ dt ν(dz)`), and the rest, on
which `L_t ≤ e^{4K} L^{y'}_t` for the stopped and clamped factor `y'`, bounded in `L²`. -/
theorem IsMPPLocallyFinite.trim_iSup_mppLaw_girsanovKernel_absolutelyContinuous
    [StandardBorelSpace E] [Nonempty E] (hloc : IsMPPLocallyFinite ν y) (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    (hQ : IsMPPHellingerFinite ν y
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀)) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQdef
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  obtain ⟨L, hL, hmart, hiff⟩ := exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff
    (G := poissonMPPKernel ν z₀) (y := y) (μ₀ := μ₀) hy (ae_poissonMPPKernel_lt_or_eq_top z₀)
    hexpl
  refine hiff.1 ?_
  have hLp : ∀ t : ℝ≥0, L t =ᵐ[P] poissonPredGirsanovDensityAt ν y t := fun t => by
    rw [← hloc.mppGirsanovDensityAt_poissonMPPKernel z₀ hy (ENNReal.coe_lt_top (r := t))]
    exact hL t
  have hincP : ∀ᵐ ω ∂P, ω ∈ mppIncreasing seqTime :=
    ae_mppLaw_lt_or_eq_top (ae_poissonMPPKernel_lt_or_eq_top z₀)
  have hincQ := ae_mem_mppIncreasing_mppLaw_girsanovKernel (ν := ν) (μ₀ := μ₀) z₀ hy
  have hexplP : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ n, (k : ℝ≥0∞) < seqTime n ω := ae_all_iff.2 fun k =>
    ae_exists_lt_seqTime_mppLaw_poissonMPPKernel z₀ (ENNReal.natCast_ne_top k)
  have hexplQ : ∀ᵐ ω ∂Q, ∀ k : ℕ, ∃ n, (k : ℝ≥0∞) < seqTime n ω := ae_all_iff.2 fun k => by
    filter_upwards [hexpl k] with ω h
    simpa using h
  have hstrQ := ae_forall_mem_iUnion_mppStratum_girsanovKernel z₀ hy hexpl
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_mppFiltration_eq_mppHellingerAt (ν := ν) hy
  have hgm : ∀ n, Measurable (g n) := fun n => (hg n).mono (𝒢.le _) le_rfl
  have hD := tendsto_measure_compl_iInter_le (μ := Q) hgm hgle hincQ hQ
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun t => ((hmart.stronglyAdapted t).mono (𝒢.le t)).aestronglyMeasurable) fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact ⟨0, fun _ => le_top⟩
  set δ := ε / 3 with hδdef
  have hδ : 0 < δ := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  have hδtop : δ ≠ ⊤ := ENNReal.div_ne_top hεtop (by norm_num)
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_nhds_zero.1 hD δ hδ).exists
  set Kₑ : ℝ≥0∞ := (K : ℝ≥0∞) with hKₑ
  have hKne : Kₑ ≠ ⊤ := ENNReal.natCast_ne_top K
  set A : ℕ → Set ℝ≥0∞ := fun j => Ioi (ENNReal.ofReal ((j : ℝ) + 4)) with hA
  have hlimA : ∀ᵐ ω ∂Q, ∀ n, ∀ᵐ q ∂((ennvolume.prod ν).restrict
      (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ)),
        ∀ᶠ j in atTop, y n (mppHist seqTime seqMark n ω, q) ∉ A j := by
    refine ae_of_all _ fun ω n => ?_
    have hsub : Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ (univ : Set E) ⊆
        Ioi (mppHist seqTime seqMark n ω (Fin.last n)).1 ×ˢ univ :=
      prod_mono Ioc_subset_Ioi_self subset_rfl
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (hloc.ae_ne_top hy n (mppHist seqTime seqMark n ω))] with q hq
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hq
    filter_upwards [eventually_ge_atTop N] with j hj hmem
    have hNle : (N : ℝ≥0∞) ≤ ENNReal.ofReal ((j : ℝ) + 4) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by
        have : (N : ℝ) ≤ j := Nat.cast_le.2 hj
        linarith)
    exact absurd (lt_trans (show ENNReal.ofReal ((j : ℝ) + 4) <
      y n (mppHist seqTime seqMark n ω, q) from hmem) hN) (not_lt.2 hNle)
  have hTail := tendsto_lintegral_hellingerTail (μ := Q) (ν := ν) hy hKne
    (fun j => measurableSet_Ioi) hincQ hexplQ hlimA
  have hTail4 : Tendsto (fun j => 4 * ∫⁻ ω, hellingerTail ν y Kₑ (A j) ω ∂Q) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hTail (Or.inr ENNReal.ofNat_ne_top)
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.1 hTail4 δ hδ).exists
  set c : ℝ := (j : ℝ) + 4 with hcdef
  have hc : 4 ≤ c := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hc1 : 1 ≤ c := by linarith
  set K' := ENNReal.ofReal ((√(ENNReal.ofReal c).toReal + 1) ^ 2) * Kₑ with hK'def
  have hK' : K' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKne
  have hsq : ∀ t : ℝ≥0, ∫⁻ ω, poissonPredGirsanovDensityAt ν (hellingerClamp ν y Kₑ c) t ω ^ 2
      ∂P ≤ ENNReal.ofReal (Real.exp K'.toReal) := fun t =>
    lintegral_poissonPredGirsanovDensityAt_sq_le z₀ (measurable_hellingerClamp hy Kₑ c)
      (ofReal_inv_ne_zero hc1) ENNReal.ofReal_ne_top (ofReal_inv_le_hellingerClamp Kₑ c)
      (hellingerClamp_le_ofReal hc1 Kₑ) hK' (by
        filter_upwards [hincP, hexplP] with ω h1 h2 using
          setLIntegral_hellingerClamp_sub_one_sq_le hy h1 h2 Kₑ hc1) ENNReal.coe_lt_top
  set B' := ENNReal.ofReal (Real.exp (8 * Kₑ.toReal)) with hB'
  set B := B' * ENNReal.ofReal (Real.exp K'.toReal) with hBdef
  have hBtop : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  set M : ℝ≥0 := (B / δ).toNNReal + 1 with hMdef
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by simp [hMdef]
  have hBM : B / M ≤ δ := by
    rw [ENNReal.div_le_iff hM0 ENNReal.coe_ne_top]
    calc B = B / δ * δ := (ENNReal.div_mul_cancel hδ.ne' hδtop).symm
      _ ≤ M * δ := by
          gcongr
          rw [hMdef, ENNReal.coe_add, ENNReal.coe_toNNReal (ENNReal.div_ne_top hBtop hδ.ne')]
          exact le_self_add
      _ = δ * M := mul_comm _ _
  refine ⟨M, fun t => ?_⟩
  set Lp := poissonPredGirsanovDensityAt ν y t with hLpdef
  set L'p := poissonPredGirsanovDensityAt ν (hellingerClamp ν y Kₑ c) t with hL'pdef
  set F₁ := mppStratumSum t (fun n h => {h | Kₑ < hellingerHist ν y n h t}.indicator 1 h)
    with hF₁
  set F₂ := mppStratumSum t (hellingerCountHist ν y Kₑ (Ioi (ENNReal.ofReal c))) with hF₂
  have htt : (t : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have hLpm : Measurable Lp := hloc.measurable_poissonPredGirsanovDensityAt z₀ hy htt
  have hF₁m : Measurable F₁ :=
    measurable_mppStratumSum fun n => measurable_indicator_lt_hellingerHist hy Kₑ t n
  have hF₂m : Measurable F₂ :=
    measurable_mppStratumSum fun n => measurable_hellingerCountHist hy Kₑ measurableSet_Ioi n
  -- the three terms
  have h1 : ∫⁻ ω, Lp ω * F₁ ω ∂P ≤ δ := by
    rw [← hloc.lintegral_mppStratumSum_girsanovKernel z₀ hy htt (hexpl t)
      (fun n => measurable_indicator_lt_hellingerHist hy Kₑ t n)]
    refine le_trans ?_ hK
    rw [← lintegral_indicator_one ((MeasurableSet.iInter fun n =>
      measurableSet_le (hgm n) measurable_const).compl)]
    refine lintegral_mono_ae ?_
    filter_upwards [hincQ, hstrQ, hexpl t] with ω h1 h2 h3
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((mem_iUnion_mppStratum_iff h1 _).2 h3)
    rw [mppStratumSum_of_mem hm]
    by_cases hω : ω ∈ (⋂ n, {ω | g n ω ≤ Kₑ})ᶜ
    · rw [indicator_of_mem hω]
      exact indicator_le_self' (fun _ _ => zero_le) _ |>.trans (by simp)
    · rw [notMem_compl_iff] at hω
      rw [indicator_of_notMem (show mppHist seqTime seqMark m ω ∉
        {h | Kₑ < hellingerHist ν y m h t} from ?_)]
      · exact zero_le
      intro hlt
      rw [mem_ofPred_eq, hellingerHist_mppHist hm.1 hm.2.1 hm.2.2.le] at hlt
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htt.ne
      obtain ⟨m', hm'⟩ := mem_iUnion.1 (h2 n)
      have hgn := mem_iInter.1 hω n
      change g n ω ≤ Kₑ at hgn
      rw [hgeq n m' ω hm'] at hgn
      exact absurd ((mppHellingerAt_mono ω (by simpa using hn.le)).trans hgn) (not_le.2 hlt)
  have h2 : ∫⁻ ω, Lp ω * F₂ ω ∂P ≤ δ := by
    rw [← hloc.lintegral_mppStratumSum_girsanovKernel z₀ hy htt (hexpl t)
      (fun n => measurable_hellingerCountHist hy Kₑ measurableSet_Ioi n)]
    refine le_trans ?_ hj
    calc ∫⁻ ω, F₂ ω ∂Q ≤ ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ
          univ).indicator (fun q => hellingerCount ν y Kₑ (Ioi (ENNReal.ofReal c)) n
            (mppHist seqTime seqMark n ω, q)) q ∂(mppCounting seqTime seqMark ω) ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hincQ, hexpl t] with ω h1 h3
          obtain ⟨m, hm⟩ := mem_iUnion.1 ((mem_iUnion_mppStratum_iff h1 _).2 h3)
          rw [hF₂, mppStratumSum_of_mem hm]
          exact hellingerCountHist_le_lintegral_mppCounting hy Kₑ measurableSet_Ioi htt hm
      _ = ∫⁻ ω, ∑' n, ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
          y n (mppHist seqTime seqMark n ω, q) * hellingerCount ν y Kₑ (Ioi (ENNReal.ofReal c)) n
            (mppHist seqTime seqMark n ω, q) ∂(ennvolume.prod ν) ∂Q :=
          hloc.lintegral_mppCounting_girsanovKernel z₀ hy
            (fun n => measurable_hellingerCount hy Kₑ measurableSet_Ioi n)
      _ ≤ ∫⁻ ω, 4 * hellingerTail ν y Kₑ (Ioi (ENNReal.ofReal c)) ω ∂Q :=
          lintegral_mono fun ω => hloc.tsum_setLIntegral_mul_hellingerCount_le hy Kₑ hc ω
      _ = 4 * ∫⁻ ω, hellingerTail ν y Kₑ (A j) ω ∂Q := by
          rw [lintegral_const_mul _ (measurable_hellingerTail hy Kₑ measurableSet_Ioi)]
  have h3 : B' / M * ∫⁻ ω, L'p ω ^ 2 ∂P ≤ δ := by
    calc B' / M * ∫⁻ ω, L'p ω ^ 2 ∂P ≤ B' / M * ENNReal.ofReal (Real.exp K'.toReal) :=
          mul_le_mul' le_rfl (hsq t)
      _ = B / M := by rw [hBdef, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ δ := hBM
  have hind : AEStronglyMeasurable ({x | M ≤ ‖(L t x).toReal‖₊}.indicator
      fun ω => (L t ω).toReal) P :=
    (((hmart.stronglyAdapted t).mono (𝒢.le t)).aestronglyMeasurable).indicator
      (measurableSet_le measurable_const
        ((hmart.stronglyAdapted t).mono (𝒢.le t)).measurable.nnNorm)
  rw [eLpNorm_one_eq_lintegral_eNorm hind]
  calc ∫⁻ ω, ‖{x | M ≤ ‖(L t x).toReal‖₊}.indicator (fun ω => (L t ω).toReal) ω‖ₑ ∂P
      ≤ ∫⁻ ω, {ω | (M : ℝ≥0∞) ≤ Lp ω}.indicator Lp ω ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hLp t] with ω hω
        have hω' : L t ω = Lp ω := hω
        by_cases hmem : ω ∈ {x | M ≤ ‖(L t x).toReal‖₊}
        · rw [indicator_of_mem hmem, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
          have hle : (M : ℝ≥0∞) ≤ L t ω := by
            have h := ENNReal.coe_le_coe.2 hmem
            rw [← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg] at h
            exact h.trans ENNReal.ofReal_toReal_le
          have hle' : (M : ℝ≥0∞) ≤ Lp ω := hω' ▸ hle
          rw [indicator_of_mem (show ω ∈ {ω | (M : ℝ≥0∞) ≤ Lp ω} from hle'), ← hω']
          exact ENNReal.ofReal_toReal_le
        · rw [indicator_of_notMem hmem, eNorm_zero]
          exact zero_le
    _ ≤ ∫⁻ ω, (Lp ω * F₁ ω + Lp ω * F₂ ω + B' / M * L'p ω ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mem_iUnion_mppStratum_poissonMPPKernel (μ₀ := μ₀) z₀ htt.ne]
          with ω hω
        obtain ⟨m, hm⟩ := mem_iUnion.1 hω
        exact hloc.indicator_le_add hy hKne hc htt hM0 ENNReal.coe_ne_top hm
    _ = ∫⁻ ω, Lp ω * F₁ ω ∂P + ∫⁻ ω, Lp ω * F₂ ω ∂P + B' / M * ∫⁻ ω, L'p ω ^ 2 ∂P := by
        have hm1 : Measurable fun ω => Lp ω * F₁ ω + Lp ω * F₂ ω :=
          (hLpm.mul hF₁m).add (hLpm.mul hF₂m)
        have hm2 : Measurable fun ω => Lp ω * F₁ ω := hLpm.mul hF₁m
        rw [lintegral_add_left hm1, lintegral_add_left hm2, lintegral_const_mul]
        have hm3 : Measurable L'p := by
          rw [hL'pdef,
            ← _root_.ProbabilityTheory.MarkedPointProcess.mppGirsanovDensityAt_poissonMPPKernel
            z₀ (measurable_hellingerClamp hy Kₑ c)
            (ofReal_inv_ne_zero hc1) ENNReal.ofReal_ne_top (ofReal_inv_le_hellingerClamp Kₑ c)
            (hellingerClamp_le_ofReal hc1 Kₑ) htt]
          exact measurable_mppGirsanovDensityAt (measurable_hellingerClamp hy Kₑ c) _
        exact hm3.pow_const 2
    _ ≤ δ + δ + δ := add_le_add (add_le_add h1 h2) h3
    _ = ε := ENNReal.add_thirds ε

end AbsCont

/-! ### Equivalence -/

section Equivalent

omit [MeasurableSpace E] in
/-- If `Pʸ = f · P` on a sub-σ-algebra `m` with `f` `m`-measurable and `P ≪ Pʸ` on `m`, then
`f > 0` `P`-almost surely. -/
theorem ae_pos_of_trim_eq_withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : Measurable[m] f)
    (heq : Q.trim hm = (P.withDensity fun ω => ENNReal.ofReal (f ω)).trim hm)
    (hPQ : P.trim hm ≪ Q.trim hm) : ∀ᵐ ω ∂P, 0 < f ω := by
  have hS : MeasurableSet[m] {ω | f ω ≤ 0} := measurableSet_le hf measurable_const
  have h1 : Q.trim hm {ω | f ω ≤ 0} = 0 := by
    rw [heq, trim_measurableSet_eq hm hS, withDensity_apply _ (hm _ hS)]
    exact (setLIntegral_congr_fun (hm _ hS) fun ω hω => ENNReal.ofReal_eq_zero.2 hω).trans
      lintegral_zero
  have h2 := hPQ h1
  rw [trim_measurableSet_eq hm hS] at h2
  rw [ae_iff]
  simpa only [not_lt] using h2

omit [MeasurableSpace E] in
/-- On increasing paths, the integral of a stratum integrand against the counting measure is at
least the sum of its values at the finite points. -/
theorem tsum_indicator_le_lintegral_mppCounting {mE : MeasurableSpace E} {ω : ℕ → ℝ≥0∞ × E}
    (hω : ω ∈ mppIncreasing seqTime) {h : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}
    (hh : ∀ n, Measurable (h n)) :
    ∑' k, (Iio ⊤ ×ˢ univ).indicator (fun q => h k (mppHist seqTime seqMark k ω, q)) (ω (k + 1)) ≤
      ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist seqTime seqMark n ω, q)) q ∂(mppCounting seqTime seqMark ω) := by
  have hm := monotone_of_mem_mppIncreasing hω
  have hf : Measurable fun q : ℝ≥0∞ × E => ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ
      univ).indicator (fun q => h n (mppHist seqTime seqMark n ω, q)) q :=
    Measurable.tsum fun n => ((hh n).comp measurable_prodMk_left).indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)
  rw [mppCounting, lintegral_sum_measure]
  refine tsum_le_tsum fun k => ?_
  by_cases hmem : ω (k + 1) ∈ Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)
  · have hT : seqTime (k + 1) ω < ⊤ := hmem.1
    have hlt : seqTime k ω < seqTime (k + 1) ω := (hω k).resolve_right hT.ne
    classical
    rw [indicator_of_mem hmem, restrict_dirac' (measurableSet_Iio.prod MeasurableSet.univ),
      ite_eq_left (show mppNext seqTime seqMark k ω ∈ Iio ⊤ ×ˢ (univ : Set E) from hmem),
      lintegral_dirac' _ hf]
    refine le_trans (le_of_eq ?_) (le_tsum _ k)
    rw [indicator_of_mem (show mppNext seqTime seqMark k ω ∈
      Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ from ⟨⟨hlt, le_rfl⟩, mem_univ _⟩)]
    rfl
  · rw [indicator_of_notMem hmem]
    exact zero_le

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

/-- **Absolute continuity of `P` with respect to `Pʸ` on `𝓕_∞`, for an unbounded positive
factor.** Under the hypotheses of
`IsMPPLocallyFinite.trim_iSup_mppLaw_girsanovKernel_absolutelyContinuous`, if moreover `y > 0`,
the Hellinger integral is finite `P`-almost surely and `Pʸ ≪ P` on `𝓕_∞`, then `P ≪ Pʸ` on
`𝓕_∞`.

With `Pʸ = L_∞ · P` on `𝓕_∞`, it suffices that `L_∞ > 0` `P`-almost surely. Off the event
`{H_∞ > K}` and off the event that a point has `φ < c⁻¹` while `H ≤ K`, whose `P`-probability is at
most `4 E_P ∫ 1{φ < c⁻¹, H ≤ K} (√φ - 1)²` (small for large `c` since `φ > 0`), the density
satisfies `L^{y'}_n ≤ e^{4K} L_n` for the stopped and clamped factor `y'`, whose limit is
positive. -/
theorem IsMPPLocallyFinite.trim_iSup_poissonMPPKernel_absolutelyContinuous [StandardBorelSpace E]
    [Nonempty E] (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n)) [∀ n,
    IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω
    ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀), ∃ n, (t : ℝ≥0∞) <
    seqTime n ω) (hpos : ∀ n p, y n p ≠ 0) (hP : IsMPPHellingerFinite ν y (mppLaw
    (poissonMPPKernel ν z₀) μ₀)) (hQP : (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
    (y n)) μ₀).trim (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E))
    measurable_seqMark).le) ≪ (mppLaw (poissonMPPKernel ν z₀) μ₀).trim (iSup_le
    (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) : (mppLaw
    (poissonMPPKernel ν z₀) μ₀).trim (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E))
    measurable_seqMark).le) ≪ (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
    μ₀).trim (iSup_le
      (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hPdef
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQdef
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  have hle := iSup_le 𝒢.le
  obtain ⟨L, hL, hmart, hiff⟩ := exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff (G
    := poissonMPPKernel ν z₀) (y := y) (μ₀ := μ₀) hy (ae_poissonMPPKernel_lt_or_eq_top z₀) hexpl
  have hUI := hiff.2 hQP
  have heq := trim_mppLaw_girsanovKernel_iSup_eq_withDensity_limitProcess hy
    (ae_poissonMPPKernel_lt_or_eq_top z₀) hexpl (fun t => hmart.stronglyAdapted t) hL hUI
  set Lim := (natFiltration 𝒢).limitProcess (fun (n : ℕ) ω => (L n ω).toReal) P with hLim
  have hmartN : Martingale (fun (n : ℕ) ω => (L n ω).toReal) (natFiltration 𝒢) P :=
    ⟨fun n => hmart.stronglyAdapted n, fun {i j} hij =>
      hmart.condExp_ae_eq (i := (i : ℝ≥0)) (j := (j : ℝ≥0)) (Nat.cast_le.2 hij)⟩
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (L n ω).toReal) atTop (𝓝 (Lim ω)) :=
    hmartN.submartingale.ae_tendsto_limitProcess ((iSup_comp_le (fun t => eLpNorm (fun ω => (L t
    ω).toReal) 1 P) _).trans_lt hUI.iSup_eLpNorm_lt)
  have hLimm : Measurable Lim := Filtration.stronglyMeasurable_limit_process'.measurable
  suffices hpos' : ∀ᵐ ω ∂P, 0 < Lim ω by
    rw [heq]
    exact (withDensity_absolutelyContinuous' hLimm.ennreal_ofReal.aemeasurable
      (hpos'.mono fun _ h => (ENNReal.ofReal_pos.2 h).ne')).trim hle
  have hLp : ∀ n : ℕ, L n =ᵐ[P] poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞) := fun n => by
    rw [← hloc.mppGirsanovDensityAt_poissonMPPKernel z₀ hy (ENNReal.coe_lt_top (r := n))]
    exact hL n
  have hLpfin : ∀ n : ℕ, ∀ᵐ ω ∂P, poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞) ω ≠ ⊤ := fun
    n => (ae_lt_top (hloc.measurable_poissonPredGirsanovDensityAt z₀ hy ENNReal.coe_lt_top)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hloc.lintegral_poissonPredGirsanovDensityAt_le_one z₀
    hy ENNReal.coe_lt_top))).mono fun _ h => h.ne
  have hincP : ∀ᵐ ω ∂P, ω ∈ mppIncreasing seqTime :=
    ae_mppLaw_lt_or_eq_top (ae_poissonMPPKernel_lt_or_eq_top z₀)
  have hexplP : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ n, (k : ℝ≥0∞) < seqTime n ω := ae_all_iff.2 fun k =>
    ae_exists_lt_seqTime_mppLaw_poissonMPPKernel z₀ (ENNReal.natCast_ne_top k)
  have hstrP : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_all_iff.2 fun n => ae_mem_iUnion_mppStratum_poissonMPPKernel z₀ ENNReal.coe_ne_top
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_mppFiltration_eq_mppHellingerAt (ν := ν) hy
  have hgm : ∀ n, Measurable (g n) := fun n => (hg n).mono (𝒢.le _) le_rfl
  have hD := tendsto_measure_compl_iInter_le (μ := P) hgm hgle hincP hP
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  rw [zero_add]
  have hδ2 : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_ne_zero.2 hδ.ne')
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_nhds_zero.1 hD _ hδ2).exists
  set Kₑ : ℝ≥0∞ := (K : ℝ≥0∞) with hKₑ
  have hKne : Kₑ ≠ ⊤ := ENNReal.natCast_ne_top K
  set A : ℕ → Set ℝ≥0∞ := fun j => Iio (ENNReal.ofReal ((j : ℝ) + 4)⁻¹) with hA
  have hlimA : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ q ∂((ennvolume.prod ν).restrict (Ioc (seqTime n ω) (seqTime (n +
      1) ω) ×ˢ univ)), ∀ᶠ j in atTop, y n (mppHist seqTime seqMark n ω, q) ∉ A j := by
    refine ae_of_all _ fun ω n => ae_of_all _ fun q => ?_
    set a := y n (mppHist seqTime seqMark n ω, q)
    rcases eq_or_ne a ⊤ with ha | ha
    · exact Eventually.of_forall fun j hj => (lt_top_iff_ne_top.1 (lt_trans hj
        ENNReal.ofReal_lt_top)) ha
    have ha0 : 0 < a.toReal := ENNReal.toReal_pos (hpos n _) ha
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha0
    filter_upwards [eventually_ge_atTop N] with j hj hmem
    have h1 : ((j : ℝ) + 4)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by
        have : (N : ℝ) ≤ j := Nat.cast_le.2 hj
        linarith)
    have h2 : ENNReal.ofReal ((j : ℝ) + 4)⁻¹ ≤ a :=
      (ENNReal.ofReal_le_iff_le_toReal ha).2 (h1.trans hN.le)
    exact absurd hmem (not_lt.2 h2)
  have hTail := tendsto_lintegral_hellingerTail (μ := P) (ν := ν) hy hKne
    (fun j => measurableSet_Iio) hincP hexplP hlimA
  have hTail4 : Tendsto (fun j => 4 * ∫⁻ ω, hellingerTail ν y Kₑ (A j) ω ∂P) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hTail (Or.inr ENNReal.ofNat_ne_top)
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.1 hTail4 _ hδ2).exists
  set c : ℝ := (j : ℝ) + 4 with hcdef
  have hc : 4 ≤ c := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hc1 : 1 ≤ c := by linarith
  -- the stopped and clamped factor
  set y' := hellingerClamp ν y Kₑ c with hy'def
  have hy' : ∀ n, Measurable (y' n) := measurable_hellingerClamp hy Kₑ c
  have _ : ∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y' n)) := fun n =>
    isMarkovKernel_girsanovKernel_hellingerClamp z₀ hy Kₑ hc1 n
  set K' := ENNReal.ofReal ((√(ENNReal.ofReal c).toReal + 1) ^ 2) * Kₑ with hK'def
  have hK' : K' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKne
  have hequiv := trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_lintegral_sq_le
    (μ₀ := μ₀) z₀ hy' (ofReal_inv_ne_zero hc1) ENNReal.ofReal_ne_top
    (ofReal_inv_le_hellingerClamp Kₑ c) (hellingerClamp_le_ofReal hc1 Kₑ) hK' (by
      filter_upwards [hincP, hexplP] with ω h1 h2 using
        setLIntegral_hellingerClamp_sub_one_sq_le hy h1 h2 Kₑ hc1)
  have hexpl' : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
      (y' n)) μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω := fun t =>
    ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred z₀ hy'
      (ofReal_inv_ne_zero hc1) ENNReal.ofReal_ne_top (ofReal_inv_le_hellingerClamp Kₑ c)
      (hellingerClamp_le_ofReal hc1 Kₑ) ENNReal.coe_lt_top
  obtain ⟨L', hL', hmart', hiff'⟩ := exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff
    (G := poissonMPPKernel ν z₀) (y := y') (μ₀ := μ₀) hy' (ae_poissonMPPKernel_lt_or_eq_top z₀)
    hexpl'
  have hUI' := hiff'.2 hequiv.1
  have heq' := trim_mppLaw_girsanovKernel_iSup_eq_withDensity_limitProcess hy'
    (ae_poissonMPPKernel_lt_or_eq_top z₀) hexpl' (fun t => hmart'.stronglyAdapted t) hL' hUI'
  set Lim' := (natFiltration 𝒢).limitProcess (fun (n : ℕ) ω => (L' n ω).toReal) P with hLim'
  have hmartN' : Martingale (fun (n : ℕ) ω => (L' n ω).toReal) (natFiltration 𝒢) P :=
    ⟨fun n => hmart'.stronglyAdapted n, fun {i j} hij =>
      hmart'.condExp_ae_eq (i := (i : ℝ≥0)) (j := (j : ℝ≥0)) (Nat.cast_le.2 hij)⟩
  have hconv' : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (L' n ω).toReal) atTop (𝓝 (Lim' ω)) :=
    hmartN'.submartingale.ae_tendsto_limitProcess ((iSup_comp_le (fun t => eLpNorm (fun ω => (L' t
    ω).toReal) 1 P) _).trans_lt hUI'.iSup_eLpNorm_lt)
  have hLim'm : Measurable[⨆ t, 𝒢 t] Lim' := by
    have h := (Filtration.stronglyMeasurable_limitProcess (𝓕 := natFiltration 𝒢)
      (X := fun (n : ℕ) ω => (L' n ω).toReal) (P := P)).measurable
    rwa [iSup_natFiltration_eq 𝒢] at h
  have hpos'' : ∀ᵐ ω ∂P, 0 < Lim' ω := ae_pos_of_trim_eq_withDensity hle hLim'm heq' hequiv.2
  have hLp' : ∀ n : ℕ, L' n =ᵐ[P] poissonPredGirsanovDensityAt ν y' ((n : ℝ≥0) : ℝ≥0∞) :=
    fun n => by
      rw [← _root_.ProbabilityTheory.MarkedPointProcess.mppGirsanovDensityAt_poissonMPPKernel z₀
        hy' (ofReal_inv_ne_zero hc1) ENNReal.ofReal_ne_top (ofReal_inv_le_hellingerClamp Kₑ c)
        (hellingerClamp_le_ofReal hc1 Kₑ) ENNReal.coe_lt_top]
      exact hL' n
  -- the bad events
  set S : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k => {ω | seqTime (k + 1) ω < ⊤ ∧
    hellingerCount ν y Kₑ (A j) k (mppHist seqTime seqMark k ω, ω (k + 1)) = 1} with hSdef
  have hSm : ∀ k, MeasurableSet (S k) := fun k =>
    (measurableSet_lt (measurable_seqTime (k + 1)) measurable_const).inter
      (measurableSet_eq_fun ((measurable_hellingerCount hy Kₑ measurableSet_Iio k).comp
        ((measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark k).prodMk
          (measurable_pi_apply (k + 1)))) measurable_const)
  have hS : P (⋃ k, S k) ≤ (δ : ℝ≥0∞) / 2 := by
    refine (measure_iUnion_le _).trans ?_
    calc ∑' k, P (S k) = ∫⁻ ω, ∑' k, (S k).indicator 1 ω ∂P := by
          rw [lintegral_tsum fun k => (measurable_one.indicator (hSm k)).aemeasurable]
          exact tsum_congr fun k => (lintegral_indicator_one (hSm k)).symm
      _ ≤ ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
          (fun q => hellingerCount ν y Kₑ (A j) n (mppHist seqTime seqMark n ω, q)) q
            ∂(mppCounting seqTime seqMark ω) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hincP] with ω hω
          refine le_trans (tsum_le_tsum fun k => ?_) (tsum_indicator_le_lintegral_mppCounting hω
              (fun n => measurable_hellingerCount hy Kₑ measurableSet_Iio n))
          by_cases hk : ω ∈ S k
          · rw [indicator_of_mem hk, indicator_of_mem (show ω (k + 1) ∈ Iio (⊤ : ℝ≥0∞) ×ˢ
              (univ : Set E) from ⟨hk.1, mem_univ _⟩), Pi.one_apply, hk.2]
          · rw [indicator_of_notMem hk]
            exact zero_le
      _ = ∫⁻ ω, ∑' n, ∫⁻ q in Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ,
          hellingerCount ν y Kₑ (A j) n (mppHist seqTime seqMark n ω, q) ∂(ennvolume.prod ν) ∂P :=
          lintegral_mppCounting_poissonMPPKernel z₀
            (fun n => measurable_hellingerCount hy Kₑ measurableSet_Iio n)
      _ ≤ ∫⁻ ω, 4 * hellingerTail ν y Kₑ (A j) ω ∂P :=
          lintegral_mono fun ω => tsum_setLIntegral_hellingerCount_le Kₑ hc ω
      _ = 4 * ∫⁻ ω, hellingerTail ν y Kₑ (A j) ω ∂P := by
          rw [lintegral_const_mul _ (measurable_hellingerTail hy Kₑ measurableSet_Iio)]
      _ ≤ _ := hj
  -- the main inclusion
  have hsub : {ω | ¬ 0 < Lim ω} ≤ᵐ[P]
      ((⋂ n, {ω | g n ω ≤ Kₑ})ᶜ ∪ ⋃ k, S k : Set (ℕ → ℝ≥0∞ × E)) := by
    filter_upwards [hincP, hstrP, hconv, hconv', hpos'', ae_all_iff.2 hLp, ae_all_iff.2 hLp',
      ae_all_iff.2 hLpfin] with ω h1 h2 h3 h4 h5 h6 h7 h8 hω
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_iUnion, not_exists] at hcon
    obtain ⟨hDK, hnS⟩ := hcon
    have hineq : ∀ n : ℕ, (L' n ω).toReal ≤ Real.exp (4 * Kₑ.toReal) * (L n ω).toReal := by
      intro n
      obtain ⟨m, hm⟩ := mem_iUnion.1 (h2 n)
      have hHn : mppHellingerAt ν y ω ((n : ℝ≥0) : ℝ≥0∞) ≤ Kₑ := by
        have := mem_iInter.1 hDK n
        change g n ω ≤ Kₑ at this
        rwa [hgeq n m ω hm] at this
      have hmono := monotone_of_mem_mppIncreasing hm.1
      have hsmall : ∀ k < m, ENNReal.ofReal c⁻¹ ≤ y k (mppHist seqTime seqMark k ω, ω (k + 1)) := by
        intro k hk
        have hT : seqTime (k + 1) ω ≤ ((n : ℝ≥0) : ℝ≥0∞) :=
          (hmono (show k + 1 ≤ m by omega)).trans (hm.2.1.resolve_left (by omega))
        have hH' := hellingerHist_mppHist (ν := ν) (y := y) hm.1 (Or.inr (hmono (Nat.le_succ k)))
          le_rfl
        by_contra hlt
        rw [not_le] at hlt
        refine hnS k ⟨hT.trans_lt ENNReal.coe_lt_top, ?_⟩
        have hmem : (mppHist seqTime seqMark k ω, ω (k + 1)) ∈ {p | y k p ∈ A j ∧ hellingerHist ν
          y k p.1 p.2.1 ≤ Kₑ} := ⟨hlt, (hH'.trans_le (mppHellingerAt_mono ω hT)).trans hHn⟩
        rw [hellingerCount, indicator_of_mem hmem, Pi.one_apply]
      have hcomp := hellingerClamp_le_poissonPredGirsanovDensityAt hloc hy hKne hc
        ENNReal.coe_lt_top hm hHn hsmall
      rw [h6 n, h7 n]
      calc (poissonPredGirsanovDensityAt ν y' ((n : ℝ≥0) : ℝ≥0∞) ω).toReal ≤ (ENNReal.ofReal
          (Real.exp (4 * Kₑ.toReal)) * poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞)
          ω).toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h8 n)) hcomp
        _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hlim := le_of_tendsto_of_tendsto' h4 (h3.const_mul (Real.exp (4 * Kₑ.toReal))) hineq
    exact hω (pos_of_mul_pos_right (h5.trans_le hlim) (Real.exp_pos _).le)
  calc P {ω | ¬ 0 < Lim ω} ≤ P ((⋂ n, {ω | g n ω ≤ Kₑ})ᶜ ∪ ⋃ k, S k) := measure_mono_ae hsub
    _ ≤ P (⋂ n, {ω | g n ω ≤ Kₑ})ᶜ + P (⋃ k, S k) := measure_union_le _ _
    _ ≤ (δ : ℝ≥0∞) / 2 + (δ : ℝ≥0∞) / 2 := add_le_add hK hS
    _ = δ := ENNReal.add_halves _

/-- **Hellinger characterization of `Pʸ ≪ P` for an unbounded factor** (Jacod 1979, Theorem 8.35(b)
with no time atoms). Let `P` be the Poisson process with finite mark intensity `ν` and `Pʸ` the law
given by Markov Girsanov kernels, with the same initial law as `P`. Suppose the factor `y ≥ 0` is
locally integrable after every finite history and `Pʸ` does not explode. Then `Pʸ ≪ P` on `𝓕_∞`
iff the Hellinger integral of `φ = mppPredFactor y`,
`∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)` is finite `Pʸ`-almost surely. -/
theorem IsMPPLocallyFinite.girsanovKernel_poissonMPPKernel_absolutelyContinuous_iff
    [StandardBorelSpace E] [Nonempty E] (hloc : IsMPPLocallyFinite ν y) (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ↔
    IsMPPHellingerFinite ν y (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀) :=
  ⟨hloc.isMPPHellingerFinite_girsanovKernel_of_absolutelyContinuous z₀ hy hexpl,
    hloc.trim_iSup_mppLaw_girsanovKernel_absolutelyContinuous z₀ hy hexpl⟩

/-- **Hellinger characterization of Poisson equivalence for an unbounded positive factor**: the
version of `girsanovKernel_poissonMPPKernel_equivalent_iff` without `ε ≤ y ≤ C`. Let `P` be the
Poisson process with finite mark intensity `ν` and `Pʸ` the law with compensator
`φ(t, z) dt ν(dz)`, `φ = mppPredFactor y`, for a locally finite factor `y > 0` with Markov
Girsanov kernels and a non-explosive `Pʸ`. Then `Pʸ` and `P` are equivalent on `𝓕_∞` iff the
Hellinger integral is finite `P`-almost surely and `Pʸ`-almost surely. The positivity `y > 0`
cannot be dropped: a factor vanishing on `(0, 1] × E` has a finite Hellinger integral, while `P`
charges `{T₁ ≤ 1}` and `Pʸ` does not. -/
theorem IsMPPLocallyFinite.girsanovKernel_poissonMPPKernel_equivalent_iff
    [StandardBorelSpace E] [Nonempty E] (hloc : IsMPPLocallyFinite ν y) (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) (hpos : ∀ n p, y n p ≠ 0) :
    ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) ↔
    IsMPPHellingerFinite ν y (mppLaw (poissonMPPKernel ν z₀) μ₀) ∧
      IsMPPHellingerFinite ν y (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
        μ₀) := by
  refine ⟨fun ⟨hQP, hPQ⟩ => ⟨hloc.isMPPHellingerFinite_poissonMPPKernel_of_absolutelyContinuous
    z₀ hy hexpl hPQ, hloc.isMPPHellingerFinite_girsanovKernel_of_absolutelyContinuous z₀ hy hexpl
      hQP⟩, fun ⟨hP, hQ⟩ => ?_⟩
  have hQP := hloc.trim_iSup_mppLaw_girsanovKernel_absolutelyContinuous z₀ hy hexpl hQ
  exact ⟨hQP, hloc.trim_iSup_poissonMPPKernel_absolutelyContinuous z₀ hy hexpl hpos hP hQP⟩

end Equivalent

/-! ### Finite horizon and the integrable case -/

section Corollaries

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

omit [IsFiniteMeasure ν] [MeasurableSingletonClass E] [IsProbabilityMeasure μ₀] in
/-- For a positive factor, the explicit density is positive on the strata. -/
theorem poissonPredGirsanovDensityAt_ne_zero (hpos : ∀ n p, y n p ≠ 0) {t : ℝ≥0∞} {m : ℕ}
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t) :
    poissonPredGirsanovDensityAt ν y t ω ≠ 0 := by
  rw [poissonPredGirsanovDensityAt_of_mem hω]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hpos k _)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- **Equivalence on `𝓕_t` for a finite horizon.** For a locally finite factor `y > 0` with
Markov Girsanov kernels and `Pʸ` non-explosive before `t < ∞`, `P ≪ Pʸ` on `𝓕_t`; with
`trim_mppLaw_girsanovKernel_absolutelyContinuous`, `Pʸ` and `P` are equivalent on `𝓕_t`. No
Hellinger condition is needed at a finite horizon. -/
theorem IsMPPLocallyFinite.trim_poissonMPPKernel_absolutelyContinuous_of_pos
    (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hpos : ∀ n p, y n p ≠ 0) {t : ℝ≥0∞} (ht : t < ⊤)
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∃ n, t < seqTime n ω) :
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) := by
  refine Measure.AbsolutelyContinuous.mk fun F hF h0 => ?_
  rw [trim_measurableSet_eq _ hF] at h0 ⊢
  rw [hloc.mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀ hy ht hexpl hF,
    lintegral_eq_zero_iff (hloc.measurable_poissonPredGirsanovDensityAt z₀ hy ht)] at h0
  have hF' := (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t F hF
  have h1 := (ae_restrict_iff' hF').1 h0
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 ((ae_mem_iUnion_mppStratum_poissonMPPKernel
    (μ₀ := μ₀) z₀ ht.ne).and h1))
  intro ⟨h2, h3⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 h2
  exact poissonPredGirsanovDensityAt_ne_zero hpos hm (h3 hω)

/-- `(√x - 1)² ≤ |x - 1|` for `x ≥ 0`. -/
theorem sqrt_sub_one_sq_le_abs_sub_one {x : ℝ} (hx : 0 ≤ x) : (√x - 1) ^ 2 ≤ |x - 1| := by
  have hs := Real.sq_sqrt hx
  have h0 := Real.sqrt_nonneg x
  rcases le_total 1 x with h | h
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [Real.one_le_sqrt.2 h]
  · rw [abs_of_nonpos (by linarith)]
    nlinarith [Real.sqrt_le_one.2 h]

/-- **Equivalence for an integrable factor**, with the integrability under both laws. For a locally
finite factor `y > 0` with Markov Girsanov kernels and a non-explosive `Pʸ`, if
`∫_{(T₀, ∞] × E} |φ - 1| ds ν(dz) < ∞` almost surely under `P` and under `Pʸ`, then `Pʸ` and `P` are
equivalent on `𝓕_∞`. -/
theorem IsMPPLocallyFinite.girsanovKernel_poissonMPPKernel_equivalent_of_lintegral_abs
    [StandardBorelSpace E] [Nonempty E] (hloc : IsMPPLocallyFinite ν y) (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) (hpos : ∀ n p, y n p ≠ 0)
    (hP : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
      ENNReal.ofReal |(mppPredFactor y ω q).toReal - 1| ∂(ennvolume.prod ν) ≠ ⊤)
    (hQ : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
        ENNReal.ofReal |(mppPredFactor y ω q).toReal - 1| ∂(ennvolume.prod ν) ≠ ⊤) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  have hle : ∀ ω : ℕ → ℝ≥0∞ × E, mppHellinger ν y ω ≤ ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
      ENNReal.ofReal |(mppPredFactor y ω q).toReal - 1| ∂(ennvolume.prod ν) := fun ω =>
    lintegral_mono fun q => ENNReal.ofReal_le_ofReal
      (sqrt_sub_one_sq_le_abs_sub_one ENNReal.toReal_nonneg)
  refine (hloc.girsanovKernel_poissonMPPKernel_equivalent_iff z₀ hy hexpl hpos).2 ⟨?_, ?_⟩
  · filter_upwards [hP] with ω h using (hle ω).trans_lt (lt_top_iff_ne_top.2 h)
  · filter_upwards [hQ] with ω h using (hle ω).trans_lt (lt_top_iff_ne_top.2 h)

end Corollaries

end ProbabilityTheory.MarkedPointProcess
