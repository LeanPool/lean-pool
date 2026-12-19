/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.KLDivergenceIncreasingLimit
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovPoissonFiltration
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationLimit
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovMarkChange

/-!
# Relative entropy of the Girsanov–Poisson law on `𝓕_∞` with a random predictable factor

Let `P = mppLaw (poissonMPPKernel ν z₀) μ₀` be the Poisson process with finite mark intensity `ν`
on the canonical space `ℕ → [0, ∞] × E`, and `Pʸ` the law with compensator `φ(t, z) dt ν(dz)`,
where `φ = mppPredFactor y` is a random predictable factor with `ε ≤ φ ≤ C`, `0 < ε`, `C < ∞`.
`MarkedPointProcessGirsanovPoissonFiltration` computes the relative entropy on `σ(Yₙ)`,
`Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`:
`H(Pʸ|σ(Yₙ) | P|σ(Yₙ)) = Eʸ[∫_{(T₀, Tₙ] × E} (φ log φ - φ + 1) ds ν(dz)]`.

The σ-algebras `σ(Yₙ)` increase and generate the σ-algebra of the canonical space, which is
`𝓕_∞` (`iSup_comap_mppHist_seqTime_seqMark`), and the relative entropy is the limit of the
relative entropies on `σ(Yₙ)` (`tendsto_klDiv_map_of_iSup_comap_eq`). On the right, monotone
convergence and the non-explosion of `Pʸ` (`Tₙ → ∞`, `Pʸ`-a.s.) replace `(T₀, Tₙ]` by
`(T₀, ∞)`. This gives the relative entropy on `𝓕_∞` for a random predictable factor:

`H(Pʸ | P) = Eʸ[∫_{(T₀, ∞) × E} (φ log φ - φ + 1) ds ν(dz)]`,

both sides in `[0, ∞]`, with no finiteness assumption.

## Main results

* `iSup_comap_mppHist_seqTime_seqMark`: the histories `Yₙ` generate the σ-algebra of the
  canonical space.
* `tendsto_setLIntegral_Ioc_seqTime`: for non-exploding increasing points,
  `∫_{(T₀, Tₙ] × E} F → ∫_{(T₀, ∞] × E} F` against `ds ν(dz)`.
* `klDiv_mppLaw_girsanovKernel_poissonMPPKernel`: **the relative entropy on `𝓕_∞` with a random
  predictable factor**, `H(Pʸ | P) = Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]`.
* `integral_sub_toReal_lintegral_klFun_le_log_integral_exp`: the Donsker–Varadhan bound
  `E_{Pʸ}[f] - H(Pʸ | P) ≤ log E_P[e^f]` with this value of the entropy.
* `klDiv_map_markChangePath_mppLaw_poissonMPPKernel`: **the relative entropy of a change of
  marks**: for a Girsanov change of marks `Γ_φ` with a random predictable factor
  (`IsMPPGirsanovMarkChange`), `H(Γ_φ#P | P) = E_P[∫_{(T₀, ∞] × E} m(φ† - 1) ds ν(dz)]`.
* `integral_comp_markChangePath_sub_le_log_integral_exp`: **the Donsker–Varadhan inequality**
  for a change of marks with a random predictable factor,
  `E_P[f(Γ_φ)] - E_P[∫_{(T₀, ∞] × E} m(φ† - 1) ds ν(dz)] ≤ log E_P[e^f]`.

Not done here: the same identity on `𝓕_t` for a fixed `t < ∞`. The equality case (the supremum
over random predictable factors), which needs the approximation of an arbitrary density by
Girsanov densities with bounded factors, is `MarkedPointProcessEntropyVariational`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, I*, Comm. Pure Appl. Math. 28 (1975), 1–47,
  doi:10.1002/cpa.3160280102 (the variational formula behind
  `tendsto_klDiv_map_of_iSup_comap_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E]

/-- The histories `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}` of the canonical space generate its σ-algebra. -/
theorem iSup_comap_mppHist_seqTime_seqMark :
    ⨆ n, MeasurableSpace.comap (mppHist (seqTime (E := E)) seqMark n) inferInstance =
      (inferInstance : MeasurableSpace (ℕ → ℝ≥0∞ × E)) := by
  refine le_antisymm (iSup_le fun n =>
    (measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n).comap_le) ?_
  refine iSup_le fun k => le_trans ?_ (le_iSup _ k)
  have : (fun ω : ℕ → ℝ≥0∞ × E => ω k) =
      (fun x : Fin (k + 1) → ℝ≥0∞ × E => x (Fin.last k)) ∘ mppHist seqTime seqMark k := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-- **Integrals over the strata up to `Tₙ`.** If the points `Tₙ` increase and pass every finite
time, then `∫_{(T₀, Tₙ] × E} F ds ν(dz) → ∫_{(T₀, ∞] × E} F ds ν(dz)`. -/
theorem tendsto_setLIntegral_Ioc_seqTime (ν : Measure E) [SFinite ν] {F : ℝ≥0∞ × E → ℝ≥0∞}
    (hF : Measurable F) {T : ℕ → ℝ≥0∞} (hT : Monotone T) (hexp : ∀ m : ℕ, ∃ n, (m : ℝ≥0∞) < T n) :
    Tendsto (fun n => ∫⁻ p in Ioc (T 0) (T n) ×ˢ univ, F p ∂(ennvolume.prod ν)) atTop
      (𝓝 (∫⁻ p in Ioi (T 0) ×ˢ univ, F p ∂(ennvolume.prod ν))) := by
  simp_rw [← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    ← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
  have hnull : (ennvolume.prod ν) ({⊤} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, ennvolume_singleton, zero_mul]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hF.indicator (measurableSet_Ioc.prod MeasurableSet.univ)).aemeasurable)
    (ae_of_all _ fun p m n hmn => indicator_le_indicator_of_subset
      (prod_mono (Ioc_subset_Ioc_right (hT hmn)) subset_rfl) (fun _ => bot_le) p) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp
  by_cases h0 : T 0 < p.1
  · have hptop : p.1 ≠ ⊤ := fun h => hp (mk_mem_prod h (mem_univ _))
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hptop
    obtain ⟨n, hn⟩ := hexp m
    rw [indicator_of_mem (⟨h0, mem_univ _⟩ : p ∈ Ioi (T 0) ×ˢ univ)]
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
    have hpk : p ∈ Ioc (T 0) (T k) ×ˢ univ := ⟨⟨h0, (hm.trans hn).le.trans (hT hk)⟩, mem_univ _⟩
    exact (indicator_of_mem hpk F).symm
  · rw [indicator_of_notMem (fun (h : p ∈ Ioi (T 0) ×ˢ univ) => h0 h.1)]
    refine tendsto_const_nhds.congr fun k => ?_
    rw [indicator_of_notMem (fun (h : p ∈ Ioc (T 0) (T k) ×ˢ univ) => h0 h.1.1)]

variable {ν : Measure E} {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- **Relative entropy of the Girsanov–Poisson law on `𝓕_∞` with a random predictable factor**
(on the whole canonical space). For the Poisson process with finite mark
intensity `ν` and a predictable factor `ε ≤ yₙ ≤ C` (`0 < ε`, `C < ∞`),
`H(Pʸ | P) = Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]` in `[0, ∞]`, where
`φ = mppPredFactor y` is the predictable factor process. -/
theorem klDiv_mppLaw_girsanovKernel_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) {ε C : ℝ≥0}
    (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
        ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
    InformationTheory.klDiv (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀)
        (mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
          ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
            ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ := by
  have hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀ :=
    fun n x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
      ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n) (hadm n)
  set Py := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hPy
  have hF : Measurable fun u : ℝ≥0∞ => ENNReal.ofReal (InformationTheory.klFun u.toReal) :=
    ENNReal.measurable_ofReal.comp
      (InformationTheory.continuous_klFun.measurable.comp ENNReal.measurable_toReal)
  have hlim := tendsto_klDiv_map_of_iSup_comap_eq
    (Y := fun n => mppHist (seqTime (E := E)) seqMark n)
    (fun n => measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n)
    (fun _ _ hmn => comap_mppHist_le_comap_mppHist hmn) iSup_comap_mppHist_seqTime_seqMark
    Py (mppLaw (poissonMPPKernel ν z₀) μ₀)
  simp only [hPy, klDiv_map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel z₀ hy hε hyε hyC]
    at hlim
  refine tendsto_nhds_unique hlim ?_
  have hinc : ∀ᵐ ω ∂Py, ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous _ (hy n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)
  have hexp : ∀ᵐ ω ∂Py, ∀ m : ℕ, ∃ n, (m : ℝ≥0∞) < seqTime n ω :=
    ae_all_iff.2 fun m => ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred z₀ hy
      (ENNReal.coe_ne_zero.2 hε) ENNReal.coe_ne_top hyε hyC (ENNReal.natCast_lt_top m)
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
  · refine (Finset.measurable_sum (Finset.range n) fun k _ =>
      measurable_setLIntegral_Ioc_seqTime (ennvolume.prod ν) k (hF.comp (hy k))).aemeasurable.congr
      ?_
    filter_upwards [hinc] with ω hω
    exact (setLIntegral_mppPredFactor_eq_sum _ (fun u => ENNReal.ofReal
      (InformationTheory.klFun u.toReal)) hω n).symm
  · filter_upwards [hinc] with ω hω m n hmn
    exact lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right
      (monotone_of_mem_mppIncreasing hω hmn)) subset_rfl)
  · filter_upwards [hinc, hexp] with ω hω hωe
    exact tendsto_setLIntegral_Ioc_seqTime ν (hF.comp (measurable_mppPredFactor hy ω))
      (monotone_of_mem_mppIncreasing hω) hωe

/-- The entropy integrand `ω ↦ ∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)` is a.e. measurable for
the Girsanov–Poisson law: it is the a.e. limit of the integrals over `(T₀, Tₙ] × E`. -/
theorem aemeasurable_setLIntegral_Ioi_klFun_mppPredFactor [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) {ε C : ℝ≥0}
    (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
        ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
    AEMeasurable (fun ω => ∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
        ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
          ∂(ennvolume.prod ν))
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀) := by
  have hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀ :=
    fun n x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
      ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n) (hadm n)
  have hF : Measurable fun u : ℝ≥0∞ => ENNReal.ofReal (InformationTheory.klFun u.toReal) :=
    ENNReal.measurable_ofReal.comp
      (InformationTheory.continuous_klFun.measurable.comp ENNReal.measurable_toReal)
  have hinc : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous _ (hy n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)
  have hexp : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∀ m : ℕ, ∃ n, (m : ℝ≥0∞) < seqTime n ω :=
    ae_all_iff.2 fun m => ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred z₀ hy
      (ENNReal.coe_ne_zero.2 hε) ENNReal.coe_ne_top hyε hyC (ENNReal.natCast_lt_top m)
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n ω =>
    ∫⁻ p in Ioc (seqTime 0 ω) (seqTime n ω) ×ˢ univ,
      ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal) ∂(ennvolume.prod ν))
    (fun n => ?_) ?_
  · refine (Finset.measurable_sum (Finset.range n) fun k _ =>
      measurable_setLIntegral_Ioc_seqTime (ennvolume.prod ν) k (hF.comp (hy k))).aemeasurable.congr
      ?_
    filter_upwards [hinc] with ω hω
    exact (setLIntegral_mppPredFactor_eq_sum _ (fun u => ENNReal.ofReal
      (InformationTheory.klFun u.toReal)) hω n).symm
  · filter_upwards [hinc, hexp] with ω hω hωe
    exact tendsto_setLIntegral_Ioc_seqTime ν (hF.comp (measurable_mppPredFactor hy ω))
      (monotone_of_mem_mppIncreasing hω) hωe

/-- **Variational upper bound with a random predictable factor** (Donsker–Varadhan inequality,
Girsanov-law form). For a bounded measurable `f` on the canonical space and a random
predictable factor `ε ≤ φ ≤ C` with finite entropy,
`E_{Pʸ}[f] - Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)] ≤ log E_P[e^f]`. -/
theorem integral_sub_toReal_lintegral_klFun_le_log_integral_exp [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) {ε C : ℝ≥0}
    (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {f : (ℕ → ℝ≥0∞ × E) → ℝ}
    (hf : Measurable f) {B : ℝ} (hfB : ∀ ω, |f ω| ≤ B) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
        ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
    (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
          ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
            ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀) ≠ ⊤ →
    ∫ ω, f ω ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ -
        (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
          ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
            ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).toReal ≤
      Real.log (∫ ω, Real.exp (f ω) ∂mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  intro hH
  have hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀ :=
    fun n x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
      ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n) (hadm n)
  have h1 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀)
    (ν := mppLaw (poissonMPPKernel ν z₀) μ₀)
    (integrable_of_abs_le hf.aestronglyMeasurable hfB)
    (integrable_of_abs_le (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable
      fun ω => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω)))
  rw [klDiv_mppLaw_girsanovKernel_poissonMPPKernel z₀ hy hε hyε hyC] at h1
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hH).1 h1
  linarith

/-! ### Changes of marks: the relative entropy and the variational bound -/

variable {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}
  {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

omit [MeasurableSpace E] in
/-- Bounds on the dual factor: `c ≤ φ ≤ C` gives `C⁻¹ ≤ φ† ≤ c⁻¹`. -/
theorem mppGirsanovDagger_mem_Icc {c C : ℝ≥0} (hc : c ≠ 0) (hC : C ≠ 0)
    (hφc : ∀ n x, (c : ℝ≥0∞) ≤ φ n x) (hφC : ∀ n x, φ n x ≤ C) (n : ℕ)
    (x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) :
    ((C⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ mppGirsanovDagger φ ginv n x ∧
      mppGirsanovDagger φ ginv n x ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_inv hC, ENNReal.coe_inv hc, mppGirsanovDagger]
  exact ⟨ENNReal.inv_le_inv.2 (hφC _ _), ENNReal.inv_le_inv.2 (hφc _ _)⟩

/-- **Relative entropy on `𝓕_∞` of a Girsanov change of marks with a random predictable
factor.** Let `P` be the Poisson process with finite mark intensity `ν`, `γ_φ` a
Girsanov change of marks (`IsMPPGirsanovMarkChange`) for a random predictable factor
`c ≤ φ ≤ C`, `0 < c`, with a measurable left inverse and keeping the mark `z₀` at `t = ∞`, and
`Γ_φ` the changed process. Then
`H(Γ_φ#P | P) = E_P[∫_{(T₀, ∞] × E} m(φ†(s, z) - 1) ds ν(dz)]`, with `m(x - 1) = klFun x` and
`φ†(ω, s, z) = 1 / φ(ω, s, γ*(s, z))`, the predictable factor of `φ†` along the changed path
(`mppPredFactor_mppGirsanovDagger_markChangePath`). -/
theorem klDiv_map_markChangePath_mppLaw_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (h : IsMPPGirsanovMarkChange ν φ g)
    (hφ : ∀ n, Measurable (φ n)) {c C : ℝ≥0} (hc : c ≠ 0) (hφc : ∀ n x, (c : ℝ≥0∞) ≤ φ n x)
    (hφC : ∀ n x, φ n x ≤ C) (hg : ∀ n, Measurable (g n)) (hginv : ∀ n, Measurable (ginv n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] :
    InformationTheory.klDiv ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g))
        (mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ, ENNReal.ofReal (InformationTheory.klFun
          (mppPredFactor (mppGirsanovDagger φ ginv) (markChangePath g ω) p).toReal)
            ∂(ennvolume.prod ν))
        ∂mppLaw (poissonMPPKernel ν z₀) μ₀ := by
  have hC : C ≠ 0 := by
    intro h0
    have := (hφc 0 (fun _ => (0, z₀), (0, z₀))).trans (hφC 0 (fun _ => (0, z₀), (0, z₀)))
    rw [h0, ENNReal.coe_zero, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at this
    exact hc this
  have hφ0 : ∀ n x, φ n x ≠ 0 := fun n x =>
    (lt_of_lt_of_le (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)) (hφc n x)).ne'
  have hφt : ∀ n x, φ n x ≠ ⊤ := fun n x => ne_top_of_le_ne_top ENNReal.coe_ne_top (hφC n x)
  have hd := mppGirsanovDagger_mem_Icc (ginv := ginv) hc hC hφc hφC
  have hdm := measurable_mppGirsanovDagger hφ hginv
  have hmap := h.map_markChangePath_mppLaw_poissonMPPKernel z₀ hφ hφ0 hφt hg hginv hleft hgtop
    (μ₀ := μ₀)
  have hkl := klDiv_mppLaw_girsanovKernel_poissonMPPKernel (ν := ν) z₀ hdm (inv_ne_zero hC)
    (fun n x => (hd n x).1) (fun n x => (hd n x).2) (μ₀ := μ₀)
  have hae := aemeasurable_setLIntegral_Ioi_klFun_mppPredFactor (ν := ν) z₀ hdm (inv_ne_zero hC)
    (fun n x => (hd n x).1) (fun n x => (hd n x).2) (μ₀ := μ₀)
  rw [← hmap] at hkl hae
  rw [hkl, lintegral_map' hae (measurable_markChangePath hg).aemeasurable]
  rfl

/-- **Donsker–Varadhan upper bound for a change of marks with a random predictable factor.** Under
the hypotheses of `klDiv_map_markChangePath_mppLaw_poissonMPPKernel`, for a bounded measurable `f`
and a factor with finite entropy,
`E_P[f(Γ_φ)] - E_P[∫_{(T₀, ∞] × E} m(φ† - 1) ds ν(dz)] ≤ log E_P[e^f]`. -/
theorem integral_comp_markChangePath_sub_le_log_integral_exp [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (h : IsMPPGirsanovMarkChange ν φ g)
    (hφ : ∀ n, Measurable (φ n)) {c C : ℝ≥0} (hc : c ≠ 0) (hφc : ∀ n x, (c : ℝ≥0∞) ≤ φ n x)
    (hφC : ∀ n x, φ n x ≤ C) (hg : ∀ n, Measurable (g n)) (hginv : ∀ n, Measurable (ginv n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
    {f : (ℕ → ℝ≥0∞ × E) → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ ω, |f ω| ≤ B)
    (hH : ∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ, ENNReal.ofReal (InformationTheory.klFun
          (mppPredFactor (mppGirsanovDagger φ ginv) (markChangePath g ω) p).toReal)
            ∂(ennvolume.prod ν))
        ∂mppLaw (poissonMPPKernel ν z₀) μ₀ ≠ ⊤) :
    ∫ ω, f (markChangePath g ω) ∂mppLaw (poissonMPPKernel ν z₀) μ₀ -
        (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ, ENNReal.ofReal (InformationTheory.klFun
          (mppPredFactor (mppGirsanovDagger φ ginv) (markChangePath g ω) p).toReal)
            ∂(ennvolume.prod ν))
        ∂mppLaw (poissonMPPKernel ν z₀) μ₀).toReal ≤
      Real.log (∫ ω, Real.exp (f ω) ∂mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  have hΓ := measurable_markChangePath hg
  have : IsProbabilityMeasure ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)) :=
    (Measure.isProbabilityMeasure_map_iff hΓ.aemeasurable).2 inferInstance
  have h1 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := (mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g))
    (ν := mppLaw (poissonMPPKernel ν z₀) μ₀)
    (integrable_of_abs_le hf.aestronglyMeasurable hfB)
    (integrable_of_abs_le (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable
      fun ω => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω)))
  rw [klDiv_map_markChangePath_mppLaw_poissonMPPKernel z₀ h hφ hc hφc hφC hg hginv hleft hgtop,
    integral_map hΓ.aemeasurable hf.aestronglyMeasurable] at h1
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hH).1 h1
  linarith

end ProbabilityTheory.MarkedPointProcess
