/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovFiltration
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessComposition
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessQuasiInvariance
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEntropy
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovPoissonInfinity

/-!
# Girsanov's theorem on `𝓕_t` for the Poisson process with a random predictable factor

Let `P = mppLaw (poissonMPPKernel ν z₀) μ₀` be the Poisson process with finite mark intensity `ν`
on the canonical space, and let `yₙ(Yₙ, t, z)` be a measurable predictable factor with
`ε ≤ yₙ ≤ C`, `0 < ε`, `C < ∞`, where `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}` is the history. On the canonical
space it defines the predictable factor process `φ(ω, t, z) = yₙ(Yₙ(ω), t, z)` for `t` in the
stratum `(Tₙ, Tₙ₊₁]` (`mppPredFactor`). The law `Pʸ` with compensator `φ(t, z) dt ν(dz)` is
`mppLaw` of Jacod's Girsanov kernels (`girsanovKernel`). `MarkedPointProcessGirsanovFiltration`
gives its density `L_t = mppGirsanovDensityAt` on `𝓕_t` in terms of the conditional survival
functions; this file computes it for the Poisson process:

`L_t = ∏_{Tₖ ≤ t, k ≥ 1} φ(Tₖ, Zₖ) · exp(-∫_{(T₀, t] × E} (φ(s, z) - 1) ds ν(dz))`,

the product running over the points of the stratum `{Tₙ ≤ t < Tₙ₊₁}` containing the outcome and
the exponent covering the current stratum `(Tₙ, t]` (`poissonPredGirsanovDensityAt`). The
survival ratio of the current stratum is `exp(-∫_{(Tₙ, t] × E} (yₙ(Yₙ, ·) - 1) ds ν(dz))`.

Since `yₙ ≤ C`, the next point comes at or after `Tₙ + 1` with probability at least
`e^{-C ν(E)}`, so by the non-explosion criterion `ae_exists_lt_seqTime_mppLaw` of
`MarkedPointProcessGirsanovPoissonInfinity`, `Pʸ` does not explode. Hence `Pʸ = L_t · P` on
`𝓕_t` for every `t < ∞`, with `E_P[L_t] = 1` and the martingale property in integrated form.

The same is done for the quasi-invariance of the Poisson process
(`MarkedPointProcessQuasiInvariance`): under `P`, a predictable change of marks `Γ` whose image of
the Poisson hazard is `φ†ₙ(Y'ₙ, ·)` times the Poisson hazard, with `ε ≤ φ† ≤ C` random, gives a
process whose law on `𝓕_t` is `L†_t · P`. Finally, the relative entropy on `σ(Yₙ)`
(`MarkedPointProcessEntropy`) is written for the Poisson process as
`Eʸ[∫_{(T₀, Tₙ] × E} (φ log φ - φ + 1) ds ν(dz)]`.

## Main results

* `girsanovKernel_apply_Ioi_prod`, `mppGirsanovSurvivalRatio_eq_exp`: survival function of a
  Girsanov kernel, and the survival ratio `Sʸₙ / Sₙ = exp(-∫_{[0, t) × E} (yₙ - 1) dLₙ)`.
* `mppGirsanovSurvivalRatio_poissonMPPKernel_pred`: the survival ratio for the Poisson kernels
  and a random predictable factor.
* `poissonPredGirsanovDensity`, `mppGirsanovDensity_poissonMPPKernel_eq_pred`,
  `poissonPredGirsanovDensity_mppHist`, `map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel_pred`:
  the density on `σ(Yₙ)` for a random predictable factor,
  `Lₙ = ∏_{k < n} yₖ(Yₖ, Tₖ₊₁, Zₖ₊₁) · exp(-∑_{k < n} ∫_{(Tₖ, Tₖ₊₁] × E} (yₖ - 1) ds ν(dz))`.
* `mppPredFactor`, `setIntegral_mppPredFactor_eq_sum`: the predictable factor process and the
  exponent along the strata.
* `mppGirsanovDensityAt_poissonMPPKernel_of_mem`,
  `mppGirsanovDensityAt_poissonMPPKernel_eq_prod_mppPredFactor`,
  `mppGirsanovDensityAt_poissonMPPKernel`: **the density on `𝓕_t` is the explicit one**.
* `ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred`: `Pʸ` does not explode
  (random predictable factor; the deterministic case and the Poisson process itself are in
  `MarkedPointProcessGirsanovPoissonInfinity`).
* `mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral`,
  `trim_mppLaw_girsanovKernel_poissonMPPKernel`: **Girsanov's theorem on `𝓕_t` with a random
  predictable factor**, `Pʸ = L_t · P` on `𝓕_t`; `lintegral_poissonPredGirsanovDensityAt`:
  `E_P[L_t] = 1`; `setLIntegral_poissonPredGirsanovDensityAt_eq`: martingale property.
* `map_mppHist_map_markChangePath_mppLaw_poissonMPPKernel_pred`,
  `map_markChangePath_mppLaw_poissonMPPKernel_eq_setLIntegral`,
  `trim_map_markChangePath_mppLaw_poissonMPPKernel`: **quasi-invariance on `σ(Y'ₙ)` and on
  `𝓕_t` with a random predictable factor `φ†`**.
* `klDiv_map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel`: **the relative entropy on `σ(Yₙ)`
  with a random predictable factor**, `H(Pʸ | P) = Eʸ[∫_{(T₀, Tₙ] × E} (φ log φ - φ + 1) ds ν(dz)]`.

Not done here: the density at stopping times (only at fixed times `t` and, through the file
`MarkedPointProcessGirsanov`, at the times `Tₙ`); the relative entropy on `𝓕_t` (only on
`σ(Yₙ)`); factors which are unbounded or not bounded away from `0`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (§5).
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer (1979), doi:10.1007/BFb0064907.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### The survival ratio as an exponential -/

section SurvivalRatio

variable {E : Type*} [MeasurableSpace E]
  {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- A measure without mass on `{t} × E` gives `(t, ∞] × E` and `[t, ∞] × E` the same mass. -/
theorem measure_Ioi_prod_eq_Ici_prod {M : Measure (ℝ≥0∞ × E)} {t : ℝ≥0∞}
    (h : M ({t} ×ˢ univ) = 0) : M (Ioi t ×ˢ univ) = M (Ici t ×ˢ univ) := by
  refine le_antisymm (measure_mono (prod_mono Ioi_subset_Ici_self subset_rfl)) ?_
  calc M (Ici t ×ˢ univ) ≤ M ({t} ×ˢ univ ∪ Ioi t ×ˢ univ) := by
        refine measure_mono fun q hq => ?_
        rcases eq_or_lt_of_le (mem_Ici.1 hq.1) with h' | h'
        · exact Or.inl ⟨h'.symm, mem_univ _⟩
        · exact Or.inr ⟨h', mem_univ _⟩
    _ ≤ M ({t} ×ˢ univ) + M (Ioi t ×ˢ univ) := measure_union_le _ _
    _ = M (Ioi t ×ˢ univ) := by rw [h, zero_add]

/-- **Survival function of a Girsanov kernel**: at a finite time `t`, the law with hazard
measure `y(x, ·) L_{κ(x)}` gives `(t, ∞] × E` the mass `exp(-∫_{[0, t) × E} y(x, ·) dL_{κ(x)})`. -/
theorem girsanovKernel_apply_Ioi_prod {H : Type*} [MeasurableSpace H] (κ : Kernel H (ℝ≥0∞ × E))
    [IsMarkovKernel κ] [MeasurableSingletonClass E] {y' : H × (ℝ≥0∞ × E) → ℝ≥0∞}
    (hy : Measurable y') {z₀ : E} {x : H} (hadm : GirsanovAdmissible (κ x) (fun q => y' (x, q)) z₀)
    {t : ℝ≥0∞} (ht : t < ⊤) :
    girsanovKernel κ y' x (Ioi t ×ˢ univ) =
      ENNReal.expNeg (∫⁻ p in Iio t ×ˢ univ, y' (x, p) ∂markedHazard (κ x)) := by
  have h0y : girsanovKernel κ y' x ({t} ×ˢ univ) = 0 :=
    girsanovKernel_apply_absolutelyContinuous κ hy x
      (measure_singleton_prod_eq_zero_of_markedHazard hadm.noAtom ht)
  rw [measure_Ioi_prod_eq_Ici_prod h0y,
    girsanovKernel_apply_eq_hazardLaw κ hy x hadm.noAtom hadm.exists_gt hadm.mass_top z₀
      hadm.mark_top,
    hazardLaw_Ici_prod (fun t => withDensity_absolutelyContinuous _ _ (hadm.noAtom t))
      hadm.exists_gt z₀ t, hazardSurvival,
    withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)]

/-- **The survival ratio is an exponential.** At a finite time `t` before which `L = L_{Gₙ(h)}`
and `yₙ(h, ·) L` have finite mass,
`Sʸₙ(h, t) / Sₙ(h, t) = exp(-∫_{[0, t) × E} (yₙ(h, ·) - 1) dL)`. -/
theorem mppGirsanovSurvivalRatio_eq_exp [∀ n, IsMarkovKernel (G n)] [MeasurableSingletonClass E]
    (hy : ∀ n, Measurable (y n)) {z₀ : E} {n : ℕ} {h : Fin (n + 1) → ℝ≥0∞ × E}
    (hadm : GirsanovAdmissible (G n h) (fun q => y n (h, q)) z₀) {t : ℝ≥0∞} (ht : t < ⊤)
    (hLfin : markedHazard (G n h) (Iio t ×ˢ univ) ≠ ⊤)
    (hyfin : ∫⁻ p in Iio t ×ˢ univ, y n (h, p) ∂markedHazard (G n h) ≠ ⊤) :
    mppGirsanovSurvivalRatio G y n t h = ENNReal.ofReal (Real.exp
      (-∫ p in Iio t ×ˢ univ, ((y n (h, p)).toReal - 1) ∂markedHazard (G n h))) := by
  have hy' : Measurable fun q => y n (h, q) := (hy n).comp measurable_prodMk_left
  have h0 : G n h ({t} ×ˢ univ) = 0 :=
    measure_singleton_prod_eq_zero_of_markedHazard hadm.noAtom ht
  have : IsFiniteMeasure ((markedHazard (G n h)).restrict (Iio t ×ˢ univ)) :=
    isFiniteMeasure_restrict.2 hLfin
  have hint : ∫ p in Iio t ×ˢ univ, ((y n (h, p)).toReal - 1) ∂markedHazard (G n h) =
      (∫⁻ p in Iio t ×ˢ univ, y n (h, p) ∂markedHazard (G n h)).toReal -
        (markedHazard (G n h) (Iio t ×ˢ univ)).toReal := by
    rw [integral_sub (integrable_toReal_of_lintegral_ne_top hy'.aemeasurable hyfin)
      (integrable_const 1), integral_toReal hy'.aemeasurable (ae_lt_top' hy'.aemeasurable hyfin),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [mppGirsanovSurvivalRatio, girsanovKernel_apply_Ioi_prod (G n) (hy n) hadm ht,
    measure_Ioi_prod_eq_Ici_prod h0, markedSurvival_eq_expNeg hadm.noAtom t,
    coe_expNeg_of_ne_top hyfin, coe_expNeg_of_ne_top hLfin,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub, hint]
  congr 2
  ring

end SurvivalRatio

/-! ### The Poisson process with a random predictable factor -/

section PoissonPred

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} {ε C : ℝ≥0∞}

/-- **The survival ratio for the Poisson process.** For the Poisson kernels and a bounded factor
`ε ≤ yₙ ≤ C`, `Sʸₙ(h, t) / Sₙ(h, t) = exp(-∫_{(Tₙ, t] × E} (yₙ(h, ·) - 1) ds ν(dz))` at every
finite `t`, where `Tₙ` is the last time of `h` (the interval is empty when `t ≤ Tₙ`). -/
theorem mppGirsanovSurvivalRatio_poissonMPPKernel_pred [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) (n : ℕ)
    (h : Fin (n + 1) → ℝ≥0∞ × E) {t : ℝ≥0∞} (ht : t < ⊤) :
    mppGirsanovSurvivalRatio (poissonMPPKernel ν z₀) y n t h = ENNReal.ofReal (Real.exp
      (-∫ p in Ioc (h (Fin.last n)).1 t ×ˢ univ, ((y n (h, p)).toReal - 1)
        ∂(ennvolume.prod ν))) := by
  have hLfin : markedHazard (poissonMPPKernel ν z₀ n h) (Iio t ×ˢ univ) ≠ ⊤ := by
    rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
    exact (poissonHazard_Iio_prod_lt_top _ ht).ne
  have hyfin : ∫⁻ p in Iio t ×ˢ univ, y n (h, p) ∂markedHazard (poissonMPPKernel ν z₀ n h) ≠ ⊤ := by
    rw [← withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ),
      poissonMPPKernel_apply, markedHazard_poissonNextKernel]
    exact (withDensity_poissonHazard_Iio_prod_lt_top hC (fun q => hyC n (h, q)) _ ht).ne
  rw [mppGirsanovSurvivalRatio_eq_exp (G := poissonMPPKernel ν z₀) hy
    (girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (h, q))
      (fun q => hyC n (h, q)) _) ht hLfin hyfin, poissonMPPKernel_apply,
    markedHazard_poissonNextKernel, setIntegral_poissonHazard_Iio_prod]

variable (ν y) in
/-- **The likelihood ratio on `σ(Yₙ)` for a random predictable factor**:
`Lₙ(Yₙ) = ∏_{k < n} yₖ(Yₖ, Tₖ₊₁, Zₖ₊₁) exp(-∫_{(Tₖ, Tₖ₊₁] × E} (yₖ(Yₖ, ·) - 1) ds ν(dz))`, read
recursively on histories `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`. -/
noncomputable def poissonPredGirsanovDensity :
    (n : ℕ) → (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞
  | 0 => fun _ => 1
  | n + 1 => fun w => poissonPredGirsanovDensity n (Fin.init w) *
      (y n (Fin.init w, w (Fin.last (n + 1))) * ENNReal.ofReal (Real.exp
        (-∫ p in Ioc (Fin.init w (Fin.last n)).1 (w (Fin.last (n + 1))).1 ×ˢ univ,
          ((y n (Fin.init w, p)).toReal - 1) ∂(ennvolume.prod ν))))

/-- **Jacod's formula for the Poisson process with a random predictable factor.** On a history
with finite times, the likelihood ratio `mppGirsanovDensity` of the Poisson process with factor
`y` is `poissonPredGirsanovDensity ν y n`. -/
theorem mppGirsanovDensity_poissonMPPKernel_eq_pred [IsFiniteMeasure ν] (z₀ : E)
    (hy : ∀ n, Measurable (y n)) (hC : C ≠ ⊤) (hyC : ∀ n p, y n p ≤ C) (n : ℕ)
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
      rw [← withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ),
        poissonMPPKernel_apply, markedHazard_poissonNextKernel]
      exact (withDensity_poissonHazard_Iio_prod_lt_top hC (fun q => hyC n (x, q)) _ hlt).ne
    change mppGirsanovDensity (poissonMPPKernel ν z₀) y n x *
      markedGirsanovDensity (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q))
        (w (Fin.last (n + 1))) = poissonPredGirsanovDensity ν y n x * _
    have hyx : Measurable fun q => y n (x, q) := (hy n).comp measurable_prodMk_left
    rw [ih x (fun i => hw _), markedGirsanovDensity_eq_mul_exp hyx hlt hLfin hyfin,
      poissonMPPKernel_apply, markedHazard_poissonNextKernel, setIntegral_poissonHazard_Iio_prod]

/-- **Closed form on the canonical space**: `Lₙ(Yₙ)` is
`∏_{k < n} yₖ(Yₖ, Tₖ₊₁, Zₖ₊₁) · exp(-∑_{k < n} ∫_{(Tₖ, Tₖ₊₁] × E} (yₖ(Yₖ, ·) - 1) ds ν(dz))`. -/
theorem poissonPredGirsanovDensity_mppHist (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) :
    poissonPredGirsanovDensity ν y n (mppHist seqTime seqMark n ω) =
      (∏ k ∈ Finset.range n, y k (mppHist seqTime seqMark k ω, ω (k + 1))) *
        ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range n,
          ∫ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
            ((y k (mppHist seqTime seqMark k ω, p)).toReal - 1) ∂(ennvolume.prod ν))) := by
  induction n with
  | zero => simp [poissonPredGirsanovDensity]
  | succ n ih =>
    have hinit : Fin.init (mppHist seqTime seqMark (n + 1) ω) = mppHist seqTime seqMark n ω := by
      rw [mppHist_succ, Fin.init_snoc]
    change poissonPredGirsanovDensity ν y n (Fin.init (mppHist seqTime seqMark (n + 1) ω)) * _ = _
    rw [hinit, ih, Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le, mul_mul_mul_comm]
    rfl

variable (y) in
/-- **The predictable factor process** on the canonical space:
`φ(ω, t, z) = yₙ(Yₙ(ω), t, z)` for `t` in the stratum `(Tₙ, Tₙ₊₁]` (`mppIndex`). -/
noncomputable def mppPredFactor (ω : ℕ → ℝ≥0∞ × E) (p : ℝ≥0∞ × E) : ℝ≥0∞ :=
  y (mppIndex seqTime ω p.1) (mppHist seqTime seqMark (mppIndex seqTime ω p.1) ω, p)

theorem measurable_mppPredFactor (hy : ∀ n, Measurable (y n)) (ω : ℕ → ℝ≥0∞ × E) :
    Measurable (mppPredFactor y ω) := by
  have h1 : Measurable fun p : (ℝ≥0∞ × E) × ℕ => y p.2 (mppHist seqTime seqMark p.2 ω, p.1) :=
    measurable_from_prod_countable_left fun n => by
      dsimp only
      exact (hy n).comp measurable_prodMk_left
  exact h1.comp (measurable_id.prodMk ((measurable_mppIndex ω).comp measurable_fst))

omit [MeasurableSpace E] in
/-- On the stratum `(Tₙ, Tₙ₊₁]` the predictable factor is `yₙ(Yₙ, ·)`. -/
theorem mppPredFactor_of_mem_Ioc {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) {n : ℕ}
    {p : ℝ≥0∞ × E} (h1 : seqTime n ω < p.1) (h2 : p.1 ≤ seqTime (n + 1) ω) :
    mppPredFactor y ω p = y n (mppHist seqTime seqMark n ω, p) := by
  rw [mppPredFactor, mppIndex_eq_of_mem_Ioc hω h1 h2]

/-- **The exponent along the strata**: for `Tₙ ≤ s ≤ Tₙ₊₁` (no lower bound when `n = 0`) and
`s < ∞`, `∫_{(T₀, s] × E} (φ - 1) = ∑_{k < n} ∫_{(Tₖ, Tₖ₊₁] × E} (yₖ(Yₖ, ·) - 1) +
∫_{(Tₙ, s] × E} (yₙ(Yₙ, ·) - 1)`. -/
theorem setIntegral_mppPredFactor_eq_sum [IsFiniteMeasure ν] (hy : ∀ n, Measurable (y n))
    (hC : C ≠ ⊤) (hyC : ∀ n p, y n p ≤ C) {ω : ℕ → ℝ≥0∞ × E}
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
    rw [← setIntegral_Ioc_prod_add (measurable_mppPredFactor hy ω) hC (fun p => hyC _ _)
      (hm (Nat.zero_le (n + 1))) h1 hs, ih (h1.trans_lt hs) (Or.inr (hm (Nat.le_succ n))) le_rfl,
      Finset.sum_range_succ]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
    rw [mppPredFactor_of_mem_Ioc hω hp.1.1 (hp.1.2.trans hs')]

/-- **The Girsanov density on `𝓕_t` for the Poisson process with a random predictable factor**
(at a fixed time). On the stratum `{Tₙ ≤ t < Tₙ₊₁}` and for `t < ∞`,
`L_t = ∏_{k < n} yₖ(Yₖ, Tₖ₊₁, Zₖ₊₁) · exp(-∫_{(T₀, t] × E} (φ(s, z) - 1) ds ν(dz))`, with `φ` the
predictable factor process `mppPredFactor y`. The product runs over the points `Tₖ ≤ t`,
`k ≥ 1`, and the exponent covers the current stratum `(Tₙ, t]`. -/
theorem mppGirsanovDensityAt_poissonMPPKernel_of_mem [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {t : ℝ≥0∞} (ht : t < ⊤)
    {n : ℕ} {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime n t) :
    mppGirsanovDensityAt (poissonMPPKernel ν z₀) y t ω =
      (∏ k ∈ Finset.range n, y k (mppHist seqTime seqMark k ω, ω (k + 1))) *
        ENNReal.ofReal (Real.exp (-∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
          ((mppPredFactor y ω p).toReal - 1) ∂(ennvolume.prod ν))) := by
  have hm := monotone_of_mem_mppIncreasing hω.1
  have hfin : mppGirsanovDensity (poissonMPPKernel ν z₀) y n (mppHist seqTime seqMark n ω) =
      poissonPredGirsanovDensity ν y n (mppHist seqTime seqMark n ω) := by
    rcases n with _ | n
    · rfl
    · refine mppGirsanovDensity_poissonMPPKernel_eq_pred z₀ hy hC hyC _ _ fun i => ?_
      exact ((hm i.is_le).trans (hω.2.1.resolve_left (Nat.succ_ne_zero n))).trans_lt ht
  rw [mppGirsanovDensityAt_of_mem hω, hfin,
    mppGirsanovSurvivalRatio_poissonMPPKernel_pred z₀ hy hε hC hyε hyC n _ ht,
    setIntegral_mppPredFactor_eq_sum hy hC hyC hω.1 n ht hω.2.1 hω.2.2.le,
    poissonPredGirsanovDensity_mppHist, neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  rfl

/-- **The density on `𝓕_t` written with the factor process**: on the stratum `{Tₙ ≤ t < Tₙ₊₁}`,
`t < ∞`, `L_t = ∏_{k = 1}^{n} φ(Tₖ, Zₖ) · exp(-∫_{(T₀, t] × E} (φ - 1) ds ν(dz))`, both the product
over the points `Tₖ ≤ t` and the exponent being written with the predictable factor process
`φ = mppPredFactor y`. -/
theorem mppGirsanovDensityAt_poissonMPPKernel_eq_prod_mppPredFactor [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {t : ℝ≥0∞} (ht : t < ⊤)
    {n : ℕ} {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime n t) :
    mppGirsanovDensityAt (poissonMPPKernel ν z₀) y t ω =
      (∏ k ∈ Finset.range n, mppPredFactor y ω (ω (k + 1))) *
        ENNReal.ofReal (Real.exp (-∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
          ((mppPredFactor y ω p).toReal - 1) ∂(ennvolume.prod ν))) := by
  rw [mppGirsanovDensityAt_poissonMPPKernel_of_mem z₀ hy hε hC hyε hyC ht hω]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hm := monotone_of_mem_mppIncreasing hω.1
  have hfin : seqTime (k + 1) ω < ⊤ :=
    ((hm (Finset.mem_range.1 hk)).trans
      (hω.2.1.resolve_left (Nat.ne_zero_of_lt (Finset.mem_range.1 hk)))).trans_lt ht
  exact (mppPredFactor_of_mem_Ioc hω.1 ((hω.1 k).resolve_right hfin.ne) le_rfl).symm

variable (ν y) in
/-- **The explicit Girsanov density at time `t`** for the Poisson process with a random
predictable factor: on the stratum `{Tₙ ≤ t < Tₙ₊₁}`,
`∏_{k < n} yₖ(Yₖ, Tₖ₊₁, Zₖ₊₁) · exp(-∫_{(T₀, t] × E} (φ - 1) ds ν(dz))`, and `0` off the strata
(on the explosion event and on non-increasing paths). -/
noncomputable def poissonPredGirsanovDensityAt (t : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) : ℝ≥0∞ :=
  ∑' n, (mppStratum seqTime n t).indicator (fun ω =>
    (∏ k ∈ Finset.range n, y k (mppHist seqTime seqMark k ω, ω (k + 1))) *
      ENNReal.ofReal (Real.exp (-∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
        ((mppPredFactor y ω p).toReal - 1) ∂(ennvolume.prod ν)))) ω

/-- For `t < ∞`, Jacod's density `mppGirsanovDensityAt` of the Poisson process with a bounded
random predictable factor is the explicit density `poissonPredGirsanovDensityAt`, at every
outcome. -/
theorem mppGirsanovDensityAt_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {t : ℝ≥0∞} (ht : t < ⊤) :
    mppGirsanovDensityAt (poissonMPPKernel ν z₀) y t = poissonPredGirsanovDensityAt ν y t := by
  funext ω
  by_cases h : ω ∈ ⋃ n, mppStratum seqTime n t
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    rw [mppGirsanovDensityAt_poissonMPPKernel_of_mem z₀ hy hε hC hyε hyC ht hn,
      poissonPredGirsanovDensityAt, tsum_eq_single n, indicator_of_mem hn]
    intro m hm
    exact indicator_of_notMem (disjoint_left.1 (pairwise_disjoint_mppStratum t hm.symm) hn) _
  · rw [mppGirsanovDensityAt_of_notMem h]
    exact (tsum_eq_zero_iff.2 fun n => indicator_of_notMem
      (fun h' => h (mem_iUnion.2 ⟨n, h'⟩)) _).symm

/-- Under the Poisson kernels, the next point comes after the last one or at `∞`. -/
theorem ae_poissonMPPKernel_lt_or_eq_top [IsFiniteMeasure ν] (z₀ : E) (n : ℕ)
    (x : Fin (n + 1) → ℝ≥0∞ × E) :
    ∀ᵐ q ∂(poissonMPPKernel ν z₀ n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤ :=
  ae_poissonNextKernel_lt_or_eq_top z₀ _

/-- **The Girsanov–Poisson process with a bounded factor does not explode**: if `yₙ ≤ C < ∞`,
then for every `t < ∞`, `Pʸ`-almost surely `t < Tₙ` for some `n`. -/
theorem ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] {t : ℝ≥0∞} (ht : t < ⊤) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
        (fun q => hyC n (x, q)) (x (Fin.last n)).1
    ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∃ n, t < seqTime n ω := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
      (fun q => hyC n (x, q)) (x (Fin.last n)).1
  have hCν : C * ν univ ≠ ⊤ := ENNReal.mul_ne_top hC (measure_ne_top ν univ)
  refine ae_exists_lt_seqTime_mppLaw (δ := ENNReal.expNeg (C * ν univ)) (fun n x =>
    (girsanovKernel_apply_absolutelyContinuous _ (hy n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)) (by simp [hCν])
    (fun n x hs => ?_) ht.ne
  have h1 : (x (Fin.last n)).1 + 1 < ⊤ := ENNReal.add_lt_top.2 ⟨hs, ENNReal.one_lt_top⟩
  refine le_trans ?_ (measure_mono (prod_mono Ioi_subset_Ici_self subset_rfl))
  rw [girsanovKernel_apply_Ioi_prod (poissonMPPKernel ν z₀ n) (hy n)
    (girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
      (fun q => hyC n (x, q)) _) h1]
  refine ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
  calc ∫⁻ p in Iio ((x (Fin.last n)).1 + 1) ×ˢ univ, y n (x, p)
        ∂markedHazard (poissonMPPKernel ν z₀ n x)
      ≤ ∫⁻ _ in Iio ((x (Fin.last n)).1 + 1) ×ˢ univ, C
        ∂markedHazard (poissonMPPKernel ν z₀ n x) := lintegral_mono fun p => hyC n (x, p)
    _ = C * ν univ := by
        rw [setLIntegral_const, poissonMPPKernel_apply, markedHazard_poissonNextKernel,
          poissonHazard_Iio_prod, ENNReal.add_sub_cancel_left hs.ne, one_mul]

/-- **Girsanov's theorem on `𝓕_t` for the Poisson process with a random predictable factor**
(at a fixed time `t < ∞`). Let `P` be the Poisson process with finite mark
intensity `ν` and `Pʸ` the law with compensator `φ(t, z) dt ν(dz)`, where `φ = mppPredFactor y`
is the predictable factor equal to `yₙ(Yₙ, ·)` on `(Tₙ, Tₙ₊₁]`, `ε ≤ yₙ ≤ C`, `0 < ε`,
`C < ∞`. For every `F ∈ 𝓕_t`, `Pʸ(F) = ∫_F L_t dP` with the explicit density
`L_t = ∏_{Tₖ ≤ t, k ≥ 1} φ(Tₖ, Zₖ) · exp(-∫_{(T₀, t] × E} (φ - 1) ds ν(dz))`
(`poissonPredGirsanovDensityAt ν y t`). -/
theorem mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] {t : ℝ≥0∞} (ht : t < ⊤) {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] F) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
        (fun q => hyC n (x, q)) (x (Fin.last n)).1
    mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ F =
      ∫⁻ ω in F, poissonPredGirsanovDensityAt ν y t ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
      (fun q => hyC n (x, q)) (x (Fin.last n)).1
  rw [← mppGirsanovDensityAt_poissonMPPKernel z₀ hy hε hC hyε hyC ht]
  exact mppLaw_girsanovKernel_eq_setLIntegral hy (ae_poissonMPPKernel_lt_or_eq_top z₀)
    (ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred z₀ hy hε hC hyε hyC ht) hF

/-- **The density of `Pʸ` on `𝓕_t`**: for `t < ∞`, the restrictions of `Pʸ` and of `L_t · P`
to `𝓕_t` coincide, `L_t = poissonPredGirsanovDensityAt ν y t`. -/
theorem trim_mppLaw_girsanovKernel_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] {t : ℝ≥0∞} (ht : t < ⊤) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
        (fun q => hyC n (x, q)) (x (Fin.last n)).1
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) =
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).withDensity (poissonPredGirsanovDensityAt ν y t)).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
      (fun q => hyC n (x, q)) (x (Fin.last n)).1
  rw [← mppGirsanovDensityAt_poissonMPPKernel z₀ hy hε hC hyε hyC ht]
  exact trim_mppLaw_girsanovKernel hy (ae_poissonMPPKernel_lt_or_eq_top z₀)
    (ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred z₀ hy hε hC hyε hyC ht)

/-- **`E_P[L_t] = 1`** for `t < ∞`. -/
theorem lintegral_poissonPredGirsanovDensityAt [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] {t : ℝ≥0∞} (ht : t < ⊤) :
    ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) = 1 := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
      (fun q => hyC n (x, q)) (x (Fin.last n)).1
  have h := mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral (ν := ν) z₀ hy hε hC hyε hyC
    (μ₀ := μ₀) ht (@MeasurableSet.univ _
      (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t))
  rw [Measure.restrict_univ, measure_univ] at h
  exact h.symm

/-- **`L` is a martingale** (in integrated form): for `s ≤ t < ∞` and `F ∈ 𝓕_s`,
`∫_F L_t dP = ∫_F L_s dP`. -/
theorem setLIntegral_poissonPredGirsanovDensityAt_eq [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] {s t : ℝ≥0∞} (hst : s ≤ t) (ht : t < ⊤) {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark s] F) :
    ∫⁻ ω in F, poissonPredGirsanovDensityAt ν y t ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ∫⁻ ω in F, poissonPredGirsanovDensityAt ν y s ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  rw [← mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral (ν := ν) (μ₀ := μ₀) z₀ hy hε hC
    hyε hyC ht ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).mono hst F hF),
    ← mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral (ν := ν) (μ₀ := μ₀) z₀ hy hε hC
      hyε hyC (hst.trans_lt ht) hF]

/-- **Girsanov's theorem on `σ(Yₙ)` for the Poisson process with a random predictable factor**
(at the times `Tₙ`). For `ν(E) > 0`, a bounded factor `ε ≤ yₙ ≤ C` and a first
point at a finite time, the law of `Yₙ` under `Pʸ` has density `poissonPredGirsanovDensity ν y n`
with respect to its law under the Poisson process. -/
theorem map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel_pred [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (n : ℕ) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
        (fun q => hyC n (x, q)) (x (Fin.last n)).1
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).map
        (mppHist seqTime seqMark n) =
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (mppHist seqTime seqMark n)).withDensity
        (poissonPredGirsanovDensity ν y n) := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
      (fun q => hyC n (x, q)) (x (Fin.last n)).1
  rw [map_mppHist_mppLaw_girsanovKernel hy n]
  refine withDensity_congr_ae ?_
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
  have hset : MeasurableSet {w : Fin (n + 1) → ℝ≥0∞ × E | ∀ i, (w i).1 < ⊤} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
  have hae := (ae_map_iff hY.aemeasurable hset).2 (by
    filter_upwards [ae_mppLaw_poissonMPPKernel hν z₀ hμ₀] with ω h
    exact fun i => h.2 i)
  filter_upwards [hae] with w hw
  exact mppGirsanovDensity_poissonMPPKernel_eq_pred z₀ hy hC hyC n w hw

end PoissonPred

/-! ### Quasi-invariance on `𝓕_t` with a random predictable factor -/

section QuasiInvariance

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {μ₀ : Measure (ℝ≥0∞ × E)}
  {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}
  {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} {ε C : ℝ≥0∞}

/-- **Quasi-invariance on `σ(Y'ₙ)` with a random predictable factor** (at the times `Tₙ`). Under the
hypotheses of `map_markChangePath_mppLaw_poissonMPPKernel`, with `ε ≤ φ†ₙ ≤ C`, `ν(E) > 0` and a
first point at a finite time, the law of the new history `Y'ₙ` under `P` is
`poissonPredGirsanovDensity ν φ† n · P(Yₙ ∈ ·)`. -/
theorem map_mppHist_map_markChangePath_mppLaw_poissonMPPKernel_pred [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E) (hφ : ∀ n, Measurable (φ n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ n p, ε ≤ φ n p) (hφC : ∀ n p, φ n p ≤ C)
    (hg : ∀ n, Measurable (g n)) (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgφ : ∀ n y', (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity fun q => φ n (y', q))
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) [IsProbabilityMeasure μ₀]
    (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (n : ℕ) :
    ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).map
        (mppHist seqTime seqMark n) =
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (mppHist seqTime seqMark n)).withDensity
        (poissonPredGirsanovDensity ν φ n) := by
  rw [map_markChangePath_mppLaw_poissonMPPKernel ν z₀ hφ hg hleft hgφ hgtop]
  exact map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel_pred hν z₀ hφ hε hC hφε hφC hμ₀ n

/-- **Quasi-invariance on `𝓕_t` with a random predictable factor** (at a fixed time `t < ∞`). Under
the hypotheses of `map_markChangePath_mppLaw_poissonMPPKernel`, with `ε ≤ φ†ₙ ≤ C`, for every
`F ∈ 𝓕_t`, `P(Γ ∈ F) = ∫_F L†_t dP`, where `Γ` is the change of marks and
`L†_t = poissonPredGirsanovDensityAt ν φ† t` is the explicit density
`∏_{Tₖ ≤ t, k ≥ 1} φ†(Tₖ, Zₖ) · exp(-∫_{(T₀, t] × E} (φ† - 1) ds ν(dz))`. -/
theorem map_markChangePath_mppLaw_poissonMPPKernel_eq_setLIntegral [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : ∀ n, Measurable (φ n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ n p, ε ≤ φ n p) (hφC : ∀ n p, φ n p ≤ C)
    (hg : ∀ n, Measurable (g n)) (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgφ : ∀ n y', (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity fun q => φ n (y', q))
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) [IsProbabilityMeasure μ₀] {t : ℝ≥0∞} (ht : t < ⊤)
    {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] F) :
    (mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g) F =
      ∫⁻ ω in F, poissonPredGirsanovDensityAt ν φ t ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  rw [map_markChangePath_mppLaw_poissonMPPKernel ν z₀ hφ hg hleft hgφ hgtop]
  exact mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀ hφ hε hC hφε hφC ht hF

/-- **Quasi-invariance on `𝓕_t`, measure form**: for `t < ∞`, the law of the changed process on
`𝓕_t` is `L†_t · P`. -/
theorem trim_map_markChangePath_mppLaw_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : ∀ n, Measurable (φ n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ n p, ε ≤ φ n p) (hφC : ∀ n p, φ n p ≤ C)
    (hg : ∀ n, Measurable (g n)) (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgφ : ∀ n y', (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity fun q => φ n (y', q))
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) [IsProbabilityMeasure μ₀] {t : ℝ≥0∞} (ht : t < ⊤) :
    ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) =
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).withDensity (poissonPredGirsanovDensityAt ν φ t)).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) := by
  refine @Measure.ext _ (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t) _ _
    fun F hF => ?_
  rw [trim_measurableSet_eq _ hF, trim_measurableSet_eq _ hF, withDensity_apply _
    ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t F hF),
    map_markChangePath_mppLaw_poissonMPPKernel_eq_setLIntegral z₀ hφ hε hC hφε hφC hg hleft
      hgφ hgtop ht hF]

end QuasiInvariance

/-! ### Relative entropy with a random predictable factor -/

section Entropy

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- Integrals over `(s, t] × E` against the Poisson hazard `1{s < u} du ν(dz)` are integrals
against `du ν(dz)`. -/
theorem setLIntegral_poissonHazard_Ioc_prod (f : ℝ≥0∞ × E → ℝ≥0∞)
    (s t : ℝ≥0∞) :
    ∫⁻ p in Ioc s t ×ˢ univ, f p ∂poissonHazard ν s =
      ∫⁻ p in Ioc s t ×ˢ univ, f p ∂(ennvolume.prod ν) := by
  rw [poissonHazard, Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
    prod_inter_prod, univ_inter, inter_eq_left.2 Ioc_subset_Ioi_self]

/-- **Integrals of the predictable factor along the strata**: for increasing points and any
measure `μ`, `∫_{(T₀, Tₙ] × E} F(φ) dμ = ∑_{k < n} ∫_{(Tₖ, Tₖ₊₁] × E} F(yₖ(Yₖ, ·)) dμ`. -/
theorem setLIntegral_mppPredFactor_eq_sum (μ : Measure (ℝ≥0∞ × E)) (F : ℝ≥0∞ → ℝ≥0∞)
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) (n : ℕ) :
    ∫⁻ p in Ioc (seqTime 0 ω) (seqTime n ω) ×ˢ univ, F (mppPredFactor y ω p) ∂μ =
      ∑ k ∈ Finset.range n, ∫⁻ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
        F (y k (mppHist seqTime seqMark k ω, p)) ∂μ := by
  have hm := monotone_of_mem_mppIncreasing hω
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Ioc_union_Ioc_eq_Ioc (hm (Nat.zero_le n)) (hm (Nat.le_succ n)), union_prod,
      lintegral_union (measurableSet_Ioc.prod MeasurableSet.univ)
        (disjoint_prod.2 (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl))), ih, Finset.sum_range_succ]
    congr 1
    refine setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
    rw [mppPredFactor_of_mem_Ioc hω hp.1.1 hp.1.2]

/-- The integral of `F(yₖ(Yₖ, ·))` over the stratum `(Tₖ, Tₖ₊₁] × E` is measurable in the
outcome. -/
theorem measurable_setLIntegral_Ioc_seqTime (μ : Measure (ℝ≥0∞ × E)) [SFinite μ] (k : ℕ)
    {f : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω : ℕ → ℝ≥0∞ × E =>
      ∫⁻ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
        f (mppHist seqTime seqMark k ω, p) ∂μ := by
  set S : Set ((ℕ → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) :=
    {x | seqTime k x.1 < x.2.1 ∧ x.2.1 ≤ seqTime (k + 1) x.1} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt ((measurable_seqTime k).comp measurable_fst) (measurable_fst.comp
      measurable_snd)).inter (measurableSet_le (measurable_fst.comp measurable_snd)
        ((measurable_seqTime (k + 1)).comp measurable_fst))
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark k
  have hg : Measurable (S.indicator fun x => f (mppHist seqTime seqMark k x.1, x.2)) :=
    (hf.comp ((hY.comp measurable_fst).prodMk measurable_snd)).indicator hSm
  convert hg.lintegral_prod_right' (ν := μ) using 1
  funext ω
  rw [← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  refine lintegral_congr fun p => ?_
  by_cases hp : p.1 ∈ Ioc (seqTime k ω) (seqTime (k + 1) ω)
  · rw [indicator_of_mem (show (ω, p) ∈ S from hp), indicator_of_mem (mk_mem_prod hp (mem_univ _))]
  · rw [indicator_of_notMem (show (ω, p) ∉ S from hp),
      indicator_of_notMem (fun h => hp (mem_prod.1 h).1)]

/-- **Relative entropy of the Girsanov–Poisson law on `σ(Yₙ)` with a random predictable factor**.
For the Poisson process with finite mark intensity `ν` and a predictable
factor `ε ≤ yₙ ≤ C` (`0 < ε`, `C < ∞`),
`H(Pʸ|σ(Yₙ) | P|σ(Yₙ)) = Eʸ[∫_{(T₀, Tₙ] × E} (φ log φ - φ + 1) ds ν(dz)]`, where
`φ = mppPredFactor y` is the predictable factor process. -/
theorem klDiv_map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n)) {ε C : ℝ≥0}
    (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (n : ℕ) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
        ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
    InformationTheory.klDiv
        ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).map
          (mppHist seqTime seqMark n))
        ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (mppHist seqTime seqMark n)) =
      ∫⁻ ω, (∫⁻ p in Ioc (seqTime 0 ω) (seqTime n ω) ×ˢ univ,
          ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
            ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ := by
  have hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀ :=
    fun n x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
      ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n) (hadm n)
  have hF : Measurable fun u : ℝ≥0∞ => ENNReal.ofReal (InformationTheory.klFun u.toReal) :=
    ENNReal.measurable_ofReal.comp
      (InformationTheory.continuous_klFun.measurable.comp ENNReal.measurable_toReal)
  rw [klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum_Ioc hy hadm
    (ae_poissonMPPKernel_lt_or_eq_top z₀) hε hyε hyC n]
  simp only [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
  have hterm : ∀ k (ω : ℕ → ℝ≥0∞ × E),
      ∫⁻ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
          ENNReal.ofReal (InformationTheory.klFun (y k (mppHist seqTime seqMark k ω, p)).toReal)
            ∂poissonHazard ν (mppHist seqTime seqMark k ω (Fin.last k)).1 =
        ∫⁻ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
          ENNReal.ofReal (InformationTheory.klFun (y k (mppHist seqTime seqMark k ω, p)).toReal)
            ∂(ennvolume.prod ν) := fun k ω =>
    setLIntegral_poissonHazard_Ioc_prod _ _ _
  simp only [hterm]
  have hmeas : ∀ k, Measurable fun ω : ℕ → ℝ≥0∞ × E =>
      ∫⁻ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
        ENNReal.ofReal (InformationTheory.klFun (y k (mppHist seqTime seqMark k ω, p)).toReal)
          ∂(ennvolume.prod ν) := fun k =>
    measurable_setLIntegral_Ioc_seqTime _ k (hF.comp (hy k))
  rw [← lintegral_finsetSum _ fun k _ => hmeas k]
  have hinc : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous _ (hy n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)
  refine lintegral_congr_ae ?_
  filter_upwards [hinc] with ω hω
  exact (setLIntegral_mppPredFactor_eq_sum _ (fun u => ENNReal.ofReal
    (InformationTheory.klFun u.toReal)) hω n).symm

end Entropy

end ProbabilityTheory.MarkedPointProcess
