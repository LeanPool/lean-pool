/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovConverse
public import LeanPool.StochasticAnalysisToolkit.LocalDensityMartingale

/-!
# Girsanov's theorem for marked point processes: the converse on histories, and time infinity

Let `P = mppLaw G μ₀` be the law on the canonical space of the marked point process with initial
law `μ₀` and conditional laws of the next point `Gₙ(Yₙ)`, `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`, and
`Pʸ = mppLaw Gʸ μ₀` with `Gʸₙ = girsanovKernel Gₙ yₙ`.

**The converse on the histories.** `MarkedPointProcessGirsanovConverse` shows that a law `P'` with
`P'|σ(Yₙ) ≪ P|σ(Yₙ)` for every `n` is the marked point process law of its conditional laws `G'ₙ`,
with `G'ₙ(h) ≪ Gₙ(h)` only for `P'`-almost every history `h`, while the kernel form of the
converse, `G'ₙ = girsanovKernel Gₙ (hazardRnDeriv G'ₙ Gₙ)`, asks for `G'ₙ(h) ≪ Gₙ(h)` for every
`h`. The gap is closed by changing the factor on a null set: `markovHazardRnDeriv G'ₙ Gₙ` is
`hazardRnDeriv G'ₙ Gₙ` on the measurable set of histories where its Girsanov transform of `Gₙ(h)`
is a probability (`girsanovMarkovSet`, which contains every `h` with `G'ₙ(h) ≪ Gₙ(h)`), and
`hazardRnDeriv Gₙ Gₙ` elsewhere, whose transform of `Gₙ(h)` is `Gₙ(h)`. Its Girsanov kernel is
Markov everywhere and equals `G'ₙ` almost surely, and the conditional laws determine the law
(`eq_mppLaw_iff`).

**Time infinity.** With `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`, the Girsanov density martingale `L'` (an adapted
version of `L_t = mppGirsanovDensityAt G y t`) is a local density of `Pʸ` with respect to `P`, and
the martingale criterion applies: `Pʸ ≪ P` on `𝓕_∞` iff `L'` is uniformly integrable, in which case
`Pʸ = L'_∞ · P` on `𝓕_∞` with `L'_∞ = lim L'_n`, and `L'_t = E_P[dPʸ/dP|_{𝓕_∞} | 𝓕_t]`. The
abstract criterion is `absolutelyContinuous_iff_uniformIntegrable` (`LocalDensityMartingale`),
stated there for a filtration generating the σ-algebra; here `𝓕_∞` is a sub-σ-algebra, so the
measures are trimmed to it. Only the non-explosion of `Pʸ` is used, to have `E L_t = 1`; nothing is
assumed on `P`.

## Main results

* `markovHazardRnDeriv`, `isMarkovKernel_girsanovKernel_markovHazardRnDeriv`,
  `girsanovKernel_markovHazardRnDeriv_apply`: a factor whose Girsanov kernel is Markov and equals
  `κ'(x)` wherever `κ'(x) ≪ κ(x)`.
* `exists_eq_mppLaw_girsanovKernel_map`, `exists_eq_mppLaw_girsanovKernel`: **converse of
  Girsanov's theorem on the histories**: `P'|σ(Yₙ) ≪ P|σ(Yₙ)` for all `n` (and the same initial
  law) gives a measurable factor `y` with `P' = Pʸ`.
* `exists_trim_eq_withDensity_mppGirsanovDensityAt`: then `P' = L_t · P` on `𝓕_t` before the
  explosion of `P'`.
* `trim_eq_withDensity_limitProcess_of_uniformIntegrable`,
  `trim_absolutelyContinuous_of_uniformIntegrable`, `ae_eq_condExp_rnDeriv_trim`,
  `uniformIntegrable_of_trim_absolutelyContinuous`,
  `uniformIntegrable_iff_trim_absolutelyContinuous_nnreal`,
  `trim_eq_withDensity_limitProcess_of_uniformIntegrable_nnreal`: the martingale criterion for
  absolute continuity on `⨆ₜ 𝒢ₜ`, for a filtration that need not generate the σ-algebra.
* `uniformIntegrable_iff_girsanovKernel_absolutelyContinuous`,
  `exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff`: **`Pʸ ≪ P` on `𝓕_∞` iff the
  Girsanov density martingale is uniformly integrable**.
* `trim_mppLaw_girsanovKernel_iSup_eq_withDensity_limitProcess`,
  `ae_eq_condExp_rnDeriv_trim_mppLaw_girsanovKernel`: the density on `𝓕_∞` and the closure of the
  martingale.
* `exists_martingale_trim_eq_withDensity_and_uniformIntegrable_iff`: both together, for a
  non-explosive `P'` locally absolutely continuous on the histories.

Not done here: the comparison of `𝓕_∞` with the whole σ-algebra of the canonical space (they
differ by the information carried by the coordinates after an explosion or at `T = ∞`), and a
Kakutani-type dichotomy (`Pʸ ≪ P` or `Pʸ ⟂ P` on `𝓕_∞`) for marked point processes.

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

/-! ### A Markov version of the hazard Radon–Nikodym derivative -/

section Kernel

variable {E H : Type*} [MeasurableSpace E] [MeasurableSpace H]

/-- The Girsanov kernel at `x` only depends on the factor `y(x, ·)`. -/
theorem girsanovKernel_apply_congr (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {y y' : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hy : Measurable y) (hy' : Measurable y') {x : H}
    (h : ∀ q, y (x, q) = y' (x, q)) : girsanovKernel κ y x = girsanovKernel κ y' x := by
  rw [girsanovKernel_apply κ hy, girsanovKernel_apply κ hy',
    show (fun q => y (x, q)) = fun q => y' (x, q) from funext h]

variable [MeasurableSpace.CountableOrCountablyGenerated H (ℝ≥0∞ × E)]

/-- The histories `x` at which the Girsanov transform of `κ(x)` by `hazardRnDeriv κ' κ` is a
probability measure. It contains every `x` with `κ'(x) ≪ κ(x)`. -/
def girsanovMarkovSet (κ' κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ] : Set H :=
  {x | girsanovKernel κ (hazardRnDeriv κ' κ) x univ = 1}

theorem measurableSet_girsanovMarkovSet (κ' κ : Kernel H (ℝ≥0∞ × E))
    [IsSFiniteKernel κ] : MeasurableSet (girsanovMarkovSet κ' κ) :=
  (Kernel.measurable_coe _ MeasurableSet.univ) (measurableSet_singleton 1)

/-- **A Markov version of the hazard Radon–Nikodym derivative**: `hazardRnDeriv κ' κ` where its
Girsanov transform of `κ` is a probability (in particular where `κ' ≪ κ`), and
`hazardRnDeriv κ κ` elsewhere, whose Girsanov transform of `κ` is `κ` itself. -/
noncomputable def markovHazardRnDeriv (κ' κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    (p : H × (ℝ≥0∞ × E)) : ℝ≥0∞ :=
  open Classical in
  if p.1 ∈ girsanovMarkovSet κ' κ then hazardRnDeriv κ' κ p else hazardRnDeriv κ κ p

variable (κ' κ : Kernel H (ℝ≥0∞ × E))

theorem measurable_markovHazardRnDeriv [IsSFiniteKernel κ'] [IsSFiniteKernel κ] :
    Measurable (markovHazardRnDeriv κ' κ) := by
  classical
  exact Measurable.ite (measurable_fst (measurableSet_girsanovMarkovSet κ' κ))
    (measurable_hazardRnDeriv κ' κ) (measurable_hazardRnDeriv κ κ)

variable [MeasurableSingletonClass E] [IsMarkovKernel κ'] [IsMarkovKernel κ] {z₀ : E}

/-- Where `κ'(x) ≪ κ(x)`, the Girsanov transform of `κ(x)` by `markovHazardRnDeriv κ' κ` is
`κ'(x)` (`girsanovKernel_hazardRnDeriv_apply`). -/
theorem girsanovKernel_markovHazardRnDeriv_apply {x : H}
    (hL : ∀ t, markedHazard (κ x) ({t} ×ˢ univ) = 0) (h : κ' x ≪ κ x)
    (hz : ∀ᵐ q ∂(κ x), q.1 = ⊤ → q.2 = z₀) :
    girsanovKernel κ (markovHazardRnDeriv κ' κ) x = κ' x := by
  have hk := girsanovKernel_hazardRnDeriv_apply κ' κ hL h hz
  have hx : x ∈ girsanovMarkovSet κ' κ := by
    simp only [girsanovMarkovSet, mem_ofPred_eq, hk, measure_univ]
  rw [girsanovKernel_apply_congr κ (measurable_markovHazardRnDeriv κ' κ)
    (measurable_hazardRnDeriv κ' κ) fun q => ite_eq_left hx, hk]

/-- The Girsanov transform of `κ` by `markovHazardRnDeriv κ' κ` is a Markov kernel when the hazard
measures of `κ` have no atoms in time and `κ` puts the mark `z₀` at `t = ∞`. -/
theorem isMarkovKernel_girsanovKernel_markovHazardRnDeriv
    (hL : ∀ x t, markedHazard (κ x) ({t} ×ˢ univ) = 0)
    (hz : ∀ x, ∀ᵐ q ∂(κ x), q.1 = ⊤ → q.2 = z₀) :
    IsMarkovKernel (girsanovKernel κ (markovHazardRnDeriv κ' κ)) := by
  refine ⟨fun x => ⟨?_⟩⟩
  by_cases hx : x ∈ girsanovMarkovSet κ' κ
  · rw [girsanovKernel_apply_congr κ (measurable_markovHazardRnDeriv κ' κ)
      (measurable_hazardRnDeriv κ' κ) fun q => ite_eq_left hx]
    exact hx
  · rw [girsanovKernel_apply_congr κ (measurable_markovHazardRnDeriv κ' κ)
      (measurable_hazardRnDeriv κ κ) fun q => ite_eq_right hx,
      girsanovKernel_hazardRnDeriv_apply κ κ (hL x) Measure.AbsolutelyContinuous.rfl (hz x),
      measure_univ]

end Kernel

/-! ### The converse of Girsanov's theorem on the histories -/

section Converse

variable {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}

/-- **Converse of Girsanov's theorem on the histories** (Jacod 1975, §5). Let `P = mppLaw G μ₀`,
with the hazard measures of the `Gₙ(h)` without atoms in time and `Gₙ(h)` putting the mark `z₀` at
`t = ∞`. If a probability `P'` on the canonical space satisfies `P'|σ(Yₙ) ≪ P|σ(Yₙ)` for every
`n`, then `P'` is the Girsanov transform of the marked point process law with kernels `Gₙ` and
the initial law of `P'`: there is a measurable factor `y` with Markov kernels
`Gʸₙ = girsanovKernel Gₙ yₙ` and `P' = mppLaw Gʸ (law of (T₀, Z₀) under P')`. Moreover `yₙ` is the
hazard Radon–Nikodym derivative `hazardRnDeriv G'ₙ Gₙ` of the conditional laws `G'ₙ` of `P'`, for
`P'`-almost every history. -/
theorem exists_eq_mppLaw_girsanovKernel_map [StandardBorelSpace E] [Nonempty E]
    [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {z₀ : E}
    (hL : ∀ n x t, markedHazard (G n x) ({t} ×ˢ univ) = 0)
    (hz : ∀ n x, ∀ᵐ q ∂(G n x), q.1 = ⊤ → q.2 = z₀)
    {P' : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure P']
    (hac : ∀ n, P'.map (mppHist seqTime seqMark n) ≪
      (mppLaw G μ₀).map (mppHist seqTime seqMark n)) :
    ∃ y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞, (∀ n, Measurable (y n)) ∧
      (∀ n, ∀ᵐ h ∂(P'.map (mppHist seqTime seqMark n)), ∀ q, y n (h, q) =
        hazardRnDeriv (condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) P')
          (G n) (h, q)) ∧
      ∃ _ : ∀ n, IsMarkovKernel (girsanovKernel (G n) (y n)),
        P' = mppLaw (fun n => girsanovKernel (G n) (y n)) (P'.map fun ω => ω 0) := by
  obtain ⟨-, hK⟩ := eq_mppLaw_condDistrib_and_ae_absolutelyContinuous hac
  set K := fun n => condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) P'
    with hKdef
  have hM : ∀ n, IsMarkovKernel (girsanovKernel (G n) (markovHazardRnDeriv (K n) (G n))) :=
    fun n => isMarkovKernel_girsanovKernel_markovHazardRnDeriv (K n) (G n) (hL n) (hz n)
  have : IsProbabilityMeasure (P'.map fun ω => ω 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  refine ⟨fun n => markovHazardRnDeriv (K n) (G n),
    fun n => measurable_markovHazardRnDeriv (K n) (G n), fun n => ?_, hM, ?_⟩
  · filter_upwards [hK n] with h hh q
    have hx : h ∈ girsanovMarkovSet (K n) (G n) := by
      simp only [girsanovMarkovSet, mem_ofPred_eq,
        girsanovKernel_hazardRnDeriv_apply (K n) (G n) (hL n h) hh (hz n h), measure_univ]
    exact ite_eq_left hx
  · refine eq_mppLaw_iff.2 ⟨rfl, fun n => ?_⟩
    filter_upwards [hK n] with h hh
    exact (girsanovKernel_markovHazardRnDeriv_apply (K n) (G n) (hL n h) hh (hz n h)).symm

/-- **Converse of Girsanov's theorem on the histories, same initial law** (Jacod 1975, §5): if
moreover `(T₀, Z₀)` has law `μ₀` under `P'`, then `P' = Pʸ = mppLaw Gʸ μ₀`. -/
theorem exists_eq_mppLaw_girsanovKernel [StandardBorelSpace E] [Nonempty E]
    [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {z₀ : E}
    (hL : ∀ n x t, markedHazard (G n x) ({t} ×ˢ univ) = 0)
    (hz : ∀ n x, ∀ᵐ q ∂(G n x), q.1 = ⊤ → q.2 = z₀)
    {P' : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure P']
    (hac : ∀ n, P'.map (mppHist seqTime seqMark n) ≪
      (mppLaw G μ₀).map (mppHist seqTime seqMark n))
    (h0 : P'.map (fun ω => ω 0) = μ₀) :
    ∃ y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞, (∀ n, Measurable (y n)) ∧
      ∃ _ : ∀ n, IsMarkovKernel (girsanovKernel (G n) (y n)),
        P' = mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ := by
  obtain ⟨y, hy, -, hM, hP⟩ := exists_eq_mppLaw_girsanovKernel_map hL hz hac
  refine ⟨y, hy, hM, ?_⟩
  rw [hP]
  simp_rw [h0]

/-- **Converse of Girsanov's theorem with the density on `𝓕_t`** (Jacod 1975, §5). Under the
hypotheses of `exists_eq_mppLaw_girsanovKernel`, with moreover each `Gₙ(h)` carried by
`{T > Tₙ(h)} ∪ {T = ∞}`, there is a measurable factor `y` such that, at every time `t` before
which `P'` does not explode, `P' = L_t · P` on `𝓕_t`, with `L_t = mppGirsanovDensityAt G y t`. -/
theorem exists_trim_eq_withDensity_mppGirsanovDensityAt [StandardBorelSpace E] [Nonempty E]
    [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {z₀ : E}
    (hL : ∀ n x t, markedHazard (G n x) ({t} ×ˢ univ) = 0)
    (hz : ∀ n x, ∀ᵐ q ∂(G n x), q.1 = ⊤ → q.2 = z₀)
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    {P' : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure P']
    (hac : ∀ n, P'.map (mppHist seqTime seqMark n) ≪
      (mppLaw G μ₀).map (mppHist seqTime seqMark n))
    (h0 : P'.map (fun ω => ω 0) = μ₀) :
    ∃ y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞, (∀ n, Measurable (y n)) ∧
      ∀ t : ℝ≥0∞, (∀ᵐ ω ∂P', ∃ n, t < seqTime n ω) →
        P'.trim ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) =
          ((mppLaw G μ₀).withDensity (mppGirsanovDensityAt G y t)).trim
            ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) := by
  obtain ⟨y, hy, hM, hP⟩ := exists_eq_mppLaw_girsanovKernel hL hz hac h0
  refine ⟨y, hy, fun t hexpl => ?_⟩
  rw [hP] at hexpl ⊢
  exact trim_mppLaw_girsanovKernel hy hG hexpl

end Converse

/-! ### Local densities and absolute continuity on `𝓕_∞ = ⨆ₙ 𝓕ₙ` -/

section LocalDensity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ρ : Measure Ω} [IsFiniteMeasure μ]
  [IsFiniteMeasure ρ]

/-- **Uniform integrability gives a density on `𝓕_∞`.** If `ρ = Λₙ · μ` on `ℱₙ` for every `n` and
`Λ` is uniformly integrable, then `ρ = Λ_∞ · μ` on `𝓕_∞ = ⨆ₙ ℱₙ`, with `Λ_∞` the limit process.
Unlike `eq_withDensity_limitProcess_of_uniformIntegrable`, `ℱ` need not generate the
σ-algebra. -/
theorem trim_eq_withDensity_limitProcess_of_uniformIntegrable {ℱ : Filtration ℕ mΩ}
    {Λ : ℕ → Ω → ℝ} (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n)) (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ)
    (hUI : UniformIntegrable Λ 1 μ) :
    ρ.trim (iSup_le ℱ.le) =
      (μ.withDensity fun x => ENNReal.ofReal (ℱ.limitProcess Λ μ x)).trim (iSup_le ℱ.le) := by
  have hmart := martingale_of_localDensity hm hnn hρ
  set g := ℱ.limitProcess Λ μ
  have hgint : Integrable g μ :=
    memLp_one_iff_integrable.mp
      (Filtration.memLp_limitProcess_of_eLpNorm_bdd (𝓕 := ℱ)
        hUI.aestronglyMeasurable hUI.iSup_eLpNorm_lt (by simp))
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hmart.submartingale.ae_tendsto_limitProcess hUI.iSup_eLpNorm_lt] with x hx
    exact ge_of_tendsto' hx fun n => hnn n x
  have hset : ∀ n s, MeasurableSet[ℱ n] s →
      ρ s = μ.withDensity (fun x => ENNReal.ofReal (g x)) s := by
    intro n s hs
    rw [withDensity_apply _ (ℱ.le n s hs), ← ofReal_integral_eq_lintegral_ofReal
      hgint.integrableOn (ae_restrict_of_ae hg0), ← setIntegral_condExp (ℱ.le n) hgint hs,
      ← setIntegral_congr_ae (ℱ.le n s hs) ?_, setIntegral_localDensity hm hnn hρ hs,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ρ s)]
    filter_upwards [hmart.ae_eq_condExp_limitProcess hUI n] with x hx _
    exact hx
  have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)) :=
    isFiniteMeasure_withDensity_ofReal hgint.2
  have hpi : IsPiSystem {s | ∃ n, MeasurableSet[ℱ n] s} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _ (fun n => (ℱ n).isPiSystem_measurableSet)
      fun _ _ => ℱ.mono
  have hle : ∀ n s, MeasurableSet[ℱ n] s → MeasurableSet[⨆ n, ℱ n] s := fun n s hs =>
    le_iSup (fun n => (ℱ n : MeasurableSpace Ω)) n s hs
  refine ext_of_generate_finite (m0 := ⨆ n, ℱ n) _ (MeasurableSpace.measurableSpace_iSup_eq _)
    hpi (fun s ⟨n, hs⟩ => ?_) ?_
  · rw [trim_measurableSet_eq _ (hle n s hs), trim_measurableSet_eq _ (hle n s hs)]
    exact hset n s hs
  · rw [trim_measurableSet_eq _ MeasurableSet.univ, trim_measurableSet_eq _ MeasurableSet.univ]
    exact hset 0 _ MeasurableSet.univ

/-- **Uniform integrability implies absolute continuity on `𝓕_∞ = ⨆ₙ ℱₙ`.** -/
theorem trim_absolutelyContinuous_of_uniformIntegrable {ℱ : Filtration ℕ mΩ}
    {Λ : ℕ → Ω → ℝ} (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n)) (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ)
    (hUI : UniformIntegrable Λ 1 μ) : ρ.trim (iSup_le ℱ.le) ≪ μ.trim (iSup_le ℱ.le) := by
  rw [trim_eq_withDensity_limitProcess_of_uniformIntegrable hm hnn hρ hUI]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [trim_measurableSet_eq _ hs] at h0 ⊢
  exact withDensity_absolutelyContinuous _ _ h0

/-- **Absolute continuity on `𝓕_∞` identifies the local densities**: if `ρ = Ψₜ · μ` on `𝒢ₜ`
for every `t` and `ρ ≪ μ` on `𝓕_∞ = ⨆ₜ 𝒢ₜ`, then `Ψₜ = E_μ[dρ/dμ|_{𝓕_∞} | 𝒢ₜ]`. -/
theorem ae_eq_condExp_rnDeriv_trim {ι : Type*} [Preorder ι] {𝒢 : Filtration ι mΩ}
    {Ψ : ι → Ω → ℝ} (hm : ∀ t, StronglyMeasurable[𝒢 t] (Ψ t)) (hnn : ∀ t ω, 0 ≤ Ψ t ω)
    (hρ : ∀ t s, MeasurableSet[𝒢 t] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Ψ t x) ∂μ)
    (hac : ρ.trim (iSup_le 𝒢.le) ≪ μ.trim (iSup_le 𝒢.le)) (t : ι) :
    Ψ t =ᵐ[μ] μ[fun ω => ((ρ.trim (iSup_le 𝒢.le)).rnDeriv (μ.trim (iSup_le 𝒢.le)) ω).toReal |
      𝒢 t] := by
  have hle := iSup_le 𝒢.le
  have hD : StronglyMeasurable[⨆ t, 𝒢 t] fun ω =>
      ((ρ.trim hle).rnDeriv (μ.trim hle) ω).toReal :=
    (@Measure.measurable_rnDeriv _ (⨆ t, 𝒢 t) _ _).ennreal_toReal.stronglyMeasurable
  have hDint : Integrable (fun ω => ((ρ.trim hle).rnDeriv (μ.trim hle) ω).toReal) μ :=
    integrable_of_integrable_trim hle Measure.integrable_toReal_rnDeriv
  have hint : Integrable (Ψ t) μ := by
    have h := hρ t Set.univ .univ
    rw [Measure.restrict_univ] at h
    refine (integrable_toReal_of_lintegral_ne_top
      ((hm t).mono (𝒢.le t)).measurable.ennreal_ofReal.aemeasurable
      (h ▸ measure_ne_top ρ _)).congr (.of_forall fun x => ?_)
    exact ENNReal.toReal_ofReal (hnn t x)
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le t) hDint
    (fun s _ _ => hint.integrableOn) (fun s hs _ => ?_) (hm t).aestronglyMeasurable
  have hs' : MeasurableSet[⨆ t, 𝒢 t] s := le_iSup (fun t => (𝒢 t : MeasurableSpace Ω)) t s hs
  rw [setIntegral_trim hle hD hs', Measure.setIntegral_toReal_rnDeriv hac,
    measureReal_def, trim_measurableSet_eq _ hs', integral_eq_lintegral_of_nonneg_ae
      (.of_forall (hnn t)) ((hm t).mono (𝒢.le t)).aestronglyMeasurable, ← hρ t s hs]

/-- **Absolute continuity on `𝓕_∞` implies uniform integrability** of the local densities, for
any time set. -/
theorem uniformIntegrable_of_trim_absolutelyContinuous {ι : Type*} [Preorder ι]
    {𝒢 : Filtration ι mΩ} {Ψ : ι → Ω → ℝ} (hm : ∀ t, StronglyMeasurable[𝒢 t] (Ψ t))
    (hnn : ∀ t ω, 0 ≤ Ψ t ω)
    (hρ : ∀ t s, MeasurableSet[𝒢 t] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Ψ t x) ∂μ)
    (hac : ρ.trim (iSup_le 𝒢.le) ≪ μ.trim (iSup_le 𝒢.le)) : UniformIntegrable Ψ 1 μ :=
  ((integrable_of_integrable_trim (iSup_le 𝒢.le) Measure.integrable_toReal_rnDeriv
    ).uniformIntegrable_condExp 𝒢.le).ae_eq fun t =>
      (ae_eq_condExp_rnDeriv_trim hm hnn hρ hac t).symm

/-- A filtration indexed by `ℝ≥0`, sampled at the integer times. -/
def _root_.ProbabilityTheory.natFiltration (ℱ : Filtration ℝ≥0 mΩ) : Filtration ℕ mΩ where
  seq n := ℱ n
  mono' _ _ h := ℱ.mono (Nat.cast_le.2 h)
  le' n := ℱ.le n

/-- Sampling a filtration indexed by `ℝ≥0` at the integer times does not change `𝓕_∞`. -/
theorem iSup_natFiltration_eq (𝒢 : Filtration ℝ≥0 mΩ) :
    ⨆ n, natFiltration 𝒢 n = ⨆ t, 𝒢 t := by
  refine le_antisymm (iSup_le fun n => le_iSup (fun t => (𝒢 t : MeasurableSpace Ω)) n) ?_
  exact iSup_le fun t => (𝒢.mono (Nat.le_ceil t)).trans
    (le_iSup (fun n => (natFiltration 𝒢 n : MeasurableSpace Ω)) ⌈t⌉₊)

/-- **Martingale criterion for absolute continuity on `𝓕_∞`, continuous time.** If `ρ = Ψₜ · μ`
on `𝒢ₜ` for every `t ∈ [0, ∞)`, then `ρ ≪ μ` on `𝓕_∞ = ⨆ₜ 𝒢ₜ` iff `(Ψₜ)_{t ≥ 0}` is uniformly
integrable. -/
theorem uniformIntegrable_iff_trim_absolutelyContinuous_nnreal {𝒢 : Filtration ℝ≥0 mΩ}
    {Ψ : ℝ≥0 → Ω → ℝ} (hm : ∀ t, StronglyMeasurable[𝒢 t] (Ψ t)) (hnn : ∀ t ω, 0 ≤ Ψ t ω)
    (hρ : ∀ t s, MeasurableSet[𝒢 t] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Ψ t x) ∂μ) :
    UniformIntegrable Ψ 1 μ ↔ ρ.trim (iSup_le 𝒢.le) ≪ μ.trim (iSup_le 𝒢.le) := by
  refine ⟨fun hUI => ?_, uniformIntegrable_of_trim_absolutelyContinuous hm hnn hρ⟩
  have hUIn : UniformIntegrable (fun n : ℕ => Ψ n) 1 μ :=
    ⟨hUI.unifIntegrable.comp _,
      (iSup_comp_le (fun t => eLpNorm (Ψ t) 1 μ) _).trans_lt hUI.iSup_eLpNorm_lt⟩
  have h := trim_absolutelyContinuous_of_uniformIntegrable (ℱ := natFiltration 𝒢)
    (Λ := fun n : ℕ => Ψ n) (fun n => hm n) (fun n => hnn n) (fun n => hρ n) hUIn
  have heq := iSup_natFiltration_eq 𝒢
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have hs' : MeasurableSet[⨆ n, natFiltration 𝒢 n] s := heq ▸ hs
  rw [trim_measurableSet_eq _ hs] at h0 ⊢
  have := h (s := s) (by rw [trim_measurableSet_eq _ hs']; exact h0)
  rwa [trim_measurableSet_eq _ hs'] at this

/-- **Uniform integrability gives a density on `𝓕_∞`, continuous time.** If `ρ = Ψₜ · μ` on `𝒢ₜ`
for every `t ∈ [0, ∞)` and `(Ψₜ)_{t ≥ 0}` is uniformly integrable, then `ρ = Ψ_∞ · μ` on
`𝓕_∞ = ⨆ₜ 𝒢ₜ`, where `Ψ_∞` is the limit process of the sampled martingale `(Ψₙ)_{n ∈ ℕ}`. -/
theorem trim_eq_withDensity_limitProcess_of_uniformIntegrable_nnreal {𝒢 : Filtration ℝ≥0 mΩ}
    {Ψ : ℝ≥0 → Ω → ℝ} (hm : ∀ t, StronglyMeasurable[𝒢 t] (Ψ t)) (hnn : ∀ t ω, 0 ≤ Ψ t ω)
    (hρ : ∀ t s, MeasurableSet[𝒢 t] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Ψ t x) ∂μ)
    (hUI : UniformIntegrable Ψ 1 μ) :
    ρ.trim (iSup_le 𝒢.le) = (μ.withDensity fun x => ENNReal.ofReal
      ((natFiltration 𝒢).limitProcess (fun n : ℕ => Ψ n) μ x)).trim (iSup_le 𝒢.le) := by
  have hUIn : UniformIntegrable (fun n : ℕ => Ψ n) 1 μ :=
    ⟨hUI.unifIntegrable.comp _,
      (iSup_comp_le (fun t => eLpNorm (Ψ t) 1 μ) _).trans_lt hUI.iSup_eLpNorm_lt⟩
  have h := trim_eq_withDensity_limitProcess_of_uniformIntegrable
    (ℱ := natFiltration 𝒢) (Λ := fun n : ℕ => Ψ n) (fun n => hm n) (fun n => hnn n)
    (fun n => hρ n) hUIn
  have heq := iSup_natFiltration_eq 𝒢
  refine @Measure.ext _ (⨆ t, 𝒢 t) _ _ fun s hs => ?_
  have hs' : MeasurableSet[⨆ n, natFiltration 𝒢 n] s := heq ▸ hs
  have := congrArg (fun ν : @Measure Ω (⨆ n, natFiltration 𝒢 n) => ν s) h
  rwa [trim_measurableSet_eq _ hs', trim_measurableSet_eq _ hs', ← trim_measurableSet_eq _ hs,
    ← trim_measurableSet_eq (iSup_le 𝒢.le) hs] at this

end LocalDensity

/-! ### The Girsanov density martingale at time infinity -/

section Infinity

variable {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} [∀ n, IsMarkovKernel (G n)]
  [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀] {L : ℝ≥0 → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞}

/-- **`L_t` is a local density of `Pʸ` with respect to `P`.** If `Pʸ` does not explode, then for
every version `L'_t` of the Girsanov density `L_t`, `Pʸ(F) = ∫_F L'_t dP` for `F ∈ 𝓕_t`, with
`L'_t` read as a real number. -/
theorem mppLaw_girsanovKernel_eq_setLIntegral_ofReal_toReal (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀),
      ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    (hL : ∀ t, L t =ᵐ[mppLaw G μ₀] mppGirsanovDensityAt G y t) (t : ℝ≥0)
    {s : Set (ℕ → ℝ≥0∞ × E)}
    (hs : MeasurableSet[mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark t] s) :
    mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ s =
      ∫⁻ ω in s, ENNReal.ofReal (L t ω).toReal ∂(mppLaw G μ₀) := by
  have hfin : ∫⁻ ω, mppGirsanovDensityAt G y t ω ∂(mppLaw G μ₀) ≠ ⊤ := by
    rw [lintegral_mppGirsanovDensityAt hy hG]
    exact measure_ne_top _ _
  rw [mppLaw_girsanovKernel_eq_setLIntegral hy hG (hexpl t) hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hL t, ae_lt_top (measurable_mppGirsanovDensityAt hy t) hfin] with ω h1 h2
  rw [h1, ENNReal.ofReal_toReal h2.ne]

/-- **Girsanov at time infinity** (Jacod 1975, §5). Let `P = mppLaw G μ₀` and
`Pʸ = mppLaw Gʸ μ₀`, `Gʸₙ = girsanovKernel Gₙ yₙ`, with Markov kernels, each `Gₙ(h)` carried by
`{T > Tₙ(h)} ∪ {T = ∞}`, and `Pʸ` non-explosive. For any `𝓕_t`-adapted version `L'` of the
Girsanov density, `Pʸ ≪ P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t` iff `(L'_t)_{t ≥ 0}` is uniformly
integrable. -/
theorem uniformIntegrable_iff_girsanovKernel_absolutelyContinuous
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀),
      ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    (hLm : ∀ t, StronglyMeasurable[mppFiltrationNNReal (measurable_seqTime (E := E))
      measurable_seqMark t] fun ω => (L t ω).toReal)
    (hL : ∀ t, L t =ᵐ[mppLaw G μ₀] mppGirsanovDensityAt G y t) :
    UniformIntegrable (fun t ω => (L t ω).toReal) 1 (mppLaw G μ₀) ↔
      (mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
        (mppLaw G μ₀).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) :=
  uniformIntegrable_iff_trim_absolutelyContinuous_nnreal
    (𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark)
    (Ψ := fun t ω => (L t ω).toReal)
    (ρ := mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀) (μ := mppLaw G μ₀) hLm
    (fun _ _ => ENNReal.toReal_nonneg)
    fun t _ hs => mppLaw_girsanovKernel_eq_setLIntegral_ofReal_toReal hy hG hexpl hL t hs

/-- **The density on `𝓕_∞`.** Under the hypotheses of
`uniformIntegrable_iff_girsanovKernel_absolutelyContinuous`, if `L'` is uniformly
integrable, then `Pʸ = L'_∞ · P` on `𝓕_∞`, where `L'_∞ = lim L'_n` is the limit process of the
sampled martingale `(L'_n)_{n ∈ ℕ}`. -/
theorem trim_mppLaw_girsanovKernel_iSup_eq_withDensity_limitProcess
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀),
      ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    (hLm : ∀ t, StronglyMeasurable[mppFiltrationNNReal (measurable_seqTime (E := E))
      measurable_seqMark t] fun ω => (L t ω).toReal)
    (hL : ∀ t, L t =ᵐ[mppLaw G μ₀] mppGirsanovDensityAt G y t)
    (hUI : UniformIntegrable (fun t ω => (L t ω).toReal) 1 (mppLaw G μ₀)) :
    (mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) =
      ((mppLaw G μ₀).withDensity fun ω => ENNReal.ofReal
        ((natFiltration (mppFiltrationNNReal (measurable_seqTime (E := E))
          measurable_seqMark)).limitProcess (fun (n : ℕ) ω => (L n ω).toReal) (mppLaw G μ₀)
            ω)).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) :=
  trim_eq_withDensity_limitProcess_of_uniformIntegrable_nnreal
    (𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark)
    (Ψ := fun t ω => (L t ω).toReal)
    (ρ := mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀) (μ := mppLaw G μ₀) hLm
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun t _ hs => mppLaw_girsanovKernel_eq_setLIntegral_ofReal_toReal hy hG hexpl hL t hs) hUI

/-- **Absolute continuity on `𝓕_∞` identifies the density martingale**: under the hypotheses of
`uniformIntegrable_iff_girsanovKernel_absolutelyContinuous`, if `Pʸ ≪ P` on `𝓕_∞`,
then `L'_t = E_P[dPʸ/dP|_{𝓕_∞} | 𝓕_t]` for every `t`. -/
theorem ae_eq_condExp_rnDeriv_trim_mppLaw_girsanovKernel
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀),
      ∃ n, (t : ℝ≥0∞) < seqTime n ω)
    (hLm : ∀ t, StronglyMeasurable[mppFiltrationNNReal (measurable_seqTime (E := E))
      measurable_seqMark t] fun ω => (L t ω).toReal)
    (hL : ∀ t, L t =ᵐ[mppLaw G μ₀] mppGirsanovDensityAt G y t)
    (hac : (mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
        (mppLaw G μ₀).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le))
    (t : ℝ≥0) :
    (fun ω => (L t ω).toReal) =ᵐ[mppLaw G μ₀] (mppLaw G μ₀)[fun ω =>
      (((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)
          ).rnDeriv ((mppLaw G μ₀).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le))
        ω).toReal | mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark t] :=
  ae_eq_condExp_rnDeriv_trim
    (𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark)
    (Ψ := fun t ω => (L t ω).toReal)
    (ρ := mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀) (μ := mppLaw G μ₀) hLm
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun t _ hs => mppLaw_girsanovKernel_eq_setLIntegral_ofReal_toReal hy hG hexpl hL t hs) hac t

/-- **The Girsanov density martingale and time infinity** (Jacod 1975, §5). Under the
hypotheses of `exists_martingale_mppGirsanovDensityAt` (Markov kernels, `Gₙ(h)` carried by
`{T > Tₙ(h)} ∪ {T = ∞}`, `Pʸ` non-explosive), there is a version `L'` of the Girsanov density which
is a real `P`-martingale for the natural filtration, and `Pʸ ≪ P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t` iff this
martingale is uniformly integrable. -/
theorem exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀),
      ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    ∃ L : ℝ≥0 → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
      (∀ t, L t =ᵐ[mppLaw G μ₀] mppGirsanovDensityAt G y t) ∧
      Martingale (fun t ω => (L t ω).toReal)
        (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark) (mppLaw G μ₀) ∧
      (UniformIntegrable (fun t ω => (L t ω).toReal) 1 (mppLaw G μ₀) ↔
        (mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).trim
            (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
          (mppLaw G μ₀).trim
            (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E))
              measurable_seqMark).le)) := by
  obtain ⟨L, hL, hmart⟩ := exists_martingale_mppGirsanovDensityAt hy hG hexpl
  exact ⟨L, hL, hmart,
    uniformIntegrable_iff_girsanovKernel_absolutelyContinuous hy hG hexpl
      (fun t => hmart.stronglyAdapted t) hL⟩

end Infinity

/-! ### The converse and time infinity together -/

section ConverseInfinity

variable {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}

/-- **Local absolute continuity and absolute continuity at infinity** (Jacod 1975, §5). Let
`P = mppLaw G μ₀`, with the hazard measures of the `Gₙ(h)` without atoms in time, `Gₙ(h)` carried
by `{T > Tₙ(h)} ∪ {T = ∞}` and putting the mark `z₀` at `t = ∞`. Let `P'` be a non-explosive
probability on the canonical space with `P'|σ(Yₙ) ≪ P|σ(Yₙ)` for every `n` and initial law `μ₀`.
Then there are a measurable factor `y` and an `𝓕_t`-martingale `L'` under `P`, a version of the
Girsanov density `L_t = mppGirsanovDensityAt G y t`, such that `P' = L'_t · P` on `𝓕_t` for every
`t ≥ 0`, and `P' ≪ P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t` iff `L'` is uniformly integrable. -/
theorem exists_martingale_trim_eq_withDensity_and_uniformIntegrable_iff [StandardBorelSpace E]
    [Nonempty E] [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
    {z₀ : E} (hL : ∀ n x t, markedHazard (G n x) ({t} ×ˢ univ) = 0)
    (hz : ∀ n x, ∀ᵐ q ∂(G n x), q.1 = ⊤ → q.2 = z₀)
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    {P' : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure P']
    (hac : ∀ n, P'.map (mppHist seqTime seqMark n) ≪
      (mppLaw G μ₀).map (mppHist seqTime seqMark n))
    (h0 : P'.map (fun ω => ω 0) = μ₀)
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂P', ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    ∃ y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞, (∀ n, Measurable (y n)) ∧
      ∃ L : ℝ≥0 → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
        (∀ t, L t =ᵐ[mppLaw G μ₀] mppGirsanovDensityAt G y t) ∧
        Martingale (fun t ω => (L t ω).toReal)
          (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark) (mppLaw G μ₀) ∧
        (∀ t : ℝ≥0,
          P'.trim ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) =
            ((mppLaw G μ₀).withDensity (L t)).trim
              ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t)) ∧
        (UniformIntegrable (fun t ω => (L t ω).toReal) 1 (mppLaw G μ₀) ↔
          P'.trim
              (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
            (mppLaw G μ₀).trim
              (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E))
                measurable_seqMark).le)) := by
  obtain ⟨y, hy, hM, hP⟩ := exists_eq_mppLaw_girsanovKernel hL hz hac h0
  rw [hP] at hexpl ⊢
  obtain ⟨L, hLae, hmart, hiff⟩ := exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff
    hy hG hexpl
  refine ⟨y, hy, L, hLae, hmart, fun t => ?_, hiff⟩
  rw [trim_mppLaw_girsanovKernel hy hG (hexpl t), withDensity_congr_ae (hLae t)]

end ConverseInfinity

end ProbabilityTheory.MarkedPointProcess
