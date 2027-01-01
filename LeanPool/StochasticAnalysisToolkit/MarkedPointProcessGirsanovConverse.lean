/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovFiltration
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationIntegrable
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessUniqueness
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# The Girsanov density as a martingale, and the converse of Girsanov's theorem

Let `P = mppLaw G μ₀` be the law on the canonical space of the marked point process with initial
law `μ₀` and conditional laws of the next point `Gₙ(Yₙ)`, `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`, and
`Pʸ = mppLaw Gʸ μ₀` with `Gʸₙ = girsanovKernel Gₙ yₙ`. The file
`MarkedPointProcessGirsanovFiltration` gives the density `L_t` (`mppGirsanovDensityAt`) of `Pʸ`
with respect to `P` on the natural filtration `𝓕_t`, but not its `𝓕_t`-measurability: on the
canonical space the points are increasing only on the event `mppIncreasing`, which is not in `𝓕_t`.

**Adaptedness.** The fixed-time trace argument is analogous to the one in the proof of Jacod's
Lemma 3.2 (1975). The reverse trace inclusion (`measurableSet_inter_mppStratum`) requires the
points to increase for every outcome. We apply it on the subtype `mppIncreasing` of the canonical
space, where they do, and note that the natural filtration of the restricted process is the
pullback of `𝓕_t` (`mppFiltration_comp`). By Doob–Dynkin, `L_t` then agrees on `mppIncreasing`
with an `𝓕_t`-measurable function, hence `P`-almost surely, since `P` is carried by
`mppIncreasing`. With `E L_t ≤ 1` and the integrated martingale property, this version of `L` is a
real martingale on `[0, ∞)` when `Pʸ` does not explode.

**Converse.** If `P' = mppLaw G' μ₀` with `G'ₙ(h) ≪ Gₙ(h)` for every history `h`, then
`G'ₙ = Gʸₙ` for the factor `yₙ = dL_{G'ₙ} / dL_{Gₙ}`, the Radon–Nikodym derivative of the hazard
measures, written with the measurable Radon–Nikodym derivative of kernels:
`yₙ(h, t, z) = (dG'ₙ(h)/dGₙ(h))(t, z) Gₙ(h)([t, ∞] × E) / G'ₙ(h)([t, ∞] × E)`
(`hazardRnDeriv`). So `P' = Pʸ`, and `P'` has density `L_t` with respect to `P` on `𝓕_t` as long
as `P'` does not explode. This route goes through the kernels and needs no stochastic calculus.
Conversely, a law `P'` on the canonical space with `P'|σ(Yₙ) ≪ P|σ(Yₙ)` for every `n` is the
marked point process law built from its own conditional laws `G'ₙ`, and `G'ₙ(h) ≪ Gₙ(h)` for
`P'`-almost every `h`.

## Main results

* `mppFiltration_comp`: the natural filtration of `(Tₙ ∘ f, Zₙ ∘ f)` is the pullback by `f`.
* `measurable_tsum_indicator_mppStratum`: for increasing points, `∑ₙ 1{Tₙ ≤ t < Tₙ₊₁} fₙ(Yₙ)` is
  `𝓕_t`-measurable.
* `exists_measurable_mppFiltration_eq_tsum_indicator`,
  `exists_measurable_mppFiltration_eq_mppGirsanovDensityAt`: on the canonical space, such sums,
  and `L_t` in particular, agree on `mppIncreasing` with an `𝓕_t`-measurable function.
* `exists_martingale_mppGirsanovDensityAt`: if `Pʸ` does not explode, a version of `L` is a
  real `P`-martingale for the natural filtration.
* `markedHazard_absolutelyContinuous`: `G' ≪ G` implies `L_{G'} ≪ L_G`.
* `withDensity_hazardRnDeriv`: `y L_{κ(x)} = L_{κ'(x)}` for `y = hazardRnDeriv κ' κ`.
* `girsanovKernel_hazardRnDeriv_apply`, `girsanovKernel_hazardRnDeriv`: **converse of Girsanov's
  theorem, kernel form**: `G'ₙ ≪ Gₙ` implies `G'ₙ = girsanovKernel Gₙ yₙ`.
* `trim_mppLaw_eq_withDensity_of_absolutelyContinuous`: then `P' = L_t · P` on `𝓕_t` if `P'`
  does not explode before `t`.
* `eq_mppLaw_condDistrib_and_ae_absolutelyContinuous`: a law absolutely continuous with respect
  to `P` on every `σ(Yₙ)` is a marked point process law whose kernels are almost surely absolutely
  continuous with respect to the `Gₙ`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Lemma 3.3, §5).
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer (1979), doi:10.1007/BFb0064907.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Pulling back the natural filtration -/

section Pullback

variable {E Ω Ω' : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
  {mΩ' : MeasurableSpace Ω'} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

/-- The natural filtration of the process `(Tₙ ∘ f, Zₙ ∘ f)` is the pullback by `f` of the natural
filtration of `(Tₙ, Zₙ)`. -/
theorem mppFiltration_comp (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    {f : Ω' → Ω} (hf : Measurable f) (t : ℝ≥0∞) :
    mppFiltration (T := fun n => T n ∘ f) (Z := fun n => Z n ∘ f) (fun n => (hT n).comp hf)
        (fun n => (hZ n).comp hf) t =
      (mppFiltration hT hZ t).comap f := by
  change MeasurableSpace.comap _ _ ⊔ MeasurableSpace.comap _ _ =
    (MeasurableSpace.comap _ _ ⊔ MeasurableSpace.comap _ _).comap f
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  rfl

/-- If the points are increasing for every outcome, a sum over the strata
`∑ₙ 1{Tₙ ≤ t < Tₙ₊₁} fₙ(Yₙ)` is `𝓕_t`-measurable. -/
theorem measurable_tsum_indicator_mppStratum (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {f : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (t : ℝ≥0∞) :
    Measurable[mppFiltration hT hZ t] fun ω =>
      ∑' n, (mppStratum T n t).indicator (fun ω => f n (mppHist T Z n ω)) ω := by
  refine @Measurable.tsum Ω ℝ≥0∞ ℕ (mppFiltration hT hZ t) _ _ _ _ _ _ _ _ _ _ _ _ fun n => ?_
  intro U hU
  rw [indicator_preimage]
  exact (measurableSet_inter_mppStratum hT hZ hinc n t ⟨_, hf n hU, rfl⟩).union
    (((@measurable_const ℝ≥0∞ Ω _ (mppFiltration hT hZ t) 0) hU).diff
      (measurableSet_mppStratum hT hZ hinc n t))

end Pullback

/-! ### Adaptedness on the canonical space -/

section Canonical

variable {E : Type*} [MeasurableSpace E]

/-- **An `𝓕_t`-measurable version of a stratum sum on the canonical space.** On the canonical
space the points are increasing only on `mppIncreasing`, which is not in `𝓕_t`; still, the sum
`∑ₙ 1{Tₙ ≤ t < Tₙ₊₁} fₙ(Yₙ)` agrees on `mppIncreasing` with an `𝓕_t`-measurable function. -/
theorem exists_measurable_mppFiltration_eq_tsum_indicator
    {f : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (t : ℝ≥0∞) :
    ∃ g : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
      Measurable[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] g ∧
      ∀ ω ∈ mppIncreasing seqTime, g ω = ∑' n, (mppStratum seqTime n t).indicator
        (fun ω => f n (mppHist seqTime seqMark n ω)) ω := by
  set S := mppIncreasing (seqTime (E := E)) with hS
  have hval : Measurable (Subtype.val : S → (ℕ → ℝ≥0∞ × E)) := measurable_subtypeVal
  have h := measurable_tsum_indicator_mppStratum
    (T := fun n => seqTime n ∘ (Subtype.val : S → (ℕ → ℝ≥0∞ × E)))
    (Z := fun n => seqMark n ∘ (Subtype.val : S → (ℕ → ℝ≥0∞ × E)))
    (fun n => (measurable_seqTime n).comp hval) (fun n => (measurable_seqMark n).comp hval)
    (fun ω n => ω.property n) hf t
  rw [mppFiltration_comp measurable_seqTime measurable_seqMark hval] at h
  obtain ⟨g, hg, hgeq⟩ := Measurable.exists_eq_measurable_comp
    (mY := mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t) h
  exact ⟨g, hg, fun ω hω => (congrFun hgeq ⟨ω, hω⟩).symm⟩

variable {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- **Adaptedness of the Girsanov density.** `L_t` agrees on `mppIncreasing` (hence almost
surely under any law with increasing points) with an `𝓕_t`-measurable function. -/
theorem exists_measurable_mppFiltration_eq_mppGirsanovDensityAt [∀ n, IsSFiniteKernel (G n)]
    (hy : ∀ n, Measurable (y n)) (t : ℝ≥0∞) :
    ∃ g : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
      Measurable[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] g ∧
      ∀ ω ∈ mppIncreasing seqTime, g ω = mppGirsanovDensityAt G y t ω :=
  exists_measurable_mppFiltration_eq_tsum_indicator
    (fun n => (measurable_mppGirsanovDensity hy n).mul
      (measurable_mppGirsanovSurvivalRatio (G := G) (y := y) n t)) t

/-- **The Girsanov density is a martingale** (Jacod 1975, §5). Let `P = mppLaw G μ₀` and
`Pʸ = mppLaw Gʸ μ₀`, `Gʸₙ = girsanovKernel Gₙ yₙ`, with Markov kernels, each `Gₙ(h)` carried by
`{T > Tₙ(h)} ∪ {T = ∞}`, and `Pʸ` non-explosive (`t < Tₙ` for some `n`, `Pʸ`-a.s., for every
finite `t`). Then there is a version `L'_t` of the density `L_t` (`L'_t = L_t`, `P`-a.s.) such
that `(L'_t)_{t ∈ [0, ∞)}` is a real martingale for the natural filtration under `P`. -/
theorem exists_martingale_mppGirsanovDensityAt [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀),
      ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    ∃ L : ℝ≥0 → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
      (∀ t, L t =ᵐ[mppLaw G μ₀] mppGirsanovDensityAt G y t) ∧
      Martingale (fun t ω => (L t ω).toReal)
        (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark) (mppLaw G μ₀) := by
  choose L hLm hLeq using fun t : ℝ≥0 =>
    exists_measurable_mppFiltration_eq_mppGirsanovDensityAt (G := G) hy (t : ℝ≥0∞)
  set P := mppLaw G μ₀ with hP
  set 𝓕 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝓕
  have hinc : ∀ᵐ ω ∂P, ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top hG
  have hae : ∀ t : ℝ≥0, L t =ᵐ[P] mppGirsanovDensityAt G y t := fun t => by
    filter_upwards [hinc] with ω hω using hLeq t ω hω
  have hLm' : ∀ t : ℝ≥0, Measurable (L t) := fun t => (hLm t).mono (𝓕.le t) le_rfl
  have hfin : ∀ t : ℝ≥0, ∫⁻ ω, L t ω ∂P ≠ ⊤ := fun t => by
    rw [lintegral_congr_ae (hae t), hP, lintegral_mppGirsanovDensityAt hy hG]
    exact measure_ne_top _ _
  have hI : ∀ t : ℝ≥0, Integrable (fun ω => (L t ω).toReal) P := fun t =>
    integrable_toReal_of_lintegral_ne_top (hLm' t).aemeasurable (hfin t)
  have hset : ∀ (s : Set (ℕ → ℝ≥0∞ × E)) (t : ℝ≥0), ∫ ω in s, (L t ω).toReal ∂P =
      (∫⁻ ω in s, mppGirsanovDensityAt G y t ω ∂P).toReal := by
    intro s t
    rw [integral_toReal (hLm' t).aemeasurable.restrict
      (ae_restrict_of_ae (ae_lt_top (hLm' t) (hfin t)))]
    exact congrArg ENNReal.toReal (lintegral_congr_ae (ae_restrict_of_ae (hae t)))
  refine ⟨L, hae, fun t => (hLm t).ennreal_toReal.stronglyMeasurable, fun {i j} hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le i) (hI j)
    (fun s _ _ => (hI i).integrableOn) (fun s hs _ => ?_)
    (hLm i).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable).symm
  rw [hset, hset, hP, setLIntegral_mppGirsanovDensityAt_eq hy hG (ENNReal.coe_le_coe.2 hij)
    (hexpl j) hs]

end Canonical

/-! ### Absolute continuity of hazard measures -/

section HazardAbsolutelyContinuous

variable {E : Type*} [MeasurableSpace E] {G G' : Measure (ℝ≥0∞ × E)}

/-- On `[0, ∞) × E`, a finite law `G` is absolutely continuous with respect to its hazard measure
`L_G = G / G([t, ∞] × E)`. -/
theorem restrict_absolutelyContinuous_markedHazard [IsFiniteMeasure G] :
    G.restrict (Iio ⊤ ×ˢ univ) ≪ markedHazard G := by
  have hA : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  refine (withDensity_absolutelyContinuous' (measurable_markedHazardDensity G).aemeasurable
    ?_).trans ?_
  · rw [ae_restrict_iff' hA]
    refine ae_of_all _ fun q hq => ?_
    rw [markedHazardDensity, indicator_of_mem hq]
    exact ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  · rw [← restrict_withDensity hA]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-- **Absolute continuity passes to hazard measures**: if `G' ≪ G` with `G` finite, then
`L_{G'} ≪ L_G`. -/
theorem markedHazard_absolutelyContinuous [IsFiniteMeasure G] (h : G' ≪ G) :
    markedHazard G' ≪ markedHazard G := by
  have h1 : (markedHazard G').restrict (Iio ⊤ ×ˢ univ) = markedHazard G' := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    refine measure_mono_null (fun q hq => ?_) (markedHazard_singleton_top_prod G')
    simp only [mem_prod, mem_Iio, mem_univ, and_true, not_lt, top_le_iff, mem_ofPred_eq] at hq
    exact ⟨hq, mem_univ _⟩
  rw [← h1]
  exact (((withDensity_absolutelyContinuous G' _).restrict _).trans (h.restrict _)).trans
    restrict_absolutelyContinuous_markedHazard

end HazardAbsolutelyContinuous

/-! ### The Radon–Nikodym derivative of the hazard measures of two kernels -/

section HazardRnDeriv

variable {E H : Type*} [MeasurableSpace E] [MeasurableSpace H]

/-- **The Radon–Nikodym derivative of the hazard measures** of two kernels `κ'`, `κ` to
`[0, ∞] × E`: `y(x, t, z) = (dκ'(x)/dκ(x))(t, z) κ(x)([t, ∞] × E) / κ'(x)([t, ∞] × E)`, with the
measurable Radon–Nikodym derivative of kernels `Kernel.rnDeriv`. If `κ'(x) ≪ κ(x)`, then
`y(x, ·) L_{κ(x)} = L_{κ'(x)}` (`withDensity_hazardRnDeriv`). -/
noncomputable def hazardRnDeriv [MeasurableSpace.CountableOrCountablyGenerated H (ℝ≥0∞ × E)]
    (κ' κ : Kernel H (ℝ≥0∞ × E)) (p : H × (ℝ≥0∞ × E)) : ℝ≥0∞ :=
  κ'.rnDeriv κ p.1 p.2 * κ p.1 (Ici p.2.1 ×ˢ univ) / κ' p.1 (Ici p.2.1 ×ˢ univ)

variable [MeasurableSpace.CountableOrCountablyGenerated H (ℝ≥0∞ × E)]

theorem measurable_hazardRnDeriv (κ' κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ']
    [IsSFiniteKernel κ] : Measurable (hazardRnDeriv κ' κ) := by
  have hc : Measurable fun p : H × (ℝ≥0∞ × E) => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact ((Kernel.measurable_rnDeriv κ' κ).mul ((measurable_kernel_markedSurvival κ).comp hc)).div
    ((measurable_kernel_markedSurvival κ').comp hc)

/-- **`y` is the density of the hazard measures**: if `κ'(x) ≪ κ(x)`, then
`hazardRnDeriv κ' κ (x, ·) · L_{κ(x)} = L_{κ'(x)}`. -/
theorem withDensity_hazardRnDeriv (κ' κ : Kernel H (ℝ≥0∞ × E)) [IsFiniteKernel κ']
    [IsFiniteKernel κ] {x : H} (h : κ' x ≪ κ x) :
    (markedHazard (κ x)).withDensity (fun q => hazardRnDeriv κ' κ (x, q)) =
      markedHazard (κ' x) := by
  have hρ : Measurable (κ'.rnDeriv κ x) := Kernel.measurable_rnDeriv_right κ' κ x
  have hr : Measurable fun q => hazardRnDeriv κ' κ (x, q) :=
    (measurable_hazardRnDeriv κ' κ).comp measurable_prodMk_left
  have hκ' : κ' x = (κ x).withDensity (κ'.rnDeriv κ x) := by
    rw [← Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv κ' κ)]
    exact (Kernel.withDensity_rnDeriv_eq h).symm
  have hR : markedHazard (κ' x) =
      (κ x).withDensity (κ'.rnDeriv κ x * markedHazardDensity (κ' x)) := by
    rw [withDensity_mul _ hρ (measurable_markedHazardDensity _), ← hκ']
    rfl
  have hL : (markedHazard (κ x)).withDensity (fun q => hazardRnDeriv κ' κ (x, q)) =
      (κ x).withDensity (markedHazardDensity (κ x) * fun q => hazardRnDeriv κ' κ (x, q)) := by
    rw [withDensity_mul _ (measurable_markedHazardDensity _) hr]
    rfl
  rw [hL, hR]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_markedSurvival_ne_zero (κ x)] with q hq
  by_cases hq' : q ∈ Iio ⊤ ×ˢ (univ : Set E)
  · simp only [Pi.mul_apply, markedHazardDensity, indicator_of_mem hq', hazardRnDeriv,
      div_eq_mul_inv]
    calc (κ x (Ici q.1 ×ˢ univ))⁻¹ *
          (κ'.rnDeriv κ x q * κ x (Ici q.1 ×ˢ univ) * (κ' x (Ici q.1 ×ˢ univ))⁻¹)
        = ((κ x (Ici q.1 ×ˢ univ))⁻¹ * κ x (Ici q.1 ×ˢ univ)) *
            (κ'.rnDeriv κ x q * (κ' x (Ici q.1 ×ˢ univ))⁻¹) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hq (measure_ne_top _ _), one_mul]
  · simp only [Pi.mul_apply, markedHazardDensity, indicator_of_notMem hq', zero_mul, mul_zero]

/-- **Converse of Girsanov's theorem for one point.** Let `κ(x)` and `κ'(x)` be probability laws
on `[0, ∞] × E` with `κ'(x) ≪ κ(x)`, the hazard measure `L_{κ(x)}` without atoms in time, and
`κ(x)` putting the mark `z₀` at `t = ∞`. Then `κ'(x)` is the Girsanov transform of `κ(x)` with the
factor `y = hazardRnDeriv κ' κ = dL_{κ'(x)} / dL_{κ(x)}`. -/
theorem girsanovKernel_hazardRnDeriv_apply [MeasurableSingletonClass E]
    (κ' κ : Kernel H (ℝ≥0∞ × E)) [IsMarkovKernel κ'] [IsMarkovKernel κ] {x : H} {z₀ : E}
    (hL : ∀ t, markedHazard (κ x) ({t} ×ˢ univ) = 0) (h : κ' x ≪ κ x)
    (hz : ∀ᵐ q ∂(κ x), q.1 = ⊤ → q.2 = z₀) :
    girsanovKernel κ (hazardRnDeriv κ' κ) x = κ' x := by
  have hy := measurable_hazardRnDeriv κ' κ
  have hkey := withDensity_hazardRnDeriv κ' κ h
  have hL' : ∀ t, markedHazard (κ' x) ({t} ×ˢ univ) = 0 := fun t =>
    markedHazard_absolutelyContinuous h (hL t)
  have hmass : κ x ({⊤} ×ˢ univ) = 0 →
      (markedHazard (κ x)).withDensity (fun q => hazardRnDeriv κ' κ (x, q)) (Iio ⊤ ×ˢ univ) =
        ⊤ := by
    intro h0
    rw [hkey, ← hazardSurvival_eq_zero_iff]
    have hS : κ' x (Ici ⊤ ×ˢ univ) = hazardSurvival (markedHazard (κ' x)) ⊤ :=
      markedSurvival_eq_expNeg hL' ⊤
    rw [← hS, Ici_top]
    exact h h0
  rw [girsanovKernel_apply_eq_hazardLaw κ hy x hL (by
      rw [hkey]
      exact fun t ht hfin => exists_markedHazard_Iio_prod_lt_top hL' ht hfin) hmass z₀ hz,
    hkey, hazardLaw_markedHazard hL' z₀ (h.ae_le hz)]

end HazardRnDeriv

/-! ### The converse of Girsanov's theorem for marked point processes -/

section MPP

variable {E : Type*} [MeasurableSpace E] {G G' : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}

/-- **Converse of Girsanov's theorem, kernel form** (Jacod 1975, §5). If the conditional laws of
the next point satisfy `G'ₙ(h) ≪ Gₙ(h)` for every history `h`, where the hazard measures of the
`Gₙ(h)` have no atoms in time and `Gₙ(h)` puts the mark `z₀` at `t = ∞`, then
`G'ₙ = Gʸₙ = girsanovKernel Gₙ yₙ` with the measurable factor
`yₙ = hazardRnDeriv G'ₙ Gₙ = dL_{G'ₙ} / dL_{Gₙ}`. -/
theorem girsanovKernel_hazardRnDeriv [MeasurableSpace.CountablyGenerated E]
    [MeasurableSingletonClass E] [∀ n, IsMarkovKernel (G n)] [∀ n, IsMarkovKernel (G' n)]
    {z₀ : E} (hL : ∀ n x t, markedHazard (G n x) ({t} ×ˢ univ) = 0)
    (hac : ∀ n x, G' n x ≪ G n x) (hz : ∀ n x, ∀ᵐ q ∂(G n x), q.1 = ⊤ → q.2 = z₀) (n : ℕ) :
    girsanovKernel (G n) (hazardRnDeriv (G' n) (G n)) = G' n :=
  Kernel.ext fun x => girsanovKernel_hazardRnDeriv_apply (G' n) (G n) (hL n x) (hac n x) (hz n x)

/-- **Converse of Girsanov's theorem** (Jacod 1975, §5). Let `P = mppLaw G μ₀` and
`P' = mppLaw G' μ₀` with the same initial law, with `G'ₙ(h) ≪ Gₙ(h)` for every history `h`, the
hazard measures of the `Gₙ(h)` without atoms in time, `Gₙ(h)` carried by
`{T > Tₙ(h)} ∪ {T = ∞}` and putting the mark `z₀` at `t = ∞`. If `P'` does not explode before `t`,
then on `𝓕_t` the law `P'` has density `L_t` with respect to `P`, the Girsanov density for the
factor `yₙ = hazardRnDeriv G'ₙ Gₙ`: `P' = Pʸ`, and `P' ≪ P` on `𝓕_t`. -/
theorem trim_mppLaw_eq_withDensity_of_absolutelyContinuous [MeasurableSpace.CountablyGenerated E]
    [MeasurableSingletonClass E] [∀ n, IsMarkovKernel (G n)] [∀ n, IsMarkovKernel (G' n)]
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {z₀ : E}
    (hL : ∀ n x t, markedHazard (G n x) ({t} ×ˢ univ) = 0)
    (hac : ∀ n x, G' n x ≪ G n x) (hz : ∀ n x, ∀ᵐ q ∂(G n x), q.1 = ⊤ → q.2 = z₀)
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {t : ℝ≥0∞}
    (hexpl : ∀ᵐ ω ∂(mppLaw G' μ₀), ∃ n, t < seqTime n ω) :
    (mppLaw G' μ₀).trim ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) =
      ((mppLaw G μ₀).withDensity
        (mppGirsanovDensityAt G (fun n => hazardRnDeriv (G' n) (G n)) t)).trim
          ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) := by
  have hk := girsanovKernel_hazardRnDeriv hL hac hz
  have _ : ∀ n, IsMarkovKernel (girsanovKernel (G n) (hazardRnDeriv (G' n) (G n))) := fun n => by
    rw [hk n]
    infer_instance
  have hP : mppLaw G' μ₀ =
      mppLaw (fun n => girsanovKernel (G n) (hazardRnDeriv (G' n) (G n))) μ₀ := by
    simp only [hk]
  rw [hP] at hexpl ⊢
  exact trim_mppLaw_girsanovKernel (fun n => measurable_hazardRnDeriv (G' n) (G n)) hG hexpl

/-- **A law absolutely continuous on the histories is a marked point process law with absolutely
continuous kernels.** If a probability `P'` on the canonical space satisfies
`P'|σ(Yₙ) ≪ P|σ(Yₙ)` for every `n`, where `P = mppLaw G μ₀`, then `P'` is the marked point
process law built from its initial law and its conditional laws of the next point
`G'ₙ = P'(Yₙ₊₁ - Yₙ ∈ · | Yₙ)` (`condDistrib`), and `G'ₙ(h) ≪ Gₙ(h)` for `P'`-almost every
history `h`. -/
theorem eq_mppLaw_condDistrib_and_ae_absolutelyContinuous [StandardBorelSpace E] [Nonempty E]
    [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
    {P' : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure P']
    (hac : ∀ n, P'.map (mppHist seqTime seqMark n) ≪
      (mppLaw G μ₀).map (mppHist seqTime seqMark n)) :
    P' = mppLaw (fun n => condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) P')
        (P'.map fun ω => ω 0) ∧
      ∀ n, ∀ᵐ h ∂(P'.map (mppHist seqTime seqMark n)),
        condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) P' h ≪ G n h := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark
  refine ⟨eq_mppLaw_iff.2 ⟨rfl, fun n => ae_eq_refl _⟩, fun n => ?_⟩
  set g : (Fin (n + 1 + 1) → ℝ≥0∞ × E) → (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) :=
    fun w => (Fin.init w, w (Fin.last (n + 1))) with hg
  have hgm : Measurable g :=
    (Measurable.of_eval fun i => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hcomp : g ∘ mppHist seqTime seqMark (n + 1) =
      fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) := by
    funext ω
    simp only [Function.comp_apply, hg, mppHist_succ, Fin.init_snoc, Fin.snoc_last]
  have h2 : P'.map (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) ≪
      (mppLaw G μ₀).map (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) := by
    rw [← hcomp, ← Measure.map_map hgm (hY (n + 1)), ← Measure.map_map hgm (hY (n + 1))]
    exact (hac (n + 1)).map hgm
  rw [map_mppHist_mppNext_mppLaw, ← compProd_map_condDistrib (hY n).aemeasurable
    (hW n).aemeasurable] at h2
  exact h2.kernel_of_compProd

end MPP

end ProbabilityTheory.MarkedPointProcess
