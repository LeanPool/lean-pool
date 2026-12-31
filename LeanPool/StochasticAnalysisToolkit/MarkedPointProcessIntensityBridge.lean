/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensity
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessPoissonExponential
public import LeanPool.StochasticAnalysisToolkit.PoissonCompensator
public import LeanPool.StochasticAnalysisToolkit.Compensator
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Construction
import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityExistence
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Intensities and compensators of random measures

The compensator (dual predictable projection, Jacod 1975, Theorem 2.1) of a random measure `ξ`
on `ℝ≥0 × E`, in intensity form: it is taken of the form `ψ(s, ω, z) ds ν(dz)`, with `ψ`
predictable for `𝒫 ⊗ 𝓔`, `[0, ∞]`-valued, unbounded and time-dependent. The random measure need
not enumerate its atoms; only the counts on the chosen mark set `A` must be finite.

## Main definitions

* `ProbabilityTheory.MarkedPointProcess.HasRandomMeasureIntensity P ℱ ξ ν ψ`: form (D) of an
  intensity. `ξ` is adapted to the filtration `ℱ` indexed by `ℝ≥0`, `ψ` is predictable and
  `E ∫ H dξ = E ∫∫ H ψ ds ν(dz)` for every predictable `H ≥ 0`.
* `nnrealFiltration 𝓕`, `horizonMeasure T Z τ`, `horizonIntensity λ τ`: lean-pool's
  `HasPredictableIntensity` (time in `[0, ∞]`, real horizon `τ`) read on `ℝ≥0`.
* `measureProcess ρ A`: the real process `t ↦ ρ(ω)([0, t] × A)`; with `ρ = ξ` it is the counting
  process `N(·, A)`, with `ρ = intensityMeasure ν ψ` it is `t ↦ ∫∫_{[0, t] × A} ψ ds ν(dz)`.
* `enlargedPoissonFiltration N hN 𝓗 h𝓗`: `𝓗 ∨ σ(N|_{[0, t] × E})`.

## Main results

* **(a) Uniqueness**: `HasRandomMeasureIntensity.ae_eq`, `HasPredictableIntensity.ae_eq`: two
  intensities agree `P ⊗ ds ⊗ ν`-almost everywhere, that is a.e. on `𝒫 ⊗ 𝓔`.
* **(b) The bridge**: `HasPredictableIntensity.hasRandomMeasureIntensity` converts the time axis
  once; `HasRandomMeasureIntensity.isCompensator` gives the compensator
  `MeasureTheory.IsCompensator` of `Compensator` (form (D)) of the counting process, and
  `HasRandomMeasureIntensity.locallyStopped_sub` the martingale form (M) through
  `MeasureTheory.isCompensator_iff`; `HasPredictableIntensity.isCompensator` and
  `HasPredictableIntensity.locallyStopped_sub` are the composite statements for lean-pool's
  intensities.
* **(c) Poisson**: `IsPoissonRandomMeasure.hasRandomMeasureIntensity` (intensity `1` in `𝓕^N`),
  `IsPoissonRandomMeasure.hasRandomMeasureIntensity_of_indep` (in every filtration whose `𝓖_a` is
  independent of `N|_{(a, ∞) × E}`), `IsPoissonRandomMeasure.hasRandomMeasureIntensity_enlarged`
  (in `σ(B) ∨ 𝓕^N_t` for `B` independent of `N`), and `HasRandomMeasureIntensity.mono` (smaller
  filtrations, such as `𝓕^B_t ⊗ 𝓕^N_t`); `map_horizonMeasure_mppLaw_poissonMPPKernel`: lean-pool's
  canonical Poisson process `mppLaw (poissonMPPKernel ν z₀)`, read through its points on
  `[0, t] × E`, has Tau Ceti's law `poissonLaw` of `ds ν(dz)` on `[0, t] × E` (finite `ν`).

## Conventions

* Time is `ℝ≥0` with Lebesgue measure `TauCeti.nnvolume`, as in `Compensator`. lean-pool's
  `HasPredictableIntensity` has time `[0, ∞]` and a real horizon `τ`; the conversion restricts
  the filtration to `ℝ≥0` and keeps the points of `[0, τ]`, with the intensity
  `1_{(0, τ]}(t) λ(t, ω, z)`. Predictable sets correspond through `t ↦ (t : ℝ≥0∞)` and
  `t ↦ t.toNNReal` (`measurable_coe_predictable`, `measurable_toNNReal_predictable`).
* The classes of `Compensator` ask every path to be regular. The bridge therefore assumes, for
  every `ω` and `t`, that `ξ([0, t] × A)` and `∫∫_{[0, t] × A} ψ` are finite (for lean-pool's
  points: finitely many points in `[0, τ]`, and a finite intensity integral on `(0, τ] × A`).
  These hold almost surely under the usual hypotheses, not surely on canonical spaces; they are
  explicit hypotheses. No integrability and no bound on `ψ` is assumed: the localising sequence is
  the first passage of the compensator at the levels `n`, a stopping time without the usual
  conditions because the compensator is continuous and adapted.
* The compensator is given by an intensity (no Doob–Meyer existence, no time atoms), and
  uniqueness is uniqueness of the intensity a.e. on `𝒫 ⊗ 𝓔`.
* The bridge does not use lean-pool's `mppCompensator` nor Mathlib's `ProbabilityTheory.Locally`:
  it goes from form (D) to `IsCompensator` and Jacod's localisation `LocallyStopped`.
* The Poisson results take a Tau Ceti `IsPoissonRandomMeasure` of intensity `ds ⊗ ν`, `ν`
  σ-finite (infinite activity allowed). The identification of lean-pool's canonical Poisson
  process with `poissonLaw` is on a finite horizon `[0, t]`, for `ν` finite and marks with
  measurable singletons (the hypotheses of lean-pool's exponential formula), and goes through
  the occurrences `(Tₖ, Zₖ)`, `k ≥ 1`, not through the occurrence times alone; the horizon
  `t → ∞` is not taken.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010, Theorem 2.1.
* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, (0.39), Theorem 1.38.
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-! ### The time axis -/

section TimeAxis

/-- The restriction to `ℝ≥0` of a filtration indexed by `[0, ∞]`. -/
def nnrealFiltration (𝓕 : Filtration ℝ≥0∞ mΩ) : Filtration ℝ≥0 mΩ where
  seq t := 𝓕 t
  mono' _ _ h := 𝓕.mono (ENNReal.coe_le_coe.2 h)
  le' t := 𝓕.le t

@[simp]
theorem nnrealFiltration_apply (𝓕 : Filtration ℝ≥0∞ mΩ) (t : ℝ≥0) :
    nnrealFiltration 𝓕 t = 𝓕 t :=
  rfl

/-- Time is predictable, for a filtration indexed by `ℝ≥0`. -/
theorem measurable_fst_predictable_nnreal (ℱ : Filtration ℝ≥0 mΩ) :
    Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω => p.1 := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine measurable_of_Ioi fun i => ?_
  have : (fun p : ℝ≥0 × Ω => p.1) ⁻¹' Ioi i = Ioi i ×ˢ univ := by ext; simp
  rw [this]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

/-- `{∞} × F` is predictable for `F` known at a finite time. -/
theorem measurableSet_predictable_top_prod {𝓕 : Filtration ℝ≥0∞ mΩ} {s : ℝ≥0} {F : Set Ω}
    (hF : MeasurableSet[𝓕 s] F) : MeasurableSet[𝓕.predictable] ({⊤} ×ˢ F) := by
  have e : ({⊤} : Set ℝ≥0∞) ×ˢ F = ⋂ n : ℕ, Ioi ((s + n : ℝ≥0) : ℝ≥0∞) ×ˢ F := by
    ext ⟨t, ω⟩
    simp only [mem_prod, mem_singleton_iff, mem_iInter, mem_Ioi]
    constructor
    · rintro ⟨rfl, h⟩ n
      exact ⟨ENNReal.coe_lt_top, h⟩
    · intro h
      refine ⟨?_, (h 0).2⟩
      by_contra ht
      obtain ⟨n, hn⟩ := exists_nat_gt t.toNNReal
      have h1 := (h n).1
      rw [← ENNReal.coe_toNNReal ht, ENNReal.coe_lt_coe] at h1
      exact absurd (hn.trans_le le_add_self) (not_lt.2 h1.le)
  rw [e]
  exact MeasurableSet.iInter fun n =>
    measurableSet_predictable_Ioi_prod (𝓕.mono (ENNReal.coe_le_coe.2 le_self_add) _ hF)

/-- The inclusion `(t, ω) ↦ (t, ω)` of `ℝ≥0 × Ω` into `[0, ∞] × Ω` is predictable. -/
theorem measurable_coe_predictable (𝓕 : Filtration ℝ≥0∞ mΩ) :
    Measurable[(nnrealFiltration 𝓕).predictable, 𝓕.predictable]
      fun p : ℝ≥0 × Ω => ((p.1 : ℝ≥0∞), p.2) := by
  refine @measurable_generateFrom _ _ (nnrealFiltration 𝓕).predictable _ _ ?_
  rintro - (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · have e : (fun p : ℝ≥0 × Ω => ((p.1 : ℝ≥0∞), p.2)) ⁻¹' ({⊥} ×ˢ A) = {⊥} ×ˢ A := by
      ext p
      simp [bot_eq_zero']
    rw [e]
    refine measurableSet_predictable_singleton_bot_prod ?_
    rwa [nnrealFiltration_apply, bot_eq_zero', ENNReal.coe_zero, ← bot_eq_zero']
  · induction i using ENNReal.recTopCoe with
    | top =>
      have e : (fun p : ℝ≥0 × Ω => ((p.1 : ℝ≥0∞), p.2)) ⁻¹' (Ioi ⊤ ×ˢ A) = ∅ := by
        ext p
        simp
      rw [e]
      exact @MeasurableSet.empty _ (nnrealFiltration 𝓕).predictable
    | coe j =>
      have e : (fun p : ℝ≥0 × Ω => ((p.1 : ℝ≥0∞), p.2)) ⁻¹' (Ioi (j : ℝ≥0∞) ×ˢ A) =
          Ioi j ×ˢ A := by
        ext p
        simp
      rw [e]
      exact measurableSet_predictable_Ioi_prod hA

/-- The map `(t, ω) ↦ (t.toNNReal, ω)` of `[0, ∞] × Ω` onto `ℝ≥0 × Ω` is predictable. -/
theorem measurable_toNNReal_predictable (𝓕 : Filtration ℝ≥0∞ mΩ) :
    Measurable[𝓕.predictable, (nnrealFiltration 𝓕).predictable]
      fun p : ℝ≥0∞ × Ω => (p.1.toNNReal, p.2) := by
  refine @measurable_generateFrom _ _ 𝓕.predictable _ _ ?_
  rintro - (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · have hA' : MeasurableSet[𝓕 ⊥] A := by
      rwa [nnrealFiltration_apply, bot_eq_zero', ENNReal.coe_zero, ← bot_eq_zero'] at hA
    have e : (fun p : ℝ≥0∞ × Ω => (p.1.toNNReal, p.2)) ⁻¹' ({⊥} ×ˢ A) =
        {⊥} ×ˢ A ∪ {⊤} ×ˢ A := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_union, bot_eq_zero',
        ENNReal.toNNReal_eq_zero_iff]
      tauto
    rw [e]
    exact (measurableSet_predictable_singleton_bot_prod hA').union
      (measurableSet_predictable_top_prod (s := ⊥) hA)
  · have e : (fun p : ℝ≥0∞ × Ω => (p.1.toNNReal, p.2)) ⁻¹' (Ioi i ×ˢ A) =
        Ioi (i : ℝ≥0∞) ×ˢ A \ {⊤} ×ˢ A := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_prod, mem_Ioi, Set.mem_sdiff]
      induction t using ENNReal.recTopCoe with
      | top => simp
      | coe t => simp [ENNReal.coe_lt_coe]
    rw [e]
    exact (measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := (i : ℝ≥0∞)) hA).diff
      (measurableSet_predictable_top_prod (s := i) hA)

/-- `((t, ω), z) ↦ (((t : ℝ≥0∞), ω), z)` is measurable for the predictable σ-fields times marks. -/
theorem measurable_coe_predictableMark (𝓕 : Filtration ℝ≥0∞ mΩ) :
    Measurable[(nnrealFiltration 𝓕).predictable.prod (inferInstance : MeasurableSpace E),
      predictableMark 𝓕] fun x : (ℝ≥0 × Ω) × E => (((x.1.1 : ℝ≥0∞), x.1.2), x.2) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := (nnrealFiltration 𝓕).predictable
  let _ : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
  exact ((measurable_coe_predictable 𝓕).comp measurable_fst).prodMk measurable_snd

/-- `((t, ω), z) ↦ ((t.toNNReal, ω), z)` is measurable for the predictable σ-fields times marks. -/
theorem measurable_toNNReal_predictableMark (𝓕 : Filtration ℝ≥0∞ mΩ) :
    Measurable[predictableMark 𝓕,
      (nnrealFiltration 𝓕).predictable.prod (inferInstance : MeasurableSpace E)]
      fun x : (ℝ≥0∞ × Ω) × E => ((x.1.1.toNNReal, x.1.2), x.2) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := (nnrealFiltration 𝓕).predictable
  let _ : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
  exact ((measurable_toNNReal_predictable 𝓕).comp measurable_fst).prodMk measurable_snd

/-- Lebesgue measure on `(0, τ]` is carried to `ℝ≥0` by `Real.toNNReal`. -/
theorem map_toNNReal_restrict_Ioc (τ : ℝ) :
    (volume.restrict (Ioc 0 τ)).map Real.toNNReal = nnvolume.restrict (Ioc 0 τ.toNNReal) := by
  have h1 : nnvolume = (volume.restrict (Ici (0 : ℝ))).map Real.toNNReal := by
    rw [← map_coe_nnvolume, Measure.map_map measurable_real_toNNReal measurable_coe_nnreal_real]
    simp [Function.comp_def]
  rw [h1, Measure.restrict_map measurable_real_toNNReal measurableSet_Ioc,
    Measure.restrict_restrict (measurable_real_toNNReal measurableSet_Ioc)]
  congr 2
  ext x
  simp only [mem_Ioc, mem_inter_iff, mem_preimage, mem_Ici, Real.toNNReal_pos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, Real.toNNReal_le_toNNReal h2⟩, h1.le⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rcases le_total 0 τ with hτ | hτ
    · exact (Real.toNNReal_le_toNNReal_iff hτ).1 h2
    · rw [Real.toNNReal_of_nonpos hτ, ← NNReal.coe_le_coe, Real.coe_toNNReal _ h3] at h2
      simp only [NNReal.coe_zero] at h2
      linarith

/-- An integral over `(0, τ] × E` is an integral over `ℝ≥0 × E`. -/
theorem lintegral_toNNReal_prod {ν : Measure E} [SFinite ν] {τ : ℝ} {g : ℝ≥0 × E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ q, g (q.1.toNNReal, q.2) ∂((volume.restrict (Ioc 0 τ)).prod ν) =
      ∫⁻ x, (Ioc 0 τ.toNNReal ×ˢ univ).indicator g x ∂(nnvolume.prod ν) := by
  rw [lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    ← Measure.prod_restrict, Measure.restrict_univ, ← map_toNNReal_restrict_Ioc,
    lintegral_prod _ hg.aemeasurable,
    lintegral_map hg.lintegral_prod_right' measurable_real_toNNReal]
  exact lintegral_prod _ (hg.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).aemeasurable

end TimeAxis

/-! ### Intensities of random measures on `ℝ≥0 × E` -/

/-- **An intensity of a random measure, in form (D).** The random measure `ξ` on `ℝ≥0 × E` is
adapted to the filtration `ℱ` (`ξ([0, t] × A)` is known at time `t`), `ψ ≥ 0` is predictable, and
`E ∫ H dξ = E ∫∫ H(s, z) ψ(s, z) ds ν(dz)` for every predictable `H ≥ 0`: the compensator of `ξ`
is `ψ(s, ω, z) ds ν(dz)`, with `ψ` in `[0, ∞]`, unbounded and time-dependent. -/
structure HasRandomMeasureIntensity (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (ξ : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞) : Prop where
  /-- `ξ` is adapted: `ξ([0, t] × A)` is known at time `t`. -/
  measurable_apply : ∀ t A, MeasurableSet A → Measurable[ℱ t] fun ω => ξ ω (Iic t ×ˢ A)
  /-- the intensity is predictable -/
  measurable_intensity : Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] ψ
  /-- the compensator identity -/
  lintegral_eq : ∀ H : (ℝ≥0 × Ω) × E → ℝ≥0∞,
    Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] H →
    ∫⁻ ω, ∫⁻ x, H ((x.1, ω), x.2) ∂(ξ ω) ∂P =
      ∫⁻ ω, ∫⁻ x, H ((x.1, ω), x.2) * ψ ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P

/-! ### Uniqueness of the intensity -/

section Uniqueness

/-- On a σ-finite trace of `μ` on `m`, two `m`-measurable densities with the same integrals
against every `m`-measurable `H ≥ 0` agree `μ`-almost everywhere. -/
private theorem ae_eq_of_forall_lintegral_mul_eq {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) {μ : Measure[m₀] α} [SigmaFinite (μ.trim hm)] {f g : α → ℝ≥0∞}
    (hf : Measurable[m] f) (hg : Measurable[m] g)
    (h : ∀ H : α → ℝ≥0∞, Measurable[m] H → ∫⁻ x, H x * f x ∂μ = ∫⁻ x, H x * g x ∂μ) :
    f =ᵐ[μ] g := by
  refine ae_eq_of_ae_eq_trim (hm := hm) ?_
  refine @ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite _ m (μ.trim hm) _ f g hf hg
    fun s hs _ => ?_
  rw [setLIntegral_trim hm hf hs, setLIntegral_trim hm hg hs,
    ← lintegral_indicator (hm s hs), ← lintegral_indicator (hm s hs)]
  have hind : Measurable[m] (s.indicator (1 : α → ℝ≥0∞)) :=
    Measurable.indicator (m := m) (@measurable_one ℝ≥0∞ α _ m _) hs
  have := h (s.indicator 1) hind
  convert this using 2 <;> · ext x; by_cases hx : x ∈ s <;> simp [hx]

/-- A trimmed measure with finite measurable spanning sets is σ-finite. -/
private theorem sigmaFinite_trim_of_iUnion {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) {μ : Measure[m₀] α} (S : ℕ → Set α) (hS : ∀ n, MeasurableSet[m] (S n))
    (hfin : ∀ n, μ (S n) < ∞) (hU : ⋃ n, S n = univ) : SigmaFinite (μ.trim hm) :=
  ⟨⟨⟨S, fun _ => trivial, fun n => by rw [trim_measurableSet_eq hm (hS n)]; exact hfin n, hU⟩⟩⟩

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ₁ ψ₂ : (ℝ≥0 × Ω) × E → ℝ≥0∞}

/-- **Uniqueness of the intensity**: two
intensities of the same random measure agree `P ⊗ ds ⊗ ν`-almost everywhere. The set where they
differ is predictable, so this is uniqueness almost everywhere on `𝒫 ⊗ 𝓔`. -/
theorem HasRandomMeasureIntensity.ae_eq [IsFiniteMeasure P] [SigmaFinite ν]
    (h₁ : HasRandomMeasureIntensity P ℱ ξ ν ψ₁) (h₂ : HasRandomMeasureIntensity P ℱ ξ ν ψ₂) :
    ∀ᵐ r ∂(P.prod (nnvolume.prod ν)), ψ₁ ((r.2.1, r.1), r.2.2) = ψ₂ ((r.2.1, r.1), r.2.2) := by
  set e : Ω × (ℝ≥0 × E) → (ℝ≥0 × Ω) × E := fun r => ((r.2.1, r.1), r.2.2)
  have he : Measurable e := by fun_prop
  have hle := predictable_prod_le (E := E) ℱ
  set μ := (P.prod (nnvolume.prod ν)).map e
  have key : ∀ ψ, HasRandomMeasureIntensity P ℱ ξ ν ψ → ∀ H : (ℝ≥0 × Ω) × E → ℝ≥0∞,
      Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] H →
      ∫⁻ y, H y * ψ y ∂μ = ∫⁻ ω, ∫⁻ x, H ((x.1, ω), x.2) ∂(ξ ω) ∂P := by
    intro ψ h H hH
    have hm : Measurable fun y => H y * ψ y :=
      (hH.mono hle le_rfl).mul (h.measurable_intensity.mono hle le_rfl)
    rw [lintegral_map hm he,
      lintegral_prod (fun r => H (e r) * ψ (e r)) (hm.comp he).aemeasurable]
    exact (h.lintegral_eq H hH).symm
  have hS : ∀ n : ℕ, MeasurableSet[ℱ.predictable.prod (inferInstance : MeasurableSpace E)]
      ((Iic (n : ℝ≥0) ×ˢ (univ : Set Ω)) ×ˢ spanningSets ν n) := by
    intro n
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have h1 : MeasurableSet (Iic (n : ℝ≥0) ×ˢ (univ : Set Ω)) := by
      have e : Iic (n : ℝ≥0) ×ˢ (univ : Set Ω) = (Ioi (n : ℝ≥0) ×ˢ univ)ᶜ := by
        ext
        simp
      rw [e]
      exact (measurableSet_predictable_Ioi_prod MeasurableSet.univ).compl
    exact h1.prod (measurableSet_spanningSets ν n)
  have : SigmaFinite (μ.trim hle) := by
    refine sigmaFinite_trim_of_iUnion hle _ hS (fun n => ?_) ?_
    · rw [Measure.map_apply he (hle _ (hS n))]
      have : e ⁻¹' ((Iic (n : ℝ≥0) ×ˢ (univ : Set Ω)) ×ˢ spanningSets ν n) =
          univ ×ˢ (Iic (n : ℝ≥0) ×ˢ spanningSets ν n) := by
        ext r
        simp [e]
      rw [this, Measure.prod_prod, Measure.prod_prod, nnvolume_Iic]
      exact ENNReal.mul_lt_top (measure_lt_top P univ)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_spanningSets_lt_top ν n))
    · rw [iUnion_prod_of_monotone (fun i j hij => prod_mono (Iic_subset_Iic.2
        (by exact_mod_cast hij)) subset_rfl) (monotone_spanningSets ν), iUnion_spanningSets,
        ← iUnion_prod_const]
      have hU : (⋃ i : ℕ, Iic (i : ℝ≥0)) = univ := by
        ext t
        simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
        exact exists_nat_ge t
      rw [hU, univ_prod_univ, univ_prod_univ]
  have hae := ae_eq_of_forall_lintegral_mul_eq hle h₁.measurable_intensity
    h₂.measurable_intensity fun H hH => (key ψ₁ h₁ H hH).trans (key ψ₂ h₂ H hH).symm
  exact ae_of_ae_map he.aemeasurable hae

end Uniqueness

/-! ### From `HasPredictableIntensity` to random measures on `ℝ≥0 × E` -/

section Horizon

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {ν : Measure E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}

/-- The points `(Tₙ, Zₙ)` with `Tₙ ≤ τ`, as a random measure on `ℝ≥0 × E`. -/
noncomputable def horizonMeasure (T : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → E) (τ : ℝ) (ω : Ω) :
    Measure (ℝ≥0 × E) :=
  Measure.sum fun n =>
    if T n ω ≤ ENNReal.ofReal τ then Measure.dirac ((T n ω).toNNReal, Z n ω) else 0

/-- An intensity `λ` on `[0, ∞]`, read on `ℝ≥0` and cut off outside `(0, τ]`. -/
noncomputable def horizonIntensity (lam : (ℝ≥0∞ × Ω) × E → ℝ≥0) (τ : ℝ) :
    (ℝ≥0 × Ω) × E → ℝ≥0∞ :=
  fun x => (Ioc 0 τ.toNNReal).indicator (fun t => (lam (((t : ℝ≥0∞), x.1.2), x.2) : ℝ≥0∞)) x.1.1

/-- Integrals against the points of `[0, τ]` are sums over the points. -/
theorem lintegral_horizonMeasure (ω : Ω) {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂horizonMeasure T Z τ ω =
      ∑' n, if T n ω ≤ ENNReal.ofReal τ then f ((T n ω).toNNReal, Z n ω) else 0 := by
  rw [horizonMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  split_ifs
  · exact lintegral_dirac' _ hf
  · exact lintegral_zero_measure _

/-- **The time conversion.** A predictable intensity `λ` on `[0, τ]` in lean-pool's sense, with
time in `[0, ∞]`, is an intensity of the points of `(0, τ]` on `ℝ≥0 × E` for the filtration
restricted to `ℝ≥0`, with the intensity `1_{(0, τ]}(t) λ(t, ω, z)`. -/
theorem HasPredictableIntensity.hasRandomMeasureIntensity [SFinite ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) :
    HasRandomMeasureIntensity P (nnrealFiltration 𝓕) (horizonMeasure T Z τ) ν
      (horizonIntensity lam τ) where
  measurable_apply t A hA := by
    have hS : MeasurableSet (Iic t ×ˢ A) := measurableSet_Iic.prod hA
    have e : (fun ω => horizonMeasure T Z τ ω (Iic t ×ˢ A)) = fun ω => ∑' n,
        {ω | T n ω ≤ min (t : ℝ≥0∞) (ENNReal.ofReal τ) ∧ Z n ω ∈ A}.indicator 1 ω := by
      funext ω
      rw [horizonMeasure, Measure.sum_apply _ hS]
      refine tsum_congr fun n => ?_
      split_ifs with h
      · have hT : T n ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
        have hmem : ((T n ω).toNNReal, Z n ω) ∈ Iic t ×ˢ A ↔
            ω ∈ {ω | T n ω ≤ min (t : ℝ≥0∞) (ENNReal.ofReal τ) ∧ Z n ω ∈ A} := by
          simp only [mem_prod, mem_Iic, mem_ofPred_eq, le_min_iff, h, and_true]
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hT]
        rw [Measure.dirac_apply' _ hS]
        by_cases hm : ω ∈ {ω | T n ω ≤ min (t : ℝ≥0∞) (ENNReal.ofReal τ) ∧ Z n ω ∈ A}
        · rw [indicator_of_mem (hmem.2 hm), indicator_of_mem hm]
          rfl
        · rw [indicator_of_notMem (fun h' => hm (hmem.1 h')), indicator_of_notMem hm]
      · have : ω ∉ {ω | T n ω ≤ min (t : ℝ≥0∞) (ENNReal.ofReal τ) ∧ Z n ω ∈ A} :=
          fun h' => h ((le_min_iff.1 h'.1).2)
        rw [indicator_of_notMem this]
        rfl
    rw [e]
    let _ : MeasurableSpace Ω := 𝓕 t
    exact Measurable.tsum fun n => measurable_one.indicator
      (𝓕.mono (min_le_left _ _) _ (H.measurableSet_mark n _ A
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)) hA))
  measurable_intensity := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := (nnrealFiltration 𝓕).predictable
    have h1 : Measurable fun x : (ℝ≥0 × Ω) × E =>
        (lam (((x.1.1 : ℝ≥0∞), x.1.2), x.2) : ℝ≥0∞) :=
      (H.measurable_intensity.comp (measurable_coe_predictableMark 𝓕)).coe_nnreal_ennreal
    have h2 : MeasurableSet {x : (ℝ≥0 × Ω) × E | x.1.1 ∈ Ioc 0 τ.toNNReal} :=
      ((measurable_fst_predictable_nnreal _).comp measurable_fst) measurableSet_Ioc
    have e : horizonIntensity lam τ = {x : (ℝ≥0 × Ω) × E | x.1.1 ∈ Ioc 0 τ.toNNReal}.indicator
        fun x => (lam (((x.1.1 : ℝ≥0∞), x.1.2), x.2) : ℝ≥0∞) := by
      funext x
      simp only [horizonIntensity, indicator_apply, mem_ofPred_eq]
    rw [e]
    exact h1.indicator h2
  lintegral_eq G hG := by
    have hGm : Measurable G := hG.mono (predictable_prod_le _) le_rfl
    have hsec (ω : Ω) : Measurable fun x : ℝ≥0 × E => G ((x.1, ω), x.2) :=
      hGm.comp (by fun_prop)
    have hlam : Measurable lam := H.measurable_intensity.mono (predictableMark_le 𝓕) le_rfl
    have hG' : Measurable[predictableMark 𝓕] fun y : (ℝ≥0∞ × Ω) × E =>
        G ((y.1.1.toNNReal, y.1.2), y.2) :=
      hG.comp (measurable_toNNReal_predictableMark 𝓕)
    calc ∫⁻ ω, ∫⁻ x, G ((x.1, ω), x.2) ∂horizonMeasure T Z τ ω ∂P
        = ∫⁻ ω, ∑' n, (if T n ω ≤ ENNReal.ofReal τ then
            G (((T n ω).toNNReal, ω), Z n ω) else 0) ∂P :=
          lintegral_congr fun ω => lintegral_horizonMeasure ω (hsec ω)
      _ = _ := H.lintegral_tsum _ hG'
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          have hg : Measurable fun x : ℝ≥0 × E =>
              G ((x.1, ω), x.2) * (lam (((x.1 : ℝ≥0∞), ω), x.2) : ℝ≥0∞) :=
            (hsec ω).mul (hlam.comp (by fun_prop)).coe_nnreal_ennreal
          refine (lintegral_toNNReal_prod hg).trans (lintegral_congr fun x => ?_)
          by_cases hx : x.1 ∈ Ioc 0 τ.toNNReal
          · simp [horizonIntensity, hx]
          · simp [horizonIntensity, hx]

/-- **Uniqueness of a predictable intensity**:
two predictable intensities of the same points on `[0, τ]` agree `P ⊗ ds ⊗ ν`-almost everywhere
on `(0, τ] × E`. -/
theorem HasPredictableIntensity.ae_eq [IsFiniteMeasure P] [SigmaFinite ν]
    {lam₁ lam₂ : (ℝ≥0∞ × Ω) × E → ℝ≥0} (H₁ : HasPredictableIntensity P 𝓕 T Z ν lam₁ τ)
    (H₂ : HasPredictableIntensity P 𝓕 T Z ν lam₂ τ) :
    ∀ᵐ r ∂(P.prod ((volume.restrict (Ioc 0 τ)).prod ν)),
      lam₁ ((ENNReal.ofReal r.2.1, r.1), r.2.2) = lam₂ ((ENNReal.ofReal r.2.1, r.1), r.2.2) := by
  set e : Ω × (ℝ × E) → (ℝ≥0∞ × Ω) × E := fun r => ((ENNReal.ofReal r.2.1, r.1), r.2.2)
  have he : Measurable e :=
    ((ENNReal.measurable_ofReal.comp measurable_snd.fst).prodMk measurable_fst).prodMk
      measurable_snd.snd
  have hle := predictableMark_le (E := E) 𝓕
  set ρ := (volume.restrict (Ioc (0 : ℝ) τ)).prod ν
  set μ := (P.prod ρ).map e
  have key : ∀ lam : (ℝ≥0∞ × Ω) × E → ℝ≥0, HasPredictableIntensity P 𝓕 T Z ν lam τ →
      ∀ G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞, Measurable[predictableMark 𝓕] G →
      ∫⁻ y, G y * (lam y : ℝ≥0∞) ∂μ = ∫⁻ ω, ∑' n,
        (if T n ω ≤ ENNReal.ofReal τ then G ((T n ω, ω), Z n ω) else 0) ∂P := by
    intro lam H G hG
    have hm : Measurable fun y => G y * (lam y : ℝ≥0∞) :=
      (hG.mono hle le_rfl).mul (H.measurable_intensity.mono hle le_rfl).coe_nnreal_ennreal
    rw [lintegral_map hm he,
      lintegral_prod (fun r => G (e r) * (lam (e r) : ℝ≥0∞)) (hm.comp he).aemeasurable]
    exact (H.lintegral_tsum G hG).symm
  have hS (n : ℕ) : MeasurableSet[predictableMark 𝓕]
      ((univ : Set (ℝ≥0∞ × Ω)) ×ˢ spanningSets ν n) :=
    @MeasurableSet.prod _ _ 𝓕.predictable _ _ _ MeasurableSet.univ (measurableSet_spanningSets ν n)
  have : SigmaFinite (μ.trim hle) := by
    refine sigmaFinite_trim_of_iUnion hle _ hS (fun n => ?_) ?_
    · rw [Measure.map_apply he (hle _ (hS n))]
      have : e ⁻¹' ((univ : Set (ℝ≥0∞ × Ω)) ×ˢ spanningSets ν n) =
          univ ×ˢ ((univ : Set ℝ) ×ˢ spanningSets ν n) := by
        ext r
        simp [e]
      rw [this, Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply_univ,
        Real.volume_Ioc]
      exact ENNReal.mul_lt_top (measure_lt_top P univ)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top ν n))
    · rw [← prod_iUnion, iUnion_spanningSets, univ_prod_univ]
  have hae := ae_eq_of_forall_lintegral_mul_eq hle H₁.measurable_intensity.coe_nnreal_ennreal
    H₂.measurable_intensity.coe_nnreal_ennreal fun G hG =>
      (key lam₁ H₁ G hG).trans (key lam₂ H₂ G hG).symm
  filter_upwards [ae_of_ae_map he.aemeasurable hae] with r hr
  exact ENNReal.coe_injective hr

end Horizon

/-! ### The bridge to compensators -/

section Bridge

/-- The real process `t ↦ ρ(ω)([0, t] × A)` of a random measure `ρ` on `ℝ≥0 × E` (`0` where the
mass is infinite). -/
noncomputable def measureProcess (ρ : Ω → Measure (ℝ≥0 × E)) (A : Set E) : ℝ≥0 → Ω → ℝ :=
  fun t ω => (ρ ω (Iic t ×ˢ A)).toReal

/-- The random measure `ψ(s, ω, z) ds ν(dz)` on `ℝ≥0 × E`. -/
noncomputable def intensityMeasure (ν : Measure E) (ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (ω : Ω) :
    Measure (ℝ≥0 × E) :=
  (nnvolume.prod ν).withDensity fun x => ψ ((x.1, ω), x.2)

variable {ρ : Ω → Measure (ℝ≥0 × E)} {A : Set E} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {ν : Measure E} {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞} {ξ : Ω → Measure (ℝ≥0 × E)}

/-- `t ↦ ρ(ω)([0, t] × A)` is right-continuous where it is finite. -/
theorem isRightContinuous_measureProcess (hA : MeasurableSet A) {ω : Ω}
    (hfin : ∀ t, ρ ω (Iic t ×ˢ A) ≠ ∞) : IsRightContinuous (measureProcess ρ A · ω) := by
  intro a
  have h := tendsto_measure_biInter_gt (μ := ρ ω) (s := fun r : ℝ≥0 => Iic r ×ˢ A) (a := a)
    (fun r _ => (measurableSet_Iic.prod hA).nullMeasurableSet)
    (fun i j _ hij => prod_mono (Iic_subset_Iic.2 hij) subset_rfl) ⟨a + 1, lt_add_one a, hfin _⟩
  have e : (⋂ r > a, Iic r ×ˢ A) = Iic a ×ˢ A := by
    ext ⟨t, z⟩
    simp only [mem_iInter, mem_prod, mem_Iic]
    constructor
    · intro h
      exact ⟨le_of_forall_gt_imp_ge_of_dense fun r hr => (h r hr).1, (h (a + 1) (lt_add_one a)).2⟩
    · rintro ⟨ht, hz⟩ r hr
      exact ⟨ht.trans hr.le, hz⟩
  rw [e] at h
  exact (ENNReal.tendsto_toReal (hfin a)).comp h

/-- `t ↦ ρ(ω)([0, t] × A)`, finite and adapted, is in $`\mathcal V^+`$. -/
theorem isIncreasingProcess_measureProcess (hA : MeasurableSet A)
    (hfin : ∀ ω t, ρ ω (Iic t ×ˢ A) ≠ ∞) (had : StronglyAdapted ℱ (measureProcess ρ A)) :
    IsIncreasingProcess ℱ (measureProcess ρ A) where
  stronglyAdapted := had
  isCadlag ω := by
    have hmono : Monotone (measureProcess ρ A · ω) := fun s t hst =>
      ENNReal.toReal_mono (hfin ω t) (measure_mono (prod_mono (Iic_subset_Iic.2 hst) subset_rfl))
    exact ⟨isRightContinuous_measureProcess hA (hfin ω), fun x => ⟨_, hmono.tendsto_nhdsLT x⟩⟩
  monotone ω s t hst :=
    ENNReal.toReal_mono (hfin ω t) (measure_mono (prod_mono (Iic_subset_Iic.2 hst) subset_rfl))
  nonneg _ _ := ENNReal.toReal_nonneg

/-- The pathwise Stieltjes measure of `t ↦ ρ(ω)([0, t] × A)` is the time marginal of `ρ(ω)` on
`ℝ≥0 × A`. -/
theorem pathStieltjesMeasure_measureProcess
    (h : IsIncreasingProcess ℱ (measureProcess ρ A)) (hfin : ∀ ω t, ρ ω (Iic t ×ˢ A) ≠ ∞)
    (ω : Ω) :
    pathStieltjesMeasure (measureProcess ρ A) ω = ((ρ ω).restrict (univ ×ˢ A)).map Prod.fst := by
  have hval (t : ℝ≥0) : ((ρ ω).restrict (univ ×ˢ A)).map Prod.fst (Iic t) = ρ ω (Iic t ×ˢ A) := by
    rw [Measure.map_apply measurable_fst measurableSet_Iic,
      Measure.restrict_apply (measurable_fst measurableSet_Iic)]
    congr 1
    ext x
    simp
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)) isPiSystem_Iic ?_
    (fun n => ⟨n, rfl⟩) (fun n => by rw [h.pathStieltjesMeasure_Iic]; exact ENNReal.ofReal_ne_top)
    ?_
  · ext t
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge t
  · rintro _ ⟨t, rfl⟩
    rw [h.pathStieltjesMeasure_Iic, hval, measureProcess, ENNReal.ofReal_toReal (hfin ω t)]

/-- Integrals against the pathwise Stieltjes measure of `t ↦ ρ(ω)([0, t] × A)`. -/
theorem lintegral_pathStieltjesMeasure_measureProcess
    (h : IsIncreasingProcess ℱ (measureProcess ρ A)) (hA : MeasurableSet A)
    (hfin : ∀ ω t, ρ ω (Iic t ×ˢ A) ≠ ∞) (ω : Ω) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂pathStieltjesMeasure (measureProcess ρ A) ω =
      ∫⁻ x, A.indicator (fun _ => f x.1) x.2 ∂(ρ ω) := by
  rw [pathStieltjesMeasure_measureProcess h hfin, lintegral_map hf measurable_fst,
    ← lintegral_indicator (MeasurableSet.univ.prod hA)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x.2 ∈ A <;> simp [hx]

/-- `y ↦ g(y) 1_A(y₂)` is measurable if `g` is. -/
private theorem measurable_indicator_snd {β : Type*} {mβ : MeasurableSpace β}
    {g : β × E → ℝ≥0∞} (hg : Measurable g) (hA : MeasurableSet A) :
    Measurable fun y : β × E => A.indicator (fun _ => g y) y.2 := by
  have e : (fun y : β × E => A.indicator (fun _ => g y) y.2) =
      {y : β × E | y.2 ∈ A}.indicator g := by
    funext y
    by_cases hy : y.2 ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y : β × E | y.2 ∈ A} from hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ {y : β × E | y.2 ∈ A} from hy)]
  rw [e]
  exact hg.indicator (measurable_snd hA)

/-- `g(s, ω, z) 1{s ≤ t}` is measurable in `((t, ω), (s, z))`, for the predictable sets in
`(t, ω)`, if `g` is predictable. -/
theorem measurable_indicator_le_predictable (ℱ : Filtration ℝ≥0 mΩ)
    {g : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hg : Measurable[ℱ.predictable.prod inferInstance] g) :
    Measurable[@Prod.instMeasurableSpace _ _ ℱ.predictable inferInstance]
      ({q : (ℝ≥0 × Ω) × (ℝ≥0 × E) | q.2.1 ≤ q.1.1}.indicator
        fun q => g ((q.2.1, q.1.2), q.2.2)) := by
  let mp : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let D := {q : (ℝ≥0 × Ω) × (ℝ≥0 × E) | q.2.1 ≤ q.1.1}
  have hD : MeasurableSet D :=
    measurableSet_le measurable_snd.fst ((measurable_fst_predictable_nnreal ℱ).comp measurable_fst)
  refine measurable_indicator_of_comapOn_id hD (hg.comp ?_)
  have h2 : Measurable[comapOn id D] fun q : (ℝ≥0 × Ω) × (ℝ≥0 × E) => q.2.2 :=
    fun B hB => le_comapOn_id _ D _ (measurable_snd.snd hB)
  refine Measurable.prodMk (m := comapOn id D) ?_ h2
  refine @measurable_generateFrom _ _ (comapOn id D) _ _ ?_
  rintro - (⟨F, hF, rfl⟩ | ⟨i, F, hF, rfl⟩)
  · rw [measurableSet_comapOn_id_iff hD]
    have e : D ∩ (fun q : (ℝ≥0 × Ω) × (ℝ≥0 × E) => (q.2.1, q.1.2)) ⁻¹' ({⊥} ×ˢ F) =
        (fun q : (ℝ≥0 × Ω) × (ℝ≥0 × E) => q.2.1) ⁻¹' {⊥} ∩
          (fun q : (ℝ≥0 × Ω) × (ℝ≥0 × E) => q.1) ⁻¹' (univ ×ˢ F) := by
      ext q
      simp only [D, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff,
        mem_univ, true_and]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1 ▸ bot_le, h1, h2⟩
    rw [e]
    have hF' : MeasurableSet[ℱ.predictable] ((univ : Set ℝ≥0) ×ˢ F) := by
      have : (univ : Set ℝ≥0) ×ˢ F = {⊥} ×ˢ F ∪ Ioi ⊥ ×ˢ F := by
        rw [← union_prod, singleton_union, insert_Ioi, Ici_bot]
      rw [this]
      exact (measurableSet_predictable_singleton_bot_prod hF).union
        (measurableSet_predictable_Ioi_prod hF)
    exact (measurable_snd.fst (measurableSet_singleton _)).inter (measurable_fst hF')
  · rw [measurableSet_comapOn_id_iff hD]
    have e : D ∩ (fun q : (ℝ≥0 × Ω) × (ℝ≥0 × E) => (q.2.1, q.1.2)) ⁻¹' (Ioi i ×ˢ F) =
        D ∩ ((fun q : (ℝ≥0 × Ω) × (ℝ≥0 × E) => q.2.1) ⁻¹' Ioi i ∩
          (fun q : (ℝ≥0 × Ω) × (ℝ≥0 × E) => q.1) ⁻¹' (Ioi i ×ˢ F)) := by
      ext q
      simp only [D, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioi]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h2.trans_le h1, h3⟩
      · rintro ⟨h1, h2, -, h4⟩
        exact ⟨h1, h2, h4⟩
    rw [e]
    exact hD.inter ((measurable_snd.fst measurableSet_Ioi).inter
      (measurable_fst (measurableSet_predictable_Ioi_prod hF)))

/-- **The compensator is predictable**: `t ↦ ∫∫_{[0, t] × A} ψ(s, ω, z) ds ν(dz)` is
predictable when `ψ` is (real-valued, `0` where the integral is infinite). -/
theorem isStronglyPredictable_measureProcess_intensityMeasure [SFinite ν]
    (hψ : Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] ψ)
    (hA : MeasurableSet A) :
    IsStronglyPredictable ℱ (measureProcess (intensityMeasure ν ψ) A) := by
  let mp : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  set ψA : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => A.indicator (fun _ => ψ y) y.2
  have hψA : Measurable ψA := measurable_indicator_snd (mβ := ℱ.predictable) hψ hA
  have h3 := (measurable_indicator_le_predictable ℱ hψA).lintegral_prod_right'
    (ν := nnvolume.prod ν)
  have e : Function.uncurry (measureProcess (intensityMeasure ν ψ) A) = fun p => (∫⁻ x,
      {q : (ℝ≥0 × Ω) × (ℝ≥0 × E) | q.2.1 ≤ q.1.1}.indicator
        (fun q => ψA ((q.2.1, q.1.2), q.2.2)) (p, x) ∂(nnvolume.prod ν)).toReal := by
    funext p
    have hψm : Measurable fun x : ℝ≥0 × E => ψ ((x.1, p.2), x.2) :=
      (hψ.mono (predictable_prod_le ℱ) le_rfl).comp (by fun_prop)
    simp only [Function.uncurry, measureProcess, intensityMeasure]
    rw [withDensity_apply _ (measurableSet_Iic.prod hA), ← lintegral_indicator
      (measurableSet_Iic.prod hA)]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases h1 : x.1 ≤ p.1 <;> by_cases h2 : x.2 ∈ A <;>
      simp [ψA, h1, h2]
  rw [IsStronglyPredictable, e]
  exact h3.ennreal_toReal.stronglyMeasurable

/-- The random measure `ψ ds ν(dz)` charges no `{s} × A`. -/
theorem intensityMeasure_singleton_prod [SFinite ν] (ω : Ω) (s : ℝ≥0) (A : Set E) :
    intensityMeasure ν ψ ω ({s} ×ˢ A) = 0 :=
  withDensity_absolutelyContinuous _ _ (by rw [Measure.prod_prod, measure_singleton, zero_mul])

/-- A measure that charges no `{s} × A` gives `[0, s] × A` at most `K` if it gives every
`[0, u] × A`, `u < s`, at most `K`. -/
private theorem measure_Iic_prod_le_of_forall_lt {μ : Measure (ℝ≥0 × E)} {s : ℝ≥0} {K : ℝ≥0∞}
    (h0 : ∀ u, μ ({u} ×ˢ A) = 0) (hK : ∀ u < s, μ (Iic u ×ˢ A) ≤ K) :
    μ (Iic s ×ˢ A) ≤ K := by
  rcases eq_or_ne s 0 with rfl | hs
  · have : Iic (0 : ℝ≥0) = {0} := by
      ext x
      simp
    rw [this, h0]
    exact zero_le
  have hs : 0 < s := pos_iff_ne_zero.2 hs
  set u : ℕ → ℝ≥0 := fun n => s - 1 / (n + 1)
  have hu : Monotone u := fun i j hij => tsub_le_tsub_left
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)) s
  have hus (n : ℕ) : u n < s := tsub_lt_self hs (by positivity)
  have hU : (⋃ n, Iic (u n) ×ˢ A) = Iio s ×ˢ A := by
    rw [← iUnion_prod_const]
    congr 1
    ext x
    simp only [mem_iUnion, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (hus n)
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hx)
      exact ⟨n, le_tsub_of_add_le_right (lt_tsub_iff_left.1 hn).le⟩
  calc μ (Iic s ×ˢ A) ≤ μ (Iio s ×ˢ A) + μ ({s} ×ˢ A) := by
        rw [← Iio_union_right, union_prod]
        exact measure_union_le _ _
    _ = ⨆ n, μ (Iic (u n) ×ˢ A) := by
        rw [h0, add_zero, ← hU,
          Monotone.measure_iUnion fun i j hij => prod_mono (Iic_subset_Iic.2 (hu hij)) subset_rfl]
    _ ≤ K := iSup_le fun n => hK _ (hus n)

/-- The compensator `t ↦ ∫∫_{[0, t] × A} ψ ds ν(dz)`, finite, is a predictable element of
$`\mathcal V^+`$. -/
theorem isIncreasingProcess_measureProcess_intensityMeasure [SFinite ν]
    (hψm : Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] ψ)
    (hA : MeasurableSet A) (hψ : ∀ ω t, intensityMeasure ν ψ ω (Iic t ×ˢ A) ≠ ∞) :
    IsIncreasingProcess ℱ (measureProcess (intensityMeasure ν ψ) A) :=
  isIncreasingProcess_measureProcess hA hψ
    (isStronglyPredictable_measureProcess_intensityMeasure hψm hA).stronglyAdapted

/-- A process in $`\mathcal V^+`$ is at least `K` at the times after its first passage at `K`. -/
private theorem le_of_hittingAfter_Ici_le {X : ℝ≥0 → Ω → ℝ} (hX : IsIncreasingProcess ℱ X)
    {K : ℝ} {ω : Ω} {i : ℝ≥0} (h : Function.hittingAfter (X · ω) (Ici K) 0 ≤ i) : K ≤ X i ω := by
  classical
  rw [Function.hittingAfter_def] at h
  by_cases hex : ∃ j, 0 ≤ j ∧ X j ω ∈ Ici K
  · rw [ite_eq_left hex, WithTop.coe_le_coe] at h
    obtain ⟨j₀, hj₀⟩ := hex
    have hs₀ : K ≤ X (sInf {j : ℝ≥0 | 0 ≤ j ∧ X j ω ∈ Ici K}) ω := by
      refine ge_of_tendsto ((hX.isCadlag ω).isRightContinuous _)
        (eventually_nhdsWithin_of_forall fun u hu => ?_)
      obtain ⟨j, hj, hju⟩ := exists_lt_of_csInf_lt ⟨j₀, hj₀⟩ hu
      exact hj.2.trans (hX.monotone ω hju.le)
    exact hs₀.trans (hX.monotone ω h)
  · rw [ite_eq_right hex] at h
    exact absurd h (WithTop.not_top_le_coe i)

/-- The first passage of a process in $`\mathcal V^+`$ at a level is a stopping time: it is at
most `i` exactly when the process is at least the level at time `i`. -/
private theorem isStoppingTime_hittingAfter_Ici {X : ℝ≥0 → Ω → ℝ} (hX : IsIncreasingProcess ℱ X)
    (K : ℝ) : IsStoppingTime ℱ (fun ω => Function.hittingAfter (X · ω) (Ici K) 0) := by
  intro i
  have e : {ω | Function.hittingAfter (X · ω) (Ici K) 0 ≤ i} = {ω | K ≤ X i ω} := by
    ext ω
    exact ⟨le_of_hittingAfter_Ici_le hX, fun h => Function.hittingAfter_le_of_mem zero_le h⟩
  rw [e]
  let _ : MeasurableSpace Ω := ℱ i
  exact measurableSet_le measurable_const (hX.stronglyAdapted i).measurable

/-- The first passages at the levels `n` localise a process in $`\mathcal V^+`$. -/
private theorem isLocalizingSequence_hittingAfter {X : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess ℱ X) :
    IsLocalizingSequence ℱ (fun (n : ℕ) ω => Function.hittingAfter (X · ω) (Ici (n : ℝ)) 0) P where
  isStoppingTime n := isStoppingTime_hittingAfter_Ici hX n
  tendsto_top := ae_of_all _ fun ω => by
    refine (WithTop.tendsto_nhds_top_iff _).2 fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (X t ω)
    filter_upwards [eventually_ge_atTop n] with k hk
    by_contra hcon
    have h1 := le_of_hittingAfter_Ici_le hX (not_lt.1 hcon)
    have h2 : (n : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  mono := ae_of_all _ fun ω i j hij =>
    Function.hittingAfter_set_antitone (X · ω) 0 (Ici_subset_Ici.2 (by exact_mod_cast hij))

/-- Stopped at its first passage at `K ≥ 0`, the compensator is at most `K`: it has no jumps. -/
private theorem stoppedProcess_measureProcess_intensityMeasure_le [SFinite ν]
    (hψm : Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] ψ)
    (hA : MeasurableSet A) (hψ : ∀ ω t, intensityMeasure ν ψ ω (Iic t ×ˢ A) ≠ ∞) {K : ℝ}
    (hK : 0 ≤ K) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (measureProcess (intensityMeasure ν ψ) A)
      (fun ω => Function.hittingAfter (measureProcess (intensityMeasure ν ψ) A · ω) (Ici K) 0)
      t ω ≤ K := by
  set Λ := measureProcess (intensityMeasure ν ψ) A
  have hΛ := isIncreasingProcess_measureProcess_intensityMeasure hψm hA hψ
  have key (s : ℝ≥0) (hs : Function.hittingAfter (Λ · ω) (Ici K) 0 = s) : Λ s ω ≤ K := by
    have hlt (u : ℝ≥0) (hu : u < s) : Λ u ω < K := by
      have := Function.notMem_of_lt_hittingAfter (f := (Λ · ω)) (A := Ici K) (t₀ := 0) (t := u)
        zero_le (by rw [hs]; exact_mod_cast hu)
      simpa using this
    have hle : intensityMeasure ν ψ ω (Iic s ×ˢ A) ≤ ENNReal.ofReal K :=
      measure_Iic_prod_le_of_forall_lt (fun u => intensityMeasure_singleton_prod ω u A)
        fun u hu => by
          rw [← ENNReal.ofReal_toReal (hψ ω u)]
          exact ENNReal.ofReal_le_ofReal (hlt u hu).le
    exact ENNReal.toReal_le_of_le_ofReal hK hle
  rcases le_total (t : WithTop ℝ≥0) (Function.hittingAfter (Λ · ω) (Ici K) 0) with h | h
  · rw [stoppedProcess_eq_of_le (τ := fun ω => Function.hittingAfter (Λ · ω) (Ici K) 0) h]
    cases hσ : Function.hittingAfter (Λ · ω) (Ici K) 0 with
    | top => exact (not_le.1 ((Function.hittingAfter_eq_top_iff.1 hσ) t zero_le)).le
    | coe s =>
      rw [hσ] at h
      exact (hΛ.monotone ω (WithTop.coe_le_coe.1 h)).trans (key s hσ)
  · rw [stoppedProcess_eq_of_ge (τ := fun ω => Function.hittingAfter (Λ · ω) (Ici K) 0) h]
    cases hσ : Function.hittingAfter (Λ · ω) (Ici K) 0 with
    | top =>
      rw [hσ] at h
      exact absurd h (WithTop.not_top_le_coe t)
    | coe s => exact key s hσ

/-- The compensator stopped at its first passage at `n` is in $`\mathcal A^+`$. -/
private theorem isIntegrableIncreasingProcess_stoppedProcess_intensityMeasure [IsFiniteMeasure P]
    [SFinite ν] (hψm : Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] ψ)
    (hA : MeasurableSet A) (hψ : ∀ ω t, intensityMeasure ν ψ ω (Iic t ×ˢ A) ≠ ∞) (n : ℕ) :
    IsIntegrableIncreasingProcess ℱ (stoppedProcess (measureProcess (intensityMeasure ν ψ) A)
      (fun ω => Function.hittingAfter (measureProcess (intensityMeasure ν ψ) A · ω)
        (Ici (n : ℝ)) 0)) P := by
  have hΛ := isIncreasingProcess_measureProcess_intensityMeasure hψm hA hψ
  refine ⟨hΛ.stoppedProcess (isStoppingTime_hittingAfter_Ici hΛ n), ?_⟩
  calc _ ≤ ∫⁻ _, ENNReal.ofReal n ∂P := lintegral_mono fun ω => iSup_le fun t =>
        ENNReal.ofReal_le_ofReal (stoppedProcess_measureProcess_intensityMeasure_le hψm hA hψ
          (Nat.cast_nonneg n) t ω)
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)

/-- The compensator is in $`\mathcal A^+_{\mathrm{loc}}`$, localised by its first passages at the
levels `n`; no integrability of `ψ` is assumed. -/
theorem locallyStopped_measureProcess_intensityMeasure [IsFiniteMeasure P] [SFinite ν]
    (hψm : Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] ψ)
    (hA : MeasurableSet A) (hψ : ∀ ω t, intensityMeasure ν ψ ω (Iic t ×ˢ A) ≠ ∞) :
    LocallyStopped (IsIntegrableIncreasingProcess ℱ · P) ℱ
      (measureProcess (intensityMeasure ν ψ) A) P :=
  ⟨_, isLocalizingSequence_hittingAfter
    (isIncreasingProcess_measureProcess_intensityMeasure hψm hA hψ),
    isIntegrableIncreasingProcess_stoppedProcess_intensityMeasure hψm hA hψ⟩

namespace HasRandomMeasureIntensity

variable (h : HasRandomMeasureIntensity P ℱ ξ ν ψ) (hA : MeasurableSet A)
  (hξ : ∀ ω t, ξ ω (Iic t ×ˢ A) ≠ ∞)
include h hA hξ

/-- The counting process `t ↦ ξ([0, t] × A)`, finite, is in $`\mathcal V^+`$. -/
theorem isIncreasingProcess_measureProcess : IsIncreasingProcess ℱ (measureProcess ξ A) :=
  MarkedPointProcess.isIncreasingProcess_measureProcess hA hξ fun t => by
    let _ : MeasurableSpace Ω := ℱ t
    exact (h.measurable_apply t A hA).ennreal_toReal.stronglyMeasurable

variable (hψ : ∀ ω t, intensityMeasure ν ψ ω (Iic t ×ˢ A) ≠ ∞)
include hψ

/-- **(D)**: the Doléans measures of the counting process `t ↦ ξ([0, t] × A)` and of
`t ↦ ∫∫_{[0, t] × A} ψ ds ν(dz)` agree on the predictable σ-field. -/
theorem doleansMeasure_eq [SFinite ν] (S : Set (ℝ≥0 × Ω))
    (hS : MeasurableSet[ℱ.predictable] S) :
    doleansMeasure (measureProcess ξ A) P S =
      doleansMeasure (measureProcess (intensityMeasure ν ψ) A) P S := by
  have hN := h.isIncreasingProcess_measureProcess hA hξ
  have hΛ := isIncreasingProcess_measureProcess_intensityMeasure h.measurable_intensity hA hψ
  refine (hN.doleansMeasure_eq_iff_lintegral_eq hΛ).2 (fun H hH => ?_) S hS
  have hHm : Measurable H := hH.mono ℱ.predictable_le_prod le_rfl
  have hsec (ω : Ω) : Measurable fun t => H (t, ω) := hHm.comp measurable_prodMk_right
  have hψm : Measurable ψ := h.measurable_intensity.mono (predictable_prod_le ℱ) le_rfl
  set H' : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => A.indicator (fun _ => H y.1) y.2
  have hH' : Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] H' :=
    measurable_indicator_snd (mβ := ℱ.predictable) (hH.comp measurable_fst) hA
  have hH'm : Measurable H' := hH'.mono (predictable_prod_le ℱ) le_rfl
  calc ∫⁻ ω, ∫⁻ t, H (t, ω) ∂pathStieltjesMeasure (measureProcess ξ A) ω ∂P
      = ∫⁻ ω, ∫⁻ x, H' ((x.1, ω), x.2) ∂(ξ ω) ∂P :=
        lintegral_congr fun ω => lintegral_pathStieltjesMeasure_measureProcess hN hA hξ ω (hsec ω)
    _ = ∫⁻ ω, ∫⁻ x, H' ((x.1, ω), x.2) * ψ ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P :=
        h.lintegral_eq H' hH'
    _ = ∫⁻ ω, ∫⁻ t, H (t, ω)
          ∂pathStieltjesMeasure (measureProcess (intensityMeasure ν ψ) A) ω ∂P := by
        refine lintegral_congr fun ω => ?_
        have hψs : Measurable fun x : ℝ≥0 × E => ψ ((x.1, ω), x.2) := hψm.comp (by fun_prop)
        have hHs : Measurable fun x : ℝ≥0 × E => H' ((x.1, ω), x.2) := hH'm.comp (by fun_prop)
        rw [lintegral_pathStieltjesMeasure_measureProcess hΛ hA hψ ω (hsec ω)]
        refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ hψs hHs).symm
        exact lintegral_congr fun x => mul_comm _ _

/-- The counting process is in $`\mathcal A^+_{\mathrm{loc}}`$, localised by the first passages
of the compensator. -/
theorem locallyStopped_measureProcess [IsFiniteMeasure P] [SFinite ν] :
    LocallyStopped (IsIntegrableIncreasingProcess ℱ · P) ℱ (measureProcess ξ A) P := by
  have hN := h.isIncreasingProcess_measureProcess hA hξ
  have hΛ := isIncreasingProcess_measureProcess_intensityMeasure h.measurable_intensity hA hψ
  refine ⟨_, isLocalizingSequence_hittingAfter hΛ, fun n => ⟨hN.stoppedProcess
    (isStoppingTime_hittingAfter_Ici hΛ n), ?_⟩⟩
  have hσ := isStoppingTime_hittingAfter_Ici hΛ n
  have hΛn := isIntegrableIncreasingProcess_stoppedProcess_intensityMeasure
    (P := P) h.measurable_intensity hA hψ n
  rw [← (hN.stoppedProcess hσ).doleansMeasure_univ, hN.doleansMeasure_stoppedProcess hσ,
    Measure.restrict_apply_univ, h.doleansMeasure_eq hA hξ hψ _ hσ.measurableSet_predictable_ge,
    ← Measure.restrict_apply_univ, ← hΛ.doleansMeasure_stoppedProcess hσ,
    (hΛ.stoppedProcess hσ).doleansMeasure_univ]
  exact hΛn.lintegral_iSup_lt_top

/-- **The compensator of a counting process, form (D)**: for a random measure `ξ` with intensity `ψ`
and a mark set `A` on which the counts and the compensator are finite, the compensator of the
counting process `t ↦ ξ([0, t] × A)` is `t ↦ ∫∫_{[0, t] × A} ψ(s, ω, z) ds ν(dz)`. -/
theorem isCompensator [IsFiniteMeasure P] [SFinite ν] :
    IsCompensator ℱ (measureProcess ξ A) (measureProcess (intensityMeasure ν ψ) A) P :=
  ⟨isIncreasingProcess_measureProcess_intensityMeasure h.measurable_intensity hA hψ,
    locallyStopped_measureProcess_intensityMeasure h.measurable_intensity hA hψ,
    isStronglyPredictable_measureProcess_intensityMeasure h.measurable_intensity hA,
    h.doleansMeasure_eq hA hξ hψ⟩

/-- **The compensated counting process, form (M)**: `t ↦ ξ([0, t] × A) - ∫∫_{[0, t] × A} ψ ds ν(dz)`
is a local martingale, in Jacod's sense (`LocallyStopped`), and vanishes at `0` almost surely. -/
theorem locallyStopped_sub [IsFiniteMeasure P] [SFinite ν] :
    measureProcess ξ A 0 =ᵐ[P] measureProcess (intensityMeasure ν ψ) A 0 ∧
      LocallyStopped (IsUniformlyIntegrableMartingale · ℱ P) ℱ
        (measureProcess ξ A - measureProcess (intensityMeasure ν ψ) A) P :=
  ((isCompensator_iff (h.isIncreasingProcess_measureProcess hA hξ)
    (h.locallyStopped_measureProcess hA hξ hψ)
    (isIncreasingProcess_measureProcess_intensityMeasure h.measurable_intensity hA hψ)
    (locallyStopped_measureProcess_intensityMeasure h.measurable_intensity hA hψ)).1
    (h.isCompensator hA hξ hψ)).2

end HasRandomMeasureIntensity

end Bridge

/-! ### The bridge for lean-pool's `HasPredictableIntensity` -/

section HorizonBridge

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {ν : Measure E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ} {A : Set E}

/-- Finitely many points in `[0, τ]` give finite counts. -/
theorem horizonMeasure_ne_top {ω : Ω} (hT : {n | T n ω ≤ ENNReal.ofReal τ}.Finite) (t : ℝ≥0)
    (A : Set E) : horizonMeasure T Z τ ω (Iic t ×ˢ A) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ _))
  rw [← lintegral_one, lintegral_horizonMeasure ω measurable_const,
    tsum_eq_sum (s := hT.toFinset) fun n hn => ?_]
  · exact ENNReal.sum_ne_top.2 fun n _ => by split_ifs <;> simp
  · rw [Set.Finite.mem_toFinset] at hn
    exact ite_eq_right hn

/-- A finite intensity integral on `(0, τ] × A` gives a finite compensator. -/
theorem intensityMeasure_horizonIntensity_ne_top [SFinite ν] (hlamm : Measurable lam)
    (hA : MeasurableSet A) {ω : Ω}
    (hlam : ∫⁻ q, A.indicator (fun z => (lam ((ENNReal.ofReal q.1, ω), z) : ℝ≥0∞)) q.2
      ∂((volume.restrict (Ioc 0 τ)).prod ν) ≠ ∞) (t : ℝ≥0) :
    intensityMeasure ν (horizonIntensity lam τ) ω (Iic t ×ˢ A) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (prod_mono (subset_univ (Iic t)) subset_rfl))
  have hg : Measurable fun x : ℝ≥0 × E =>
      A.indicator (fun _ => (lam (((x.1 : ℝ≥0∞), ω), x.2) : ℝ≥0∞)) x.2 :=
    measurable_indicator_snd (hlamm.comp (by fun_prop)).coe_nnreal_ennreal hA
  refine ne_of_eq_of_ne ?_ ((lintegral_toNNReal_prod hg).symm.trans_ne hlam)
  rw [intensityMeasure, withDensity_apply _ (MeasurableSet.univ.prod hA),
    ← lintegral_indicator (MeasurableSet.univ.prod hA)]
  refine lintegral_congr fun x => ?_
  by_cases h1 : x.1 ∈ Ioc 0 τ.toNNReal <;> by_cases h2 : x.2 ∈ A <;>
    simp [horizonIntensity, h1, h2]

/-- **The bridge, (D)**: if the points of `[0, τ]` have
the predictable intensity `λ` in lean-pool's sense (time in `[0, ∞]`), are finitely many and have
a finite intensity integral on `(0, τ] × A` at every `ω`, then on the filtration restricted to
`ℝ≥0`, the counting process `t ↦ #{n : Tₙ ≤ t ∧ τ, Zₙ ∈ A}` has the compensator
`t ↦ ∫∫_{(0, t ∧ τ] × A} λ(s, ω, z) ds ν(dz)`, in the sense of `MeasureTheory.IsCompensator`. -/
theorem HasPredictableIntensity.isCompensator [IsFiniteMeasure P] [SFinite ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) (hA : MeasurableSet A)
    (hT : ∀ ω, {n | T n ω ≤ ENNReal.ofReal τ}.Finite)
    (hlam : ∀ ω, ∫⁻ q, A.indicator (fun z => (lam ((ENNReal.ofReal q.1, ω), z) : ℝ≥0∞)) q.2
      ∂((volume.restrict (Ioc 0 τ)).prod ν) ≠ ∞) :
    IsCompensator (nnrealFiltration 𝓕) (measureProcess (horizonMeasure T Z τ) A)
      (measureProcess (intensityMeasure ν (horizonIntensity lam τ)) A) P :=
  H.hasRandomMeasureIntensity.isCompensator hA (fun ω t => horizonMeasure_ne_top (hT ω) t A)
    fun ω t => intensityMeasure_horizonIntensity_ne_top
      (H.measurable_intensity.mono (predictableMark_le 𝓕) le_rfl) hA (hlam ω) t

/-- **The bridge, (M)**: under the hypotheses of
`HasPredictableIntensity.isCompensator`, the compensated counting process is a local martingale
(Jacod's localisation) on the filtration restricted to `ℝ≥0`, null at `0` almost surely. -/
theorem HasPredictableIntensity.locallyStopped_sub [IsFiniteMeasure P] [SFinite ν]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) (hA : MeasurableSet A)
    (hT : ∀ ω, {n | T n ω ≤ ENNReal.ofReal τ}.Finite)
    (hlam : ∀ ω, ∫⁻ q, A.indicator (fun z => (lam ((ENNReal.ofReal q.1, ω), z) : ℝ≥0∞)) q.2
      ∂((volume.restrict (Ioc 0 τ)).prod ν) ≠ ∞) :
    measureProcess (horizonMeasure T Z τ) A 0 =ᵐ[P]
        measureProcess (intensityMeasure ν (horizonIntensity lam τ)) A 0 ∧
      LocallyStopped (IsUniformlyIntegrableMartingale · (nnrealFiltration 𝓕) P)
        (nnrealFiltration 𝓕) (measureProcess (horizonMeasure T Z τ) A -
          measureProcess (intensityMeasure ν (horizonIntensity lam τ)) A) P :=
  H.hasRandomMeasureIntensity.locallyStopped_sub hA (fun ω t => horizonMeasure_ne_top (hT ω) t A)
    fun ω t => intensityMeasure_horizonIntensity_ne_top
      (H.measurable_intensity.mono (predictableMark_le 𝓕) le_rfl) hA (hlam ω) t

end HorizonBridge

/-! ### The Poisson case -/

section Poisson

open TauCeti.Probability

variable {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

/-- **Poisson, natural filtration**: a Poisson random measure of intensity `ds ⊗ ν` has the
intensity `1` for its natural filtration (lean-pool's
`IsPoissonRandomMeasure.lintegral_lintegral_predictable_prod`). -/
theorem IsPoissonRandomMeasure.hasRandomMeasureIntensity [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) :
    HasRandomMeasureIntensity P (poissonFiltration N h.measurable) N ν 1 where
  measurable_apply t A hA := by
    have hm : Measurable[poissonFiltration N h.measurable t]
        fun ω => (N ω).restrict (Iic t ×ˢ univ) := comap_measurable _
    have e : (fun ω => N ω (Iic t ×ˢ A)) = (fun μ : Measure (ℝ≥0 × E) => μ (Iic t ×ˢ A)) ∘
        fun ω => (N ω).restrict (Iic t ×ˢ univ) := by
      funext ω
      rw [Function.comp_apply, Measure.restrict_apply (measurableSet_Iic.prod hA),
        prod_inter_prod, inter_self, inter_univ]
    rw [e]
    exact (Measure.measurable_coe (measurableSet_Iic.prod hA)).comp hm
  measurable_intensity := measurable_const
  lintegral_eq H hH := by
    rw [IsPoissonRandomMeasure.lintegral_lintegral_predictable_prod h (measure_singleton 0) hH]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.one_apply, mul_one]
    have hm : Measurable fun x : ℝ≥0 × E => H ((x.1, ω), x.2) :=
      (hH.mono (predictable_prod_le _) le_rfl).comp (by fun_prop)
    exact (lintegral_prod _ hm.aemeasurable).symm

/-- On an elementary predictable rectangle of a filtration `𝓖` whose `𝓖_a` is independent of
`N|_{(a, ∞) × E}`, the count of `N` has mean `P(F) Λ(T × B)`. -/
private theorem lintegral_indicator_mul_apply_of_indep {Λ : Measure (ℝ≥0 × E)}
    (h : IsPoissonRandomMeasure P N Λ) {𝓖 : Filtration ℝ≥0 mΩ}
    (hind : ∀ a : ℝ≥0, Indep (𝓖 a)
      (MeasurableSpace.comap (fun ω => (N ω).restrict (Ioi a ×ˢ univ)) inferInstance) P)
    {a : ℝ≥0} {T : Set ℝ≥0} (hT : MeasurableSet T) (hTa : T ⊆ Ioi a) {F : Set Ω}
    (hF : MeasurableSet[𝓖 a] F) {B : Set E} (hB : MeasurableSet B) :
    ∫⁻ ω, F.indicator 1 ω * N ω (T ×ˢ B) ∂P = P F * Λ (T ×ˢ B) := by
  set S : Ω → Measure (ℝ≥0 × E) := fun ω => (N ω).restrict (Ioi a ×ˢ univ)
  have hS : Measurable S := (h.restrict (measurableSet_Ioi.prod MeasurableSet.univ)).measurable
  have hg : Measurable[MeasurableSpace.comap S inferInstance] fun ω => N ω (T ×ˢ B) := by
    have e : (fun ω => N ω (T ×ˢ B)) = (fun μ : Measure (ℝ≥0 × E) => μ (T ×ˢ B)) ∘ S := by
      funext ω
      simp only [Function.comp_apply, S]
      rw [Measure.restrict_apply (hT.prod hB), inter_eq_left.2 (prod_mono hTa (subset_univ B))]
    rw [e]
    exact (Measure.measurable_coe (hT.prod hB)).comp (comap_measurable S)
  have hf : Measurable[𝓖 a] (F.indicator (1 : Ω → ℝ≥0∞)) :=
    Measurable.indicator (m := 𝓖 a) (@measurable_one ℝ≥0∞ Ω _ (𝓖 a) _) hF
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (𝓖.le a)
    hS.comap_le (hind a) hf hg, lintegral_indicator_one (𝓖.le a _ hF),
    IsPoissonRandomMeasure.lintegral_apply h (hT.prod hB)]

/-- **Poisson, independent filtrations**: a Poisson random measure of intensity `ds ⊗ ν` has the
intensity `1` for every filtration `𝓖` to which it is adapted and such that `𝓖_a` is
independent of `N|_{(a, ∞) × E}` for every `a`. The proof is lean-pool's π-λ argument
(`IsPoissonRandomMeasure.lintegral_lintegral_predictable`), with independence from `𝓖_a`. -/
theorem IsPoissonRandomMeasure.hasRandomMeasureIntensity_of_indep [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {𝓖 : Filtration ℝ≥0 mΩ}
    (hadapt : ∀ t A, MeasurableSet A → Measurable[𝓖 t] fun ω => N ω (Iic t ×ˢ A))
    (hind : ∀ a : ℝ≥0, Indep (𝓖 a)
      (MeasurableSpace.comap (fun ω => (N ω).restrict (Ioi a ×ˢ univ)) inferInstance) P) :
    HasRandomMeasureIntensity P 𝓖 N ν 1 where
  measurable_apply := hadapt
  measurable_intensity := measurable_const
  lintegral_eq H hH := by
    have := h.isProbabilityMeasure
    set Λ := nnvolume.prod ν
    have h0 : Λ ({0} ×ˢ univ) = 0 := by rw [Measure.prod_prod, measure_singleton, zero_mul]
    obtain ⟨κ, hκ, hae⟩ := IsPoissonRandomMeasure.exists_isSFiniteKernel_ae_eq h
    set e : Ω × (ℝ≥0 × E) → (ℝ≥0 × Ω) × E := fun p => ((p.2.1, p.1), p.2.2)
    have he : Measurable e := by fun_prop
    have hle := predictable_prod_le (E := E) 𝓖
    set μ₁ := (P ⊗ₘ κ).map e
    set μ₂ := (P.prod Λ).map e
    have key₁ : ∀ G : (ℝ≥0 × Ω) × E → ℝ≥0∞, Measurable G →
        ∫⁻ y, G y ∂μ₁ = ∫⁻ ω, ∫⁻ x, G ((x.1, ω), x.2) ∂(N ω) ∂P := by
      intro G hG
      rw [lintegral_map hG he, Measure.lintegral_compProd (f := fun p => G (e p)) (hG.comp he)]
      exact lintegral_congr_ae (hae.mono fun ω hω => by simp only [hω, e])
    have key₂ : ∀ G : (ℝ≥0 × Ω) × E → ℝ≥0∞, Measurable G →
        ∫⁻ y, G y ∂μ₂ = ∫⁻ ω, ∫⁻ x, G ((x.1, ω), x.2) ∂Λ ∂P := by
      intro G hG
      rw [lintegral_map hG he, lintegral_prod (fun p => G (e p)) (hG.comp he).aemeasurable]
    have rect : ∀ {T : Set ℝ≥0} {F : Set Ω} {B : Set E}, MeasurableSet T → MeasurableSet F →
        MeasurableSet B →
        μ₁ ((T ×ˢ F) ×ˢ B) = ∫⁻ ω, F.indicator 1 ω * N ω (T ×ˢ B) ∂P ∧
          μ₂ ((T ×ˢ F) ×ˢ B) = P F * Λ (T ×ˢ B) := by
      intro T F B hT hF hB
      have hm := (hT.prod hF).prod hB
      constructor
      · rw [← lintegral_indicator_one hm, key₁ _ (measurable_one.indicator hm)]
        simp_rw [lintegral_indicator_rect _ hT hB]
      · rw [← lintegral_indicator_one hm, key₂ _ (measurable_one.indicator hm)]
        simp_rw [lintegral_indicator_rect _ hT hB]
        rw [lintegral_mul_const _ (measurable_one.indicator hF), lintegral_indicator_one hF]
    have hagree : ∀ s ∈ predictableRect (E := E) 𝓖, μ₂ s = μ₁ s := by
      rintro _ ⟨a, b, F, B, hF, hB, rfl | ⟨rfl, rfl⟩⟩
      · rw [(rect measurableSet_Ioc (𝓖.le a _ hF) hB).1, (rect measurableSet_Ioc
          (𝓖.le a _ hF) hB).2, lintegral_indicator_mul_apply_of_indep h hind
          measurableSet_Ioc Ioc_subset_Ioi_self hF hB]
      · rw [(rect measurableSet_Iic (𝓖.le 0 _ hF) hB).1, (rect measurableSet_Iic
          (𝓖.le 0 _ hF) hB).2, measure_Iic_prod_eq Λ h0,
          ← lintegral_indicator_mul_apply_of_indep h hind measurableSet_Ioc Ioc_subset_Ioi_self
            hF hB]
        refine lintegral_congr_ae ?_
        filter_upwards [h.ae_eq_zero h0] with ω hω
        rw [measure_Iic_prod_eq (N ω) hω]
    have htrim : μ₂.trim hle = μ₁.trim hle := by
      refine Measure.ext_of_generateFrom_of_iUnion (predictableRect (E := E) 𝓖)
        (fun n => (Iic (n : ℝ≥0) ×ˢ univ) ×ˢ spanningSets ν n)
        (predictable_prod_eq_generateFrom 𝓖) (isPiSystem_predictableRect 𝓖) ?_ ?_ ?_ ?_
      · ext ⟨⟨t, ω⟩, z⟩
        simp only [mem_iUnion, mem_prod, mem_Iic, mem_univ, and_true, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge t
        obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_spanningSets ν).symm ▸ mem_univ z)
        exact ⟨max n m, hn.trans (by exact_mod_cast le_max_left n m),
          monotone_spanningSets ν (le_max_right n m) hm⟩
      · exact fun n => ⟨0, n, univ, spanningSets ν n, MeasurableSet.univ,
          measurableSet_spanningSets ν n, Or.inr ⟨rfl, rfl⟩⟩
      · intro n
        have hmem : (Iic (n : ℝ≥0) ×ˢ (univ : Set Ω)) ×ˢ spanningSets ν n ∈
            predictableRect (E := E) 𝓖 :=
          ⟨0, n, univ, spanningSets ν n, MeasurableSet.univ, measurableSet_spanningSets ν n,
            Or.inr ⟨rfl, rfl⟩⟩
        rw [trim_measurableSet_eq hle (measurableSet_of_mem_predictableRect 𝓖 hmem),
          (rect measurableSet_Iic MeasurableSet.univ (measurableSet_spanningSets ν n)).2,
          measure_univ, one_mul, Measure.prod_prod, nnvolume_Iic]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_spanningSets_lt_top ν n).ne
      · intro s hs
        have hsm := measurableSet_of_mem_predictableRect 𝓖 hs
        rw [trim_measurableSet_eq hle hsm, trim_measurableSet_eq hle hsm, hagree s hs]
    have hHm : Measurable H := hH.mono hle le_rfl
    simp only [Pi.one_apply, mul_one]
    rw [← key₁ H hHm, ← key₂ H hHm, ← lintegral_trim hle hH, ← lintegral_trim hle hH, htrim]

/-- The natural filtration of `N` enlarged at time `0` by a σ-algebra `𝓗`:
`𝓖_t = 𝓗 ∨ σ(N|_{[0, t] × E})`. For `𝓗 = 𝓕^B_∞` this is `𝓕^B_∞ ⊗ 𝓕^N_t`, which contains
`𝓕^B_t ⊗ 𝓕^N_t`. -/
noncomputable def enlargedPoissonFiltration (N : Ω → Measure (ℝ≥0 × E)) (hN : Measurable N)
    (𝓗 : MeasurableSpace Ω) (h𝓗 : 𝓗 ≤ mΩ) : Filtration ℝ≥0 mΩ where
  seq t := 𝓗 ⊔ poissonFiltration N hN t
  mono' _ _ hst := sup_le_sup_left ((poissonFiltration N hN).mono hst) 𝓗
  le' t := sup_le h𝓗 ((poissonFiltration N hN).le t)

/-- **Poisson, independent enlargement**: a Poisson random measure of intensity `ds ⊗ ν` keeps the
intensity `1` in its natural filtration enlarged by `σ(B)`, for a random element `B` independent
of `N` (on a product space, `B` can be a Brownian path and `𝓖_t = 𝓕^B_∞ ⊗ 𝓕^N_t`). -/
theorem IsPoissonRandomMeasure.hasRandomMeasureIntensity_enlarged [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {β : Type*} [MeasurableSpace β]
    {B : Ω → β} (hB : Measurable B) (hind : IndepFun B N P) :
    HasRandomMeasureIntensity P
      (enlargedPoissonFiltration N h.measurable (MeasurableSpace.comap B inferInstance)
        hB.comap_le) N ν 1 := by
  have := h.isProbabilityMeasure
  refine IsPoissonRandomMeasure.hasRandomMeasureIntensity_of_indep h (fun t A hA =>
    ((IsPoissonRandomMeasure.hasRandomMeasureIntensity h).measurable_apply t A hA).mono
      le_sup_right le_rfl) fun a => ?_
  have hcomap (s : Set (ℝ≥0 × E)) (hs : MeasurableSet s) :
      MeasurableSpace.comap (fun ω => (N ω).restrict s) inferInstance ≤
        MeasurableSpace.comap N inferInstance := by
    rw [show (fun ω => (N ω).restrict s) = (fun μ : Measure (ℝ≥0 × E) => μ.restrict s) ∘ N
      from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measure.measurable_restrict hs).comap_le
  have hR : MeasurableSet (Iic a ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
  have hS : MeasurableSet (Ioi a ×ˢ (univ : Set E)) := measurableSet_Ioi.prod MeasurableSet.univ
  have h₁ : Indep (MeasurableSpace.comap (fun ω => (N ω).restrict (Iic a ×ˢ univ)) inferInstance)
      (MeasurableSpace.comap (fun ω => (N ω).restrict (Ioi a ×ˢ univ)) inferInstance) P :=
    h.indepFun_restrict hR hS (disjoint_prod.2 (Or.inl (Iic_disjoint_Ioi le_rfl)))
  have h₂ := indep_of_indep_of_le_right (show Indep (MeasurableSpace.comap B inferInstance)
    (MeasurableSpace.comap N inferInstance) P from hind) (sup_le (hcomap _ hR) (hcomap _ hS))
  have hNle : MeasurableSpace.comap N inferInstance ≤ mΩ := h.measurable.comap_le
  have h₃ := Indep.sup_left h₁ h₂ ((hcomap _ hR).trans hNle) hB.comap_le
    ((hcomap _ hS).trans hNle)
  rwa [sup_comm] at h₃

/-- An intensity for a filtration is an intensity for every smaller filtration to which the random
measure is adapted and for which the intensity is predictable. -/
theorem HasRandomMeasureIntensity.mono {ℱ 𝓖 : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)}
    {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞} (h : HasRandomMeasureIntensity P ℱ ξ ν ψ) (h𝓖 : 𝓖 ≤ ℱ)
    (hadapt : ∀ t A, MeasurableSet A → Measurable[𝓖 t] fun ω => ξ ω (Iic t ×ˢ A))
    (hψ : Measurable[𝓖.predictable.prod (inferInstance : MeasurableSpace E)] ψ) :
    HasRandomMeasureIntensity P 𝓖 ξ ν ψ where
  measurable_apply := hadapt
  measurable_intensity := hψ
  lintegral_eq H hH := by
    have hp : 𝓖.predictable ≤ ℱ.predictable :=
      measurableSpace_le_predictable_of_measurableSet
        (fun A hA => measurableSet_predictable_singleton_bot_prod (h𝓖 ⊥ A hA))
        fun i A hA => measurableSet_predictable_Ioi_prod (h𝓖 i A hA)
    exact h.lintegral_eq H (hH.mono (sup_le_sup_right (MeasurableSpace.comap_mono hp) _) le_rfl)

end Poisson

/-! ### The canonical Poisson marked point process and Tau Ceti's `poissonLaw` -/

section PoissonLaw

open TauCeti.Probability

variable {ν : Measure E}

/-- The points of `[0, τ]` form a random measure. -/
theorem measurable_horizonMeasure {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n)) (τ : ℝ) :
    Measurable (horizonMeasure T Z τ) :=
  Measure.measurable_sum.comp (measurable_pi_iff.2 fun n =>
    Measurable.ite (measurableSet_le (hT n) measurable_const)
      (Measure.measurable_dirac.comp ((ENNReal.measurable_toNNReal.comp (hT n)).prodMk (hZ n)))
      measurable_const)

/-- `exp(∫∫ (ψ - 1))` over `(0, t] × E` in lean-pool's form is `e^{-∫ (1 - ψ)}` on `ℝ≥0 × E`, for
`ψ = e^{-f}`. -/
private theorem ofReal_exp_setIntegral_eq_expNeg [IsFiniteMeasure ν] {f : ℝ≥0 × E → ℝ≥0∞}
    (hf : Measurable f) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (∫ p in Ioc 0 (t : ℝ≥0∞) ×ˢ univ,
        ((ENNReal.expNeg (f (p.1.toNNReal, p.2)) : ℝ≥0∞).toReal - 1) ∂(ennvolume.prod ν))) =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
        ∂((nnvolume.prod ν).restrict (Iic t ×ˢ univ))) : ℝ≥0∞) := by
  set ψ : ℝ≥0∞ × E → ℝ≥0∞ := fun p => (ENNReal.expNeg (f (p.1.toNNReal, p.2)) : ℝ≥0∞)
  have hψ : Measurable ψ := (measurable_coe_nnreal_ennreal.comp
    (ENNReal.measurable_expNeg.comp (hf.comp ((ENNReal.measurable_toNNReal.comp
      measurable_fst).prodMk measurable_snd))))
  have hψ1 (p : ℝ≥0∞ × E) : ψ p ≤ 1 := ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
  have hg : Measurable fun x : ℝ≥0 × E => 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp hf))
  set L := ∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂((nnvolume.prod ν).restrict (Iic t ×ˢ univ))
  -- the integral `∫ (1 - ψ)` in the two time axes
  have hL : ∫⁻ p in Ioc 0 (t : ℝ≥0∞) ×ˢ univ, (1 - ψ p) ∂(ennvolume.prod ν) = L := by
    have hg' : Measurable fun p : ℝ≥0∞ × E => 1 - ψ p := measurable_const.sub hψ
    have h1 := lintegral_ofReal_prod (ν := ν) t.coe_nonneg hg'
    rw [ENNReal.ofReal_coe_nnreal] at h1
    rw [← h1]
    refine (lintegral_toNNReal_prod (τ := (t : ℝ)) hg).trans ?_
    rw [Real.toNNReal_coe, lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine congrArg (fun μ => ∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ)
      (Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩))
    · exact measure_mono_null (fun x hx => (hx.2 (prod_mono Ioc_subset_Iic_self subset_rfl
        hx.1)).elim) measure_empty
    · refine measure_mono_null (t := {0} ×ˢ univ) (fun x hx => ⟨?_, mem_univ _⟩) ?_
      · by_contra h0
        exact hx.2 ⟨⟨pos_iff_ne_zero.2 h0, hx.1.1⟩, mem_univ _⟩
      · rw [Measure.prod_prod, measure_singleton, zero_mul]
  have hLfin : L ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (nnvolume.prod ν).restrict (Iic t ×ˢ univ) univ) ?_ ?_
    · rw [Measure.restrict_apply_univ, Measure.prod_prod, nnvolume_Iic]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν univ)
    · rw [← lintegral_one]
      exact lintegral_mono fun x => tsub_le_self
  -- the Bochner integral of `ψ - 1`
  have hB : ∫ p in Ioc 0 (t : ℝ≥0∞) ×ˢ univ, ((ψ p).toReal - 1) ∂(ennvolume.prod ν) =
      -L.toReal := by
    have hnn : 0 ≤ᵐ[(ennvolume.prod ν).restrict (Ioc 0 (t : ℝ≥0∞) ×ˢ univ)]
        fun p => 1 - (ψ p).toReal :=
      ae_of_all _ fun p => sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact hψ1 p))
    rw [show (fun p => (ψ p).toReal - 1) = fun p => -(1 - (ψ p).toReal) from
        funext fun p => by ring, integral_neg,
      integral_eq_lintegral_of_nonneg_ae hnn
        (measurable_const.sub hψ.ennreal_toReal).aestronglyMeasurable, ← hL]
    congr 3
  rw [hB, ← ENNReal.coe_toNNReal hLfin, ENNReal.expNeg_coe, ENNReal.coe_toReal]
  rfl

/-- **The canonical Poisson marked point process is Tau Ceti's Poisson law** (finite horizon):
under lean-pool's Poisson process `mppLaw (poissonMPPKernel ν z₀)` started at `(0, z₀)`, with
`ν` finite, the points `(Tₖ, Zₖ)`, `k ≥ 1`, of `[0, t]` form a random measure on `ℝ≥0 × E` whose
law is `poissonLaw` of `ds ν(dz)` restricted to `[0, t] × E`. The proof compares Laplace
functionals on simple tests, with lean-pool's exponential formula `lintegral_mppProdAt`. -/
theorem map_horizonMeasure_mppLaw_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (t : ℝ≥0) :
    (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac ((0 : ℝ≥0∞), z₀))).map
        (horizonMeasure (fun n => seqTime (n + 1)) (fun n => seqMark (n + 1)) t) =
      ((nnvolume.prod ν).restrict (Iic t ×ˢ univ)).poissonLaw := by
  set Q := mppLaw (poissonMPPKernel ν z₀) (Measure.dirac ((0 : ℝ≥0∞), z₀))
  set M := horizonMeasure (fun n => seqTime (E := E) (n + 1)) (fun n => seqMark (n + 1)) (t : ℝ)
  set Λ := (nnvolume.prod ν).restrict (Iic t ×ˢ univ)
  have hM : Measurable M :=
    measurable_horizonMeasure (fun n => measurable_seqTime _) (fun n => measurable_seqMark _) _
  have key := Measure.map_eq_of_laplaceFunctional_sum_indicator_eq (P := Q) (Q := Λ.poissonLaw)
    (N := M) (M := id) hM.aemeasurable measurable_id.aemeasurable ?_
  · rwa [Measure.map_id] at key
  intro k A hA _ c
  set f : ℝ≥0 × E → ℝ≥0∞ := fun x => ∑ i, (A i).indicator (fun _ => (c i : ℝ≥0∞)) x
  have hf : Measurable f := Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hA i)
  have hfle (x : ℝ≥0 × E) : f x ≤ ∑ i, (c i : ℝ≥0∞) :=
    Finset.sum_le_sum fun i _ => by by_cases hx : x ∈ A i <;> simp [hx]
  set ψ : ℝ≥0∞ × E → ℝ≥0∞ := fun p => (ENNReal.expNeg (f (p.1.toNNReal, p.2)) : ℝ≥0∞)
  have hψ : Measurable ψ := (measurable_coe_nnreal_ennreal.comp
    (ENNReal.measurable_expNeg.comp (hf.comp ((ENNReal.measurable_toNNReal.comp
      measurable_fst).prodMk measurable_snd))))
  have hε : (ENNReal.expNeg (∑ i, (c i : ℝ≥0∞)) : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.natCast_ne_top _
  have hψε (p : ℝ≥0∞ × E) : (ENNReal.expNeg (∑ i, (c i : ℝ≥0∞)) : ℝ≥0∞) ≤ ψ p :=
    ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg (hfle _))
  have hψC (p : ℝ≥0∞ × E) : ψ p ≤ 1 := ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
  have hμ₀ : ∀ᵐ q ∂(Measure.dirac ((0 : ℝ≥0∞), z₀)), q.1 = 0 :=
    (ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)).2 rfl
  have hexp := lintegral_mppProdAt (ν := ν) (t := (t : ℝ≥0∞)) z₀ hψ hε ENNReal.one_ne_top hψε hψC
    hμ₀ ENNReal.coe_lt_top
  have hae : ∀ᵐ ω ∂Q, (ENNReal.expNeg (∫⁻ x, f x ∂M ω) : ℝ≥0∞) = mppProdAt ψ t ω := by
    filter_upwards [ae_mem_iUnion_mppStratum_poissonMPPKernel (μ₀ := Measure.dirac
      ((0 : ℝ≥0∞), z₀)) (ν := ν) z₀ ENNReal.coe_ne_top] with ω hω
    obtain ⟨m, hm⟩ := mem_iUnion.1 hω
    rw [mppProdAt_of_mem hm]
    have hmono := monotone_of_mem_mppIncreasing hm.1
    have hiff (n : ℕ) : seqTime (n + 1) ω ≤ ENNReal.ofReal t ↔ n < m := by
      rw [ENNReal.ofReal_coe_nnreal]
      constructor
      · intro hn
        by_contra hnm
        exact absurd ((hmono (Nat.succ_le_succ (not_lt.1 hnm))).trans hn) (not_le.2 hm.2.2)
      · intro hn
        have hm0 : m ≠ 0 := by omega
        exact (hmono (Nat.succ_le_of_lt hn)).trans (hm.2.1.resolve_left hm0)
    rw [lintegral_horizonMeasure ω hf, tsum_eq_sum (s := Finset.range m) fun n hn =>
      ite_eq_right ((hiff n).not.2 (by simpa using hn)), ENNReal.expNeg_sum,
      ENNReal.ofNNReal_finsetProd]
    refine Finset.prod_congr rfl fun n hn => ?_
    rw [ite_eq_left ((hiff n).2 (Finset.mem_range.1 hn))]
    rfl
  rw [Measure.laplaceFunctional_poissonLaw Λ hf, Measure.laplaceFunctional_def,
    lintegral_congr_ae hae, hexp, ofReal_exp_setIntegral_eq_expNeg hf]

end PoissonLaw


end ProbabilityTheory.MarkedPointProcess
