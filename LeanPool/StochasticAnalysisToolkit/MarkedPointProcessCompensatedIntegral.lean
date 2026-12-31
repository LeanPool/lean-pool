/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityBridge
public import LeanPool.StochasticAnalysisToolkit.RandomMeasureIntegral
public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
public import TauCeti.Probability.PointProcess.Poisson.Simplicity
import Mathlib.MeasureTheory.Function.Floor

/-!
# Integrals against a compensated random measure

The random measure `ξ` on `ℝ≥0 × E` has a form (D) intensity `ψ`
(`HasRandomMeasureIntensity P ℱ ξ ν ψ`, from `MarkedPointProcessIntensityBridge`): its
compensator is `ψ(s, ω, z) ds ν(dz)` with `ψ` predictable, `[0, ∞]`-valued and time-dependent,
`ν` σ-finite, any filtration, and `ξ([0, t] × E)` may be infinite (infinite activity). This file
builds the `L¹` and `L²` integrals of predictable integrands against `ξ - ψ ds ν(dz)`. The model
is Jacod (1979), Chapter III, §3c, for an absolutely continuous compensator.

## Main definitions

* `IsAdaptedRandomMeasure P ℱ ξ`: `ξ|_{[0, t] × E}` is an `𝓕_t`-measurable random measure, a.s.
  finite on `[0, t] × Aₙ` for a countable measurable cover `(Aₙ)` of the marks.
* `IsTimeSimple ρ`: `ρ` is s-finite and, for `ρ`-a.e. `a`, `ρ|_{{a₁} × E} = δ_a` (at most one
  point at each time; Jacod's integer-valued measures, (3.18)–(3.19), by
  `isTimeSimple_of_isIntegerValued`).
* `compensatorMeasure P ν ψ`: the measure `P(dω) ψ ds ν(dz)` on `(ℝ≥0 × Ω) × E`. `Integrable W`
  and `MemLp W 2` against it are `E ∫ |W| ψ dλ < ∞` and `E ∫ W² ψ dλ < ∞`.
* `compensatedIntegral ξ ν ψ H ω = ∫ H dξ(ω) - ∫ H ψ dλ`, pathwise (Bochner integrals), and
  `compensatedProcess ξ ν ψ W t`, the integral of `W 1_{s ≤ t}`.
* `compensatorTruncation ν ψ H n`: `H` on `{|H| ≤ n, ψ ≤ n, z ∈ Eₙ, s ≤ n}`, `Eₙ` the spanning
  sets of `ν`; its compensator `∫ |H| ψ dλ` is bounded pathwise.
* `compensatedL2Integral P ξ ν ψ H ∈ L²(P)`, the `L²` limit of the integrals of the truncations,
  and `compensatedL2Process P ξ ν ψ W t`.

## Main results

* **`L¹`** (Jacod (3.64), (3.67)(a), (3.71)(b)):
  `HasRandomMeasureIntensity.integrable_compensatedIntegral` (a.s. pathwise integrability,
  integrability, mean zero);
  `HasRandomMeasureIntensity.setIntegral_compensatedProcess_eq`, `condExp_compensatedProcess`,
  `martingale_compensatedProcess`: a martingale for `E ∫_{[0, t] × E} |W| ψ dλ < ∞`.
* **Second moments** (Jacod (3.65), (3.66), (3.71)(a)):
  `HasRandomMeasureIntensity.lintegral_mul_add_lintegral_mul`, the identity
  `E[ξU ξV] + E[λU λV] = E ∫ UV ψ dλ + E[ξU λV] + E[ξV λU]` in `[0, ∞]` for predictable
  `U, V ≥ 0`, with no integrability assumption; `lintegral_sq_compensatedIntegral_of_le` (bounded
  compensator) and `eLpNorm_compensatedIntegral`: **the isometry**
  `‖∫ H d(ξ - ψλ)‖_{L²(P)} = ‖H‖_{L²(P ⊗ ψλ)}` for `H ∈ L¹ ∩ L²`, `ξ` a.s. time-simple.
* **`L²`**: `tendsto_compensatedL2Integral_truncation`, `tendsto_compensatedL2Integral` (the
  `L²` integral is the `L²` limit of the `L¹ ∩ L²` integrals, for every approximating sequence),
  `eLpNorm_compensatedL2Integral` (isometry), `compensatedL2Integral_ae_eq` (it is the pathwise
  integral on `L¹ ∩ L²`), `setIntegral_compensatedL2Process_eq`,
  `aestronglyMeasurable_compensatedL2Process` and `martingale_compensatedL2Process`: a
  square-integrable martingale.
* **The isometry needs time-simplicity**: `exists_lintegral_sq_compensatedIntegral_ne` (`ξ = λ`
  has intensity `1` and all its compensated integrals vanish).
* **Poisson**: `IsPoissonRandomMeasure.ae_measure_singleton_prod_le_one`,
  `IsPoissonRandomMeasure.ae_isTimeSimple`, `IsPoissonRandomMeasure.isAdaptedRandomMeasure`,
  and the Itô isometry `IsPoissonRandomMeasure.lintegral_sq_compensatedIntegral`
  (`E[(∫ W dN - ∫ W dλ)²] = E ∫ W² dλ`) and `IsPoissonRandomMeasure.eLpNorm_compensatedL2Integral`.
* **Tools**: `exists_isSFiniteKernel_eq_of_ne_top` (a measurable family of measures is an s-finite
  kernel where it is finite on a cover), `exists_predictable_ae_eq_leftIntegral` (predictable
  versions of `s ↦ ∫_{[0, s) × E} V dξ`), `lintegral_mul_lintegral_eq_add` (the pathwise product
  formula along `b₁ < a₁`, `b₁ = a₁`, `b₁ > a₁`).

## Conventions and differences from Jacod

* Time is `ℝ≥0` with `TauCeti.nnvolume`, `λ = ds ν(dz)`, marks in `E`; integrands are real and
  predictable for `𝒫 ⊗ 𝓔` (Mathlib's `Filtration.predictable`, lean-pool's `predictable_prod_le`).
  A time horizon is a cut `W 1_{s ≤ t}`. The integrals are pathwise Bochner integrals, a.s.
  integrable under the `L¹` hypothesis.
* **No time atoms.** `ψλ({s} × E) = 0`, so both Jacod's `a = ν({s} × E)` and his `W`-hat term
  vanish.
  `C⁰(W, ν) = |W| ψ * λ`, `C^∞(W, ν) = W² ψ * λ`, and there is no `a`-term in the isometry. In the
  proofs, the diagonals `{s = s'}` of `ξ ⊗ ψλ` and `ψλ ⊗ ψλ` are null
  (`lintegral_mul_lintegral_of_measure_singleton_prod`).
* **Regularity of `ξ`.** `HasRandomMeasureIntensity` gives only the first moments, and its field
  `measurable_apply` (counts of `[0, t] × A`) does not make `ω ↦ ∫ H dξ(ω)` measurable when masses
  are infinite: `IsAdaptedRandomMeasure` is an explicit hypothesis. The `L²` theory also needs
  `ξ` a.s. time-simple, which Jacod builds into his integer-valued measures (3.18); without it the
  isometry is false. Both hold for a Poisson random measure in its natural filtration.
* **Martingales.** The integrals are a.s. `𝓕_t`-measurable only (no completion of `𝓕`): the
  martingale in Mathlib's sense is the version `t ↦ E[M_t | 𝓕_t]`, a.s. equal to `M_t` at every
  `t`. No càdlàg version is built (it needs Doob's `L²` maximal inequality); the `L²` process is
  defined at every `t ∈ ℝ≥0`.
* **Localisation.** Instead of Jacod's stopping, the `L²` integral is reached through the
  truncations `compensatorTruncation`, whose compensator is bounded pathwise; for them the second
  moment comes from the bilinear identity and Fatou's lemma in `L²`.
* **Poisson.** `IsPoissonRandomMeasure` of Tau Ceti, intensity `ds ⊗ ν` with `ν` σ-finite
  (infinite activity), marks in a standard Borel space (Tau Ceti's Dirac decomposition of
  integer-valued measures and the simplicity of Poisson random measures).

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Chapter III, (3.18), (3.19), (3.61)–(3.71).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2018),
  doi:10.1017/9781316104477, Chapter 6 (simplicity and Dirac decompositions, via Tau Ceti).
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-! ### Integrals against a measurable family of measures -/

section Measurability

variable {X : Type*} [MeasurableSpace X]

/-- A measurable family of measures is an s-finite kernel where it is finite on the sets of a
countable measurable cover: `κ = ∑ₙ ∑ₖ 1{⌊ρ(Dₙ)⌋ = k} ρ|_{Dₙ}` for the disjointed cover `Dₙ`. -/
theorem exists_isSFiniteKernel_eq_of_ne_top {m : MeasurableSpace Ω} {ρ : Ω → Measure X}
    (hρ : Measurable[m] ρ) {D : ℕ → Set X} (hD : ∀ n, MeasurableSet (D n))
    (hDU : ⋃ n, D n = univ) :
    ∃ κ : @Kernel Ω X m _, IsSFiniteKernel κ ∧ ∀ ω, (∀ n, ρ ω (D n) ≠ ∞) → κ ω = ρ ω := by
  classical
  set D' := disjointed D
  have hD' : ∀ n, MeasurableSet (D' n) := MeasurableSet.disjointed hD
  have hcoe : ∀ n, Measurable[m] fun ω => ρ ω (D' n) := fun n =>
    (Measure.measurable_coe (hD' n)).comp hρ
  let F : ℕ × ℕ → Ω → Measure X := fun p ω =>
    if ρ ω (D' p.1) ≠ ∞ ∧ ⌊(ρ ω (D' p.1)).toNNReal⌋₊ = p.2 then (ρ ω).restrict (D' p.1) else 0
  have hF : ∀ p, Measurable[m] (F p) := fun p => Measurable.ite
    ((measurableSet_eq_fun (hcoe p.1) measurable_const).compl.inter
      (measurableSet_eq_fun (Measurable.nat_floor (ENNReal.measurable_toNNReal.comp (hcoe p.1)))
        measurable_const))
    ((Measure.measurable_restrict (hD' p.1)).comp hρ) measurable_const
  let κ : ℕ × ℕ → @Kernel Ω X m _ := fun p => ⟨F p, hF p⟩
  have hκ : ∀ p, IsFiniteKernel (κ p) := fun p =>
    ⟨⟨p.2 + 1, by simp, fun ω => by
      change F p ω univ ≤ _
      simp only [F]
      split_ifs with hk
      · rw [Measure.restrict_apply_univ, ← ENNReal.coe_toNNReal hk.1, ← hk.2]
        exact_mod_cast (Nat.lt_floor_add_one _).le
      · simp⟩⟩
  refine ⟨Kernel.sum κ, inferInstance, fun ω hω => ?_⟩
  have hsum : Measure.sum (fun n => (ρ ω).restrict (D' n)) = ρ ω := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed D) hD', iUnion_disjointed, hDU,
      Measure.restrict_univ]
  have hfin : ∀ n, ρ ω (D' n) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top (hω n) (measure_mono (disjointed_subset D n))
  ext s hs
  conv_rhs => rw [← hsum]
  rw [Kernel.sum_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    tsum_prod (f := fun n k => κ (n, k) ω s)]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_single ⌊(ρ ω (D' n)).toNNReal⌋₊]
  · change F _ ω s = _
    simp [F, hfin n]
  · intro k hk
    change F _ ω s = 0
    simp only [F]
    rw [ite_eq_right fun h => absurd h.2.symm hk]
    rfl

/-- **Integrals against a measurable family of measures** that is almost surely finite on the
sets of a countable measurable cover: `ω ↦ ∫⁻ f(ω, ·) dρ(ω)` is almost everywhere equal to an
`m`-measurable function, for every `m ⊗ 𝓑`-measurable `f ≥ 0`. -/
theorem exists_measurable_ae_eq_lintegral {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {ρ : Ω → Measure X} (hρ : Measurable[m] ρ) {D : ℕ → Set X}
    (hD : ∀ n, MeasurableSet (D n)) (hDU : ⋃ n, D n = univ)
    (hfin : ∀ n, ∀ᵐ ω ∂P, ρ ω (D n) ≠ ∞) {f : Ω × X → ℝ≥0∞}
    (hf : Measurable[m.prod inferInstance] f) :
    ∃ g : Ω → ℝ≥0∞, Measurable[m] g ∧ (fun ω => ∫⁻ x, f (ω, x) ∂ρ ω) =ᵐ[P] g := by
  obtain ⟨κ, hκ, heq⟩ := exists_isSFiniteKernel_eq_of_ne_top hρ hD hDU
  refine ⟨fun ω => ∫⁻ x, f (ω, x) ∂κ ω,
    @Measurable.lintegral_kernel_prod_right' _ _ m _ κ hκ f hf, ?_⟩
  filter_upwards [ae_all_iff.2 hfin] with ω hω
  rw [heq ω hω]

end Measurability


/-! ### Predictable integrands on `[0, t]` -/

section TimeCut

/-- `(ω, (s, z)) ↦ ((s ∧ t, ω), z)` is measurable from `𝓕_t ⊗ 𝓑(ℝ≥0 × E)` to `𝒫 ⊗ 𝓔`: a
predictable integrand, read on `[0, t]`, is `𝓕_t ⊗ 𝓑`-measurable. -/
theorem measurable_minTime_predictable (ℱ : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    @Measurable (Ω × (ℝ≥0 × E)) ((ℝ≥0 × Ω) × E) ((ℱ t).prod inferInstance)
      (ℱ.predictable.prod inferInstance) fun p => ((min p.2.1 t, p.1), p.2.2) := by
  let m1 : MeasurableSpace (Ω × (ℝ≥0 × E)) := (ℱ t).prod inferInstance
  have hsnd : Measurable[m1] fun p : Ω × (ℝ≥0 × E) => p.2 := measurable_snd
  have hfst : ∀ {F : Set Ω}, MeasurableSet[ℱ t] F →
      MeasurableSet[m1] ((fun p : Ω × (ℝ≥0 × E) => p.1) ⁻¹' F) :=
    fun hF => @measurable_fst Ω (ℝ≥0 × E) (ℱ t) _ _ hF
  refine Measurable.prodMk ?_ hsnd.snd
  refine @measurable_generateFrom _ _ m1 _ _ ?_
  rintro - (⟨F, hF, rfl⟩ | ⟨i, F, hF, rfl⟩)
  · have e : (fun p : Ω × (ℝ≥0 × E) => (min p.2.1 t, p.1)) ⁻¹' ({⊥} ×ˢ F) =
        (fun p : Ω × (ℝ≥0 × E) => min p.2.1 t) ⁻¹' {⊥} ∩
          (fun p : Ω × (ℝ≥0 × E) => p.1) ⁻¹' F := by
      ext p
      simp
    rw [e]
    exact ((hsnd.fst.min measurable_const) (measurableSet_singleton _)).inter
      (hfst (ℱ.mono bot_le _ hF))
  · by_cases hit : i < t
    · have e : (fun p : Ω × (ℝ≥0 × E) => (min p.2.1 t, p.1)) ⁻¹' (Ioi i ×ˢ F) =
          (fun p : Ω × (ℝ≥0 × E) => p.2.1) ⁻¹' Ioi i ∩
            (fun p : Ω × (ℝ≥0 × E) => p.1) ⁻¹' F := by
        ext p
        simp [lt_min_iff, hit]
      rw [e]
      exact (hsnd.fst measurableSet_Ioi).inter (hfst (ℱ.mono hit.le _ hF))
    · have e : (fun p : Ω × (ℝ≥0 × E) => (min p.2.1 t, p.1)) ⁻¹' (Ioi i ×ˢ F) = ∅ := by
        ext p
        simp only [mem_preimage, mem_prod, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd (h.trans_le (min_le_right _ _)) hit
      rw [e]
      exact MeasurableSet.empty

/-- `{s ≤ t}` is a predictable set. -/
theorem measurableSet_predictable_time_le (ℱ : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    MeasurableSet[ℱ.predictable.prod (inferInstance : MeasurableSpace E)]
      {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t} :=
  @measurable_fst _ _ ℱ.predictable _ _
    ((measurable_fst_predictable_nnreal ℱ) measurableSet_Iic)

/-- Integrals over `[0, t] × E` of a predictable integrand against `ρ(ω)|_{[0, t] × E}`. -/
theorem setLIntegral_eq_lintegral_minTime (ρ : Measure (ℝ≥0 × E)) (t : ℝ≥0) (ω : Ω)
    (H : (ℝ≥0 × Ω) × E → ℝ≥0∞) :
    ∫⁻ x in Iic t ×ˢ univ, H ((x.1, ω), x.2) ∂ρ =
      ∫⁻ x, H ((min x.1 t, ω), x.2) ∂ρ.restrict (Iic t ×ˢ univ) :=
  setLIntegral_congr_fun (measurableSet_Iic.prod MeasurableSet.univ) fun x hx => by
    have h : min x.1 t = x.1 := min_eq_left hx.1
    simp only [h]

end TimeCut

/-! ### Adapted random measures -/

section Adapted

/-- **An adapted random measure, a.s. locally finite in the marks.** For every `t`, the
restriction `ξ(ω)|_{[0, t] × E}` is an `𝓕_t`-measurable random measure, and `ξ([0, t] × Aₙ)` is
almost surely finite for a countable measurable cover `(Aₙ)` of the marks. Infinite activity is
allowed: `ξ([0, t] × E)` may be infinite. This is the regularity needed to read integrals
against `ξ` as random variables; `HasRandomMeasureIntensity.measurable_apply` (counts of the sets
`[0, t] × A` only) does not give it when masses are infinite. -/
structure IsAdaptedRandomMeasure (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (ξ : Ω → Measure (ℝ≥0 × E)) : Prop where
  /-- `ξ|_{[0, t] × E}` is `𝓕_t`-measurable -/
  measurable_restrict : ∀ t, Measurable[ℱ t] fun ω => (ξ ω).restrict (Iic t ×ˢ univ)
  /-- a cover of the marks on which `ξ` is a.s. finite on bounded times -/
  exists_cover : ∃ A : ℕ → Set E, (∀ n, MeasurableSet (A n)) ∧ ⋃ n, A n = univ ∧
    ∀ t n, ∀ᵐ ω ∂P, ξ ω (Iic t ×ˢ A n) ≠ ∞

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)}

namespace IsAdaptedRandomMeasure

variable (hξ : IsAdaptedRandomMeasure P ℱ ξ)
include hξ

/-- An adapted random measure is measurable. -/
theorem measurable : Measurable ξ := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : (fun ω => ξ ω B) = fun ω => ⨆ n : ℕ, (ξ ω).restrict (Iic (n : ℝ≥0) ×ˢ univ) B := by
    funext ω
    simp_rw [Measure.restrict_apply hB]
    rw [← Monotone.measure_iUnion fun i j hij => inter_subset_inter_right _
      (prod_mono (Iic_subset_Iic.2 (by exact_mod_cast hij)) subset_rfl), ← inter_iUnion,
      ← iUnion_prod_const]
    have hU : (⋃ i : ℕ, Iic (i : ℝ≥0)) = univ := by
      ext t
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge t
    rw [hU, univ_prod_univ, inter_univ]
  rw [e]
  exact Measurable.iSup fun n =>
    ((Measure.measurable_coe hB).comp (hξ.measurable_restrict n)).mono (ℱ.le n) le_rfl

/-- **Integrals of predictable integrands over `[0, t] × E`** are a.s. equal to
`𝓕_t`-measurable random variables. -/
theorem exists_measurable_ae_eq_setLIntegral (t : ℝ≥0) {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hH : Measurable[ℱ.predictable.prod inferInstance] H) :
    ∃ g : Ω → ℝ≥0∞, Measurable[ℱ t] g ∧
      (fun ω => ∫⁻ x in Iic t ×ˢ univ, H ((x.1, ω), x.2) ∂ξ ω) =ᵐ[P] g := by
  obtain ⟨A, hA, hAU, hAfin⟩ := hξ.exists_cover
  have hf := @Measurable.comp _ _ _ ((ℱ t).prod inferInstance)
    (ℱ.predictable.prod inferInstance) _ _ _ hH (measurable_minTime_predictable ℱ t)
  obtain ⟨g, hg, hae⟩ := exists_measurable_ae_eq_lintegral (P := P)
    (ρ := fun ω => (ξ ω).restrict (Iic t ×ˢ univ))
    (hξ.measurable_restrict t) (D := fun n => univ ×ˢ A n)
    (fun n => MeasurableSet.univ.prod (hA n)) (by rw [← prod_iUnion, hAU, univ_prod_univ])
    (fun n => (hAfin t n).mono fun ω hω => by
      rwa [Measure.restrict_apply (MeasurableSet.univ.prod (hA n)), prod_inter_prod, univ_inter,
        inter_univ]) hf
  exact ⟨g, hg, EventuallyEq.trans (Eventually.of_forall fun ω =>
    setLIntegral_eq_lintegral_minTime _ t ω H) hae⟩

/-- Integrals against an adapted random measure are a.s. measurable. -/
theorem aemeasurable_lintegral {f : Ω × (ℝ≥0 × E) → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun ω => ∫⁻ x, f (ω, x) ∂ξ ω) P := by
  obtain ⟨A, hA, hAU, hAfin⟩ := hξ.exists_cover
  have hU : ⋃ k : ℕ, Iic (k.unpair.1 : ℝ≥0) ×ˢ A k.unpair.2 = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x.1
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hAU.symm ▸ mem_univ x.2 : x.2 ∈ ⋃ n, A n)
    exact ⟨Nat.pair n j, by simpa [Nat.unpair_pair] using ⟨hn, hj⟩⟩
  obtain ⟨g, hg, hae⟩ := exists_measurable_ae_eq_lintegral (P := P) (m := mΩ)
    (ρ := ξ) hξ.measurable
    (D := fun k : ℕ => Iic (k.unpair.1 : ℝ≥0) ×ˢ A k.unpair.2)
    (fun k => measurableSet_Iic.prod (hA _)) hU (fun k => hAfin _ _) hf
  exact ⟨g, hg, hae⟩

end IsAdaptedRandomMeasure

end Adapted

/-! ### The compensator measure and the compensated integral -/

section Compensated

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞}

/-- **The compensator measure** `P(dω) ψ(s, ω, z) ds ν(dz)` on `(ℝ≥0 × Ω) × E`, the Doléans
measure of the compensator `ψλ`. Integrability against it is Jacod's condition
`E ∫ |W| ψ dλ < ∞`, membership in `L²` is `E ∫ W² ψ dλ < ∞`. -/
noncomputable def compensatorMeasure (P : Measure Ω) (ν : Measure E)
    (ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞) : Measure ((ℝ≥0 × Ω) × E) :=
  ((P.prod (nnvolume.prod ν)).map fun r => ((r.2.1, r.1), r.2.2)).withDensity ψ

/-- **The compensated integral** `∫ H d(ξ - ψλ)(ω)` over `ℝ≥0 × E`, pathwise: the difference of
the Bochner integrals against `ξ(ω)` and against `ψ(·, ω, ·) ds ν(dz)`. -/
noncomputable def compensatedIntegral (ξ : Ω → Measure (ℝ≥0 × E)) (ν : Measure E)
    (ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (H : (ℝ≥0 × Ω) × E → ℝ) (ω : Ω) : ℝ :=
  ∫ x, H ((x.1, ω), x.2) ∂ξ ω - ∫ x, H ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω

/-- **The compensated process** `t ↦ ∫_{[0, t] × E} W d(ξ - ψλ)`. -/
noncomputable def compensatedProcess (ξ : Ω → Measure (ℝ≥0 × E)) (ν : Measure E)
    (ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (W : (ℝ≥0 × Ω) × E → ℝ) (t : ℝ≥0) : Ω → ℝ :=
  compensatedIntegral ξ ν ψ ({y | y.1.1 ≤ t}.indicator W)

theorem lintegral_intensityMeasure (hψ : Measurable ψ) (ω : Ω)
    {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂intensityMeasure ν ψ ω = ∫⁻ x, f x * ψ ((x.1, ω), x.2) ∂(nnvolume.prod ν) := by
  have hψω : Measurable fun x : ℝ≥0 × E => ψ ((x.1, ω), x.2) := hψ.comp (by fun_prop)
  rw [intensityMeasure, lintegral_withDensity_eq_lintegral_mul _ hψω hf]
  simp only [Pi.mul_apply, mul_comm]

/-- Integrals against `ψλ` are measurable in `ω`. -/
theorem measurable_lintegral_intensityMeasure [SFinite ν] (hψ : Measurable ψ)
    {f : Ω × (ℝ≥0 × E) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω => ∫⁻ x, f (ω, x) ∂intensityMeasure ν ψ ω := by
  have e : (fun ω => ∫⁻ x, f (ω, x) ∂intensityMeasure ν ψ ω) =
      fun ω => ∫⁻ x, f (ω, x) * ψ ((x.1, ω), x.2) ∂(nnvolume.prod ν) := by
    funext ω
    exact lintegral_intensityMeasure hψ ω (hf.comp measurable_prodMk_left)
  have hψ' : Measurable fun p : Ω × (ℝ≥0 × E) => ψ ((p.2.1, p.1), p.2.2) :=
    hψ.comp (by fun_prop)
  rw [e]
  exact (hf.mul hψ').lintegral_prod_right'

/-- Integrals of predictable integrands over `[0, t] × E` against `ψλ` are `𝓕_t`-measurable. -/
theorem measurable_setLIntegral_intensityMeasure [SFinite ν]
    (hψ : Measurable[ℱ.predictable.prod inferInstance] ψ) (t : ℝ≥0) {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hH : Measurable[ℱ.predictable.prod inferInstance] H) :
    Measurable[ℱ t] fun ω => ∫⁻ x in Iic t ×ˢ univ, H ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω := by
  have hle := predictable_prod_le (E := E) ℱ
  have e : (fun ω => ∫⁻ x in Iic t ×ˢ univ, H ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω) =
      fun ω => ∫⁻ x, (fun y => H y * ψ y) ((min x.1 t, ω), x.2)
        ∂(nnvolume.prod ν).restrict (Iic t ×ˢ univ) := by
    funext ω
    have hψω : Measurable fun x : ℝ≥0 × E => ψ ((x.1, ω), x.2) :=
      (hψ.mono hle le_rfl).comp (by fun_prop)
    have hHω : Measurable fun x : ℝ≥0 × E => H ((x.1, ω), x.2) :=
      (hH.mono hle le_rfl).comp (by fun_prop)
    rw [intensityMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _ hψω hHω
      (measurableSet_Iic.prod MeasurableSet.univ)]
    rw [← setLIntegral_eq_lintegral_minTime _ t ω fun y => H y * ψ y]
    simp only [Pi.mul_apply, mul_comm]
  rw [e]
  exact @Measurable.lintegral_prod_right' Ω (ℝ≥0 × E) (ℱ t) _ _ _ _
    (@Measurable.comp _ _ _ ((ℱ t).prod inferInstance) (ℱ.predictable.prod inferInstance) _ _ _
      (hH.mul hψ) (measurable_minTime_predictable ℱ t))

theorem lintegral_compensatorMeasure [SFinite ν] (hψ : Measurable ψ)
    {f : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂compensatorMeasure P ν ψ =
      ∫⁻ ω, ∫⁻ x, f ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω ∂P := by
  have he : Measurable fun r : Ω × (ℝ≥0 × E) => ((r.2.1, r.1), r.2.2) := by fun_prop
  rw [compensatorMeasure, lintegral_withDensity_eq_lintegral_mul _ hψ hf,
    lintegral_map (hψ.mul hf) he,
    lintegral_prod (fun a : Ω × (ℝ≥0 × E) => (ψ * f) ((a.2.1, a.1), a.2.2))
      ((hψ.mul hf).comp he).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [lintegral_intensityMeasure hψ ω (f := fun x => f ((x.1, ω), x.2)) (hf.comp (by fun_prop))]
  simp only [Pi.mul_apply, mul_comm]

theorem intensityMeasure_one (ν : Measure E) (ω : Ω) :
    intensityMeasure ν (1 : (ℝ≥0 × Ω) × E → ℝ≥0∞) ω = nnvolume.prod ν := by
  rw [intensityMeasure]
  exact withDensity_one

theorem compensatorMeasure_one (P : Measure Ω) (ν : Measure E) :
    compensatorMeasure P ν 1 =
      (P.prod (nnvolume.prod ν)).map fun r : Ω × (ℝ≥0 × E) => ((r.2.1, r.1), r.2.2) :=
  withDensity_one

/-- **The compensator identity, against the compensator measure**: `E ∫ H dξ = ∫ H d(P ⊗ ψλ)`
for predictable `H ≥ 0`. -/
theorem HasRandomMeasureIntensity.lintegral_eq_compensatorMeasure [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ) {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hH : Measurable[ℱ.predictable.prod inferInstance] H) :
    ∫⁻ ω, ∫⁻ x, H ((x.1, ω), x.2) ∂ξ ω ∂P = ∫⁻ y, H y ∂compensatorMeasure P ν ψ := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  rw [h.lintegral_eq H hH, lintegral_compensatorMeasure hψ (hH.mono hle le_rfl)]
  refine lintegral_congr fun ω => ?_
  rw [lintegral_intensityMeasure hψ ω (f := fun x => H ((x.1, ω), x.2))
    ((hH.mono hle le_rfl).comp (by fun_prop))]

/-- `F(ω, x) = H((x₁, ω), x₂)` is measurable. -/
private theorem measurable_uncurry_swap {H : (ℝ≥0 × Ω) × E → ℝ} (hH : Measurable H) :
    Measurable fun p : Ω × (ℝ≥0 × E) => H ((p.2.1, p.1), p.2.2) :=
  hH.comp (by fun_prop)

/-- **The compensated integral of an `L¹` integrand** (Jacod 1979, Lemma 3.67(a), Remark 3.64
and Proposition 3.71(b), for an absolutely continuous compensator): for `H` predictable and
integrable against the compensator measure, `H(·, ω, ·)` is a.s. integrable against `ξ(ω)` and
against `ψλ(ω)`, and `∫ H d(ξ - ψλ)` is integrable with mean zero. -/
theorem HasRandomMeasureIntensity.integrable_compensatedIntegral [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    {H : (ℝ≥0 × Ω) × E → ℝ} (hH : Measurable[ℱ.predictable.prod inferInstance] H)
    (hHi : Integrable H (compensatorMeasure P ν ψ)) :
    (∀ᵐ ω ∂P, Integrable (fun x => H ((x.1, ω), x.2)) (ξ ω)) ∧
      (∀ᵐ ω ∂P, Integrable (fun x => H ((x.1, ω), x.2)) (intensityMeasure ν ψ ω)) ∧
      Integrable (compensatedIntegral ξ ν ψ H) P ∧
      ∫ ω, compensatedIntegral ξ ν ψ H ω ∂P = 0 := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  have hHm : Measurable H := hH.mono hle le_rfl
  have hF := measurable_uncurry_swap hHm
  have hfin : ∫⁻ y, ‖H y‖ₑ ∂compensatorMeasure P ν ψ ≠ ∞ := hHi.2.ne
  have h1 := integral_integral_eq_toReal_sub hF (fun g hg => hξ.aemeasurable_lintegral hg)
    ((h.lintegral_eq_compensatorMeasure (measurable_eNorm.comp hH)).trans_ne hfin)
  have h2 := integral_integral_eq_toReal_sub (M := intensityMeasure ν ψ) (P := P) hF
    (fun g hg => (measurable_lintegral_intensityMeasure hψ hg).aemeasurable)
    ((lintegral_compensatorMeasure hψ (measurable_eNorm.comp hHm)).symm.trans_ne hfin)
  have hpos := h.lintegral_eq_compensatorMeasure (ENNReal.measurable_ofReal.comp hH)
  have hneg := h.lintegral_eq_compensatorMeasure (ENNReal.measurable_ofReal.comp hH.neg)
  rw [lintegral_compensatorMeasure hψ (ENNReal.measurable_ofReal.comp hHm)] at hpos
  rw [lintegral_compensatorMeasure hψ (ENNReal.measurable_ofReal.comp hHm.neg)] at hneg
  dsimp only at h1 h2
  simp only [Function.comp_apply, Pi.neg_apply] at hpos hneg
  refine ⟨h1.1, h2.1, h1.2.1.sub h2.2.1, ?_⟩
  unfold compensatedIntegral
  rw [integral_sub h1.2.1 h2.2.1, h1.2.2, h2.2.2, hpos, hneg, sub_self]

end Compensated

/-! ### The `L¹` theory: a martingale -/

section MartingaleL1

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞} {W : (ℝ≥0 × Ω) × E → ℝ}

/-- A time cut of a predictable integrand is predictable. -/
theorem measurable_indicator_le_of_predictable
    (hW : Measurable[ℱ.predictable.prod inferInstance] W) (t : ℝ≥0) :
    Measurable[ℱ.predictable.prod inferInstance] ({y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t}.indicator W) :=
  hW.indicator (measurableSet_predictable_time_le ℱ t)

/-- `∫ φ(W 1_{[0, t]}) dρ = ∫_{[0, t] × E} φ(W) dρ` for `φ(0) = 0`. -/
theorem lintegral_comp_indicator_le (ρ : Measure (ℝ≥0 × E)) (t : ℝ≥0) (ω : Ω)
    {φ : ℝ → ℝ≥0∞} (hφ : φ 0 = 0) :
    ∫⁻ x, φ ({y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t}.indicator W ((x.1, ω), x.2)) ∂ρ =
      ∫⁻ x in Iic t ×ˢ univ, φ (W ((x.1, ω), x.2)) ∂ρ := by
  rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x.1 ≤ t
  · simp [indicator, hx]
  · simp [indicator, hx, hφ]

variable [SFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ)
  (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hW : Measurable[ℱ.predictable.prod inferInstance] W)
include h hξ hW

/-- The compensated process is integrable at every time `t` with
`E ∫_{[0, t] × E} |W| ψ dλ < ∞`. -/
theorem HasRandomMeasureIntensity.integrable_compensatedProcess {t : ℝ≥0}
    (hWi : Integrable ({y | y.1.1 ≤ t}.indicator W) (compensatorMeasure P ν ψ)) :
    Integrable (compensatedProcess ξ ν ψ W t) P :=
  (h.integrable_compensatedIntegral hξ (measurable_indicator_le_of_predictable hW t) hWi).2.2.1

/-- **The martingale identity** (Jacod 1979, Remark 3.64 and Proposition 3.71(b), absolutely
continuous compensator): `E[1_F M_t] = E[1_F M_s]` for `s ≤ t` and `F ∈ 𝓕_s`, where
`M_t = ∫_{[0, t] × E} W d(ξ - ψλ)` and `E ∫_{[0, t] × E} |W| ψ dλ < ∞`. -/
theorem HasRandomMeasureIntensity.setIntegral_compensatedProcess_eq {s t : ℝ≥0} (hst : s ≤ t)
    (hWi : Integrable ({y | y.1.1 ≤ t}.indicator W) (compensatorMeasure P ν ψ)) {F : Set Ω}
    (hF : MeasurableSet[ℱ s] F) :
    ∫ ω in F, compensatedProcess ξ ν ψ W t ω ∂P = ∫ ω in F, compensatedProcess ξ ν ψ W s ω ∂P := by
  have hle := predictable_prod_le (E := E) ℱ
  set Wt := {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t}.indicator W
  set Ws := {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s}.indicator W
  have hWt := measurable_indicator_le_of_predictable hW t
  have hWs := measurable_indicator_le_of_predictable hW s
  have hsub : Ws = {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s}.indicator Wt := by
    funext y
    by_cases hy : y.1.1 ≤ s
    · simp [Ws, Wt, indicator, hy, hy.trans hst]
    · simp [Ws, Wt, indicator, hy]
  have hWsi : Integrable Ws (compensatorMeasure P ν ψ) := by
    rw [hsub]
    exact hWi.indicator (hle _ (measurableSet_predictable_time_le ℱ s))
  set S := (Ioi s ×ˢ F) ×ˢ (univ : Set E)
  have hS : MeasurableSet[ℱ.predictable.prod inferInstance] S :=
    (measurableSet_predictable_Ioi_prod hF).prod MeasurableSet.univ
  obtain ⟨-, -, -, hzero⟩ := h.integrable_compensatedIntegral hξ (hWt.indicator hS)
    (hWi.indicator (hle _ hS))
  obtain ⟨ht1, ht2, hMt, -⟩ := h.integrable_compensatedIntegral hξ hWt hWi
  obtain ⟨hs1, hs2, hMs, -⟩ := h.integrable_compensatedIntegral hξ hWs hWsi
  have hae : compensatedIntegral ξ ν ψ (S.indicator Wt) =ᵐ[P] F.indicator
      (fun ω => compensatedProcess ξ ν ψ W t ω - compensatedProcess ξ ν ψ W s ω) := by
    filter_upwards [ht1, ht2, hs1, hs2] with ω h1 h2 h3 h4
    by_cases hω : ω ∈ F
    · rw [indicator_of_mem hω]
      have e : (fun x : ℝ≥0 × E => S.indicator Wt ((x.1, ω), x.2)) =
          fun x => Wt ((x.1, ω), x.2) - Ws ((x.1, ω), x.2) := by
        funext x
        by_cases hxs : x.1 ≤ s
        · simp [S, Wt, Ws, indicator, hω, hxs, hxs.trans hst, not_lt.2 hxs]
        · simp [S, Wt, Ws, indicator, hω, hxs, lt_of_not_ge hxs]
      unfold compensatedProcess compensatedIntegral
      rw [e, integral_sub h1 h3, integral_sub h2 h4]
      ring
    · rw [indicator_of_notMem hω]
      have e : (fun x : ℝ≥0 × E => S.indicator Wt ((x.1, ω), x.2)) = 0 := by
        funext x
        simp [S, indicator, hω]
      unfold compensatedIntegral
      rw [e]
      simp
  have hMt' : Integrable (compensatedProcess ξ ν ψ W t) P := hMt
  have hMs' : Integrable (compensatedProcess ξ ν ψ W s) P := hMs
  have key := (integral_congr_ae hae).symm.trans hzero
  rw [integral_indicator (ℱ.le s _ hF), integral_sub hMt'.integrableOn hMs'.integrableOn] at key
  exact sub_eq_zero.1 key

/-- The compensated process at time `t` is a.s. equal to an `𝓕_t`-measurable random variable. -/
theorem HasRandomMeasureIntensity.aestronglyMeasurable_compensatedProcess {t : ℝ≥0}
    (hWi : Integrable ({y | y.1.1 ≤ t}.indicator W) (compensatorMeasure P ν ψ)) :
    AEStronglyMeasurable[ℱ t] (compensatedProcess ξ ν ψ W t) P := by
  have hψ := h.measurable_intensity
  obtain ⟨gp, hgp, hp⟩ := hξ.exists_measurable_ae_eq_setLIntegral t
    (ENNReal.measurable_ofReal.comp hW)
  obtain ⟨gn, hgn, hn⟩ := hξ.exists_measurable_ae_eq_setLIntegral t
    (ENNReal.measurable_ofReal.comp hW.neg)
  have hlp := measurable_setLIntegral_intensityMeasure (ν := ν) hψ t
    (ENNReal.measurable_ofReal.comp hW)
  have hln := measurable_setLIntegral_intensityMeasure (ν := ν) hψ t
    (ENNReal.measurable_ofReal.comp hW.neg)
  obtain ⟨h1, h2, -, -⟩ := h.integrable_compensatedIntegral hξ
    (measurable_indicator_le_of_predictable hW t) hWi
  refine ⟨_, (((hgp.ennreal_toReal.sub hgn.ennreal_toReal).sub
    (hlp.ennreal_toReal.sub hln.ennreal_toReal))).stronglyMeasurable, ?_⟩
  filter_upwards [h1, h2, hp, hn] with ω h1 h2 hp hn
  simp only [Function.comp_apply, Pi.neg_apply] at hp hn
  unfold compensatedProcess compensatedIntegral
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h1,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h2,
    lintegral_comp_indicator_le _ t ω ENNReal.ofReal_zero,
    lintegral_comp_indicator_le (φ := fun r => ENNReal.ofReal (-r)) _ t ω (by simp),
    lintegral_comp_indicator_le _ t ω ENNReal.ofReal_zero,
    lintegral_comp_indicator_le (φ := fun r => ENNReal.ofReal (-r)) _ t ω (by simp), hp, hn]
  rfl

/-- **The martingale property, conditional form**: `E[M_t | 𝓕_s] = M_s` for `s ≤ t`. -/
theorem HasRandomMeasureIntensity.condExp_compensatedProcess [IsFiniteMeasure P] {s t : ℝ≥0}
    (hst : s ≤ t) (hWi : Integrable ({y | y.1.1 ≤ t}.indicator W) (compensatorMeasure P ν ψ)) :
    P[compensatedProcess ξ ν ψ W t | ℱ s] =ᵐ[P] compensatedProcess ξ ν ψ W s := by
  have hle := predictable_prod_le (E := E) ℱ
  have hWsi : Integrable ({y | y.1.1 ≤ s}.indicator W) (compensatorMeasure P ν ψ) := by
    have e : {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s}.indicator W =
        {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s}.indicator ({y | y.1.1 ≤ t}.indicator W) := by
      funext y
      by_cases hy : y.1.1 ≤ s
      · simp [indicator, hy, hy.trans hst]
      · simp [indicator, hy]
    rw [e]
    exact hWi.indicator (hle _ (measurableSet_predictable_time_le ℱ s))
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    (h.integrable_compensatedProcess hξ hW hWi)
    (fun _ _ _ => (h.integrable_compensatedProcess hξ hW hWsi).integrableOn)
    (fun _ hF _ => (h.setIntegral_compensatedProcess_eq hξ hW hst hWi hF).symm)
    (h.aestronglyMeasurable_compensatedProcess hξ hW hWsi)).symm

/-- **The compensated integral is a martingale** (Jacod 1979, Remark 3.64 and Proposition
3.71(b), for an absolutely continuous compensator): if `E ∫_{[0, t] × E} |W| ψ dλ < ∞` for every
`t`, the compensated process has the `𝓕`-adapted version `t ↦ E[M_t | 𝓕_t]`, which is a
martingale. -/
theorem HasRandomMeasureIntensity.martingale_compensatedProcess [IsFiniteMeasure P]
    (hWi : ∀ t, Integrable ({y | y.1.1 ≤ t}.indicator W) (compensatorMeasure P ν ψ)) :
    Martingale (fun t => P[compensatedProcess ξ ν ψ W t | ℱ t]) ℱ P ∧
      ∀ t, P[compensatedProcess ξ ν ψ W t | ℱ t] =ᵐ[P] compensatedProcess ξ ν ψ W t := by
  have hv : ∀ t, P[compensatedProcess ξ ν ψ W t | ℱ t] =ᵐ[P] compensatedProcess ξ ν ψ W t :=
    fun t => condExp_of_aestronglyMeasurable' (ℱ.le t)
      (h.aestronglyMeasurable_compensatedProcess hξ hW (hWi t))
      (h.integrable_compensatedProcess hξ hW (hWi t))
  refine ⟨⟨fun t => stronglyMeasurable_condExp, fun {s t} hst => ?_⟩, hv⟩
  exact (condExp_condExp_of_le (ℱ.mono hst) (ℱ.le t)).trans
    ((h.condExp_compensatedProcess hξ hW hst (hWi t)).trans (hv s).symm)

end MartingaleL1

/-! ### Left integrals and the pathwise product formula -/

section LeftIntegral

/-- `(s, ω) ↦ 1_{c < s} Y(ω)` is predictable for an `𝓕_c`-measurable `Y`. -/
theorem measurable_ite_lt_predictable (ℱ : Filtration ℝ≥0 mΩ) (c : ℝ≥0) {Y : Ω → ℝ≥0∞}
    (hY : Measurable[ℱ c] Y) :
    Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω => if c < p.1 then Y p.2 else 0 := by
  refine @measurable_of_Ioi _ _ _ _ _ ℱ.predictable _ _ _ _ fun a => ?_
  have e : (fun p : ℝ≥0 × Ω => if c < p.1 then Y p.2 else 0) ⁻¹' Ioi a =
      Ioi c ×ˢ (Y ⁻¹' Ioi a) := by
    ext p
    simp only [mem_preimage, mem_Ioi, mem_prod]
    split_ifs with hc
    · simp [hc]
    · simp [hc]
  rw [e]
  exact measurableSet_predictable_Ioi_prod (hY measurableSet_Ioi)

/-- Left integrals over `[0, s) × E` are suprema over rational times. -/
theorem iSup_rat_setLIntegral_Iic (μ : Measure (ℝ≥0 × E)) {f : ℝ≥0 × E → ℝ≥0∞}
    (hf : Measurable f) (s : ℝ≥0) :
    ⨆ q : ℚ, (if (q : ℝ).toNNReal < s then ∫⁻ x in Iic (q : ℝ).toNNReal ×ˢ univ, f x ∂μ
      else 0) = ∫⁻ x in Iio s ×ˢ univ, f x ∂μ := by
  set c : ℚ → ℝ≥0 := fun q => (q : ℝ).toNNReal
  set F : ℚ → ℝ≥0 × E → ℝ≥0∞ := fun q x =>
    if c q < s then (Iic (c q) ×ˢ (univ : Set E)).indicator f x else 0
  have hF : ∀ q, Measurable (F q) := fun q => by
    by_cases hq : c q < s
    · simp only [F, hq, ite_true]
      exact hf.indicator (measurableSet_Iic.prod MeasurableSet.univ)
    · simp only [F, hq, ite_false]
      exact measurable_const
  have hc : Monotone c := fun q r hqr => Real.toNNReal_mono (by exact_mod_cast hqr)
  have hdir : Directed (· ≤ ·) F := by
    intro q r
    by_cases hq : c q < s <;> by_cases hr : c r < s
    · refine ⟨max q r, fun x => ?_, fun x => ?_⟩ <;>
        simp only [F, hq, hr, (show c (max q r) < s by
          rcases le_total q r with h | h
          · rw [max_eq_right h]; exact hr
          · rw [max_eq_left h]; exact hq), ite_true]
      · exact indicator_le_indicator_of_subset (prod_mono (Iic_subset_Iic.2 (hc (le_max_left q r)))
          subset_rfl) (fun _ => zero_le) x
      · exact indicator_le_indicator_of_subset (prod_mono (Iic_subset_Iic.2
          (hc (le_max_right q r))) subset_rfl) (fun _ => zero_le) x
    · exact ⟨q, le_rfl, fun x => by simp [F, hr]⟩
    · exact ⟨r, fun x => by simp [F, hq], le_rfl⟩
    · exact ⟨q, le_rfl, fun x => by simp [F, hr]⟩
  have hpt : ∀ x, ⨆ q, F q x = (Iio s ×ˢ (univ : Set E)).indicator f x := by
    intro x
    by_cases hx : x.1 < s
    · rw [indicator_of_mem (show x ∈ Iio s ×ˢ (univ : Set E) from ⟨hx, mem_univ _⟩)]
      refine le_antisymm (iSup_le fun q => ?_) ?_
      · simp only [F]
        split_ifs
        · exact indicator_le_self _ _ x
        · exact zero_le
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (x.1 : ℝ) < s from hx)
        have hq0 : (0 : ℝ) ≤ q := x.1.coe_nonneg.trans hq1.le
        have hcs : c q < s := (Real.toNNReal_lt_iff_lt_coe hq0).2 hq2
        have hxc : x.1 ≤ c q := (Real.le_toNNReal_iff_coe_le hq0).2 hq1.le
        refine le_iSup_of_le q ?_
        simp only [F, hcs, ite_true]
        rw [indicator_of_mem (show x ∈ Iic (c q) ×ˢ (univ : Set E) from ⟨hxc, mem_univ _⟩)]
    · rw [indicator_of_notMem (fun (h : x ∈ Iio s ×ˢ (univ : Set E)) => hx h.1)]
      refine le_antisymm (iSup_le fun q => ?_) zero_le
      simp only [F]
      split_ifs with hq
      · rw [indicator_of_notMem fun (h : x ∈ Iic (c q) ×ˢ (univ : Set E)) =>
          hx (lt_of_le_of_lt h.1 hq)]
      · exact le_rfl
  rw [← lintegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
  simp_rw [← hpt]
  rw [lintegral_iSup_directed (fun q => (hF q).aemeasurable) hdir]
  refine iSup_congr fun q => ?_
  simp only [F]
  split_ifs
  · exact (lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ) f).symm
  · simp

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Predictable left integrals.** If `ω ↦ ∫_{[0, r] × E} V dρ(ω)` is a.s. equal to an
`𝓕_r`-measurable random variable for every `r`, then `(s, ω) ↦ ∫_{[0, s) × E} V dρ(ω)` has a
predictable version: it agrees with a predictable `G`, for almost every `ω`, at every time. -/
theorem exists_predictable_ae_eq_leftIntegral (ρ : Ω → Measure (ℝ≥0 × E))
    {V : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hV : Measurable V)
    (hv : ∀ r : ℝ≥0, ∃ g : Ω → ℝ≥0∞, Measurable[ℱ r] g ∧
      (fun ω => ∫⁻ x in Iic r ×ˢ univ, V ((x.1, ω), x.2) ∂ρ ω) =ᵐ[P] g) :
    ∃ G : ℝ≥0 × Ω → ℝ≥0∞, Measurable[ℱ.predictable] G ∧
      ∀ᵐ ω ∂P, ∀ s, G (s, ω) = ∫⁻ x in Iio s ×ˢ univ, V ((x.1, ω), x.2) ∂ρ ω := by
  choose g hg hae using hv
  set c : ℚ → ℝ≥0 := fun q => (q : ℝ).toNNReal
  refine ⟨fun p => ⨆ q : ℚ, if c q < p.1 then g (c q) p.2 else 0,
    Measurable.iSup fun q => measurable_ite_lt_predictable ℱ (c q) (hg (c q)), ?_⟩
  filter_upwards [ae_all_iff.2 fun q : ℚ => hae (c q)] with ω hω s
  rw [← iSup_rat_setLIntegral_Iic (ρ ω) (f := fun x => V ((x.1, ω), x.2))
    (hV.comp (by fun_prop)) s]
  refine iSup_congr fun q => ?_
  split_ifs
  · exact (hω q).symm
  · rfl

end LeftIntegral

section ProductFormula

variable {f g : ℝ≥0 × E → ℝ≥0∞}

/-- `a ↦ ∫_{S(a₁) × E} g dμ` is measurable when `{(s, r) | r ∈ S(s)}` is. -/
private theorem measurable_setLIntegral_slice (μ : Measure (ℝ≥0 × E)) [SFinite μ]
    (hg : Measurable g) {S : ℝ≥0 → Set ℝ≥0} (hS : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ∈ S p.1}) :
    Measurable fun a : ℝ≥0 × E => ∫⁻ b in S a.1 ×ˢ univ, g b ∂μ := by
  have hS' : MeasurableSet {p : (ℝ≥0 × E) × (ℝ≥0 × E) | p.2.1 ∈ S p.1.1} :=
    (measurable_fst.fst.prodMk measurable_snd.fst) hS
  have e : (fun a : ℝ≥0 × E => ∫⁻ b in S a.1 ×ˢ univ, g b ∂μ) = fun a =>
      ∫⁻ b, {p : (ℝ≥0 × E) × (ℝ≥0 × E) | p.2.1 ∈ S p.1.1}.indicator (fun p => g p.2) (a, b)
        ∂μ := by
    funext a
    have hm : MeasurableSet (S a.1) := by
      have : MeasurableSet (Prod.mk a.1 ⁻¹' {p : ℝ≥0 × ℝ≥0 | p.2 ∈ S p.1}) :=
        measurable_prodMk_left hS
      exact this
    rw [← lintegral_indicator (hm.prod MeasurableSet.univ)]
    refine lintegral_congr fun b => ?_
    by_cases hb : b.1 ∈ S a.1
    · simp [indicator, hb]
    · simp [indicator, hb]
  rw [e]
  exact ((hg.comp measurable_snd).indicator hS').lintegral_prod_right'

/-- **The pathwise product formula** for two s-finite measures on `ℝ≥0 × E`: the double integral
of `f(a) g(b)` splits along `b₁ < a₁`, `b₁ = a₁` and `b₁ > a₁`. -/
theorem lintegral_mul_lintegral_eq_add (ρ μ : Measure (ℝ≥0 × E)) [SFinite ρ] [SFinite μ]
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a ∂ρ) * ∫⁻ b, g b ∂μ =
      ∫⁻ a, f a * ∫⁻ b in Iio a.1 ×ˢ univ, g b ∂μ ∂ρ +
        ∫⁻ a, f a * ∫⁻ b in {a.1} ×ˢ univ, g b ∂μ ∂ρ +
        ∫⁻ b, g b * ∫⁻ a in Iio b.1 ×ˢ univ, f a ∂ρ ∂μ := by
  have hIio := measurable_setLIntegral_slice μ hg (S := (Iio : ℝ≥0 → Set ℝ≥0))
    (measurableSet_lt (f := fun p : ℝ≥0 × ℝ≥0 => p.2) (g := fun p => p.1) measurable_snd
      measurable_fst)
  have hsing := measurable_setLIntegral_slice μ hg (S := fun s : ℝ≥0 => ({s} : Set ℝ≥0))
    (measurableSet_eq_fun measurable_snd measurable_fst)
  have hIoi := measurable_setLIntegral_slice μ hg (S := (Ioi : ℝ≥0 → Set ℝ≥0))
    (measurableSet_lt (f := fun p : ℝ≥0 × ℝ≥0 => p.1) (g := fun p => p.2) measurable_fst
      measurable_snd)
  have hsplit : ∀ a : ℝ≥0 × E, ∫⁻ b, g b ∂μ = ∫⁻ b in Iio a.1 ×ˢ univ, g b ∂μ +
      ∫⁻ b in {a.1} ×ˢ univ, g b ∂μ + ∫⁻ b in Ioi a.1 ×ˢ univ, g b ∂μ := by
    intro a
    have h1 : Iic a.1 ×ˢ (univ : Set E) ∪ Ioi a.1 ×ˢ univ = univ := by
      rw [← union_prod, Iic_union_Ioi, univ_prod_univ]
    have h2 : Iio a.1 ×ˢ (univ : Set E) ∪ {a.1} ×ˢ univ = Iic a.1 ×ˢ univ := by
      rw [← union_prod, Iio_union_right]
    rw [← lintegral_union ((measurableSet_singleton _).prod MeasurableSet.univ)
      (disjoint_prod.2 (Or.inl (disjoint_singleton_right.2 (lt_irrefl _)))), h2,
      ← lintegral_union (measurableSet_Ioi.prod MeasurableSet.univ)
      (disjoint_prod.2 (Or.inl (Iic_disjoint_Ioi le_rfl))), h1, setLIntegral_univ]
  set T := {p : (ℝ≥0 × E) × (ℝ≥0 × E) | p.1.1 < p.2.1}
  have hT : MeasurableSet T := measurableSet_lt measurable_fst.fst measurable_snd.fst
  set K : (ℝ≥0 × E) × (ℝ≥0 × E) → ℝ≥0∞ := T.indicator fun p => f p.1 * g p.2
  have hK : Measurable K := ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).indicator hT
  have hswap : ∫⁻ a, f a * ∫⁻ b in Ioi a.1 ×ˢ univ, g b ∂μ ∂ρ =
      ∫⁻ b, g b * ∫⁻ a in Iio b.1 ×ˢ univ, f a ∂ρ ∂μ := by
    have e1 : ∀ a, f a * ∫⁻ b in Ioi a.1 ×ˢ univ, g b ∂μ = ∫⁻ b, K (a, b) ∂μ := by
      intro a
      rw [← lintegral_const_mul _ hg, ← lintegral_indicator (measurableSet_Ioi.prod
        MeasurableSet.univ)]
      refine lintegral_congr fun b => ?_
      by_cases hb : a.1 < b.1
      · simp [K, T, indicator, hb]
      · simp [K, T, indicator, hb]
    have e2 : ∀ b, g b * ∫⁻ a in Iio b.1 ×ˢ univ, f a ∂ρ = ∫⁻ a, K (a, b) ∂ρ := by
      intro b
      rw [← lintegral_const_mul _ hf, ← lintegral_indicator (measurableSet_Iio.prod
        MeasurableSet.univ)]
      refine lintegral_congr fun a => ?_
      by_cases hb : a.1 < b.1
      · simp [K, T, indicator, hb, mul_comm]
      · simp [K, T, indicator, hb]
    simp_rw [e1, e2]
    exact lintegral_lintegral_swap (f := fun a b => K (a, b)) hK.aemeasurable
  calc (∫⁻ a, f a ∂ρ) * ∫⁻ b, g b ∂μ = ∫⁻ a, f a * ∫⁻ b, g b ∂μ ∂ρ :=
        (lintegral_mul_const _ hf).symm
    _ = ∫⁻ a, (f a * ∫⁻ b in Iio a.1 ×ˢ univ, g b ∂μ + f a * ∫⁻ b in {a.1} ×ˢ univ, g b ∂μ) +
          f a * ∫⁻ b in Ioi a.1 ×ˢ univ, g b ∂μ ∂ρ := by
        refine lintegral_congr fun a => ?_
        rw [hsplit a]
        ring
    _ = _ := by
        have m1 : Measurable fun a => f a * ∫⁻ b in Iio a.1 ×ˢ univ, g b ∂μ := hf.mul hIio
        have m2 : Measurable fun a => f a * ∫⁻ b in {a.1} ×ˢ univ, g b ∂μ := hf.mul hsing
        have m12 : Measurable fun a => f a * (∫⁻ b in Iio a.1 ×ˢ univ, g b ∂μ) +
            f a * ∫⁻ b in {a.1} ×ˢ univ, g b ∂μ := m1.add m2
        rw [lintegral_add_left m12, lintegral_add_left m1, hswap]

/-- **A measure with at most one point at each time.** `ρ` is s-finite and, for `ρ`-almost every
`a`, the restriction of `ρ` to the time slice `{a₁} × E` is the point mass at `a`. For an
integer-valued σ-finite `ρ` this says `ρ({s} × E) ≤ 1` for every `s`
(`isTimeSimple_of_isIntegerValued`). -/
def IsTimeSimple (ρ : Measure (ℝ≥0 × E)) : Prop :=
  SFinite ρ ∧ ∀ᵐ a ∂ρ, ρ.restrict ({a.1} ×ˢ univ) = Measure.dirac a

/-- **The pathwise product formula for a time-simple measure**:
`∫f dρ ∫g dρ = ∫ fg dρ + ∫ f(a) ∫_{b₁ < a₁} g dρ dρ(a) + ∫ g(b) ∫_{a₁ < b₁} f dρ dρ(b)`. -/
theorem IsTimeSimple.lintegral_mul_lintegral {ρ : Measure (ℝ≥0 × E)} (hρ : IsTimeSimple ρ)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a ∂ρ) * ∫⁻ b, g b ∂ρ =
      ∫⁻ a, f a * g a ∂ρ + ∫⁻ a, f a * ∫⁻ b in Iio a.1 ×ˢ univ, g b ∂ρ ∂ρ +
        ∫⁻ b, g b * ∫⁻ a in Iio b.1 ×ˢ univ, f a ∂ρ ∂ρ := by
  have := hρ.1
  rw [lintegral_mul_lintegral_eq_add ρ ρ hf hg, add_comm (∫⁻ a, f a * g a ∂ρ)]
  congr 2
  refine lintegral_congr_ae (hρ.2.mono fun a ha => ?_)
  dsimp only
  rw [ha, lintegral_dirac' a hg]

/-- **The pathwise product formula against a measure with no time atoms**: the diagonal
`b₁ = a₁` does not contribute. -/
theorem lintegral_mul_lintegral_of_measure_singleton_prod (ρ μ : Measure (ℝ≥0 × E)) [SFinite ρ]
    [SFinite μ] (hμ : ∀ s, μ ({s} ×ˢ univ) = 0) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a ∂ρ) * ∫⁻ b, g b ∂μ =
      ∫⁻ a, f a * ∫⁻ b in Iio a.1 ×ˢ univ, g b ∂μ ∂ρ +
        ∫⁻ b, g b * ∫⁻ a in Iio b.1 ×ˢ univ, f a ∂ρ ∂μ := by
  rw [lintegral_mul_lintegral_eq_add ρ μ hf hg]
  congr 1
  have : ∀ a : ℝ≥0 × E, ∫⁻ b in {a.1} ×ˢ univ, g b ∂μ = 0 := fun a =>
    setLIntegral_measure_zero _ _ (hμ a.1)
  simp [this]

end ProductFormula

/-! ### The second moment -/

section SecondMoment

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞}

instance intensityMeasure.instSFinite [SFinite ν] (ω : Ω) : SFinite (intensityMeasure ν ψ ω) := by
  unfold intensityMeasure
  infer_instance

/-- **The bilinear identity behind the isometry.** For predictable `U, V ≥ 0`, with
`ξU = ∫ U dξ` and `λU = ∫ U ψ dλ`:
`E[ξU ξV] + E[λU λV] = E ∫ UV ψ dλ + E[ξU λV] + E[ξV λU]`, with no integrability assumption.
The proof expands the products pathwise: along `b₁ < a₁`, `b₁ = a₁`, `b₁ > a₁` for `ξ ⊗ ξ`
(time-simple `ξ`: the diagonal is `∫ UV dξ`), and with no diagonal term when `ψλ` is one of the
factors (no time atoms). Each term `∫ U(a) (∫_{b₁ < a₁} V dξ) dξ(a)` has a predictable integrand
and the compensator identity applies. -/
theorem HasRandomMeasureIntensity.lintegral_mul_add_lintegral_mul [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hs : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω)) {U V : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hU : Measurable[ℱ.predictable.prod inferInstance] U)
    (hV : Measurable[ℱ.predictable.prod inferInstance] V) :
    ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω) * ∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω ∂P +
        ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω) *
          ∫⁻ x, V ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω ∂P =
      ∫⁻ y, U y * V y ∂compensatorMeasure P ν ψ +
        ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω) * ∫⁻ x, V ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω ∂P +
        ∫⁻ ω, (∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω) *
          ∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω ∂P := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψp := h.measurable_intensity
  have hψ := hψp.mono hle le_rfl
  set mp : MeasurableSpace ((ℝ≥0 × Ω) × E) := ℱ.predictable.prod inferInstance
  set Lam := intensityMeasure ν ψ
  -- left integrals and their predictable versions
  obtain ⟨GU, hGU, hGUae⟩ := exists_predictable_ae_eq_leftIntegral (P := P) ξ (hU.mono hle le_rfl)
    fun r => hξ.exists_measurable_ae_eq_setLIntegral r hU
  obtain ⟨GV, hGV, hGVae⟩ := exists_predictable_ae_eq_leftIntegral (P := P) ξ (hV.mono hle le_rfl)
    fun r => hξ.exists_measurable_ae_eq_setLIntegral r hV
  obtain ⟨HU, hHU, hHUae⟩ := exists_predictable_ae_eq_leftIntegral (P := P) Lam
    (hU.mono hle le_rfl) fun r => ⟨_, measurable_setLIntegral_intensityMeasure hψp r hU,
      EventuallyEq.rfl⟩
  obtain ⟨HV, hHV, hHVae⟩ := exists_predictable_ae_eq_leftIntegral (P := P) Lam
    (hV.mono hle le_rfl) fun r => ⟨_, measurable_setLIntegral_intensityMeasure hψp r hV,
      EventuallyEq.rfl⟩
  have hc : ∀ {G : ℝ≥0 × Ω → ℝ≥0∞}, Measurable[ℱ.predictable] G →
      Measurable[mp] fun y : (ℝ≥0 × Ω) × E => G y.1 := fun hG => hG.comp measurable_fst
  -- the compensator identity, for `ξ` and for `ψλ`
  have hEξ : ∀ K : (ℝ≥0 × Ω) × E → ℝ≥0∞, Measurable[mp] K →
      ∫⁻ ω, ∫⁻ x, K ((x.1, ω), x.2) ∂ξ ω ∂P = ∫⁻ y, K y ∂compensatorMeasure P ν ψ :=
    fun K hK => h.lintegral_eq_compensatorMeasure hK
  have hELam : ∀ K : (ℝ≥0 × Ω) × E → ℝ≥0∞, Measurable[mp] K →
      ∫⁻ ω, ∫⁻ x, K ((x.1, ω), x.2) ∂Lam ω ∂P = ∫⁻ y, K y ∂compensatorMeasure P ν ψ :=
    fun K hK => (lintegral_compensatorMeasure hψ (hK.mono hle le_rfl)).symm
  have hmξ : ∀ K : (ℝ≥0 × Ω) × E → ℝ≥0∞, Measurable[mp] K →
      AEMeasurable (fun ω => ∫⁻ x, K ((x.1, ω), x.2) ∂ξ ω) P :=
    fun K hK => hξ.aemeasurable_lintegral (f := fun p => K ((p.2.1, p.1), p.2.2))
      ((hK.mono hle le_rfl).comp (by fun_prop))
  have hmLam : ∀ K : (ℝ≥0 × Ω) × E → ℝ≥0∞, Measurable[mp] K →
      AEMeasurable (fun ω => ∫⁻ x, K ((x.1, ω), x.2) ∂Lam ω) P :=
    fun K hK => (measurable_lintegral_intensityMeasure hψ
      (f := fun p => K ((p.2.1, p.1), p.2.2))
      ((hK.mono hle le_rfl).comp (by fun_prop))).aemeasurable
  have hω : ∀ {K : (ℝ≥0 × Ω) × E → ℝ≥0∞}, Measurable[mp] K → ∀ ω,
      Measurable fun x : ℝ≥0 × E => K ((x.1, ω), x.2) :=
    fun hK ω => (hK.mono hle le_rfl).comp (by fun_prop)
  have h0 : ∀ ω s, Lam ω ({s} ×ˢ univ) = 0 := fun ω s => intensityMeasure_singleton_prod ω s univ
  -- the four products, pathwise
  have hA : (fun ω => (∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω) * ∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω) =ᵐ[P]
      fun ω => ∫⁻ x, U ((x.1, ω), x.2) * V ((x.1, ω), x.2) ∂ξ ω +
        ∫⁻ x, U ((x.1, ω), x.2) * GV (x.1, ω) ∂ξ ω +
          ∫⁻ x, V ((x.1, ω), x.2) * GU (x.1, ω) ∂ξ ω := by
    filter_upwards [hs, hGUae, hGVae] with ω hsω hGUω hGVω
    rw [hsω.lintegral_mul_lintegral (hω hU ω) (hω hV ω)]
    simp_rw [hGUω, hGVω]
  have hB : ∀ {U V : (ℝ≥0 × Ω) × E → ℝ≥0∞} {GU HV : ℝ≥0 × Ω → ℝ≥0∞},
      Measurable[mp] U → Measurable[mp] V →
      (∀ᵐ ω ∂P, ∀ s, GU (s, ω) = ∫⁻ x in Iio s ×ˢ univ, U ((x.1, ω), x.2) ∂ξ ω) →
      (∀ᵐ ω ∂P, ∀ s, HV (s, ω) = ∫⁻ x in Iio s ×ˢ univ, V ((x.1, ω), x.2) ∂Lam ω) →
      (fun ω => (∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω) * ∫⁻ x, V ((x.1, ω), x.2) ∂Lam ω) =ᵐ[P]
        fun ω => ∫⁻ x, U ((x.1, ω), x.2) * HV (x.1, ω) ∂ξ ω +
          ∫⁻ x, V ((x.1, ω), x.2) * GU (x.1, ω) ∂Lam ω := by
    intro U V GU HV hU hV hGU hHV
    filter_upwards [hs, hGU, hHV] with ω hsω hGUω hHVω
    have := hsω.1
    rw [lintegral_mul_lintegral_of_measure_singleton_prod (ξ ω) (Lam ω) (h0 ω) (hω hU ω)
      (hω hV ω)]
    simp_rw [hGUω, hHVω]
  have hC : (fun ω => (∫⁻ x, U ((x.1, ω), x.2) ∂Lam ω) * ∫⁻ x, V ((x.1, ω), x.2) ∂Lam ω) =ᵐ[P]
      fun ω => ∫⁻ x, U ((x.1, ω), x.2) * HV (x.1, ω) ∂Lam ω +
        ∫⁻ x, V ((x.1, ω), x.2) * HU (x.1, ω) ∂Lam ω := by
    filter_upwards [hHUae, hHVae] with ω hHUω hHVω
    rw [lintegral_mul_lintegral_of_measure_singleton_prod (Lam ω) (Lam ω) (h0 ω) (hω hU ω)
      (hω hV ω)]
    simp_rw [hHUω, hHVω]
  -- integrate
  have pUV : Measurable[mp] fun y => U y * V y := hU.mul hV
  have pUGV : Measurable[mp] fun y => U y * GV y.1 := hU.mul (hc hGV)
  have pVGU : Measurable[mp] fun y => V y * GU y.1 := hV.mul (hc hGU)
  have pUHV : Measurable[mp] fun y => U y * HV y.1 := hU.mul (hc hHV)
  have pVHU : Measurable[mp] fun y => V y * HU y.1 := hV.mul (hc hHU)
  set Ic : ((ℝ≥0 × Ω) × E → ℝ≥0∞) → ℝ≥0∞ := fun K => ∫⁻ y, K y ∂compensatorMeasure P ν ψ
  -- each term, integrated
  have iξ : ∀ {K : (ℝ≥0 × Ω) × E → ℝ≥0∞} {k : Ω → (ℝ≥0 × E) → ℝ≥0∞}, Measurable[mp] K →
      (∀ ω x, k ω x = K ((x.1, ω), x.2)) →
      AEMeasurable (fun ω => ∫⁻ x, k ω x ∂ξ ω) P ∧ ∫⁻ ω, ∫⁻ x, k ω x ∂ξ ω ∂P = Ic K := by
    intro K k hK hk
    have e : (fun ω => ∫⁻ x, k ω x ∂ξ ω) = fun ω => ∫⁻ x, K ((x.1, ω), x.2) ∂ξ ω := by
      funext ω
      simp_rw [hk]
    rw [e]
    exact ⟨hmξ K hK, hEξ K hK⟩
  have iL : ∀ {K : (ℝ≥0 × Ω) × E → ℝ≥0∞} {k : Ω → (ℝ≥0 × E) → ℝ≥0∞}, Measurable[mp] K →
      (∀ ω x, k ω x = K ((x.1, ω), x.2)) →
      AEMeasurable (fun ω => ∫⁻ x, k ω x ∂Lam ω) P ∧ ∫⁻ ω, ∫⁻ x, k ω x ∂Lam ω ∂P = Ic K := by
    intro K k hK hk
    have e : (fun ω => ∫⁻ x, k ω x ∂Lam ω) = fun ω => ∫⁻ x, K ((x.1, ω), x.2) ∂Lam ω := by
      funext ω
      simp_rw [hk]
    rw [e]
    exact ⟨hmLam K hK, hELam K hK⟩
  obtain ⟨m1, e1⟩ := iξ (k := fun ω x => U ((x.1, ω), x.2) * V ((x.1, ω), x.2)) pUV
    fun _ _ => rfl
  obtain ⟨m2, e2⟩ := iξ (k := fun ω x => U ((x.1, ω), x.2) * GV (x.1, ω)) pUGV fun _ _ => rfl
  obtain ⟨m3, e3⟩ := iξ (k := fun ω x => V ((x.1, ω), x.2) * GU (x.1, ω)) pVGU fun _ _ => rfl
  obtain ⟨m4, e4⟩ := iξ (k := fun ω x => U ((x.1, ω), x.2) * HV (x.1, ω)) pUHV fun _ _ => rfl
  obtain ⟨m5, e5⟩ := iξ (k := fun ω x => V ((x.1, ω), x.2) * HU (x.1, ω)) pVHU fun _ _ => rfl
  obtain ⟨-, f3⟩ := iL (k := fun ω x => V ((x.1, ω), x.2) * GU (x.1, ω)) pVGU fun _ _ => rfl
  obtain ⟨-, f2⟩ := iL (k := fun ω x => U ((x.1, ω), x.2) * GV (x.1, ω)) pUGV fun _ _ => rfl
  obtain ⟨n4, f4⟩ := iL (k := fun ω x => U ((x.1, ω), x.2) * HV (x.1, ω)) pUHV fun _ _ => rfl
  obtain ⟨-, f5⟩ := iL (k := fun ω x => V ((x.1, ω), x.2) * HU (x.1, ω)) pVHU fun _ _ => rfl
  have m12 : AEMeasurable (fun ω => (∫⁻ x, U ((x.1, ω), x.2) * V ((x.1, ω), x.2) ∂ξ ω) +
      ∫⁻ x, U ((x.1, ω), x.2) * GV (x.1, ω) ∂ξ ω) P := m1.add m2
  rw [lintegral_congr_ae hA, lintegral_congr_ae hC, lintegral_congr_ae (hB hU hV hGUae hHVae),
    lintegral_congr_ae (hB hV hU hGVae hHUae), lintegral_add_left' m12,
    lintegral_add_left' m1, lintegral_add_left' n4, lintegral_add_left' m4,
    lintegral_add_left' m5, e1, e2, e3, e4, e5, f2, f3, f4, f5]
  ring

/-- `E[X²] = ‖X‖₂²`. -/
theorem lintegral_eNorm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at this
  exact this.symm

/-- **The isometry needs a time-simple `ξ`.** The deterministic random measure `ξ = ds ν(dz)`
has the intensity `1` in every filtration and is adapted, but all its compensated integrals
vanish: for `H = 1_{[0, 1] × A}` with `ν(A) < ∞`, `E[(∫ H d(ξ - λ))²] = 0` while
`E ∫ H² dλ = ν(A)`, which is positive as soon as `ν(A) > 0`. A form (D) intensity fixes the
first moments of `ξ` only; the second
moment needs `ξ` integer-valued with at most one point at each time. -/
theorem exists_lintegral_sq_compensatedIntegral_ne [SigmaFinite ν] [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) {A : Set E} (hA : MeasurableSet A) (hAt : ν A ≠ ∞) :
    HasRandomMeasureIntensity P ℱ (fun _ => nnvolume.prod ν) ν 1 ∧
      IsAdaptedRandomMeasure P ℱ (fun _ : Ω => nnvolume.prod ν) ∧
      ∃ H : (ℝ≥0 × Ω) × E → ℝ, Measurable[ℱ.predictable.prod inferInstance] H ∧
        Integrable H (compensatorMeasure P ν 1) ∧ MemLp H 2 (compensatorMeasure P ν 1) ∧
        ∫⁻ ω, ‖compensatedIntegral (fun _ => nnvolume.prod ν) ν 1 H ω‖ₑ ^ 2 ∂P = 0 ∧
        ∫⁻ y, ‖H y‖ₑ ^ 2 ∂compensatorMeasure P ν 1 = ν A := by
  have hle := predictable_prod_le (E := E) ℱ
  refine ⟨⟨fun _ _ _ => measurable_const, measurable_const, fun H _ => by simp⟩,
    ⟨fun _ => measurable_const, spanningSets ν, measurableSet_spanningSets ν,
      iUnion_spanningSets ν, fun t n => ae_of_all _ fun _ => ?_⟩, ?_⟩
  · rw [Measure.prod_prod, nnvolume_Iic]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_spanningSets_lt_top ν n).ne
  set S := {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ 1 ∧ y.2 ∈ A}
  have hS : MeasurableSet[ℱ.predictable.prod inferInstance] S :=
    (measurableSet_predictable_time_le ℱ 1).inter (@measurable_snd _ _ ℱ.predictable _ _ hA)
  set H : (ℝ≥0 × Ω) × E → ℝ := S.indicator 1
  have hH : Measurable[ℱ.predictable.prod inferInstance] H :=
    Measurable.indicator (@measurable_one ℝ ((ℝ≥0 × Ω) × E) _ (ℱ.predictable.prod inferInstance)
      _) hS
  have hHm : Measurable H := hH.mono hle le_rfl
  have hp : ∀ q : ℕ, q ≠ 0 → ∫⁻ y, ‖H y‖ₑ ^ q ∂compensatorMeasure P ν 1 = ν A := by
    intro q hq
    rw [compensatorMeasure_one, lintegral_map (f := fun y => ‖H y‖ₑ ^ q)
      ((measurable_eNorm.comp hHm).pow_const q) (by fun_prop),
      lintegral_prod (fun r : Ω × (ℝ≥0 × E) => ‖H ((r.2.1, r.1), r.2.2)‖ₑ ^ q)
      (((measurable_eNorm.comp hHm).pow_const q).comp (by fun_prop)).aemeasurable]
    have e : ∀ ω : Ω, ∫⁻ x, ‖H ((x.1, ω), x.2)‖ₑ ^ q ∂(nnvolume.prod ν) = ν A := by
      intro ω
      have : (fun x : ℝ≥0 × E => ‖H ((x.1, ω), x.2)‖ₑ ^ q) =
          (Iic (1 : ℝ≥0) ×ˢ A).indicator fun _ => 1 := by
        funext x
        by_cases hx : x.1 ≤ 1 ∧ x.2 ∈ A
        · rw [indicator_of_mem (show x ∈ Iic (1 : ℝ≥0) ×ˢ A from hx)]
          simp [H, S, hx]
        · rw [indicator_of_notMem (show x ∉ Iic (1 : ℝ≥0) ×ˢ A from hx)]
          simp [H, S, hx, hq]
      rw [this, lintegral_indicator_const (measurableSet_Iic.prod hA), Measure.prod_prod,
        nnvolume_Iic]
      simp
    simp_rw [e]
    simp
  have hfin : ∫⁻ y, ‖H y‖ₑ ∂compensatorMeasure P ν 1 < ∞ := by
    simpa using (hp 1 one_ne_zero).trans_lt hAt.lt_top
  refine ⟨H, hH, ⟨hHm.aestronglyMeasurable, hfin⟩, ?_, ?_, hp 2 two_ne_zero⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      ←(ENNReal.pow_right_strictMono two_ne_zero).lt_iff_lt, ENNReal.top_pow two_ne_zero,
      ← lintegral_eNorm_sq_eq_eLpNorm_sq hHm.aestronglyMeasurable, hp 2 two_ne_zero]
    exact hAt.lt_top
  · have : ∀ ω, compensatedIntegral (fun _ => nnvolume.prod ν) ν 1 H ω = 0 := fun ω => by
      simp [compensatedIntegral, intensityMeasure_one]
    simp [this]

/-- `xy ≤ x² + y²` in `[0, ∞]`. -/
private theorem mul_le_sq_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with hxy | hxy
  · calc x * y ≤ y * y := mul_le_mul_left hxy y
      _ = y ^ 2 := (sq y).symm
      _ ≤ x ^ 2 + y ^ 2 := le_add_self
  · calc x * y ≤ x * x := mul_le_mul_right hxy x
      _ = x ^ 2 := (sq x).symm
      _ ≤ x ^ 2 + y ^ 2 := le_self_add

/-- Expanding `E[(a - b)(c - d)]`. -/
private theorem integral_sub_mul_sub_eq {P : Measure Ω} {a b c d : Ω → ℝ}
    (iAC : Integrable (fun ω => a ω * c ω) P) (iAD : Integrable (fun ω => a ω * d ω) P)
    (iBC : Integrable (fun ω => b ω * c ω) P) (iBD : Integrable (fun ω => b ω * d ω) P) :
    Integrable (fun ω => (a ω - b ω) * (c ω - d ω)) P ∧
      ∫ ω, (a ω - b ω) * (c ω - d ω) ∂P = ∫ ω, a ω * c ω ∂P - ∫ ω, a ω * d ω ∂P -
        ∫ ω, b ω * c ω ∂P + ∫ ω, b ω * d ω ∂P := by
  have e : (fun ω => (a ω - b ω) * (c ω - d ω)) =
      fun ω => a ω * c ω - a ω * d ω - b ω * c ω + b ω * d ω := by
    funext ω
    ring
  have i1 : Integrable (fun ω => a ω * c ω - a ω * d ω) P := iAC.sub iAD
  have i2 : Integrable (fun ω => a ω * c ω - a ω * d ω - b ω * c ω) P := i1.sub iBC
  rw [e]
  exact ⟨i2.add iBD, by rw [integral_add i2 iBD, integral_sub i1 iBC, integral_sub iAC iAD]⟩

/-- Real products of `[0, ∞]`-valued random variables with finite second moments. -/
private theorem integrable_toReal_mul_toReal {x y : Ω → ℝ≥0∞} {P : Measure Ω}
    (hx : AEMeasurable x P) (hy : AEMeasurable y P) (hx2 : ∫⁻ ω, x ω ^ 2 ∂P ≠ ∞)
    (hy2 : ∫⁻ ω, y ω ^ 2 ∂P ≠ ∞) :
    ∫⁻ ω, x ω * y ω ∂P ≠ ∞ ∧ Integrable (fun ω => (x ω).toReal * (y ω).toReal) P ∧
      ∫ ω, (x ω).toReal * (y ω).toReal ∂P = (∫⁻ ω, x ω * y ω ∂P).toReal := by
  have hfin : ∫⁻ ω, x ω * y ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => mul_le_sq_add_sq (x ω) (y ω))
    rw [lintegral_add_left' (hx.pow_const 2)]
    exact ENNReal.add_ne_top.2 ⟨hx2, hy2⟩
  simp_rw [← ENNReal.toReal_mul]
  exact ⟨hfin, integrable_toReal_of_lintegral_ne_top (hx.mul hy) hfin,
    integral_toReal (hx.mul hy) (ae_lt_top' (hx.mul hy) hfin)⟩

variable [SFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ)
  (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hs : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω))
include h hξ hs

/-- **The bilinear isometry for `U, V ≥ 0`**: if `∫ U dξ`, `∫ U ψ dλ`, `∫ V dξ`, `∫ V ψ dλ` are
in `L²(P)`, then `E[(∫ U d(ξ - ψλ)) (∫ V d(ξ - ψλ))] = E ∫ UV ψ dλ`. -/
theorem HasRandomMeasureIntensity.integral_sub_mul_sub {U V : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hU : Measurable[ℱ.predictable.prod inferInstance] U)
    (hV : Measurable[ℱ.predictable.prod inferInstance] V)
    (hUξ : ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω) ^ 2 ∂P ≠ ∞)
    (hUL : ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω) ^ 2 ∂P ≠ ∞)
    (hVξ : ∫⁻ ω, (∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω) ^ 2 ∂P ≠ ∞)
    (hVL : ∫⁻ ω, (∫⁻ x, V ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω) ^ 2 ∂P ≠ ∞) :
    Integrable (fun ω => ((∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω).toReal -
        (∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω).toReal) *
        ((∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω).toReal -
          (∫⁻ x, V ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω).toReal)) P ∧
    ∫ ω, ((∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω).toReal -
        (∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω).toReal) *
        ((∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω).toReal -
          (∫⁻ x, V ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω).toReal) ∂P =
      (∫⁻ y, U y * V y ∂compensatorMeasure P ν ψ).toReal := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  have mξ : ∀ {K : (ℝ≥0 × Ω) × E → ℝ≥0∞}, Measurable[ℱ.predictable.prod inferInstance] K →
      AEMeasurable (fun ω => ∫⁻ x, K ((x.1, ω), x.2) ∂ξ ω) P :=
    fun {K} hK => hξ.aemeasurable_lintegral (f := fun p => K ((p.2.1, p.1), p.2.2))
      ((hK.mono hle le_rfl).comp (by fun_prop))
  have mL : ∀ {K : (ℝ≥0 × Ω) × E → ℝ≥0∞}, Measurable[ℱ.predictable.prod inferInstance] K →
      AEMeasurable (fun ω => ∫⁻ x, K ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω) P :=
    fun {K} hK => (measurable_lintegral_intensityMeasure hψ
      (f := fun p => K ((p.2.1, p.1), p.2.2))
      ((hK.mono hle le_rfl).comp (by fun_prop))).aemeasurable
  obtain ⟨fA, iA, eA⟩ := integrable_toReal_mul_toReal (mξ hU) (mξ hV) hUξ hVξ
  obtain ⟨fB, iB, eB⟩ := integrable_toReal_mul_toReal (mξ hU) (mL hV) hUξ hVL
  obtain ⟨fB', iB', eB'⟩ := integrable_toReal_mul_toReal (mL hU) (mξ hV) hUL hVξ
  obtain ⟨fC, iC, eC⟩ := integrable_toReal_mul_toReal (mL hU) (mL hV) hUL hVL
  have key := h.lintegral_mul_add_lintegral_mul hξ hs hU hV
  have hI : ∫⁻ y, U y * V y ∂compensatorMeasure P ν ψ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨fA, fC⟩) (key.symm ▸ le_self_add.trans
      (le_add_right le_rfl) |>.trans_eq' rfl)
  have hB'' : ∫⁻ ω, (∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω) *
      ∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω ∂P ≠ ∞ := by
    refine ne_of_eq_of_ne (lintegral_congr fun ω => mul_comm _ _) fB'
  have hkey := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_add fA fC, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hI, fB⟩) hB'',
    ENNReal.toReal_add hI fB] at hkey
  have eB'' : ∫ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω).toReal *
      (∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω).toReal ∂P = (∫⁻ ω, (∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω) *
      ∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω ∂P).toReal := by
    rw [eB']
    congr 1
    exact lintegral_congr fun ω => mul_comm _ _
  obtain ⟨hint, heq⟩ := integral_sub_mul_sub_eq iA iB iB' iC
  refine ⟨hint, ?_⟩
  rw [heq, eA, eB, eB'', eC]
  linarith

/-- Second moments of `∫ U dξ` and `∫ U ψ dλ` for a predictable `U ≥ 0` with a bounded
compensator, `∫ U ψ dλ ≤ C`, and `E ∫ U² ψ dλ < ∞`. -/
theorem HasRandomMeasureIntensity.lintegral_sq_ne_top_of_le [IsFiniteMeasure P]
    {U : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hU : Measurable[ℱ.predictable.prod inferInstance] U)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hUC : ∀ ω, ∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω ≤ C)
    (hU2 : ∫⁻ y, U y ^ 2 ∂compensatorMeasure P ν ψ ≠ ∞) :
    ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω) ^ 2 ∂P ≠ ∞ ∧
      ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω) ^ 2 ∂P ≠ ∞ := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  have hPu : P univ ≠ ∞ := measure_ne_top P univ
  have hL : ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω) ^ 2 ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, C ^ 2 ∂P) ?_ (lintegral_mono fun ω => pow_le_pow_left₀
      zero_le (hUC ω) 2)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hC) hPu
  have hEξ : ∫⁻ ω, ∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω ∂P ≤ C * P univ := by
    rw [h.lintegral_eq_compensatorMeasure hU, lintegral_compensatorMeasure hψ (hU.mono hle le_rfl),
      ← lintegral_const]
    exact lintegral_mono hUC
  have hB : ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω) *
      ∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (C * P univ) * C) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hC hPu) hC) ?_
    calc _ ≤ ∫⁻ ω, (∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω) * C ∂P :=
          lintegral_mono fun ω => mul_le_mul_right (hUC ω) _
      _ = (∫⁻ ω, ∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω ∂P) * C := lintegral_mul_const' _ _ hC
      _ ≤ (C * P univ) * C := mul_le_mul_left hEξ _
  have key := h.lintegral_mul_add_lintegral_mul hξ hs hU hU
  have hUU : ∫⁻ y, U y * U y ∂compensatorMeasure P ν ψ ≠ ∞ := by
    simpa only [sq] using hU2
  refine ⟨?_, hL⟩
  simp only [sq]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hUU, hB⟩, hB⟩) ?_
  rw [← key]
  exact le_self_add

/-- **The isometry for integrands with a bounded compensator** (Jacod 1979, Proposition 3.71(a),
absolutely continuous compensator, no `a`-term): if `∫ |H| ψ dλ ≤ C` pathwise and
`E ∫ H² ψ dλ < ∞`, then `E[(∫ H d(ξ - ψλ))²] = E ∫ H² ψ dλ`. -/
theorem HasRandomMeasureIntensity.lintegral_sq_compensatedIntegral_of_le [IsFiniteMeasure P]
    {H : (ℝ≥0 × Ω) × E → ℝ} (hH : Measurable[ℱ.predictable.prod inferInstance] H)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hHC : ∀ ω, ∫⁻ x, ‖H ((x.1, ω), x.2)‖ₑ ∂intensityMeasure ν ψ ω ≤ C)
    (hH2 : ∫⁻ y, ‖H y‖ₑ ^ 2 ∂compensatorMeasure P ν ψ ≠ ∞) :
    ∫⁻ ω, ‖compensatedIntegral ξ ν ψ H ω‖ₑ ^ 2 ∂P =
      ∫⁻ y, ‖H y‖ₑ ^ 2 ∂compensatorMeasure P ν ψ := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  have hHm : Measurable H := hH.mono hle le_rfl
  set U : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => ENNReal.ofReal (H y)
  set V : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => ENNReal.ofReal (-H y)
  have hU : Measurable[ℱ.predictable.prod inferInstance] U := ENNReal.measurable_ofReal.comp hH
  have hV : Measurable[ℱ.predictable.prod inferInstance] V :=
    ENNReal.measurable_ofReal.comp hH.neg
  have hUle : ∀ y, U y ≤ ‖H y‖ₑ := fun y => Real.ofReal_le_eNorm _
  have hVle : ∀ y, V y ≤ ‖H y‖ₑ := fun y => (Real.ofReal_le_eNorm _).trans_eq (eNorm_neg _)
  have hUV : ∀ y, U y * V y = 0 := by
    intro y
    rcases le_total 0 (H y) with hy | hy
    · simp [V, ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 hy)]
    · simp [U, ENNReal.ofReal_eq_zero.2 hy]
  have hsq : ∀ y, U y * U y + V y * V y = ‖H y‖ₑ ^ 2 := by
    intro y
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rcases le_total 0 (H y) with hy | hy
    · simp only [U, V, ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 hy), mul_zero, add_zero,
        ← ENNReal.ofReal_mul hy, sq]
    · simp only [U, V, ENNReal.ofReal_eq_zero.2 hy, mul_zero, zero_add,
        ← ENNReal.ofReal_mul (neg_nonneg.2 hy), sq, neg_mul_neg]
  have hU2 : ∫⁻ y, U y ^ 2 ∂compensatorMeasure P ν ψ ≠ ∞ :=
    ne_top_of_le_ne_top hH2 (lintegral_mono fun y => pow_le_pow_left₀ zero_le (hUle y) 2)
  have hV2 : ∫⁻ y, V y ^ 2 ∂compensatorMeasure P ν ψ ≠ ∞ :=
    ne_top_of_le_ne_top hH2 (lintegral_mono fun y => pow_le_pow_left₀ zero_le (hVle y) 2)
  obtain ⟨hUξ, hUL⟩ := h.lintegral_sq_ne_top_of_le hξ hs hU hC
    (fun ω => (lintegral_mono fun x => hUle _).trans (hHC ω)) hU2
  obtain ⟨hVξ, hVL⟩ := h.lintegral_sq_ne_top_of_le hξ hs hV hC
    (fun ω => (lintegral_mono fun x => hVle _).trans (hHC ω)) hV2
  obtain ⟨iUU, eUU⟩ := h.integral_sub_mul_sub hξ hs hU hU hUξ hUL hUξ hUL
  obtain ⟨iUV, eUV⟩ := h.integral_sub_mul_sub hξ hs hU hV hUξ hUL hVξ hVL
  obtain ⟨iVV, eVV⟩ := h.integral_sub_mul_sub hξ hs hV hV hVξ hVL hVξ hVL
  -- `H` is integrable against the compensator measure
  have hHi : Integrable H (compensatorMeasure P ν ψ) := by
    refine ⟨hHm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_compensatorMeasure hψ (f := fun y => ‖H y‖ₑ)
      (measurable_eNorm.comp hHm)]
    refine lt_of_le_of_lt (lintegral_mono fun ω => hHC ω) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hC.lt_top (measure_lt_top P univ)
  obtain ⟨h1, h2, -, -⟩ := h.integrable_compensatedIntegral hξ hH hHi
  set a : Ω → ℝ := fun ω => (∫⁻ x, U ((x.1, ω), x.2) ∂ξ ω).toReal -
    (∫⁻ x, U ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω).toReal
  set c : Ω → ℝ := fun ω => (∫⁻ x, V ((x.1, ω), x.2) ∂ξ ω).toReal -
    (∫⁻ x, V ((x.1, ω), x.2) ∂intensityMeasure ν ψ ω).toReal
  have hM : compensatedIntegral ξ ν ψ H =ᵐ[P] fun ω => a ω - c ω := by
    filter_upwards [h1, h2] with ω h1 h2
    unfold compensatedIntegral
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h1,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part h2]
    simp only [a, c, U, V]
    ring
  have hsqM : (fun ω => ‖compensatedIntegral ξ ν ψ H ω‖ₑ ^ 2) =ᵐ[P]
      fun ω => ENNReal.ofReal (a ω * a ω - 2 * (a ω * c ω) + c ω * c ω) := by
    filter_upwards [hM] with ω hω
    rw [hω, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    congr 1
    ring
  have iAA : Integrable (fun ω => a ω * a ω) P := iUU
  have iAC : Integrable (fun ω => a ω * c ω) P := iUV
  have iCC : Integrable (fun ω => c ω * c ω) P := iVV
  have eAA : ∫ ω, a ω * a ω ∂P = (∫⁻ y, U y * U y ∂compensatorMeasure P ν ψ).toReal := eUU
  have eAC : ∫ ω, a ω * c ω ∂P = (∫⁻ y, U y * V y ∂compensatorMeasure P ν ψ).toReal := eUV
  have eCC : ∫ ω, c ω * c ω ∂P = (∫⁻ y, V y * V y ∂compensatorMeasure P ν ψ).toReal := eVV
  have i1 : Integrable (fun ω => a ω * a ω - 2 * (a ω * c ω)) P := iAA.sub (iAC.const_mul 2)
  have iS : Integrable (fun ω => a ω * a ω - 2 * (a ω * c ω) + c ω * c ω) P := i1.add iCC
  have hnn : 0 ≤ᵐ[P] fun ω => a ω * a ω - 2 * (a ω * c ω) + c ω * c ω :=
    Eventually.of_forall fun ω => by
      have e : a ω * a ω - 2 * (a ω * c ω) + c ω * c ω = (a ω - c ω) ^ 2 := by ring
      change 0 ≤ a ω * a ω - 2 * (a ω * c ω) + c ω * c ω
      rw [e]
      exact sq_nonneg _
  rw [lintegral_congr_ae hsqM, ← ofReal_integral_eq_lintegral_ofReal iS hnn,
    integral_add i1 iCC, integral_sub iAA (iAC.const_mul 2), integral_const_mul, eAA, eAC, eCC]
  simp only [hUV, lintegral_zero, ENNReal.toReal_zero, mul_zero, sub_zero]
  rw [← ENNReal.toReal_add (by simpa only [sq] using hU2) (by simpa only [sq] using hV2),
    ← lintegral_add_left (f := fun y => U y * U y) ((hU.mono hle le_rfl).mul (hU.mono hle le_rfl))]
  simp_rw [hsq]
  exact ENNReal.ofReal_toReal hH2

end SecondMoment

/-! ### The isometry for integrands in `L¹ ∩ L²` -/

section IsometryL1L2

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞}

/-- **The truncation of an integrand** to `|H| ≤ n`, `ψ ≤ n`, marks in the `n`-th spanning set
of `ν` and times in `[0, n]`: its compensator `∫ |H| ψ dλ` is bounded by `n² · n ν(Eₙ)`. -/
noncomputable def compensatorTruncation (ν : Measure E) [SigmaFinite ν]
    (ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (H : (ℝ≥0 × Ω) × E → ℝ) (n : ℕ) : (ℝ≥0 × Ω) × E → ℝ :=
  {y | |H y| ≤ n ∧ ψ y ≤ n ∧ y.2 ∈ spanningSets ν n ∧ y.1.1 ≤ n}.indicator H

variable [SigmaFinite ν] {H : (ℝ≥0 × Ω) × E → ℝ}

theorem measurable_compensatorTruncation
    (hψ : Measurable[ℱ.predictable.prod inferInstance] ψ)
    (hH : Measurable[ℱ.predictable.prod inferInstance] H) (n : ℕ) :
    Measurable[ℱ.predictable.prod inferInstance] (compensatorTruncation ν ψ H n) := by
  refine hH.indicator ?_
  exact (measurableSet_le (continuous_abs.measurable.comp hH) measurable_const).inter
    ((measurableSet_le hψ measurable_const).inter
      ((@measurable_snd _ _ ℱ.predictable _ _ (measurableSet_spanningSets ν n)).inter
        (measurableSet_predictable_time_le ℱ (n : ℝ≥0))))

theorem eNorm_compensatorTruncation_le (n : ℕ) (y : (ℝ≥0 × Ω) × E) :
    ‖compensatorTruncation ν ψ H n y‖ₑ ≤ ‖H y‖ₑ := by
  unfold compensatorTruncation
  by_cases hy : y ∈ {y : (ℝ≥0 × Ω) × E | |H y| ≤ n ∧ ψ y ≤ n ∧ y.2 ∈ spanningSets ν n ∧
    y.1.1 ≤ n}
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, eNorm_zero]
    exact zero_le

theorem eNorm_compensatorTruncation_sub_le (n m : ℕ) (y : (ℝ≥0 × Ω) × E) :
    ‖compensatorTruncation ν ψ H n y - compensatorTruncation ν ψ H m y‖ₑ ≤ ‖H y‖ₑ := by
  unfold compensatorTruncation
  simp only [indicator]
  split_ifs <;> simp

/-- The compensator of a truncation is bounded, pathwise. -/
theorem lintegral_eNorm_compensatorTruncation_le (hψ : Measurable ψ) (n : ℕ) (ω : Ω) :
    ∫⁻ x, ‖compensatorTruncation ν ψ H n ((x.1, ω), x.2)‖ₑ ∂intensityMeasure ν ψ ω ≤
      (n : ℝ≥0∞) * n * (n * ν (spanningSets ν n)) := by
  have hS : MeasurableSet (Iic (n : ℝ≥0) ×ˢ spanningSets ν n) :=
    measurableSet_Iic.prod (measurableSet_spanningSets ν n)
  refine (lintegral_withDensity_le_lintegral_mul _ (hψ.comp (by fun_prop)) _).trans ?_
  calc _ ≤ ∫⁻ x, (Iic (n : ℝ≥0) ×ˢ spanningSets ν n).indicator (fun _ => (n : ℝ≥0∞) * n) x
        ∂(nnvolume.prod ν) := by
        refine lintegral_mono fun x => ?_
        simp only [Pi.mul_apply, compensatorTruncation]
        by_cases hy : ((x.1, ω), x.2) ∈ {y : (ℝ≥0 × Ω) × E | |H y| ≤ n ∧ ψ y ≤ n ∧
            y.2 ∈ spanningSets ν n ∧ y.1.1 ≤ n}
        · rw [indicator_of_mem hy, indicator_of_mem (show x ∈ Iic (n : ℝ≥0) ×ˢ spanningSets ν n
            from ⟨hy.2.2.2, hy.2.2.1⟩), mul_comm]
          refine mul_le_mul' ?_ hy.2.1
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hy.1
        · rw [indicator_of_notMem hy, eNorm_zero, mul_zero]
          exact zero_le
    _ = _ := by
        rw [lintegral_indicator_const hS, Measure.prod_prod, nnvolume_Iic, ENNReal.coe_natCast]

omit [SigmaFinite ν] in
/-- An `L²` integrand vanishes, for the compensator measure, where `ψ = ∞`. -/
theorem compensatorMeasure_setOf_eq_top_ne_zero (hψ : Measurable ψ) (hH : Measurable H)
    (hH2 : ∫⁻ y, ‖H y‖ₑ ^ 2 ∂compensatorMeasure P ν ψ ≠ ∞) :
    compensatorMeasure P ν ψ {y | ψ y = ∞ ∧ H y ≠ 0} = 0 := by
  set base := (P.prod (nnvolume.prod ν)).map fun r : Ω × (ℝ≥0 × E) => ((r.2.1, r.1), r.2.2)
  set S := {y : (ℝ≥0 × Ω) × E | ψ y = ∞ ∧ H y ≠ 0}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun hψ measurable_const).inter
      (measurableSet_eq_fun hH measurable_const).compl
  have hbase : base S = 0 := by
    by_contra hne
    apply hH2
    have hm : Measurable fun y => ‖H y‖ₑ ^ 2 := (measurable_eNorm.comp hH).pow_const 2
    rw [compensatorMeasure, lintegral_withDensity_eq_lintegral_mul _ hψ hm, eq_top_iff,
      ← ENNReal.top_mul hne,
      ← lintegral_indicator_const hS]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, Pi.mul_apply, hy.1, ENNReal.top_mul]
      exact pow_ne_zero 2 (eNorm_ne_zero.2 hy.2)
    · rw [indicator_of_notMem hy]
      exact zero_le
  exact withDensity_absolutelyContinuous base ψ hbase

/-- The truncations converge to the integrand, almost everywhere for the compensator measure. -/
theorem ae_tendsto_compensatorTruncation (hψ : Measurable ψ) (hH : Measurable H)
    (hH2 : ∫⁻ y, ‖H y‖ₑ ^ 2 ∂compensatorMeasure P ν ψ ≠ ∞) :
    ∀ᵐ y ∂compensatorMeasure P ν ψ,
      Tendsto (fun n => compensatorTruncation ν ψ H n y) atTop (𝓝 (H y)) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (compensatorMeasure_setOf_eq_top_ne_zero hψ hH hH2)] with y hy
  by_cases hH0 : H y = 0
  · have : ∀ n, compensatorTruncation ν ψ H n y = H y := fun n => by
      simp [compensatorTruncation, indicator, hH0]
    simp only [this]
    exact tendsto_const_nhds
  have hψy : ψ y ≠ ∞ := fun h => hy ⟨h, hH0⟩
  obtain ⟨N1, hN1⟩ := exists_nat_ge |H y|
  obtain ⟨N2, hN2⟩ := ENNReal.exists_nat_gt hψy
  obtain ⟨N3, hN3⟩ := mem_iUnion.1 ((iUnion_spanningSets ν).symm ▸ mem_univ y.2 :
    y.2 ∈ ⋃ n, spanningSets ν n)
  obtain ⟨N4, hN4⟩ := exists_nat_ge y.1.1
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max (max N1 N2) (max N3 N4),
    fun n hn => ?_⟩)
  have h1 : N1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h2 : N2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have h3 : N3 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h4 : N4 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  refine (indicator_of_mem (show y ∈ {y : (ℝ≥0 × Ω) × E | |H y| ≤ n ∧ ψ y ≤ n ∧
    y.2 ∈ spanningSets ν n ∧ y.1.1 ≤ n} from ⟨hN1.trans (by exact_mod_cast h1),
      hN2.le.trans (by exact_mod_cast h2), monotone_spanningSets ν h3 hN3,
      hN4.trans (by exact_mod_cast h4)⟩) H).symm

theorem eNorm_compensatorTruncation_sub_self_le (n : ℕ) (y : (ℝ≥0 × Ω) × E) :
    ‖compensatorTruncation ν ψ H n y - H y‖ₑ ≤ ‖H y‖ₑ := by
  simp only [compensatorTruncation, indicator]
  split_ifs <;> simp

/-- The truncations converge to `H` in `L²(P ⊗ ψλ)`. -/
theorem tendsto_eLpNorm_compensatorTruncation_sub (hψ : Measurable ψ) (hHm : Measurable H)
    (hH2 : MemLp H 2 (compensatorMeasure P ν ψ)) :
    Tendsto (fun n => eLpNorm (compensatorTruncation ν ψ H n - H) 2 (compensatorMeasure P ν ψ))
      atTop (𝓝 0) := by
  set μψ := compensatorMeasure P ν ψ
  set T := compensatorTruncation ν ψ H
  have hH2' : ∫⁻ y, ‖H y‖ₑ ^ 2 ∂μψ ≠ ∞ := by
    rw [lintegral_eNorm_sq_eq_eLpNorm_sq hH2.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hH2.eLpNorm_ne_top
  have hconv := ae_tendsto_compensatorTruncation hψ hHm hH2'
  have hdom : ∀ n y, ‖T n y - H y‖ₑ ≤ ‖H y‖ₑ := eNorm_compensatorTruncation_sub_self_le
  have hTm : ∀ n, Measurable (T n) := fun n => hHm.indicator (by
    exact (measurableSet_le (continuous_abs.measurable.comp hHm) measurable_const).inter
      ((measurableSet_le hψ measurable_const).inter
        ((measurable_snd (measurableSet_spanningSets ν n)).inter
          (measurable_fst.fst measurableSet_Iic))))
  have hsq : Tendsto (fun n => ∫⁻ y, ‖T n y - H y‖ₑ ^ 2 ∂μψ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := μψ) (f := fun _ => 0)
      (fun y => ‖H y‖ₑ ^ 2) (fun n => ((measurable_eNorm.comp ((hTm n).sub hHm)).pow_const 2))
      (fun n => Eventually.of_forall fun y => pow_le_pow_left₀ zero_le (hdom n y) 2) hH2'
      (hconv.mono fun y hy => by
        have := ((ENNReal.continuous_pow 2).tendsto _).comp
          ((continuous_eNorm.tendsto _).comp (hy.sub_const (H y)))
        rw [sub_self, eNorm_zero, zero_pow two_ne_zero] at this
        exact this)
    rwa [lintegral_zero] at this
  have e : ∀ n, eLpNorm (T n - H) 2 μψ = (∫⁻ y, ‖T n y - H y‖ₑ ^ 2 ∂μψ) ^ ((2 : ℕ) : ℝ)⁻¹ := by
    intro n
    have := lintegral_eNorm_sq_eq_eLpNorm_sq (μ := μψ) (f := T n - H)
      ((hTm n).sub hHm).aestronglyMeasurable
    simp only [Pi.sub_apply] at this
    rw [this, ENNReal.pow_rpow_inv_natCast two_ne_zero]
  simp_rw [e]
  have := (ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0 |>.comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact this

variable (h : HasRandomMeasureIntensity P ℱ ξ ν ψ) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
include h hξ

/-- The compensated integral is linear on integrands integrable against the compensator
measure. -/
theorem HasRandomMeasureIntensity.compensatedIntegral_sub {K L : (ℝ≥0 × Ω) × E → ℝ}
    (hK : Measurable[ℱ.predictable.prod inferInstance] K)
    (hL : Measurable[ℱ.predictable.prod inferInstance] L)
    (hKi : Integrable K (compensatorMeasure P ν ψ))
    (hLi : Integrable L (compensatorMeasure P ν ψ)) :
    compensatedIntegral ξ ν ψ (K - L) =ᵐ[P]
      compensatedIntegral ξ ν ψ K - compensatedIntegral ξ ν ψ L := by
  obtain ⟨hK1, hK2, -, -⟩ := h.integrable_compensatedIntegral hξ hK hKi
  obtain ⟨hL1, hL2, -, -⟩ := h.integrable_compensatedIntegral hξ hL hLi
  filter_upwards [hK1, hK2, hL1, hL2] with ω h1 h2 h3 h4
  simp only [compensatedIntegral, Pi.sub_apply]
  rw [integral_sub h1 h3, integral_sub h2 h4]
  ring

/-- **The `L¹` bound**: `E |∫ K d(ξ - ψλ)| ≤ 2 E ∫ |K| ψ dλ`. -/
theorem HasRandomMeasureIntensity.lintegral_eNorm_compensatedIntegral_le
    {K : (ℝ≥0 × Ω) × E → ℝ} (hK : Measurable[ℱ.predictable.prod inferInstance] K) :
    ∫⁻ ω, ‖compensatedIntegral ξ ν ψ K ω‖ₑ ∂P ≤ 2 * ∫⁻ y, ‖K y‖ₑ ∂compensatorMeasure P ν ψ := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  have hKe : Measurable[ℱ.predictable.prod inferInstance] fun y => ‖K y‖ₑ :=
    measurable_eNorm.comp hK
  calc ∫⁻ ω, ‖compensatedIntegral ξ ν ψ K ω‖ₑ ∂P ≤ ∫⁻ ω, ((∫⁻ x, ‖K ((x.1, ω), x.2)‖ₑ ∂ξ ω) +
        ∫⁻ x, ‖K ((x.1, ω), x.2)‖ₑ ∂intensityMeasure ν ψ ω) ∂P :=
        lintegral_mono fun ω => eNorm_sub_le.trans (add_le_add
          (eNorm_integral_le_lintegral_eNorm _) (eNorm_integral_le_lintegral_eNorm _))
    _ = _ := by
        rw [lintegral_add_left' (hξ.aemeasurable_lintegral
          (f := fun p => ‖K ((p.2.1, p.1), p.2.2)‖ₑ)
          ((hKe.mono hle le_rfl).comp (by fun_prop))), h.lintegral_eq_compensatorMeasure hKe,
          ← lintegral_compensatorMeasure hψ (hKe.mono hle le_rfl), two_mul]

/-- **The isometry in `L¹ ∩ L²`** (Jacod 1979, Propositions 3.66 and 3.71(a), for an
absolutely continuous compensator): for a time-simple `ξ` and a predictable `H` with
`E ∫ |H| ψ dλ < ∞` and `E ∫ H² ψ dλ < ∞`, `‖∫ H d(ξ - ψλ)‖_{L²(P)} = ‖H‖_{L²(P ⊗ ψλ)}`. -/
theorem HasRandomMeasureIntensity.eLpNorm_compensatedIntegral [IsFiniteMeasure P]
    (hs : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω)) (hH : Measurable[ℱ.predictable.prod inferInstance] H)
    (hHi : Integrable H (compensatorMeasure P ν ψ)) (hH2 : MemLp H 2 (compensatorMeasure P ν ψ)) :
    eLpNorm (compensatedIntegral ξ ν ψ H) 2 P = eLpNorm H 2 (compensatorMeasure P ν ψ) := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψp := h.measurable_intensity
  have hψ := hψp.mono hle le_rfl
  have hHm : Measurable H := hH.mono hle le_rfl
  set μψ := compensatorMeasure P ν ψ
  set M := compensatedIntegral ξ ν ψ
  set T := compensatorTruncation ν ψ H
  have hH2' : ∫⁻ y, ‖H y‖ₑ ^ 2 ∂μψ ≠ ∞ := by
    rw [lintegral_eNorm_sq_eq_eLpNorm_sq hH2.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hH2.eLpNorm_ne_top
  have hT : ∀ n, Measurable[ℱ.predictable.prod inferInstance] (T n) := fun n =>
    measurable_compensatorTruncation hψp hH n
  set C : ℕ → ℝ≥0∞ := fun n => (n : ℝ≥0∞) * n * (n * ν (spanningSets ν n))
  have hC : ∀ n, C n ≠ ∞ := fun n => ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top n))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_spanningSets_lt_top ν n).ne)
  have hTC : ∀ n ω, ∫⁻ x, ‖T n ((x.1, ω), x.2)‖ₑ ∂intensityMeasure ν ψ ω ≤ C n := fun n ω =>
    lintegral_eNorm_compensatorTruncation_le hψ n ω
  -- integrands with a bounded compensator, dominated by `|H|`, satisfy the isometry
  have good : ∀ K : (ℝ≥0 × Ω) × E → ℝ, Measurable[ℱ.predictable.prod inferInstance] K →
      ∀ c : ℝ≥0∞, c ≠ ∞ → (∀ ω, ∫⁻ x, ‖K ((x.1, ω), x.2)‖ₑ ∂intensityMeasure ν ψ ω ≤ c) →
      (∀ y, ‖K y‖ₑ ≤ ‖H y‖ₑ) →
      Integrable K μψ ∧ eLpNorm (M K) 2 P = eLpNorm K 2 μψ := by
    intro K hK c hc hKc hKH
    have hKm : Measurable K := hK.mono hle le_rfl
    have hKi : Integrable K μψ := by
      refine ⟨hKm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_compensatorMeasure hψ (f := fun y => ‖K y‖ₑ)
        (measurable_eNorm.comp hKm)]
      refine lt_of_le_of_lt (lintegral_mono fun ω => hKc ω) ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top P univ)
    have hK2 : ∫⁻ y, ‖K y‖ₑ ^ 2 ∂μψ ≠ ∞ :=
      ne_top_of_le_ne_top hH2' (lintegral_mono fun y => pow_le_pow_left₀ zero_le (hKH y) 2)
    have hiso := h.lintegral_sq_compensatedIntegral_of_le hξ hs hK hc hKc hK2
    have hMi := (h.integrable_compensatedIntegral hξ hK hKi).2.2.1
    refine ⟨hKi, (ENNReal.pow_right_strictMono two_ne_zero).injective ?_⟩
    rw [← lintegral_eNorm_sq_eq_eLpNorm_sq hMi.1, ← lintegral_eNorm_sq_eq_eLpNorm_sq
      hKm.aestronglyMeasurable, hiso]
  have gT : ∀ n, Integrable (T n) μψ ∧ eLpNorm (M (T n)) 2 P = eLpNorm (T n) 2 μψ := fun n =>
    good _ (hT n) _ (hC n) (hTC n) (eNorm_compensatorTruncation_le n)
  have gTT : ∀ n m, eLpNorm (M (T n) - M (T m)) 2 P = eLpNorm (T n - T m) 2 μψ := by
    intro n m
    rw [← eLpNorm_congr_ae (h.compensatedIntegral_sub hξ (hT n) (hT m) (gT n).1 (gT m).1)]
    refine (good _ ((hT n).sub (hT m)) _ (ENNReal.add_ne_top.2 ⟨hC n, hC m⟩) (fun ω => ?_)
      (eNorm_compensatorTruncation_sub_le n m)).2
    refine (lintegral_mono fun (x : ℝ≥0 × E) =>
      (eNorm_sub_le : ‖T n ((x.1, ω), x.2) - T m ((x.1, ω), x.2)‖ₑ ≤ _)).trans ?_
    have hm : AEMeasurable (fun x : ℝ≥0 × E => ‖T n ((x.1, ω), x.2)‖ₑ) (intensityMeasure ν ψ ω) :=
      ((measurable_eNorm.comp ((hT n).mono hle le_rfl)).comp
        (by fun_prop : Measurable fun x : ℝ≥0 × E => ((x.1, ω), x.2))).aemeasurable
    rw [lintegral_add_left' hm]
    exact add_le_add (hTC n ω) (hTC m ω)
  -- convergence of the truncations
  have hconv := ae_tendsto_compensatorTruncation hψ hHm hH2'
  have hdom : ∀ n y, ‖T n y - H y‖ₑ ≤ ‖H y‖ₑ := eNorm_compensatorTruncation_sub_self_le
  have hTm : ∀ n, Measurable (T n) := fun n => (hT n).mono hle le_rfl
  have hL2 := tendsto_eLpNorm_compensatorTruncation_sub hψ hHm hH2
  have hL1 : Tendsto (fun n => ∫⁻ y, ‖T n y - H y‖ₑ ∂μψ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := μψ) (f := fun _ => 0)
      (fun y => ‖H y‖ₑ) (fun n => measurable_eNorm.comp ((hTm n).sub hHm))
      (fun n => Eventually.of_forall fun y => hdom n y) hHi.2.ne
      (hconv.mono fun y hy => by
        have := (continuous_eNorm.tendsto _).comp (hy.sub_const (H y))
        rw [sub_self, eNorm_zero] at this
        exact this)
    rwa [lintegral_zero] at this
  have hMH := (h.integrable_compensatedIntegral hξ hH hHi).2.2.1
  -- `M (T n) → M H` in `L¹(P)`, hence along a subsequence a.e.
  have hM1 : Tendsto (fun n => eLpNorm (M (T n) - M H) 1 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hL1 (Or.inr ENNReal.ofNat_ne_top) : Tendsto
        (fun n => 2 * ∫⁻ y, ‖T n y - H y‖ₑ ∂μψ) atTop (𝓝 0)) (fun n => zero_le)
      fun n => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (((gT n).1.sub hHi |> fun _ =>
      (h.integrable_compensatedIntegral hξ (hT n) (gT n).1).2.2.1.sub hMH).1)]
    calc ∫⁻ ω, ‖(M (T n) - M H) ω‖ₑ ∂P = ∫⁻ ω, ‖M (T n - H) ω‖ₑ ∂P :=
          lintegral_congr_ae ((h.compensatedIntegral_sub hξ (hT n) hH (gT n).1 hHi).mono
            fun ω hω => by simp only [M, hω])
      _ ≤ 2 * ∫⁻ y, ‖(T n - H) y‖ₑ ∂μψ :=
          h.lintegral_eNorm_compensatedIntegral_le hξ ((hT n).sub hH)
      _ = 2 * ∫⁻ y, ‖T n y - H y‖ₑ ∂μψ := rfl
  obtain ⟨φ, hφ, hφae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hM1).exists_seq_tendsto_ae
  have hMT : ∀ n, AEStronglyMeasurable (M (T n)) P := fun n =>
    (h.integrable_compensatedIntegral hξ (hT n) (gT n).1).2.2.1.1
  -- Fatou: `‖M (T n) - M H‖₂ ≤ ‖T n - H‖₂`
  have hF : ∀ n, eLpNorm (M (T n) - M H) 2 P ≤ eLpNorm (T n - H) 2 μψ := by
    intro n
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun k => M (T n) - M (T (φ k)))
      (fun k => (hMT n).sub (hMT _)) (M (T n) - M H) ((hMT n).sub hMH.1)
      (hφae.mono fun ω hω => (tendsto_const_nhds.sub hω))).trans ?_
    simp_rw [gTT]
    have hlim : Tendsto (fun k => eLpNorm (T n - H) 2 μψ + eLpNorm (T (φ k) - H) 2 μψ) atTop
        (𝓝 (eLpNorm (T n - H) 2 μψ + 0)) :=
      tendsto_const_nhds.add (hL2.comp hφ.tendsto_atTop)
    rw [add_zero] at hlim
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
    have e : T n - T (φ k) = (T n - H) + (H - T (φ k)) := by abel
    rw [e, eLpNorm_sub_comm (T (φ k)) H]
    exact eLpNorm_add_le one_le_two
  -- the limit
  have hTH : ∀ n, eLpNorm (T n) 2 μψ ≤ eLpNorm H 2 μψ := fun n =>
    eLpNorm_mono_eNorm (hTm n).aestronglyMeasurable (eNorm_compensatorTruncation_le n)
  refine le_antisymm ?_ ?_
  · have hup : ∀ n, eLpNorm (M H) 2 P ≤ eLpNorm H 2 μψ + eLpNorm (T n - H) 2 μψ := by
      intro n
      have e : M H = M (T n) - (M (T n) - M H) := by abel
      rw [e]
      refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ (hF n))
      rw [(gT n).2]
      exact hTH n
    have hlim : Tendsto (fun n => eLpNorm H 2 μψ + eLpNorm (T n - H) 2 μψ) atTop
        (𝓝 (eLpNorm H 2 μψ + 0)) := tendsto_const_nhds.add hL2
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim hup
  · have hlow : ∀ n, eLpNorm H 2 μψ ≤
        eLpNorm (M H) 2 P + eLpNorm (T n - H) 2 μψ + eLpNorm (T n - H) 2 μψ := by
      intro n
      have e1 : H = T n - (T n - H) := by abel
      have e2 : M (T n) = M H + (M (T n) - M H) := by abel
      calc eLpNorm H 2 μψ ≤ eLpNorm (T n) 2 μψ + eLpNorm (T n - H) 2 μψ := by
            conv_lhs => rw [e1]
            exact eLpNorm_sub_le one_le_two
        _ = eLpNorm (M (T n)) 2 P + eLpNorm (T n - H) 2 μψ := by rw [(gT n).2]
        _ ≤ eLpNorm (M H) 2 P + eLpNorm (M (T n) - M H) 2 P + eLpNorm (T n - H) 2 μψ := by
            refine add_le_add_left ?_ _
            conv_lhs => rw [e2]
            exact eLpNorm_add_le one_le_two
        _ ≤ _ := add_le_add_left (add_le_add_right (hF n) _) _
    have hlim : Tendsto (fun n => eLpNorm (M H) 2 P + eLpNorm (T n - H) 2 μψ +
        eLpNorm (T n - H) 2 μψ) atTop (𝓝 (eLpNorm (M H) 2 P + 0 + 0)) :=
      (tendsto_const_nhds.add hL2).add hL2
    rw [add_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim hlow

end IsometryL1L2

/-! ### The `L²` integral -/

section IntegralL2

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞} [SigmaFinite ν] {H W : (ℝ≥0 × Ω) × E → ℝ}

/-- **The `L²` compensated integral** `∫ H d(ξ - ψλ)` of `H ∈ L²(P ⊗ ψλ)`, an element of `L²(P)`:
the `L²(P)`-limit of the compensated integrals of the truncations `compensatorTruncation ν ψ H n`,
which lie in `L¹ ∩ L²` (`HasRandomMeasureIntensity.tendsto_compensatedL2Integral`; a junk value
if the limit does not exist). -/
noncomputable def compensatedL2Integral (P : Measure Ω) (ξ : Ω → Measure (ℝ≥0 × E))
    (ν : Measure E) [SigmaFinite ν] (ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (H : (ℝ≥0 × Ω) × E → ℝ) :
    Lp ℝ 2 P :=
  limUnder atTop fun n => open scoped Classical in
    if hn : MemLp (compensatedIntegral ξ ν ψ (compensatorTruncation ν ψ H n)) 2 P then
      hn.toLp _ else 0

/-- **The `L²` compensated process** `t ↦ ∫_{[0, t] × E} W d(ξ - ψλ)` in `L²(P)`. -/
noncomputable def compensatedL2Process (P : Measure Ω) (ξ : Ω → Measure (ℝ≥0 × E))
    (ν : Measure E) [SigmaFinite ν] (ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (W : (ℝ≥0 × Ω) × E → ℝ)
    (t : ℝ≥0) : Lp ℝ 2 P :=
  compensatedL2Integral P ξ ν ψ ({y | y.1.1 ≤ t}.indicator W)

/-- The truncations have a bounded compensator, hence are integrable. -/
theorem integrable_compensatorTruncation [IsFiniteMeasure P] (hψ : Measurable ψ)
    (hHm : Measurable H) (n : ℕ) :
    Integrable (compensatorTruncation ν ψ H n) (compensatorMeasure P ν ψ) := by
  have hTm : Measurable (compensatorTruncation ν ψ H n) := hHm.indicator (by
    exact (measurableSet_le (continuous_abs.measurable.comp hHm) measurable_const).inter
      ((measurableSet_le hψ measurable_const).inter
        ((measurable_snd (measurableSet_spanningSets ν n)).inter
          (measurable_fst.fst measurableSet_Iic))))
  refine ⟨hTm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_compensatorMeasure hψ
    (f := fun y => ‖compensatorTruncation ν ψ H n y‖ₑ) (measurable_eNorm.comp hTm)]
  refine lt_of_le_of_lt (lintegral_mono fun ω =>
    lintegral_eNorm_compensatorTruncation_le hψ n ω) ?_
  rw [lintegral_const]
  refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 ?_) (measure_lt_top P univ)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
    (ENNReal.natCast_ne_top n))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_spanningSets_lt_top ν n).ne)

theorem memLp_compensatorTruncation {n : ℕ} (hH2 : MemLp H 2 (compensatorMeasure P ν ψ))
    (hTm : Measurable (compensatorTruncation ν ψ H n)) :
    MemLp (compensatorTruncation ν ψ H n) 2 (compensatorMeasure P ν ψ) :=
  hH2.of_le hTm.aestronglyMeasurable (Eventually.of_forall fun _ =>
    norm_indicator_le_norm_self _ _)

/-- Convergence in `L²(P)` gives convergence in `L¹(P)` on a finite measure space. -/
private theorem tendsto_lintegral_eNorm_sub_of_eLpNorm_two [IsFiniteMeasure P]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n - g) P)
    (h2 : Tendsto (fun n => eLpNorm (f n - g) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, ‖f n ω - g ω‖ₑ ∂P) atTop (𝓝 0) := by
  have hc : P univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top P univ)
  have hlim : Tendsto (fun n => eLpNorm (f n - g) 2 P *
      P univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    fun n => ?_
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P) (p := 1) (q := 2) one_le_two (hf n)
  rw [eLpNorm_one_eq_lintegral_eNorm (hf n)] at this
  exact this

/-- Truncation commutes with time cuts. -/
theorem indicator_le_compensatorTruncation_indicator_le {s t : ℝ≥0}
    (hst : s ≤ t) (n : ℕ) :
    {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s}.indicator
        (compensatorTruncation ν ψ ({y | y.1.1 ≤ t}.indicator W) n) =
      compensatorTruncation ν ψ ({y | y.1.1 ≤ s}.indicator W) n := by
  classical
  funext y
  have key : ∀ V : (ℝ≥0 × Ω) × E → ℝ, V y = W y →
      compensatorTruncation ν ψ V n y = compensatorTruncation ν ψ W n y := by
    intro V hV
    simp only [compensatorTruncation, Set.indicator_apply, Set.mem_ofPred_eq, hV]
  by_cases hys : y.1.1 ≤ s
  · rw [indicator_of_mem (show y ∈ {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s} from hys),
      key _ (indicator_of_mem (show y ∈ {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t} from hys.trans hst) W),
      key _ (indicator_of_mem (show y ∈ {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s} from hys) W)]
  · rw [indicator_of_notMem (show y ∉ {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s} from hys)]
    rw [compensatorTruncation, Set.indicator_apply]
    split_ifs
    · exact (indicator_of_notMem (show y ∉ {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s} from hys) W).symm
    · rfl

variable [IsFiniteMeasure P] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ)
  (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hs : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω))
include h hξ hs

/-- **The `L²` integral is the `L²` limit of the truncated integrals.** -/
theorem HasRandomMeasureIntensity.tendsto_compensatedL2Integral_truncation
    (hH : Measurable[ℱ.predictable.prod inferInstance] H)
    (hH2 : MemLp H 2 (compensatorMeasure P ν ψ)) :
    Tendsto (fun n => eLpNorm (compensatedIntegral ξ ν ψ (compensatorTruncation ν ψ H n) -
      ⇑(compensatedL2Integral P ξ ν ψ H)) 2 P) atTop (𝓝 0) := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψp := h.measurable_intensity
  have hψ := hψp.mono hle le_rfl
  have hHm : Measurable H := hH.mono hle le_rfl
  set μψ := compensatorMeasure P ν ψ
  set M := compensatedIntegral ξ ν ψ
  set T := compensatorTruncation ν ψ H
  have hT : ∀ n, Measurable[ℱ.predictable.prod inferInstance] (T n) := fun n =>
    measurable_compensatorTruncation hψp hH n
  have hTi : ∀ n, Integrable (T n) μψ := fun n => integrable_compensatorTruncation hψ hHm n
  have hT2 : ∀ n, MemLp (T n) 2 μψ := fun n =>
    memLp_compensatorTruncation hH2 ((hT n).mono hle le_rfl)
  have hiso : ∀ n, eLpNorm (M (T n)) 2 P = eLpNorm (T n) 2 μψ := fun n =>
    h.eLpNorm_compensatedIntegral hξ hs (hT n) (hTi n) (hT2 n)
  have hmem : ∀ n, MemLp (M (T n)) 2 P := fun n => by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, hiso n]
    exact (hT2 n).eLpNorm_lt_top
  have hdiff : ∀ n k, eLpNorm (M (T n) - M (T k)) 2 P = eLpNorm (T n - T k) 2 μψ := by
    intro n k
    rw [eLpNorm_congr_ae (h.compensatedIntegral_sub hξ (hT n) (hT k) (hTi n) (hTi k)).symm]
    exact h.eLpNorm_compensatedIntegral hξ hs ((hT n).sub (hT k)) ((hTi n).sub (hTi k))
      ((hT2 n).sub (hT2 k))
  set u : ℕ → Lp ℝ 2 P := fun n => (hmem n).toLp _
  have hL2 := tendsto_eLpNorm_compensatorTruncation_sub hψ hHm hH2
  have hcauchy : CauchySeq u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hL2.eventually (gt_mem_nhds hε2))
    refine ⟨N, fun n hn => ?_⟩
    rw [Lp.dist_def, eLpNorm_congr_ae (((hmem n).coeFn_toLp).sub (hmem N).coeFn_toLp), hdiff]
    have e : T n - T N = (T n - H) - (T N - H) := by abel
    have hlt : eLpNorm (T n - T N) 2 μψ < ENNReal.ofReal ε := by
      rw [e]
      refine (eLpNorm_sub_le one_le_two).trans_lt ?_
      calc eLpNorm (T n - H) 2 μψ + eLpNorm (T N - H) 2 μψ <
            ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add (hN n hn) (hN N le_rfl)
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    exact ENNReal.toReal_lt_of_lt_ofReal hlt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdef : compensatedL2Integral P ξ ν ψ H = limUnder atTop u := by
    unfold compensatedL2Integral
    congr 1
    funext n
    exact dite_eq_left (hmem n)
  have hu : Tendsto u atTop (𝓝 (compensatedL2Integral P ξ ν ψ H)) := by
    rw [hdef]
    exact tendsto_nhds_limUnder ⟨L, hL⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hu
  exact hu.congr fun n => eLpNorm_congr_ae (((hmem n).coeFn_toLp).sub EventuallyEq.rfl)

/-- **The `L²` isometry**: `‖∫ H d(ξ - ψλ)‖_{L²(P)} = ‖H‖_{L²(P ⊗ ψλ)}`. -/
theorem HasRandomMeasureIntensity.eLpNorm_compensatedL2Integral
    (hH : Measurable[ℱ.predictable.prod inferInstance] H)
    (hH2 : MemLp H 2 (compensatorMeasure P ν ψ)) :
    eLpNorm (⇑(compensatedL2Integral P ξ ν ψ H)) 2 P = eLpNorm H 2 (compensatorMeasure P ν ψ) := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  have hHm : Measurable H := hH.mono hle le_rfl
  set μψ := compensatorMeasure P ν ψ
  set M := compensatedIntegral ξ ν ψ
  set T := compensatorTruncation ν ψ H
  set L := ⇑(compensatedL2Integral P ξ ν ψ H)
  have hT : ∀ n, Measurable[ℱ.predictable.prod inferInstance] (T n) := fun n =>
    measurable_compensatorTruncation h.measurable_intensity hH n
  have hiso : ∀ n, eLpNorm (M (T n)) 2 P = eLpNorm (T n) 2 μψ := fun n =>
    h.eLpNorm_compensatedIntegral hξ hs (hT n) (integrable_compensatorTruncation hψ hHm n)
      (memLp_compensatorTruncation hH2 ((hT n).mono hle le_rfl))
  have hδ := h.tendsto_compensatedL2Integral_truncation hξ hs hH hH2
  have hε := tendsto_eLpNorm_compensatorTruncation_sub hψ hHm hH2
  have hTH : ∀ n, eLpNorm (T n) 2 μψ ≤ eLpNorm H 2 μψ := fun n =>
    eLpNorm_mono_eNorm ((hT n).mono hle le_rfl).aestronglyMeasurable
      (eNorm_compensatorTruncation_le n)
  refine le_antisymm ?_ ?_
  · have hup : ∀ n, eLpNorm L 2 P ≤ eLpNorm H 2 μψ + eLpNorm (M (T n) - L) 2 P := by
      intro n
      have e : L = M (T n) - (M (T n) - L) := by abel
      conv_lhs => rw [e]
      refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ le_rfl)
      rw [hiso]
      exact hTH n
    have hlim := (tendsto_const_nhds (x := eLpNorm H 2 μψ)).add hδ
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim hup
  · have hlow : ∀ n, eLpNorm H 2 μψ ≤
        eLpNorm L 2 P + eLpNorm (M (T n) - L) 2 P + eLpNorm (T n - H) 2 μψ := by
      intro n
      have e1 : H = T n - (T n - H) := by abel
      have e2 : M (T n) = L + (M (T n) - L) := by abel
      calc eLpNorm H 2 μψ ≤ eLpNorm (T n) 2 μψ + eLpNorm (T n - H) 2 μψ := by
            conv_lhs => rw [e1]
            exact eLpNorm_sub_le one_le_two
        _ = eLpNorm (M (T n)) 2 P + eLpNorm (T n - H) 2 μψ := by rw [hiso]
        _ ≤ _ := by
            refine add_le_add ?_ le_rfl
            conv_lhs => rw [e2]
            exact eLpNorm_add_le one_le_two
    have hlim := ((tendsto_const_nhds (x := eLpNorm L 2 P)).add hδ).add hε
    rw [add_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim hlow

/-- **The `L²` integral is the `L²` limit of the `L¹ ∩ L²` integrals**: for predictable `Kₖ` in
`L¹ ∩ L²(P ⊗ ψλ)` with `Kₖ → H` in `L²(P ⊗ ψλ)`, `∫ Kₖ d(ξ - ψλ) → ∫ H d(ξ - ψλ)` in `L²(P)`. -/
theorem HasRandomMeasureIntensity.tendsto_compensatedL2Integral
    (hH : Measurable[ℱ.predictable.prod inferInstance] H)
    (hH2 : MemLp H 2 (compensatorMeasure P ν ψ)) {K : ℕ → (ℝ≥0 × Ω) × E → ℝ}
    (hK : ∀ k, Measurable[ℱ.predictable.prod inferInstance] (K k))
    (hKi : ∀ k, Integrable (K k) (compensatorMeasure P ν ψ))
    (hK2 : ∀ k, MemLp (K k) 2 (compensatorMeasure P ν ψ))
    (hKH : Tendsto (fun k => eLpNorm (K k - H) 2 (compensatorMeasure P ν ψ)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (compensatedIntegral ξ ν ψ (K k) -
      ⇑(compensatedL2Integral P ξ ν ψ H)) 2 P) atTop (𝓝 0) := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  have hHm : Measurable H := hH.mono hle le_rfl
  set μψ := compensatorMeasure P ν ψ
  set M := compensatedIntegral ξ ν ψ
  set T := compensatorTruncation ν ψ H
  set L := ⇑(compensatedL2Integral P ξ ν ψ H)
  have hT : ∀ n, Measurable[ℱ.predictable.prod inferInstance] (T n) := fun n =>
    measurable_compensatorTruncation h.measurable_intensity hH n
  have hTi : ∀ n, Integrable (T n) μψ := fun n => integrable_compensatorTruncation hψ hHm n
  have hT2 : ∀ n, MemLp (T n) 2 μψ := fun n =>
    memLp_compensatorTruncation hH2 ((hT n).mono hle le_rfl)
  have hδ := h.tendsto_compensatedL2Integral_truncation hξ hs hH hH2
  have hε := tendsto_eLpNorm_compensatorTruncation_sub hψ hHm hH2
  have hbd : ∀ k, eLpNorm (M (K k) - L) 2 P ≤ eLpNorm (K k - H) 2 μψ := by
    intro k
    have hup : ∀ n, eLpNorm (M (K k) - L) 2 P ≤
        eLpNorm (K k - H) 2 μψ + (eLpNorm (T n - H) 2 μψ + eLpNorm (M (T n) - L) 2 P) := by
      intro n
      have e1 : M (K k) - L = (M (K k) - M (T n)) + (M (T n) - L) := by abel
      have e2 : K k - T n = (K k - H) - (T n - H) := by abel
      have hKT : eLpNorm (M (K k) - M (T n)) 2 P = eLpNorm (K k - T n) 2 μψ := by
        rw [eLpNorm_congr_ae (h.compensatedIntegral_sub hξ (hK k) (hT n) (hKi k) (hTi n)).symm]
        exact h.eLpNorm_compensatedIntegral hξ hs ((hK k).sub (hT n)) ((hKi k).sub (hTi n))
          ((hK2 k).sub (hT2 n))
      rw [e1, ← add_assoc]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
      rw [hKT, e2]
      exact eLpNorm_sub_le one_le_two
    have hlim := (tendsto_const_nhds (x := eLpNorm (K k - H) 2 μψ)).add (hε.add hδ)
    rw [add_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKH (fun k => zero_le) hbd

/-- **Consistency**: for `H` in `L¹ ∩ L²(P ⊗ ψλ)` the `L²` integral is the pathwise compensated
integral. -/
theorem HasRandomMeasureIntensity.compensatedL2Integral_ae_eq
    (hH : Measurable[ℱ.predictable.prod inferInstance] H)
    (hHi : Integrable H (compensatorMeasure P ν ψ)) (hH2 : MemLp H 2 (compensatorMeasure P ν ψ)) :
    ⇑(compensatedL2Integral P ξ ν ψ H) =ᵐ[P] compensatedIntegral ξ ν ψ H := by
  have := h.tendsto_compensatedL2Integral hξ hs hH hH2 (K := fun _ => H) (fun _ => hH)
    (fun _ => hHi) (fun _ => hH2) (by simp)
  have h0 := tendsto_nhds_unique tendsto_const_nhds this
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  exact ((sub_ae_eq_zero _ _).1 h0).symm

/-- **The martingale identity for the `L²` process**: `E[1_F M_t] = E[1_F M_s]` for `s ≤ t` and
`F ∈ 𝓕_s`, where `M_t = ∫_{[0, t] × E} W d(ξ - ψλ)` and `E ∫_{[0, t] × E} W² ψ dλ < ∞`. -/
theorem HasRandomMeasureIntensity.setIntegral_compensatedL2Process_eq {s t : ℝ≥0} (hst : s ≤ t)
    (hW : Measurable[ℱ.predictable.prod inferInstance] W)
    (hW2 : MemLp ({y | y.1.1 ≤ t}.indicator W) 2 (compensatorMeasure P ν ψ)) {F : Set Ω}
    (hF : MeasurableSet[ℱ s] F) :
    ∫ ω in F, compensatedL2Process P ξ ν ψ W t ω ∂P =
      ∫ ω in F, compensatedL2Process P ξ ν ψ W s ω ∂P := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  set μψ := compensatorMeasure P ν ψ
  set M := compensatedIntegral ξ ν ψ
  set Wt := {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t}.indicator W
  set Ws := {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s}.indicator W
  have hWt := measurable_indicator_le_of_predictable hW t
  have hWs := measurable_indicator_le_of_predictable hW s
  have hWst : Ws = {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s}.indicator Wt := by
    funext y
    by_cases hy : y.1.1 ≤ s
    · simp [Ws, Wt, indicator, hy, hy.trans hst]
    · simp [Ws, Wt, indicator, hy]
  have hWs2 : MemLp Ws 2 μψ := hW2.of_le ((hWs.mono hle le_rfl).aestronglyMeasurable)
    (Eventually.of_forall fun y => by rw [hWst]; exact norm_indicator_le_norm_self _ _)
  set Kt := compensatorTruncation ν ψ Wt
  set Ks := compensatorTruncation ν ψ Ws
  have hKt : ∀ n, Measurable[ℱ.predictable.prod inferInstance] (Kt n) := fun n =>
    measurable_compensatorTruncation h.measurable_intensity hWt n
  have hKs : ∀ n, Measurable[ℱ.predictable.prod inferInstance] (Ks n) := fun n =>
    measurable_compensatorTruncation h.measurable_intensity hWs n
  have hKti : ∀ n, Integrable (Kt n) μψ := fun n =>
    integrable_compensatorTruncation hψ (hWt.mono hle le_rfl) n
  have hKsi : ∀ n, Integrable (Ks n) μψ := fun n =>
    integrable_compensatorTruncation hψ (hWs.mono hle le_rfl) n
  -- the identity for the truncations, from the `L¹` theory
  have hmart : ∀ n, ∫ ω in F, M (Kt n) ω ∂P = ∫ ω in F, M (Ks n) ω ∂P := by
    intro n
    have hct := indicator_le_compensatorTruncation_indicator_le (ν := ν) (ψ := ψ) (W := W)
      (s := t) (t := t) le_rfl n
    have hcs := indicator_le_compensatorTruncation_indicator_le (ν := ν) (ψ := ψ) (W := W) hst n
    have := h.setIntegral_compensatedProcess_eq hξ (hKt n) hst (by
      rw [show {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t}.indicator (Kt n) = Kt n from hct]
      exact hKti n) hF
    unfold compensatedProcess at this
    rwa [show {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t}.indicator (Kt n) = Kt n from hct,
      show {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ s}.indicator (Kt n) = Ks n from hcs] at this
  -- passing to the limit
  have hlim : ∀ {K : ℕ → (ℝ≥0 × Ω) × E → ℝ} {V : (ℝ≥0 × Ω) × E → ℝ},
      (∀ n, Measurable[ℱ.predictable.prod inferInstance] (K n)) →
      (∀ n, Integrable (K n) μψ) → Measurable[ℱ.predictable.prod inferInstance] V →
      MemLp V 2 μψ → K = compensatorTruncation ν ψ V →
      Tendsto (fun n => ∫ ω in F, M (K n) ω ∂P) atTop
        (𝓝 (∫ ω in F, compensatedL2Integral P ξ ν ψ V ω ∂P)) := by
    intro K V hK hKi hV hV2 hKV
    have hδ := h.tendsto_compensatedL2Integral_truncation hξ hs hV hV2
    rw [← hKV] at hδ
    have hMi : ∀ n, Integrable (M (K n)) P := fun n =>
      (h.integrable_compensatedIntegral hξ (hK n) (hKi n)).2.2.1
    exact tendsto_setIntegral_of_L1 _ (Lp.aestronglyMeasurable _)
      (Eventually.of_forall hMi) (tendsto_lintegral_eNorm_sub_of_eLpNorm_two
        (fun n => (hMi n).1.sub (Lp.aestronglyMeasurable _)) hδ) F
  have ht := hlim hKt hKti hWt hW2 rfl
  have hs' := hlim hKs hKsi hWs hWs2 rfl
  exact tendsto_nhds_unique ht (hs'.congr fun n => (hmart n).symm)

/-- The `L²` process at time `t` is a.s. equal to an `𝓕_t`-measurable random variable: it is
an `L²` limit of such variables (`isClosed_aestronglyMeasurable`). -/
theorem HasRandomMeasureIntensity.aestronglyMeasurable_compensatedL2Process {t : ℝ≥0}
    (hW : Measurable[ℱ.predictable.prod inferInstance] W)
    (hW2 : MemLp ({y | y.1.1 ≤ t}.indicator W) 2 (compensatorMeasure P ν ψ)) :
    AEStronglyMeasurable[ℱ t] (⇑(compensatedL2Process P ξ ν ψ W t)) P := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψ := h.measurable_intensity.mono hle le_rfl
  set Wt := {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t}.indicator W
  have hWt := measurable_indicator_le_of_predictable hW t
  set Kt := compensatorTruncation ν ψ Wt
  have hKt : ∀ n, Measurable[ℱ.predictable.prod inferInstance] (Kt n) := fun n =>
    measurable_compensatorTruncation h.measurable_intensity hWt n
  have hKti : ∀ n, Integrable (Kt n) (compensatorMeasure P ν ψ) := fun n =>
    integrable_compensatorTruncation hψ (hWt.mono hle le_rfl) n
  have hmem : ∀ n, MemLp (compensatedIntegral ξ ν ψ (Kt n)) 2 P := fun n => by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      h.eLpNorm_compensatedIntegral hξ hs (hKt n) (hKti n)
        (memLp_compensatorTruncation hW2 ((hKt n).mono hle le_rfl))]
    exact (memLp_compensatorTruncation hW2 ((hKt n).mono hle le_rfl)).eLpNorm_lt_top
  have hδ := h.tendsto_compensatedL2Integral_truncation hξ hs hWt hW2
  have hu : Tendsto (fun n => (hmem n).toLp _) atTop (𝓝 (compensatedL2Process P ξ ν ψ W t)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (hδ.congr fun n =>
      (eLpNorm_congr_ae (((hmem n).coeFn_toLp).sub EventuallyEq.rfl)).symm)
  refine (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) (ℱ.le t)).mem_of_tendsto hu
    (Eventually.of_forall fun n => ?_)
  have hct : {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ t}.indicator (Kt n) = Kt n :=
    indicator_le_compensatorTruncation_indicator_le (ν := ν) (ψ := ψ) (W := W) le_rfl n
  have hm := h.aestronglyMeasurable_compensatedProcess hξ (hKt n) (t := t)
    (by rw [hct]; exact hKti n)
  unfold compensatedProcess at hm
  rw [hct] at hm
  exact hm.congr (hmem n).coeFn_toLp.symm

/-- **The `L²` process is a square-integrable martingale** (Jacod 1979, Definition 3.63 and
Proposition 3.66, for an absolutely continuous compensator and a time-simple `ξ`): if
`E ∫_{[0, t] × E} W² ψ dλ < ∞` for every `t`, then `M_t = ∫_{[0, t] × E} W d(ξ - ψλ)` in `L²(P)`
has the `𝓕`-adapted version `t ↦ E[M_t | 𝓕_t]`, which is a martingale. -/
theorem HasRandomMeasureIntensity.martingale_compensatedL2Process
    (hW : Measurable[ℱ.predictable.prod inferInstance] W)
    (hW2 : ∀ t, MemLp ({y | y.1.1 ≤ t}.indicator W) 2 (compensatorMeasure P ν ψ)) :
    Martingale (fun t => P[⇑(compensatedL2Process P ξ ν ψ W t) | ℱ t]) ℱ P ∧
      ∀ t, P[⇑(compensatedL2Process P ξ ν ψ W t) | ℱ t] =ᵐ[P] compensatedL2Process P ξ ν ψ W t := by
  have hint : ∀ u, Integrable (⇑(compensatedL2Process P ξ ν ψ W u)) P := fun u =>
    (Lp.memLp _).integrable one_le_two
  have hv : ∀ t, P[⇑(compensatedL2Process P ξ ν ψ W t) | ℱ t] =ᵐ[P]
      compensatedL2Process P ξ ν ψ W t := fun t =>
    condExp_of_aestronglyMeasurable' (ℱ.le t)
      (h.aestronglyMeasurable_compensatedL2Process hξ hs hW (hW2 t)) (hint t)
  refine ⟨⟨fun t => stronglyMeasurable_condExp, fun {s t} hst => ?_⟩, hv⟩
  refine (condExp_condExp_of_le (ℱ.mono hst) (ℱ.le t)).trans ?_
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (ℱ.le s)
    (fun _ _ _ => integrable_condExp.integrableOn) (fun _ _ _ => integrable_condExp.integrableOn)
    (fun F hF _ => ?_) stronglyMeasurable_condExp.aestronglyMeasurable
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp (ℱ.le s) (hint t) hF, setIntegral_condExp (ℱ.le s) (hint s) hF]
  exact h.setIntegral_compensatedL2Process_eq hξ hs hst hW (hW2 t) hF

end IntegralL2

/-! ### Time-simple measures and the Poisson case -/

section Poisson

open TauCeti.Probability

/-- **An integer-valued σ-finite measure with at most one point at each time is time-simple**
(marks in a standard Borel space). -/
theorem isTimeSimple_of_isIntegerValued [StandardBorelSpace E] {ρ : Measure (ℝ≥0 × E)}
    [SigmaFinite ρ] (hint : ρ.IsIntegerValued) (h1 : ∀ s, ρ ({s} ×ˢ univ) ≤ 1) :
    IsTimeSimple ρ := by
  classical
  refine ⟨inferInstance, ?_⟩
  obtain ⟨x, hx⟩ := hint.exists_eq_sum_dirac
  set S := ⋃ n, {a : ℝ≥0 × E | x n = some a}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun n => Set.Subsingleton.measurableSet (by
    intro a ha b hb
    exact Option.some_injective _ ((show x n = some a from ha).symm.trans hb))
  have hSc : ρ Sᶜ = 0 := by
    rw [hx, Measure.sum_apply _ hS.compl]
    refine tsum_eq_zero_iff.2 fun n => ?_
    rcases hxn : x n with _ | a
    · simp
    · have : a ∈ S := mem_iUnion.2 ⟨n, hxn⟩
      simp [Measure.dirac_apply' _ hS.compl, this]
  refine (measure_eq_zero_iff_ae_notMem.1 hSc).mono fun a ha => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 ha)
  set D := ({a.1} : Set ℝ≥0) ×ˢ (univ : Set E)
  have hD : MeasurableSet D := (measurableSet_singleton _).prod MeasurableSet.univ
  have haD : a ∈ D := ⟨rfl, mem_univ _⟩
  have hterm : ∀ m, m ≠ n → ((x m).elim 0 Measure.dirac : Measure (ℝ≥0 × E)) D = 0 := by
    intro m hm
    have hsum : ∑' k, ((x k).elim 0 Measure.dirac : Measure (ℝ≥0 × E)) D ≤ 1 := by
      rw [← Measure.sum_apply _ hD, ← hx]
      exact h1 a.1
    have hn1 : ((x n).elim 0 Measure.dirac : Measure (ℝ≥0 × E)) D = 1 := by
      rw [show x n = some a from hn]
      simp [Measure.dirac_apply' _ hD, haD]
    have hpair := sum_le_tsum (f := fun k => ((x k).elim 0 Measure.dirac : Measure (ℝ≥0 × E)) D)
      ({n, m} : Finset ℕ)
    rw [Finset.sum_pair hm.symm, hn1] at hpair
    have h2 : 1 + ((x m).elim 0 Measure.dirac : Measure (ℝ≥0 × E)) D ≤ 1 + 0 := by
      rw [add_zero]
      exact hpair.trans hsum
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h2)
  ext B hB
  rw [Measure.restrict_apply hB, hx, Measure.sum_apply _ (hB.inter hD),
    tsum_eq_single n fun m hm => measure_mono_null inter_subset_right (hterm m hm),
    show x n = some a from hn]
  simp only [Option.elim_some]
  rw [Measure.dirac_apply' _ (hB.inter hD), Measure.dirac_apply' _ hB]
  by_cases haB : a ∈ B
  · rw [indicator_of_mem (show a ∈ B ∩ D from ⟨haB, haD⟩), indicator_of_mem haB]
  · rw [indicator_of_notMem (fun (h : a ∈ B ∩ D) => haB h.1), indicator_of_notMem haB]

variable {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

/-- **A Poisson random measure of intensity `ds ν(dz)` has a.s. at most one point at each time**,
`ν` σ-finite (infinite activity allowed): the time projection of `N` on `ℝ≥0 × Aₙ` is a Poisson
random measure of intensity `ν(Aₙ) ds`, which is simple (Tau Ceti). -/
theorem IsPoissonRandomMeasure.ae_measure_singleton_prod_le_one [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) :
    ∀ᵐ ω ∂P, ∀ s, N ω ({s} ×ˢ univ) ≤ 1 := by
  set A := spanningSets ν
  have hpiece : ∀ n, ∀ᵐ ω ∂P, ∀ s, N ω ({s} ×ˢ A n) ≤ 1 := by
    intro n
    have hA : MeasurableSet ((univ : Set ℝ≥0) ×ˢ A n) :=
      MeasurableSet.univ.prod (measurableSet_spanningSets ν n)
    have hM := (h.restrict hA).map (measurable_fst (α := ℝ≥0) (β := E))
    have hΛ : ((nnvolume.prod ν).restrict (univ ×ˢ A n)).map Prod.fst =
        (((ν (A n)).toNNReal : ℝ≥0) : ℝ≥0∞) • nnvolume := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.map_fst_prod,
        Measure.restrict_apply_univ, ENNReal.coe_toNNReal (measure_spanningSets_lt_top ν n).ne]
    rw [hΛ] at hM
    filter_upwards [hM.ae_forall_singleton_le_one_smul_nnvolume] with ω hω s
    have := hω s
    rwa [Measure.map_apply measurable_fst (measurableSet_singleton s),
      Measure.restrict_apply (measurable_fst (measurableSet_singleton s)),
      show Prod.fst ⁻¹' ({s} : Set ℝ≥0) ∩ univ ×ˢ A n = {s} ×ˢ A n by ext; simp] at this
  filter_upwards [ae_all_iff.2 hpiece] with ω hω s
  have hU : {s} ×ˢ (univ : Set E) = ⋃ n, {s} ×ˢ A n := by
    rw [← prod_iUnion, iUnion_spanningSets]
  rw [hU, Monotone.measure_iUnion fun i j hij => prod_mono subset_rfl
    (monotone_spanningSets ν hij)]
  exact iSup_le fun n => hω n s

/-- **A Poisson random measure of intensity `ds ν(dz)` is a.s. time-simple** (`ν` σ-finite,
marks in a standard Borel space). -/
theorem IsPoissonRandomMeasure.ae_isTimeSimple [SigmaFinite ν] [StandardBorelSpace E]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) : ∀ᵐ ω ∂P, IsTimeSimple (N ω) := by
  filter_upwards [h.ae_sigmaFinite, h.ae_isIntegerValued,
    IsPoissonRandomMeasure.ae_measure_singleton_prod_le_one h] with ω h1 h2 h3
  exact isTimeSimple_of_isIntegerValued h2 h3

/-- **A Poisson random measure is an adapted random measure** for every filtration to which its
restrictions are adapted, in particular for its natural filtration. -/
theorem IsPoissonRandomMeasure.isAdaptedRandomMeasure [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {𝓖 : Filtration ℝ≥0 mΩ}
    (hadapt : ∀ t, Measurable[𝓖 t] fun ω => (N ω).restrict (Iic t ×ˢ univ)) :
    IsAdaptedRandomMeasure P 𝓖 N where
  measurable_restrict := hadapt
  exists_cover := ⟨spanningSets ν, measurableSet_spanningSets ν, iUnion_spanningSets ν,
    fun t n => (h.ae_lt_top (measurableSet_Iic.prod (measurableSet_spanningSets ν n)) (by
      rw [Measure.prod_prod, nnvolume_Iic]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_spanningSets_lt_top ν n))).mono
      fun _ hω => hω.ne⟩

/-- The restrictions of `N` are adapted to its natural filtration. -/
theorem IsPoissonRandomMeasure.measurable_restrict_poissonFiltration
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (t : ℝ≥0) :
    Measurable[poissonFiltration N h.measurable t] fun ω => (N ω).restrict (Iic t ×ˢ univ) :=
  comap_measurable _

/-- **The Itô isometry for the compensated Poisson random measure** (`L¹ ∩ L²` integrands): for
a Poisson random measure `N` of intensity `λ = ds ν(dz)` (`ν` σ-finite, infinite activity
allowed, marks standard Borel), a filtration `𝓖` in which `N` has intensity `1` and is adapted,
and a `𝓖`-predictable `W` with `E ∫ |W| dλ < ∞`, `E ∫ W² dλ < ∞`:
`E[(∫ W dN - ∫ W dλ)²] = E ∫ W² dλ`. -/
theorem IsPoissonRandomMeasure.lintegral_sq_compensatedIntegral [SigmaFinite ν]
    [StandardBorelSpace E] (h : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    {𝓖 : Filtration ℝ≥0 mΩ} (h𝓖 : HasRandomMeasureIntensity P 𝓖 N ν 1)
    (hadapt : ∀ t, Measurable[𝓖 t] fun ω => (N ω).restrict (Iic t ×ˢ univ))
    {W : (ℝ≥0 × Ω) × E → ℝ} (hW : Measurable[𝓖.predictable.prod inferInstance] W)
    (hWi : Integrable W ((P.prod (nnvolume.prod ν)).map fun r => ((r.2.1, r.1), r.2.2)))
    (hW2 : MemLp W 2 ((P.prod (nnvolume.prod ν)).map fun r => ((r.2.1, r.1), r.2.2))) :
    ∫⁻ ω, ‖∫ x, W ((x.1, ω), x.2) ∂N ω - ∫ x, W ((x.1, ω), x.2) ∂(nnvolume.prod ν)‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∫⁻ x, ‖W ((x.1, ω), x.2)‖ₑ ^ 2 ∂(nnvolume.prod ν) ∂P := by
  have := h.isProbabilityMeasure
  have hle := predictable_prod_le (E := E) 𝓖
  have hWm : Measurable W := hW.mono hle le_rfl
  rw [← compensatorMeasure_one] at hWi hW2
  have hξ := IsPoissonRandomMeasure.isAdaptedRandomMeasure h hadapt
  have hiso := h𝓖.eLpNorm_compensatedIntegral hξ (IsPoissonRandomMeasure.ae_isTimeSimple h) hW
    hWi hW2
  have hMi := (h𝓖.integrable_compensatedIntegral hξ hW hWi).2.2.1
  have e1 := lintegral_eNorm_sq_eq_eLpNorm_sq hMi.1
  have e2 := lintegral_eNorm_sq_eq_eLpNorm_sq (μ := compensatorMeasure P ν 1)
    hWm.aestronglyMeasurable
  rw [hiso, ← e2, compensatorMeasure_one, lintegral_map (f := fun y => ‖W y‖ₑ ^ 2)
    ((measurable_eNorm.comp hWm).pow_const 2) (by fun_prop),
    lintegral_prod (fun r : Ω × (ℝ≥0 × E) => ‖W ((r.2.1, r.1), r.2.2)‖ₑ ^ 2)
    (((measurable_eNorm.comp hWm).pow_const 2).comp (by fun_prop)).aemeasurable] at e1
  simpa only [compensatedIntegral, intensityMeasure_one] using e1

/-- **The Itô isometry for the compensated Poisson random measure** (`L²` integrands): for
`W ∈ L²(P ⊗ λ)` predictable, the `L²` integral `∫ W d(N - λ)` has
`‖∫ W d(N - λ)‖_{L²(P)} = ‖W‖_{L²(P ⊗ λ)}`; it is the `L²` limit of the `L¹ ∩ L²` integrals
(`HasRandomMeasureIntensity.tendsto_compensatedL2Integral`). -/
theorem IsPoissonRandomMeasure.eLpNorm_compensatedL2Integral [SigmaFinite ν]
    [StandardBorelSpace E] (h : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    {𝓖 : Filtration ℝ≥0 mΩ} (h𝓖 : HasRandomMeasureIntensity P 𝓖 N ν 1)
    (hadapt : ∀ t, Measurable[𝓖 t] fun ω => (N ω).restrict (Iic t ×ˢ univ))
    {W : (ℝ≥0 × Ω) × E → ℝ} (hW : Measurable[𝓖.predictable.prod inferInstance] W)
    (hW2 : MemLp W 2 ((P.prod (nnvolume.prod ν)).map fun r => ((r.2.1, r.1), r.2.2))) :
    eLpNorm (⇑(compensatedL2Integral P N ν 1 W)) 2 P =
      eLpNorm W 2 ((P.prod (nnvolume.prod ν)).map fun r => ((r.2.1, r.1), r.2.2)) := by
  have := h.isProbabilityMeasure
  rw [← compensatorMeasure_one] at hW2 ⊢
  exact h𝓖.eLpNorm_compensatedL2Integral (IsPoissonRandomMeasure.isAdaptedRandomMeasure h hadapt)
    (IsPoissonRandomMeasure.ae_isTimeSimple h) hW hW2

end Poisson

end ProbabilityTheory.MarkedPointProcess
