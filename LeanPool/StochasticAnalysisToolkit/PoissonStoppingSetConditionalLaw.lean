/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonStoppingSetMarkov
public import Mathlib.Probability.HasCondDistrib
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.RandomMeasure.Determination

/-!
# The conditional law of a Poisson process outside a stopping set

Let `N` be a Poisson random measure with σ-finite intensity `Λ`, and `Z` a stopping set on the
integer-valued locally finite measures (`IsStoppingSetOn`). Given the configuration `N|_{Z(N)}`
inside `Z(N)`, the configuration `N|_{Z(N)ᶜ}` outside is a Poisson random measure with intensity
`Λ|_{Z(N)ᶜ}`.

* `IsPoissonRandomMeasure.condExp_stoppingSet`: the statement for conditional probabilities, on a
  countably generated space, with configurations finite on each set of an increasing sequence.
* `IsPoissonRandomMeasure.hasCondDistrib_stoppingSet`: the statement with Mathlib's
  `HasCondDistrib`, on any measurable space and for any class of measures with the stability
  properties used in the proof.

## Sources

The result is known; no novelty is claimed.

* G. Last and I. Molchanov, *Efron type identities for stopping sets and Poisson hulls*,
  arXiv:2608.06038v2, Corollary 2.3. Their Markov property (2.3) conditions on the pair
  `(N|_{Z(N)}, Λ|_{Z(N)})`; they note that for a stopping set it takes the form (2.4), which is the
  one proved here.
* A. Khezeli, *On Stopping Sets and Continuous-Time Decision Trees*, arXiv:2610.22011v2,
  Theorem 1.4 (Spatial Markov Property; numbered 1.1 in v1). Its Theorem 2.4, for marked processes,
  is not treated here.

The papers take a Borel space and an intensity finite on every `B n`. A Borel space is countably
generated, and such an intensity is σ-finite, so `condExp_stoppingSet` covers their setting.

## Proof

The Laplace identity `IsPoissonRandomMeasure.lintegral_restrict_stoppingSet`, for `F` the indicator
of a set of configurations, compares the Laplace functionals of two finite measures on the space of
measures. Tau Ceti's `Measure.map_eq_of_laplaceFunctional_eq` gives their equality. Last–Molchanov
conclude their proof of Theorem 2.2 in the same way. The law outside depends measurably on the
configuration (`PoissonStoppingSet.outerPoissonKernel`), because it is the image of the law
`Π_Λ` under a restriction.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {X : Type*} [MeasurableSpace X]

namespace PoissonStoppingSet

open PoissonMecke

/-! ### Configurations -/

/-- The integer-valued measures on `X` that are finite on every `B n`. For `B` an increasing
sequence of measurable sets with union `X`, these are the locally finite point configurations. -/
def configurations (B : ℕ → Set X) : Set (Measure X) :=
  {μ | μ.IsIntegerValued ∧ ∀ n, μ (B n) < ∞}

theorem zero_mem_configurations (B : ℕ → Set X) : 0 ∈ configurations B :=
  ⟨Measure.isIntegerValued_zero, fun n => by simp⟩

theorem add_dirac_mem_configurations {B : ℕ → Set X} {μ : Measure X} (hμ : μ ∈ configurations B)
    (x : X) : μ + Measure.dirac x ∈ configurations B :=
  ⟨hμ.1.add (Measure.isIntegerValued_dirac x), fun n => by
    rw [add_apply]
    exact ENNReal.add_lt_top.2 ⟨hμ.2 n, measure_lt_top _ _⟩⟩

theorem restrict_mem_configurations {B : ℕ → Set X} {μ : Measure X} (hμ : μ ∈ configurations B)
    (s : Set X) : μ.restrict s ∈ configurations B :=
  ⟨hμ.1.restrict, fun n => (Measure.restrict_apply_le s (B n)).trans_lt (hμ.2 n)⟩

/-- On a countably generated space the set of configurations is measurable. -/
theorem measurableSet_configurations [MeasurableSpace.CountablyGenerated X] {B : ℕ → Set X}
    (hB : ∀ n, MeasurableSet (B n)) (hBU : ⋃ n, B n = univ) :
    MeasurableSet (configurations B) := by
  obtain ⟨S, hcount, hpi, huniv, hgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  have hS : ∀ s ∈ S, MeasurableSet s := fun s hs => by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hs
  have e : configurations B = (⋂ n, {μ : Measure X | μ (B n) < ∞}) ∩
      ⋂ n, ⋂ s ∈ S, {μ : Measure X | μ (s ∩ B n) ∈ range ((↑) : ℕ → ℝ≥0∞)} := by
    ext μ
    simp only [configurations, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hint, hfin⟩
      refine ⟨hfin, fun n s hs => ?_⟩
      obtain ⟨k, hk⟩ := hint.exists_eq_natCast ((hS s hs).inter (hB n))
        ((measure_mono inter_subset_right).trans_lt (hfin n))
      exact ⟨k, hk.symm⟩
    · rintro ⟨hfin, hint⟩
      refine ⟨Measure.isIntegerValued_of_restrict hBU fun n => ?_, hfin⟩
      have key : ∀ s ∈ S, ∃ k : ℕ, μ.restrict (B n) s = k := fun s hs => by
        obtain ⟨k, hk⟩ := hint n s hs
        exact ⟨k, by rw [Measure.restrict_apply (hS s hs), hk]⟩
      exact Measure.isIntegerValued_of_isPiSystem hgen hpi key (key _ huniv)
  rw [e]
  refine (MeasurableSet.iInter fun n =>
    measurableSet_lt (Measure.measurable_coe (hB n)) measurable_const).inter
    (MeasurableSet.iInter fun n => MeasurableSet.biInter hcount fun s hs => ?_)
  exact Measure.measurable_coe ((hS s hs).inter (hB n)) (countable_range _).measurableSet

/-- Restricting a random locally finite configuration to a random set with measurable graph is
measurable. -/
theorem measurable_restrict_of_lt_top {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure X}
    (hN : Measurable N) {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n)) (hBm : Monotone B)
    (hBU : ⋃ n, B n = univ) (hfin : ∀ ω n, N ω (B n) < ∞) {s : Ω → Set X}
    (hs : MeasurableSet {q : Ω × X | q.2 ∈ s q.1}) :
    Measurable fun ω => (N ω).restrict (s ω) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hsA : MeasurableSet {q : Ω × X | q.2 ∈ A ∩ s q.1} := (measurable_snd hA).inter hs
  have e : (fun ω => (N ω).restrict (s ω) A) = fun ω => ⨆ n,
      ∫⁻ y, {q : Ω × X | q.2 ∈ A ∩ s q.1}.indicator 1 (ω, y) ∂finPart ((N ω).restrict (B n)) := by
    funext ω
    have hm : MeasurableSet (A ∩ s ω) := measurable_prodMk_left hsA
    have h1 : ∀ n, ∫⁻ y, {q : Ω × X | q.2 ∈ A ∩ s q.1}.indicator 1 (ω, y)
        ∂finPart ((N ω).restrict (B n)) = N ω (A ∩ s ω ∩ B n) := fun n => by
      rw [finPart_of_lt_top (by rw [Measure.restrict_apply_univ]; exact hfin ω n),
        ← Measure.restrict_apply hm]
      exact lintegral_indicator_one hm
    simp_rw [h1]
    rw [Measure.restrict_apply hA, ← Monotone.measure_iUnion fun i j hij =>
      inter_subset_inter_right _ (hBm hij), ← inter_iUnion, hBU, inter_univ]
  rw [e]
  exact Measurable.iSup fun n => measurable_lintegral_finPart
    ((Measure.measurable_restrict (hB n)).comp hN) (measurable_one.indicator hsA)

/-! ### The Poisson law outside a random set -/

theorem poissonLaw_restrict_apply (Λ : Measure X) [SigmaFinite Λ] {S : Set X}
    (hS : MeasurableSet S) {A : Set (Measure X)} (hA : MeasurableSet A) :
    (Λ.restrict S).poissonLaw A = Λ.poissonLaw {M | (sfPart Λ M).restrict S ∈ A} := by
  have h := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hS' := h.restrict hS
  rw [← hS'.hasLaw_poissonLaw.map_eq, Measure.map_apply hS'.measurable hA]
  refine measure_congr ?_
  filter_upwards [h.ae_disjointed_lt_top] with M hM
  have e := sfPart_eq_self Λ (μ := M) hM
  change M.restrict S ∈ A ↔ (sfPart Λ M).restrict S ∈ A
  rw [e]

/-- The kernel `μ ↦ Π_{Λ|_{(S μ)ᶜ}}`: the law of a Poisson random measure with intensity `Λ`
restricted to the complement of `S μ`, for `S` with a measurable graph. -/
def outerPoissonKernel (Λ : Measure X) [SigmaFinite Λ] {S : Measure X → Set X}
    (hS : MeasurableSet {q : Measure X × X | q.2 ∈ S q.1}) : Kernel (Measure X) (Measure X) where
  toFun μ := (Λ.restrict (S μ)ᶜ).poissonLaw
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [fun μ => poissonLaw_restrict_apply Λ (measurableSet_section hS μ).compl hA]
    exact measurable_measure_prodMk_left (measurable_sfPart_restrict Λ
      (β := Measure X × Measure X) measurable_snd (s := fun q => (S q.1)ᶜ)
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hS.compl) hA)

theorem outerPoissonKernel_apply (Λ : Measure X) [SigmaFinite Λ] {S : Measure X → Set X}
    (hS : MeasurableSet {q : Measure X × X | q.2 ∈ S q.1}) (μ : Measure X) :
    outerPoissonKernel Λ hS μ = (Λ.restrict (S μ)ᶜ).poissonLaw := rfl

instance (Λ : Measure X) [SigmaFinite Λ] {S : Measure X → Set X}
    (hS : MeasurableSet {q : Measure X × X | q.2 ∈ S q.1}) :
    IsMarkovKernel (outerPoissonKernel Λ hS) :=
  ⟨fun μ => by rw [outerPoissonKernel_apply]; infer_instance⟩

end PoissonStoppingSet

open PoissonStoppingSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **The strong Markov property at a stopping set, for conditional laws.** In the setting of
`IsPoissonRandomMeasure.lintegral_restrict_stoppingSet`, let moreover `C` contain `0` and be stable
under restriction to measurable sets. Then the conditional law of `N|_{Z(N)ᶜ}` given `N|_{Z(N)}` is
the law of a Poisson random measure with intensity `Λ|_{Z(N)ᶜ}`, in the sense that the law of the
pair is the composition of the law of `N|_{Z(N)}` with the kernel `μ ↦ Π_{Λ|_{Z(μ)ᶜ}}`. -/
theorem IsPoissonRandomMeasure.hasCondDistrib_stoppingSet [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {C : Set (Measure X)} (hC : MeasurableSet C)
    (hNC : ∀ᵐ ω ∂P, N ω ∈ C) (h0 : 0 ∈ C) (hCadd : ∀ μ ∈ C, ∀ x, μ + Measure.dirac x ∈ C)
    (hCr : ∀ μ ∈ C, ∀ s, MeasurableSet s → μ.restrict s ∈ C) {Z : Measure X → Set X}
    (hZ : IsStoppingSetOn C Z) :
    HasCondDistrib (fun ω => (N ω).restrict (Z (N ω))ᶜ) (fun ω => (N ω).restrict (Z (N ω)))
      (outerPoissonKernel Λ (measurableSet_graph_extend hC hZ)) P := by
  have := h.isProbabilityMeasure
  have hg := measurableSet_graph_extend hC hZ
  have hgN : MeasurableSet {q : Ω × X | q.2 ∈ extend C Z (N q.1)} :=
    (h.measurable.comp measurable_fst).prodMk measurable_snd hg
  have hin : AEMeasurable (fun ω => (N ω).restrict (Z (N ω))) P :=
    (aemeasurable_restrict h hg).congr (hNC.mono fun ω hω => by simp only [extend_of_mem Z hω])
  have hout : AEMeasurable (fun ω => (N ω).restrict (Z (N ω))ᶜ) P := by
    refine ⟨_, PoissonStoppingSet.measurable_sfPart_restrict Λ h.measurable
      (s := fun ω => (extend C Z (N ω))ᶜ) hgN.compl, ?_⟩
    filter_upwards [hNC, h.ae_disjointed_lt_top] with ω hω hω'
    rw [PoissonMecke.sfPart_eq_self Λ hω', extend_of_mem Z hω]
  -- the kernel at the configuration inside `Z`
  have hκ : ∀ᵐ ω ∂P, outerPoissonKernel Λ hg ((N ω).restrict (Z (N ω))) =
      (Λ.restrict (Z (N ω))ᶜ).poissonLaw := by
    filter_upwards [hNC] with ω hω
    rw [outerPoissonKernel_apply, extend_of_mem Z (hCr _ hω _ (hZ.measurableSet hω)),
      hZ.restrict_self h0 hω]
  refine ⟨hin.prodMk hout, Measure.ext_prod fun {s t} hs ht => ?_⟩
  set κ := outerPoissonKernel Λ hg
  set E := (fun ω => (N ω).restrict (Z (N ω))) ⁻¹' s
  have hE : NullMeasurableSet E P := hin.nullMeasurableSet_preimage hs
  have hlaw : (P.restrict E).map (fun ω => (N ω).restrict (Z (N ω))ᶜ) =
      ((((P.map fun ω => (N ω).restrict (Z (N ω))).restrict s).bind κ).map id) := by
    refine Measure.map_eq_of_laplaceFunctional_eq hout.restrict measurable_id.aemeasurable
      fun f hf => ?_
    have he : Measurable fun M : Measure X => (ENNReal.expNeg (∫⁻ x, f x ∂M) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (Measure.measurable_lintegral hf))
    have hL := h.lintegral_restrict_stoppingSet hC hNC hCadd hZ
      (F := s.indicator 1) (measurable_one.indicator hs) hf
    have hi : ∀ u : Ω → ℝ≥0∞, ∫⁻ ω in E, u ω ∂P =
        ∫⁻ ω, s.indicator 1 ((N ω).restrict (Z (N ω))) * u ω ∂P := fun u => by
      rw [← lintegral_indicator₀ hE]
      refine lintegral_congr fun ω => ?_
      by_cases hω : (N ω).restrict (Z (N ω)) ∈ s
      · rw [indicator_of_mem (show ω ∈ E from hω), indicator_of_mem hω, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem (show ω ∉ E from hω), indicator_of_notMem hω, zero_mul]
    rw [Measure.laplaceFunctional_def, Measure.laplaceFunctional_def, hi, hL, ← hi,
      show (∫⁻ M, (ENNReal.expNeg (∫⁻ x, f x ∂id M) : ℝ≥0∞)
          ∂((P.map fun ω => (N ω).restrict (Z (N ω))).restrict s).bind κ) =
        ∫⁻ M, (ENNReal.expNeg (∫⁻ x, f x ∂M) : ℝ≥0∞)
          ∂((P.map fun ω => (N ω).restrict (Z (N ω))).restrict s).bind κ from rfl,
      Measure.lintegral_bind κ.measurable.aemeasurable he.aemeasurable,
      ← lintegral_indicator hs, lintegral_map' (((he.lintegral_kernel).indicator hs).aemeasurable)
        hin, ← lintegral_indicator₀ hE]
    refine lintegral_congr_ae (hκ.mono fun ω hω => ?_)
    by_cases hs' : (N ω).restrict (Z (N ω)) ∈ s
    · rw [indicator_of_mem (show ω ∈ E from hs')]
      simp only [indicator_of_mem hs']
      rw [hω]
      have e := Measure.laplaceFunctional_poissonLaw (Λ.restrict (Z (N ω))ᶜ) hf
      rw [Measure.laplaceFunctional_def] at e
      exact e.symm
    · rw [indicator_of_notMem (show ω ∉ E from hs')]
      simp only [indicator_of_notMem hs']
  have hst := congrArg (fun m : Measure (Measure X) => m t) hlaw
  simp only [Measure.map_id] at hst
  rw [Measure.map_apply_of_aemeasurable hout.restrict ht,
    Measure.restrict_apply₀ ((hout.nullMeasurableSet_preimage ht).mono_ac
      Measure.restrict_le_self.absolutelyContinuous),
    Measure.bind_apply ht κ.measurable.aemeasurable] at hst
  rw [Measure.map_apply_of_aemeasurable (hin.prodMk hout) (hs.prod ht),
    Measure.compProd_apply_prod hs ht, ← hst]
  congr 1
  ext ω
  exact and_comm

/-- **The Markov property of a Poisson process at every stopping set.** Let `X` be countably
generated, `B n` measurable sets increasing to `X`, and `N` a Poisson random measure with σ-finite
intensity `Λ` whose values are integer-valued measures finite on every `B n`. Let `Z` be a stopping
set on these configurations. Then, for every measurable set `A` of measures, almost surely

`P(N|_{Z(N)ᶜ} ∈ A | N|_{Z(N)}) = Π_{Λ|_{Z(N)ᶜ}}(A)`,

where `Π_ν` is the law of a Poisson random measure with intensity `ν`. For `X` a Borel space and `Λ`
finite on every `B n` (hence σ-finite), this is Corollary 2.3 of Last–Molchanov,
arXiv:2608.06038v2, in the form (2.4), and Theorem 1.4 of Khezeli, arXiv:2610.22011v2 (numbered 1.1
in v1). -/
theorem IsPoissonRandomMeasure.condExp_stoppingSet [MeasurableSpace.CountablyGenerated X]
    [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) {B : ℕ → Set X}
    (hB : ∀ n, MeasurableSet (B n)) (hBm : Monotone B) (hBU : ⋃ n, B n = univ)
    (hN : ∀ ω, N ω ∈ configurations B) {Z : Measure X → Set X}
    (hZ : IsStoppingSetOn (configurations B) Z) {A : Set (Measure X)} (hA : MeasurableSet A) :
    P[((fun ω => (N ω).restrict (Z (N ω))ᶜ) ⁻¹' A).indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap (fun ω => (N ω).restrict (Z (N ω))) inferInstance] =ᵐ[P]
    fun ω => (Λ.restrict (Z (N ω))ᶜ).poissonLaw.real A := by
  have := h.isProbabilityMeasure
  have hC := measurableSet_configurations hB hBU
  have hg := measurableSet_graph_extend hC hZ
  have hgN : MeasurableSet {q : Ω × X | q.2 ∈ Z (N q.1)} := by
    have e : {q : Ω × X | q.2 ∈ Z (N q.1)} =
        {q : Ω × X | q.2 ∈ extend (configurations B) Z (N q.1)} := by
      ext q
      simp only [mem_ofPred_eq, extend_of_mem Z (hN q.1)]
    rw [e]
    exact (h.measurable.comp measurable_fst).prodMk measurable_snd hg
  have hin : Measurable fun ω => (N ω).restrict (Z (N ω)) :=
    measurable_restrict_of_lt_top h.measurable hB hBm hBU (fun ω => (hN ω).2) hgN
  have hout : Measurable fun ω => (N ω).restrict (Z (N ω))ᶜ :=
    measurable_restrict_of_lt_top h.measurable hB hBm hBU (fun ω => (hN ω).2)
      (s := fun ω => (Z (N ω))ᶜ) hgN.compl
  have hlaw := h.hasCondDistrib_stoppingSet hC (ae_of_all _ hN) (zero_mem_configurations B)
    (fun μ hμ x => add_dirac_mem_configurations hμ x)
    (fun μ hμ s _ => restrict_mem_configurations hμ s) hZ
  set κ := outerPoissonKernel Λ hg
  have hκ : ∀ ω, κ ((N ω).restrict (Z (N ω))) = (Λ.restrict (Z (N ω))ᶜ).poissonLaw := fun ω => by
    rw [outerPoissonKernel_apply, extend_of_mem Z (restrict_mem_configurations (hN ω) _),
      hZ.restrict_self (zero_mem_configurations B) (hN ω)]
  have hκm : Measurable fun μ => (κ μ).real A := (κ.measurable_coe hA).ennreal_toReal
  simp_rw [← hκ]
  have hint : Integrable (fun ω => (κ ((N ω).restrict (Z (N ω)))).real A) P :=
    Integrable.of_bound (hκm.comp hin).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hin.comap_le
    ((integrable_const (1 : ℝ)).indicator (hout hA)) (fun _ _ _ => hint.integrableOn) ?_ ?_).symm
  · rintro _ ⟨s, hs, rfl⟩ -
    have hprod := congrArg (fun m => m (s ×ˢ A)) hlaw.map_eq
    simp only at hprod
    rw [Measure.map_apply (hin.prodMk hout) (hs.prod hA), Measure.compProd_apply_prod hs hA,
      setLIntegral_map hs (κ.measurable_coe hA) hin] at hprod
    rw [integral_indicator (hout hA), setIntegral_const, smul_eq_mul, mul_one,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => measureReal_nonneg)
        (hκm.comp hin).aestronglyMeasurable, measureReal_restrict_apply (hout hA), Measure.real]
    congr 1
    calc _ = ∫⁻ ω in (fun ω => (N ω).restrict (Z (N ω))) ⁻¹' s,
          κ ((N ω).restrict (Z (N ω))) A ∂P :=
          lintegral_congr fun ω => ofReal_measureReal
      _ = _ := hprod.symm
      _ = _ := by
          congr 1
          ext ω
          exact and_comm
  · exact (hκm.comp (comap_measurable _)).aestronglyMeasurable

end TauCeti.Probability
