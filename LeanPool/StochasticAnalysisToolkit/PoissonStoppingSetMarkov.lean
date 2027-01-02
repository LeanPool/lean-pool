/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MeckeInsertion
public import LeanPool.StochasticAnalysisToolkit.PoissonStoppingSet
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# The strong Markov property of a Poisson random measure at a stopping set

Let `N` be a Poisson random measure with σ-finite intensity `Λ` on a measurable space, and `Z` a
stopping set on a measurable class `C` of measures (`IsStoppingSetOn`), where `C` contains almost
every realisation of `N` and is stable under the insertion of a point. Then

  `E[F(N|_{Z(N)}) exp(-∫_{Z(N)ᶜ} f dN)] = E[F(N|_{Z(N)}) exp(-∫_{Z(N)ᶜ} (1 - e^{-f}) dΛ)]`

for all measurable `F, f ≥ 0` (`IsPoissonRandomMeasure.lintegral_restrict_stoppingSet`). The right
side contains the Laplace functional at `f` of a Poisson random measure of intensity `Λ|_{Z(N)ᶜ}`:
this is the Laplace form of the statement that, given the configuration inside `Z(N)`, the
configuration outside is Poisson with intensity `Λ|_{Z(N)ᶜ}`. The statement for conditional laws is
deduced in `LeanPool.StochasticAnalysisToolkit.PoissonStoppingSetConditionalLaw`.

## Sources

The result is known; no novelty is claimed.

* G. Last and I. Molchanov, *Efron type identities for stopping sets and Poisson hulls*,
  arXiv:2608.06038v2, Corollary 2.3 with (2.4): every stopping set has the Markov property.
* A. Khezeli, *On Stopping Sets and Continuous-Time Decision Trees*, arXiv:2610.22011v2,
  Theorem 1.4 (Spatial Markov Property; numbered 1.1 in v1): the same result, with another proof.
* G. Last, G. Peccati and D. Yogeshwaran, *Phase transitions and noise sensitivity on the Poisson
  space via stopping sets and decision trees*, arXiv:2101.07180v3, Theorem A.3 (on the event that
  `Z(N)` has finitely many points) and Theorem A.6 (increasing limits of stopping sets with almost
  surely finitely many points).

The papers take a Borel space, a locally finite intensity, and for `C` the integer-valued locally
finite measures. Here the space is any measurable space, `Λ` is σ-finite and may have atoms, and
`C` may be another class, for example that of all measures.

## Proof

Last–Molchanov and Khezeli use the multivariate Mecke equation. Here the points outside `Z` are
counted, in a set `B` with `Λ(B) < ∞`, with the univariate equation only. By (A.1), inserting a
point off `Z(μ)` does not change `Z(μ)` (`IsStoppingSetOn.add_dirac_eq`), hence changes neither
`W = B ∩ Z(μ)ᶜ` nor `μ|_{Z(μ)}`, and `MeckeInsertion.lintegral_mul_exp_eq` applies. That `N(W)` is
almost surely an integer, for the random set `W`, is read on a realisation of the law of `N` whose
values are all integer-valued (`IsPoissonRandomMeasure.ae_mem_of_isIntegerValued`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {X : Type*} [MeasurableSpace X]

/-! ### A realisation with integer-valued configurations -/

namespace PoissonStoppingSetMarkov

/-- The configuration `∑_{i < n} δ_{x i}` of a sample `(n, x)`. -/
def sample (p : ℕ × (ℕ → X)) : Measure X := ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)

theorem measurable_sample : Measurable (sample (X := X)) := by
  refine measurable_from_prod_countable_right fun n => ?_
  change Measurable fun x : ℕ → X => ∑ i ∈ Finset.range n, Measure.dirac (x i)
  exact Finset.measurable_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)

theorem isIntegerValued_sample (p : ℕ × (ℕ → X)) : (sample p).IsIntegerValued := by
  unfold sample
  induction Finset.range p.1 using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Measure.isIntegerValued_dirac _).add ih

theorem exists_map_sample_eq [Nonempty X] (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ Q : Measure (ℕ × (ℕ → X)), IsProbabilityMeasure Q ∧ Q.map sample = μ.finitePoissonLawOf := by
  by_cases h0 : μ = 0
  · refine ⟨Measure.dirac (0, fun _ => Classical.arbitrary X), inferInstance, ?_⟩
    rw [Measure.map_dirac' measurable_sample, h0, Measure.finitePoissonLawOf_zero]
    simp [sample]
  · have : NeZero μ := ⟨h0⟩
    refine ⟨(poissonMeasure (μ univ).toNNReal).prod
      (Measure.infinitePi fun _ : ℕ => (μ univ)⁻¹ • μ), inferInstance, ?_⟩
    rw [Measure.finitePoissonLawOf_def, finitePoissonLaw_eq_map_prod_infinitePi]
    rfl

end PoissonStoppingSetMarkov

open PoissonStoppingSetMarkov in
/-- A Poisson random measure with σ-finite intensity lies almost surely in every **measurable** set
of configurations that contains the integer-valued ones. No assumption on the space is needed
(with a countably generated one, `N` itself is almost surely integer-valued). -/
theorem IsPoissonRandomMeasure.ae_mem_of_isIntegerValued {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {E : Set (Measure X)} (hE : MeasurableSet E)
    (hsub : ∀ μ : Measure X, μ.IsIntegerValued → μ ∈ E) : ∀ᵐ ω ∂P, N ω ∈ E := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    refine ae_of_all _ fun ω => hsub _ ?_
    rw [Measure.eq_zero_of_isEmpty (N ω)]
    exact Measure.isIntegerValued_zero
  | inr hX =>
    choose Q hQp hQ using fun n => exists_map_sample_eq (Λ.poissonPiece n)
    have hlaw : P.map N = (Measure.infinitePi Q).map
        fun p => Measure.sum fun n => sample (p n) := by
      rw [h.hasLaw_poissonLaw.map_eq, Measure.poissonLaw_def]
      simp_rw [← hQ]
      rw [← Measure.infinitePi_map_pi Q fun _ => measurable_sample,
        Measure.map_map Measure.measurable_sum]
      · rfl
      · exact measurable_pi_iff.2 fun n => measurable_sample.comp (measurable_pi_apply n)
    have hM : Measurable fun p : ℕ → ℕ × (ℕ → X) => Measure.sum fun n => sample (p n) :=
      Measure.measurable_sum.comp
        (measurable_pi_iff.2 fun n => measurable_sample.comp (measurable_pi_apply n))
    refine (ae_map_iff h.measurable.aemeasurable hE).1 ?_
    rw [hlaw]
    exact (ae_map_iff hM.aemeasurable hE).2 (ae_of_all _ fun p =>
      hsub _ (Measure.IsIntegerValued.sum fun n => isIntegerValued_sample (p n)))

namespace PoissonStoppingSetMarkov

theorem isIntegerValued_sfPart (Λ : Measure X) [SigmaFinite Λ] {μ : Measure X}
    (hμ : μ.IsIntegerValued) : (PoissonMecke.sfPart Λ μ).IsIntegerValued := by
  classical
  refine Measure.IsIntegerValued.sum fun n => ?_
  unfold PoissonMecke.finPart
  split_ifs
  · exact hμ.restrict
  · exact Measure.isIntegerValued_zero

/-! ### The exponential -/

theorem expSeries_eq (a : ℝ≥0) :
    MeckeInsertion.expSeries a = ENNReal.ofReal (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (NormedSpace.expSeries_div_summable (a : ℝ))]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow a.coe_nonneg,
    ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, ENNReal.div_eq_inv_mul]

theorem expSeries_eq_expNeg_mul {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    MeckeInsertion.expSeries a =
      (ENNReal.expNeg b : ℝ≥0∞) * MeckeInsertion.expSeries (a + b) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  rw [← ENNReal.coe_add, expSeries_eq, expSeries_eq, ENNReal.expNeg_coe]
  change _ = ENNReal.ofReal _ * _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  push_cast
  ring

end PoissonStoppingSetMarkov

/-! ### The strong Markov property -/

open PoissonMecke PoissonStoppingSet PoissonStoppingSetMarkov in
/-- The Laplace identity at a random region `Z` with measurable graph that the insertion of a point
off itself does not change, on a class `C` of measures that contains almost every `N ω` and is
stable under the insertion of a point. -/
private theorem lintegral_restrict_of_insertion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) {C : Set (Measure X)}
    (hNC : ∀ᵐ ω ∂P, N ω ∈ C) (hCadd : ∀ μ ∈ C, ∀ x, μ + Measure.dirac x ∈ C)
    {Z : Measure X → Set X} (hZ : MeasurableSet {q : Measure X × X | q.2 ∈ Z q.1})
    (hmem : ∀ μ ∈ C, ∀ x, x ∈ Z (μ + Measure.dirac x) ↔ x ∈ Z μ)
    (heq : ∀ μ ∈ C, ∀ x ∉ Z μ, Z (μ + Measure.dirac x) = Z μ)
    {F : Measure X → ℝ≥0∞} (hF : Measurable F) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, F ((N ω).restrict (Z (N ω))) * outerW Z f (N ω) ∂P =
      ∫⁻ ω, F ((N ω).restrict (Z (N ω))) * poissonW Λ Z f (N ω) ∂P := by
  have hZm : ∀ μ, MeasurableSet (Z μ) := fun μ => measurable_prodMk_left hZ
  have := h.isProbabilityMeasure
  refine lintegral_restrict_eq_of_forall_spanningSets h hZ (fun m g hg G hG => ?_) hF hf
  set B := spanningSets Λ m
  have hB : MeasurableSet B := measurableSet_spanningSets Λ m
  set good : Set (Measure X) := {μ | μ ∈ C ∧ ∀ n, μ (disjointed (spanningSets Λ) n) < ∞}
  have hgood : ∀ᵐ ω ∂P, N ω ∈ good := by
    filter_upwards [hNC, h.ae_disjointed_lt_top] with ω h1 h2 using ⟨h1, h2⟩
  have hadd : ∀ μ ∈ good, ∀ x, μ + Measure.dirac x ∈ good := fun μ hμ x =>
    ⟨hCadd μ hμ.1 x, fun n => by
      rw [add_apply]
      exact ENNReal.add_lt_top.2 ⟨hμ.2 n, measure_lt_top _ _⟩⟩
  have hsf : ∀ μ ∈ good, sfPart Λ μ = μ := fun μ hμ => sfPart_eq_self Λ hμ.2
  set W : Measure X → Set X := fun μ => B ∩ (Z μ)ᶜ
  have hWm : ∀ μ, MeasurableSet (W μ) := fun μ => hB.inter (hZm μ).compl
  have hWg : MeasurableSet {q : Measure X × X | q.2 ∈ W q.1} :=
    (measurable_snd hB).inter hZ.compl
  set c : Measure X → ℝ≥0∞ := fun μ => sfPart Λ μ (W μ)
  have hc : Measurable c := measurable_sfPart_apply Λ measurable_id hWg
  have hW : MeckeInsertion.IsInsertionRegion good W c :=
    { measurableSet_graph := measurable_swap hWg
      add_mem := hadd
      mem_iff := fun μ hμ x => and_congr_right fun _ => not_congr (hmem μ hμ.1 x)
      eq_of_mem := fun μ hμ x hx => by simp only [W, heq μ hμ.1 x hx.2]
      measurable_count := hc
      count_eq := fun μ hμ => by simp only [c, hsf μ hμ] }
  have hexp : Measurable fun a : ℝ≥0∞ => (ENNReal.expNeg a : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg
  -- the number of points of `N` in `W` is almost surely an integer
  have hcount : ∀ᵐ ω ∂P, ∃ k : ℕ, c (N ω) = k := by
    have hE : MeasurableSet {μ | c μ ∈ insert ∞ (range ((↑) : ℕ → ℝ≥0∞))} :=
      hc ((countable_range _).insert _).measurableSet
    have hsub : ∀ μ : Measure X, μ.IsIntegerValued →
        μ ∈ {μ | c μ ∈ insert ∞ (range ((↑) : ℕ → ℝ≥0∞))} := fun μ hμ => by
      rcases Measure.isIntegerValued_iff.1 (isIntegerValued_sfPart Λ hμ) _ (hWm μ) with
        ⟨k, hk⟩ | hk
      · exact Or.inr ⟨k, hk.symm⟩
      · exact Or.inl hk
    filter_upwards [hgood, h.ae_lt_top hB (measure_spanningSets_lt_top Λ m),
      h.ae_mem_of_isIntegerValued hE hsub] with ω hω hfin hmem
    rcases hmem with htop | ⟨k, hk⟩
    · have hle : c (N ω) ≤ N ω B := by
        simp only [c, hsf _ hω]
        exact measure_mono inter_subset_left
      exact absurd htop (hle.trans_lt hfin).ne
    · exact ⟨k, hk.symm⟩
  have key := MeckeInsertion.lintegral_mul_exp_eq (P := P) (N := N) (Λ := Λ)
    (e := fun a => (ENNReal.expNeg a : ℝ≥0∞)) (f := g)
    (R := fun μ => ∫⁻ y, (W μ).indicator g y ∂sfPart Λ μ)
    (G := fun μ => G ((sfPart Λ μ).restrict (Z μ)))
    h.measurable (fun _ hg => h.lintegral_mecke hg) hW hgood hcount
    (fun μ => ne_top_of_le_ne_top (measure_spanningSets_lt_top Λ m).ne
      (measure_mono inter_subset_left))
    hexp (by simp) (fun a b => by simp)
    (fun a => ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _))
    (fun a b ha hb => expSeries_eq_expNeg_mul ha hb) hg
    (measurable_lintegral_sfPart Λ measurable_id (G := fun μ y => (W μ).indicator g y)
      ((hg.comp measurable_snd).indicator hWg))
    (fun μ hμ => by simp only [hsf μ hμ, lintegral_indicator (hWm μ)])
    (hG.comp (measurable_sfPart_restrict Λ measurable_id hZ))
    (fun μ hμ x hx => by
      simp only [hsf μ hμ, hsf _ (hadd μ hμ x), heq μ hμ.1 x hx.2,
        restrict_add_dirac_of_notMem (hZm μ) hx.2])
  calc _ = ∫⁻ ω, G ((sfPart Λ (N ω)).restrict (Z (N ω))) *
        (ENNReal.expNeg (∫⁻ y, (W (N ω)).indicator g y ∂sfPart Λ (N ω)) : ℝ≥0∞) ∂P := by
        refine lintegral_congr_ae (hgood.mono fun ω hω => ?_)
        simp only [outerW, hsf _ hω, lintegral_indicator (hWm _), W,
          setLIntegral_compl_indicator _ _ hB]
    _ = _ := key
    _ = _ := by
        refine lintegral_congr_ae (hgood.mono fun ω hω => ?_)
        simp only [poissonW, hsf _ hω, W, one_sub_expNeg_indicator,
          setLIntegral_compl_indicator _ _ hB]

open PoissonStoppingSet in
/-- **The strong Markov property at a stopping set, in Laplace form.** Let `N` be a Poisson random
measure with σ-finite intensity `Λ` on a measurable space. Let `C` be a measurable class of measures
that contains almost every `N ω` and is stable under the insertion of a point, and `Z` a stopping
set on `C`. Then, for all measurable `F, f ≥ 0`,

`E[F(N|_{Z(N)}) exp(-∫_{Z(N)ᶜ} f dN)] = E[F(N|_{Z(N)}) exp(-∫_{Z(N)ᶜ} (1 - e^{-f}) dΛ)]`.

`N(Z(N))` may be infinite and `Λ` may have atoms. -/
theorem IsPoissonRandomMeasure.lintegral_restrict_stoppingSet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) {C : Set (Measure X)}
    (hC : MeasurableSet C) (hNC : ∀ᵐ ω ∂P, N ω ∈ C)
    (hCadd : ∀ μ ∈ C, ∀ x, μ + Measure.dirac x ∈ C) {Z : Measure X → Set X}
    (hZ : IsStoppingSetOn C Z) {F : Measure X → ℝ≥0∞} (hF : Measurable F)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, F ((N ω).restrict (Z (N ω))) *
      (ENNReal.expNeg (∫⁻ x in (Z (N ω))ᶜ, f x ∂N ω) : ℝ≥0∞) ∂P =
    ∫⁻ ω, F ((N ω).restrict (Z (N ω))) *
      (ENNReal.expNeg (∫⁻ x in (Z (N ω))ᶜ, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) ∂P := by
  have key := lintegral_restrict_of_insertion h hNC hCadd (measurableSet_graph_extend hC hZ)
    (fun μ hμ x => by
      rw [extend_of_mem Z hμ, extend_of_mem Z (hCadd μ hμ x)]
      exact hZ.mem_add_dirac_iff hμ (hCadd μ hμ x))
    (fun μ hμ x hx => by
      rw [extend_of_mem Z hμ] at hx ⊢
      rw [extend_of_mem Z (hCadd μ hμ x)]
      exact hZ.add_dirac_eq hμ (hCadd μ hμ x) hx) hF hf
  calc _ = _ := lintegral_congr_ae (hNC.mono fun ω hω => by
        simp only [outerW, extend_of_mem Z hω])
    _ = _ := key
    _ = _ := lintegral_congr_ae (hNC.mono fun ω hω => by
        simp only [poissonW, extend_of_mem Z hω])

end TauCeti.Probability
