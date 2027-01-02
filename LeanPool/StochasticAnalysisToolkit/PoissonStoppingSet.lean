/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonMultivariateMecke

/-!
# Stopping sets of a configuration, and the reduction to finite intensity

A **stopping set** (`IsGraphStoppingSet`) is a map `Z` from measures on `X` to subsets of `X` with a
measurable graph, such that changing the configuration outside `Z μ` leaves `Z μ` unchanged. The
file gives the definition and the measure-theoretic steps used in
`LeanPool.StochasticAnalysisToolkit.PoissonStoppingSetMarkov`:

* measurability of `μ ↦ μ|_{Z μ}` through the locally finite part `PoissonMecke.sfPart`;
* `PoissonStoppingSet.lintegral_restrict_eq_of_forall_spanningSets`: the Laplace identity at a
  stopping set for functions that vanish off a set of finite intensity gives it for every
  measurable function.

## Sources

* G. Last, G. Peccati and D. Yogeshwaran, *Phase transitions and noise sensitivity on the Poisson
  space via stopping sets and decision trees*, arXiv:2101.07180v3, Appendix A: the definition
  through (A.1), and (A.2).
* G. Last and I. Molchanov, *Efron type identities for stopping sets and Poisson hulls*,
  arXiv:2608.06038v2, (2.1), and A. Khezeli, *On Stopping Sets and Continuous-Time Decision Trees*,
  arXiv:2610.22011v2, Definition 2.1, have the same notion.

In these papers `Z` is defined on the integer-valued locally finite measures of a Borel space.
Here `X` is any measurable space, `Z` is defined on all measures on `X`, and both the measurability
of the graph and (A.1) are asked on all of them. On the configurations of the papers this is a
stronger requirement on `Z`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter Topology MeasurableSpace
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {X : Type*} [MeasurableSpace X]

/-- **A stopping set**, after Last–Peccati–Yogeshwaran, arXiv:2101.07180v3, Appendix A, (A.1): a map
`Z` from measures on `X` to subsets of `X` with a measurable graph, such that replacing the
configuration outside `Z μ` by any other leaves `Z μ` unchanged. The paper asks this for
integer-valued locally finite `μ` and `ψ` only; here it is asked for all measures. -/
structure IsGraphStoppingSet (Z : Measure X → Set X) : Prop where
  measurableSet_graph : MeasurableSet {p : X × Measure X | p.1 ∈ Z p.2}
  eq_restrict_add_restrict_compl :
    ∀ μ ψ : Measure X, Z (μ.restrict (Z μ) + ψ.restrict (Z μ)ᶜ) = Z μ

namespace IsGraphStoppingSet

variable {Z : Measure X → Set X}

theorem measurableSet (hZ : IsGraphStoppingSet Z) (μ : Measure X) : MeasurableSet (Z μ) :=
  measurable_prodMk_right hZ.measurableSet_graph

/-- Equation (A.2) of Last–Peccati–Yogeshwaran, arXiv:2101.07180v3: a stopping set is determined
by the configuration inside it. -/
theorem restrict_self (hZ : IsGraphStoppingSet Z) (μ : Measure X) :
    Z (μ.restrict (Z μ)) = Z μ := by
  simpa using hZ.eq_restrict_add_restrict_compl μ 0

end IsGraphStoppingSet

namespace PoissonStoppingSet

open PoissonMecke

/-! ### Measurability through the locally finite part -/

section Measurability

variable (Λ : Measure X) [SigmaFinite Λ]

/-- The mass that the locally finite part of a measurably parametrised measure gives to a
measurably parametrised set is measurable. -/
theorem measurable_sfPart_apply {β : Type*} [MeasurableSpace β] {f : β → Measure X}
    (hf : Measurable f) {s : β → Set X} (hs : MeasurableSet {q : β × X | q.2 ∈ s q.1}) :
    Measurable fun b => sfPart Λ (f b) (s b) := by
  have e : (fun b => sfPart Λ (f b) (s b)) =
      fun b => ∫⁻ y, {q : β × X | q.2 ∈ s q.1}.indicator 1 (b, y) ∂sfPart Λ (f b) := by
    funext b
    exact (lintegral_indicator_one (measurable_prodMk_left hs)).symm
  rw [e]
  exact measurable_lintegral_sfPart Λ hf (measurable_one.indicator hs)

variable {Λ} {Z : Measure X → Set X}

theorem _root_.TauCeti.Probability.IsGraphStoppingSet.measurableSet_graph_swap
    (hZ : IsGraphStoppingSet Z) : MeasurableSet {q : Measure X × X | q.2 ∈ Z q.1} :=
  measurable_swap hZ.measurableSet_graph

/-- The configuration restricted to the stopping set, read through the locally finite part. -/
theorem measurable_sfPart_restrict (hZ : IsGraphStoppingSet Z) :
    Measurable fun μ => (sfPart Λ μ).restrict (Z μ) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [Measure.restrict_apply hB]
  exact measurable_sfPart_apply Λ measurable_id (s := fun μ => B ∩ Z μ)
    ((measurable_snd hB).inter hZ.measurableSet_graph_swap)

end Measurability

/-! ### The two weights and their measurability -/

/-- `exp(-∫_{(Z μ)ᶜ} f dμ)`. -/
def outerW (Z : Measure X → Set X) (f : X → ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  ENNReal.expNeg (∫⁻ x in (Z μ)ᶜ, f x ∂μ)

/-- `exp(-∫_{(Z μ)ᶜ} (1 - e^{-f}) dΛ)`, the Laplace functional of `Π_{Λ|_{(Z μ)ᶜ}}` at `f`. -/
def poissonW (Λ : Measure X) (Z : Measure X → Set X) (f : X → ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  ENNReal.expNeg (∫⁻ x in (Z μ)ᶜ, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ)

theorem outerW_le_one (Z : Measure X → Set X) (f : X → ℝ≥0∞) (μ : Measure X) :
    outerW Z f μ ≤ 1 :=
  ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)

theorem poissonW_le_one (Λ : Measure X) (Z : Measure X → Set X) (f : X → ℝ≥0∞) (μ : Measure X) :
    poissonW Λ Z f μ ≤ 1 :=
  ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)

variable {Λ : Measure X} [SigmaFinite Λ] {Z : Measure X → Set X}

theorem measurable_poissonW (hZ : IsGraphStoppingSet Z) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (poissonW Λ Z f) := by
  have hg : Measurable fun y => 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
  have hl : Measurable fun μ : Measure X =>
      ∫⁻ y, (Z μ)ᶜ.indicator (fun y => 1 - (ENNReal.expNeg (f y) : ℝ≥0∞)) y ∂Λ :=
    Measurable.lintegral_prod_right'
      (f := fun q : Measure X × X =>
        (Z q.1)ᶜ.indicator (fun y => 1 - (ENNReal.expNeg (f y) : ℝ≥0∞)) q.2)
      ((hg.comp measurable_snd).indicator hZ.measurableSet_graph_swap.compl)
  have e : poissonW Λ Z f = fun μ => (ENNReal.expNeg
      (∫⁻ y, (Z μ)ᶜ.indicator (fun y => 1 - (ENNReal.expNeg (f y) : ℝ≥0∞)) y ∂Λ) : ℝ≥0∞) := by
    funext μ
    simp only [poissonW, lintegral_indicator (hZ.measurableSet μ).compl]
  rw [e]
  exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hl)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure X}

theorem ae_lt_top_disjointed (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, ∀ n, N ω (disjointed (spanningSets Λ) n) < ∞ :=
  ae_all_iff.2 fun n => h.ae_lt_top
    (MeasurableSet.disjointed (fun k => measurableSet_spanningSets Λ k) n)
    ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top Λ n))

theorem aemeasurable_restrict (h : IsPoissonRandomMeasure P N Λ) (hZ : IsGraphStoppingSet Z) :
    AEMeasurable (fun ω => (N ω).restrict (Z (N ω))) P := by
  refine ⟨fun ω => (sfPart Λ (N ω)).restrict (Z (N ω)),
    (measurable_sfPart_restrict (Λ := Λ) hZ).comp h.measurable, ?_⟩
  filter_upwards [ae_lt_top_disjointed h] with ω hω
  rw [sfPart_eq_self Λ hω]

theorem aemeasurable_outerW (h : IsPoissonRandomMeasure P N Λ) (hZ : IsGraphStoppingSet Z)
    {f : X → ℝ≥0∞} (hf : Measurable f) : AEMeasurable (fun ω => outerW Z f (N ω)) P := by
  have hl : Measurable fun μ : Measure X => ∫⁻ y, (Z μ)ᶜ.indicator f y ∂sfPart Λ μ :=
    measurable_lintegral_sfPart Λ measurable_id (G := fun μ y => (Z μ)ᶜ.indicator f y)
      ((hf.comp measurable_snd).indicator hZ.measurableSet_graph_swap.compl)
  refine ⟨fun ω => (ENNReal.expNeg (∫⁻ y, (Z (N ω))ᶜ.indicator f y ∂sfPart Λ (N ω)) : ℝ≥0∞),
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hl)).comp h.measurable, ?_⟩
  filter_upwards [ae_lt_top_disjointed h] with ω hω
  simp only [outerW, sfPart_eq_self Λ hω, lintegral_indicator (hZ.measurableSet _).compl]

/-! ### The π-system step -/

/-- **The π-system step.** Let `B` increase to `X`. If two finite weights `u, v` give the same
integrals `E[1_A(Φ|_{B_k}) u] = E[1_A(Φ|_{B_k}) v]` for every `k` and measurable `A`, then
`E[F(Φ) u] = E[F(Φ) v]` for every measurable `F ≥ 0`. -/
theorem lintegral_comp_mul_eq_of_restrict {B : ℕ → Set X} (hBm : ∀ k, MeasurableSet (B k))
    (hB : Monotone B) (hBU : ⋃ k, B k = univ) {Φ : Ω → Measure X} (hΦ : AEMeasurable Φ P)
    {u v : Ω → ℝ≥0∞} (hu : AEMeasurable u P) (hv : AEMeasurable v P) (hufin : ∫⁻ ω, u ω ∂P ≠ ∞)
    (h : ∀ k (A : Set (Measure X)), MeasurableSet A →
      ∫⁻ ω, ((fun ν : Measure X => ν.restrict (B k)) ⁻¹' A).indicator 1 (Φ ω) * u ω ∂P =
      ∫⁻ ω, ((fun ν : Measure X => ν.restrict (B k)) ⁻¹' A).indicator 1 (Φ ω) * v ω ∂P)
    {F : Measure X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (Φ ω) * u ω ∂P = ∫⁻ ω, F (Φ ω) * v ω ∂P := by
  have key : ∀ w : Ω → ℝ≥0∞, AEMeasurable w P → ∀ G : Measure X → ℝ≥0∞, Measurable G →
      ∫⁻ ν, G ν ∂(P.withDensity w).map Φ = ∫⁻ ω, G (Φ ω) * w ω ∂P := by
    intro w hw G hG
    have hΦw : AEMeasurable Φ (P.withDensity w) :=
      hΦ.mono_ac (withDensity_absolutelyContinuous P w)
    rw [lintegral_map' hG.aemeasurable hΦw,
      lintegral_withDensity_eq_lintegral_mul₀ hw (g := fun ω => G (Φ ω))
        (hG.comp_aemeasurable hΦ)]
    simp only [Pi.mul_apply, mul_comm]
  have hS : ∀ w : Ω → ℝ≥0∞, AEMeasurable w P → ∀ s, MeasurableSet s →
      (P.withDensity w).map Φ s = ∫⁻ ω, s.indicator 1 (Φ ω) * w ω ∂P := by
    intro w hw s hs
    rw [← key w hw _ (measurable_one.indicator hs), lintegral_indicator_one hs]
  have hr : ∀ k, Measurable fun ν : Measure X => ν.restrict (B k) :=
    fun k => Measure.measurable_restrict (hBm k)
  have huniv : (P.withDensity u).map Φ univ = (P.withDensity v).map Φ univ := by
    have := h 0 univ MeasurableSet.univ
    rw [preimage_univ] at this
    rw [hS u hu _ .univ, hS v hv _ .univ]
    exact this
  have : IsFiniteMeasure ((P.withDensity u).map Φ) :=
    ⟨by rw [hS u hu _ .univ]; simpa using hufin.lt_top⟩
  have hgen : (Measure.instMeasurableSpace : MeasurableSpace (Measure X)) = generateFrom
      {s | ∃ k A, MeasurableSet A ∧ s = (fun ν : Measure X => ν.restrict (B k)) ⁻¹' A} := by
    refine le_antisymm ?_ (generateFrom_le ?_)
    · have hid : @Measurable (Measure X) (Measure X) (generateFrom
          {s | ∃ k A, MeasurableSet A ∧ s = (fun ν : Measure X => ν.restrict (B k)) ⁻¹' A}) _
          id := by
        refine @Measure.measurable_of_measurable_coe _ _ _ (generateFrom _) id fun s hs => ?_
        have e : (fun ν : Measure X => id ν s) = fun ν => ⨆ k, ν.restrict (B k) s := by
          funext ν
          simp_rw [id, Measure.restrict_apply hs]
          rw [← Monotone.measure_iUnion fun i j hij => inter_subset_inter_right s (hB hij),
            ← inter_iUnion, hBU, inter_univ]
        rw [e]
        refine Measurable.iSup (mδ := generateFrom _) fun k => ?_
        intro U hU
        exact measurableSet_generateFrom ⟨k, _, Measure.measurable_coe hs hU, rfl⟩
      exact fun s hs => hid hs
    · rintro s ⟨k, A, hA, rfl⟩
      exact hr k hA
  have hμ : (P.withDensity u).map Φ = (P.withDensity v).map Φ := by
    refine ext_of_generate_finite _ hgen ?_ ?_ huniv
    · rintro s ⟨k, A, hA, rfl⟩ t ⟨j, A', hA', rfl⟩ -
      refine ⟨max k j, (fun ν : Measure X => ν.restrict (B k)) ⁻¹' A ∩
        (fun ν : Measure X => ν.restrict (B j)) ⁻¹' A', (hr k hA).inter (hr j hA'), ?_⟩
      ext ν
      simp only [mem_inter_iff, mem_preimage, Measure.restrict_restrict (hBm k),
        Measure.restrict_restrict (hBm j), inter_eq_left.2 (hB (le_max_left k j)),
        inter_eq_left.2 (hB (le_max_right k j))]
    · rintro s ⟨k, A, hA, rfl⟩
      rw [hS u hu _ (hr k hA), hS v hv _ (hr k hA)]
      exact h k A hA
  rw [← key u hu F hF, ← key v hv F hF, hμ]

/-! ### Small identities -/

theorem setLIntegral_compl_indicator (μ : Measure X) (S : Set X) {B : Set X}
    (hB : MeasurableSet B) (g : X → ℝ≥0∞) :
    ∫⁻ x in Sᶜ, B.indicator g x ∂μ = ∫⁻ x, g x ∂μ.restrict (B ∩ Sᶜ) := by
  rw [lintegral_indicator hB, Measure.restrict_restrict hB]

omit [MeasurableSpace X] in
theorem one_sub_expNeg_indicator (B : Set X) (g : X → ℝ≥0∞) :
    (fun x => 1 - (ENNReal.expNeg (B.indicator g x) : ℝ≥0∞)) =
      B.indicator fun x => 1 - (ENNReal.expNeg (g x) : ℝ≥0∞) := by
  funext x
  by_cases hx : x ∈ B <;> simp [hx]

theorem indicator_one_le (s : Set (Measure X)) (ν : Measure X) :
    s.indicator (1 : Measure X → ℝ≥0∞) ν ≤ 1 :=
  Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one

/-- **From functions `f` that vanish off a set of finite intensity to every `f`.** If the strong
Markov identity at the stopping set `Z` holds for every `f` that vanishes off some
`spanningSets Λ m`, then it holds for every measurable `f`. -/
theorem lintegral_restrict_eq_of_forall_spanningSets (h : IsPoissonRandomMeasure P N Λ)
    (hZ : IsGraphStoppingSet Z)
    (stage2 : ∀ m (g : X → ℝ≥0∞), Measurable g → ∀ G : Measure X → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G ((N ω).restrict (Z (N ω))) *
        outerW Z ((spanningSets Λ m).indicator g) (N ω) ∂P =
      ∫⁻ ω, G ((N ω).restrict (Z (N ω))) *
        poissonW Λ Z ((spanningSets Λ m).indicator g) (N ω) ∂P)
    {F : Measure X → ℝ≥0∞} (hF : Measurable F) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, F ((N ω).restrict (Z (N ω))) * outerW Z f (N ω) ∂P =
      ∫⁻ ω, F ((N ω).restrict (Z (N ω))) * poissonW Λ Z f (N ω) ∂P := by
  have := h.isProbabilityMeasure
  set B := spanningSets Λ
  have hBm : ∀ k, MeasurableSet (B k) := measurableSet_spanningSets Λ
  have hB : Monotone B := monotone_spanningSets Λ
  have hBU : ⋃ k, B k = univ := iUnion_spanningSets Λ
  set r : ℕ → Measure X → Measure X := fun k ν => ν.restrict (B k)
  have hr : ∀ k, Measurable (r k) := fun k => Measure.measurable_restrict (hBm k)
  have hint1 : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P ≠ ∞ := by simp
  have hΦ := aemeasurable_restrict h hZ
  -- Stage 3: every measurable `f`, `F` an indicator.
  have hfm : ∀ x, ∀ᶠ m in atTop, (B m).indicator f x = f x := by
    intro x
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hBU.symm ▸ mem_univ x : x ∈ ⋃ k, B k)
    filter_upwards [eventually_ge_atTop m] with m' hm'
    exact indicator_of_mem (hB hm' hm) f
  have hmonof : ∀ x, Monotone fun m => (B m).indicator f x :=
    fun x a b hab => indicator_le_indicator_of_subset (hB hab) (fun _ => zero_le) x
  have stage3 : ∀ A : Set (Measure X), MeasurableSet A →
      ∫⁻ ω, A.indicator 1 ((N ω).restrict (Z (N ω))) *
        outerW Z f (N ω) ∂P =
      ∫⁻ ω, A.indicator 1 ((N ω).restrict (Z (N ω))) *
        poissonW Λ Z f (N ω) ∂P := by
    intro A hA
    have hF1 : Measurable (A.indicator (1 : Measure X → ℝ≥0∞)) := measurable_one.indicator hA
    have hF1top : ∀ ν, A.indicator (1 : Measure X → ℝ≥0∞) ν ≠ ∞ :=
      fun ν => ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le _ _)
    have hL : Tendsto (fun m => ∫⁻ ω, A.indicator 1 ((N ω).restrict (Z (N ω))) *
        outerW Z ((B m).indicator f) (N ω) ∂P) atTop
        (𝓝 (∫⁻ ω, A.indicator 1 ((N ω).restrict (Z (N ω))) *
          outerW Z f (N ω) ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence' 1 (fun m => ?_) (fun m => ?_) hint1 ?_
      · exact (hF1.comp_aemeasurable hΦ).mul (aemeasurable_outerW h hZ (hf.indicator (hBm m)))
      · exact Eventually.of_forall fun ω =>
          mul_le_one (indicator_one_le _ _) (outerW_le_one _ _ _)
      · refine Eventually.of_forall fun ω => ENNReal.Tendsto.const_mul ?_ (Or.inr (hF1top _))
        simp only [outerW]
        refine (ENNReal.continuous_coe.tendsto _).comp
          ((ENNReal.continuous_expNeg.tendsto _).comp ?_)
        exact lintegral_tendsto_of_tendsto_of_monotone
          (fun m => (hf.indicator (hBm m)).aemeasurable) (ae_of_all _ hmonof)
          (ae_of_all _ fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (hfm x)))
    have hR : Tendsto (fun m => ∫⁻ ω, A.indicator 1 ((N ω).restrict (Z (N ω))) *
        poissonW Λ Z ((B m).indicator f) (N ω) ∂P) atTop
        (𝓝 (∫⁻ ω, A.indicator 1 ((N ω).restrict (Z (N ω))) *
          poissonW Λ Z f (N ω) ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence' 1 (fun m => ?_) (fun m => ?_) hint1 ?_
      · exact (hF1.comp_aemeasurable hΦ).mul
          ((measurable_poissonW hZ (hf.indicator (hBm m))).comp h.measurable).aemeasurable
      · exact Eventually.of_forall fun ω =>
          mul_le_one (indicator_one_le _ _) (poissonW_le_one _ _ _ _)
      · refine Eventually.of_forall fun ω => ENNReal.Tendsto.const_mul ?_ (Or.inr (hF1top _))
        simp only [poissonW]
        refine (ENNReal.continuous_coe.tendsto _).comp
          ((ENNReal.continuous_expNeg.tendsto _).comp ?_)
        refine lintegral_tendsto_of_tendsto_of_monotone (fun m => ?_)
          (ae_of_all _ fun x a b hab => ENNReal.monotone_one_sub_expNeg (hmonof x hab))
          (ae_of_all _ fun x => tendsto_const_nhds.congr' ?_)
        · exact (measurable_const.sub (measurable_coe_nnreal_ennreal.comp
            (ENNReal.measurable_expNeg.comp (hf.indicator (hBm m))))).aemeasurable
        · filter_upwards [hfm x] with m hm
          rw [hm]
    have e := funext fun m => stage2 m f hf _ hF1
    rw [e] at hL
    exact tendsto_nhds_unique hL hR
  -- Conclusion: every measurable `F`.
  exact lintegral_comp_mul_eq_of_restrict hBm hB hBU hΦ (aemeasurable_outerW h hZ hf)
    ((measurable_poissonW hZ hf).comp h.measurable).aemeasurable
    (ne_top_of_le_ne_top hint1 (lintegral_mono fun ω => outerW_le_one _ _ _))
    (fun k A hA => stage3 _ (hr k hA)) hF

end PoissonStoppingSet

end TauCeti.Probability
