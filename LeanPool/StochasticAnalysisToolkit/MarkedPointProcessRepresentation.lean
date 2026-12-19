/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationOneJump
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntegral
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessUniqueness

/-!
# Martingale representation for marked point processes (Jacod 1975), bounded case

Let `(Tₙ, Zₙ)` be a marked point process on `Ω` with values in a standard Borel space `E`, with
natural filtration `𝓕` (`mppFiltration`), counting measure `ξ` (`mppCounting`) and compensator
`ν` (`mppCompensator`), built from the conditional laws `Gₙ(Yₙ)` (`condDistrib`) of the next point
`(Tₙ₊₁, Zₙ₊₁)` given the history `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`. The points are assumed increasing for
every `ω` (`Tₙ < Tₙ₊₁` or `Tₙ₊₁ = ∞`).

For a bounded measurable `g`, this file computes `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]` explicitly and,
when the laws `Gₖ(Yₖ)` have no atoms in time, represents it as a compensated integral of a
predictable integrand:
`E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t] = M_{T₀} + ∑_{k ≤ n} ∫_{[0, t] × E} Wₖ d(ξ - ν)`.
On the stratum `{Tₖ ≤ t < Tₖ₊₁}` the martingale is a one-point martingale (Chou–Meyer), handled
by `MarkedPointProcessRepresentationOneJump`; the strata are glued by integrating out the later
points.

## Hypotheses

* `E` is standard Borel and nonempty (for `condDistrib`), `P` is finite.
* `hinc`: for every `ω`, the times are increasing (`Tₙ < Tₙ₊₁` or `Tₙ₊₁ = ∞`).
* `g` is measurable and bounded; times `t` are finite.
* For the representation (not for the conditional expectations): `hatom`, the conditional laws
  `Gₖ(Yₖ)` have, almost surely, no atoms at finite times.

## Main results

* `setIntegral_mppStratum_eq_mppTailMean`: on the stratum `{Tₙ ≤ t < Tₙ₊₁}`,
  `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]` is the tail mean `mppTailMean`.
* `condExp_mppFirstJump`, `condExp_mppCondExpProcess`: the explicit version
  `mppCondExpProcess n g t` of `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]`.
* `measurable_mppStratumIntegrand`: the stratum integrands
  `Wₙ(s, z) = 1{Tₙ < s ≤ Tₙ₊₁} (g(Yₙ, s, z) - mₙ(s))` are predictable.
* `ae_mppStratum_representation`: the representation on one stratum, pathwise.
* `ae_mppCondExpProcess_representation`, `condExp_mppRepresentation`: **martingale
  representation** of `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]`, as the sum `mppRepIntegral` of the
  compensated integrals of the stratum integrands.

The extension to every bounded `𝓕_∞`-measurable variable (a limit in `n`, which needs
non-explosion), to local martingales, and the uniqueness of the integrand are not treated here.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Proposition 3.1, proof of Lemma 3.2, Lemma 3.3, and Theorem 5.4).
* C. S. Chou, P.-A. Meyer, *Sur la représentation des martingales comme intégrales stochastiques
  dans les processus ponctuels*, Séminaire de Probabilités IX, Lecture Notes in Math. 465 (1975),
  226–236, doi:10.1007/BFb0102993.
* R. Boel, P. Varaiya, E. Wong, *Martingales on jump processes. I: Representation results*,
  SIAM J. Control 13 (1975), 999–1021, doi:10.1137/0313063.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Predictability of stratum integrands -/

section Predictable

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E}

variable (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
  (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
include hinc

/-- `{(s, ω) : Tₖ(ω) < s}` is predictable. -/
theorem measurableSet_predictable_lt_mppTime (k : ℕ) :
    MeasurableSet[(mppFiltration hT hZ).predictable] {x : ℝ≥0∞ × Ω | T k x.2 < x.1} := by
  have := measurableSet_predictable_lt_mppTime_mppHist_mem hT hZ hinc k MeasurableSet.univ
  simpa only [mem_univ, and_true] using this

/-- After `Tₖ`, the history `Yₖ` is predictable: `(s, ω) ↦ Yₖ(ω)` on `{Tₖ < s}`, `y₀` elsewhere,
is measurable for the predictable σ-algebra. -/
theorem measurable_predictable_mppHist (k : ℕ) (y₀ : Fin (k + 1) → ℝ≥0∞ × E) :
    Measurable[(mppFiltration hT hZ).predictable]
      fun x : ℝ≥0∞ × Ω => if T k x.2 < x.1 then mppHist T Z k x.2 else y₀ := by
  intro C hC
  have : (fun x : ℝ≥0∞ × Ω => if T k x.2 < x.1 then mppHist T Z k x.2 else y₀) ⁻¹' C =
      {x : ℝ≥0∞ × Ω | T k x.2 < x.1 ∧ mppHist T Z k x.2 ∈ C} ∪
        ({x : ℝ≥0∞ × Ω | T k x.2 < x.1}ᶜ ∩ {_x | y₀ ∈ C}) := by
    ext x
    simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    split_ifs with h <;> tauto
  rw [this]
  refine (measurableSet_predictable_lt_mppTime_mppHist_mem hT hZ hinc k hC).union
    ((measurableSet_predictable_lt_mppTime hT hZ hinc k).compl.inter ?_)
  by_cases hy : y₀ ∈ C
  · simp only [hy, ofPred_true, MeasurableSet.univ]
  · simp only [hy, ofPred_false, MeasurableSet.empty]

end Predictable


/-! ### The stratum integrals against `ξ` and `ν` -/

section StratumIntegrals

variable {E Ω : Type*} [MeasurableSpace E] {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

omit [MeasurableSpace E] in
theorem mppTime_le_of_mem_mppIncreasing {ω : Ω} (hω : ω ∈ mppIncreasing T) {i j : ℕ}
    (hij : i ≤ j) : T i ω ≤ T j ω :=
  monotone_of_mem_mppIncreasing hω hij

/-- On `(Tₙ, Tₙ₊₁ ∧ t] × E`, the counting measure is the Dirac mass at the next point if
`Tₙ₊₁ ≤ t < ∞`, and zero otherwise. -/
theorem mppCounting_restrict_stratum {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ) (t : ℝ≥0∞) :
    (mppCounting T Z ω).restrict (Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ univ) =
      if T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤ then Measure.dirac (mppNext T Z n ω) else 0 := by
  have hR : MeasurableSet (Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ (univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  ext s hs
  rw [Measure.restrict_apply hs, mppCounting_apply ω (hs.inter hR), tsum_eq_single n]
  · split_ifs with h
    · rw [Measure.dirac_apply' _ hs]
      by_cases hmem : mppNext T Z n ω ∈ s
      · have hlt : T n ω < T (n + 1) ω := (hω n).resolve_right h.2
        rw [indicator_of_mem hmem, indicator_of_mem (show mppNext T Z n ω ∈
          (s ∩ Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ) from
          ⟨⟨hmem, ⟨hlt, le_min h.1 le_rfl⟩, trivial⟩, lt_top_iff_ne_top.2 h.2, trivial⟩)]
      · rw [indicator_of_notMem hmem, indicator_of_notMem (fun (h' : mppNext T Z n ω ∈
          (s ∩ Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ)) => hmem h'.1.1)]
    · rw [FunLike.coe_zero, Pi.zero_apply]
      refine indicator_of_notMem (fun h' => h ⟨?_, ?_⟩) _
      · exact h'.1.2.1.2.trans (min_le_left _ _)
      · exact lt_top_iff_ne_top.1 h'.2.1
  · intro k hk
    refine indicator_of_notMem (fun h' => ?_) _
    have h1 : T n ω < T (k + 1) ω := h'.1.2.1.1
    have h2 : T (k + 1) ω ≤ T (n + 1) ω := h'.1.2.1.2.trans (min_le_right _ _)
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact absurd (h1.trans_le (mppTime_le_of_mem_mppIncreasing hω (by omega : k + 1 ≤ n)))
        (lt_irrefl _)
    · have hne : T (k + 1) ω ≠ ⊤ := lt_top_iff_ne_top.1 h'.2.1
      exact absurd (mppTime_lt_of_lt hω (by omega : n + 1 < k + 1) hne) (not_lt.2 h2)

/-- The integral of a function supported by the stratum `(Tₙ, Tₙ₊₁] × E` against the counting
measure on `[0, t] × E`. -/
theorem setIntegral_mppCounting_stratum {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ)
    (t : ℝ≥0∞) {V : ℝ≥0∞ × E → ℝ} (hV : Measurable V) :
    ∫ q in Iic t ×ˢ univ, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator V q
        ∂(mppCounting T Z ω) =
      if T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤ then V (mppNext T Z n ω) else 0 := by
  have hset : (Iic t ×ˢ (univ : Set E)) ∩ (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ) =
      Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ univ := by
    rw [prod_inter_prod, univ_inter]
    congr 1
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), hset,
    mppCounting_restrict_stratum hω n t]
  split_ifs
  · exact integral_dirac' _ _ hV.stronglyMeasurable
  · exact integral_zero_measure _

variable [StandardBorelSpace E] [Nonempty E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- On `(Tₙ, Tₙ₊₁ ∧ t] × E`, Jacod's compensator is the hazard measure of the conditional law of
the next point. -/
theorem mppCompensator_restrict_stratum {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ)
    (t : ℝ≥0∞) :
    (mppCompensator T Z P ω).restrict (Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ univ) =
      (markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω))).restrict
        (Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ univ) := by
  have hR : MeasurableSet (Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ (univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, mppCompensator,
    Measure.sum_apply _ (hs.inter hR), tsum_eq_single n]
  · rw [Measure.restrict_apply (hs.inter hR), inter_assoc, inter_eq_left.2
      (prod_mono (Ioc_subset_Ioc_right (min_le_right _ _)) subset_rfl)]
  · intro k hk
    rw [Measure.restrict_apply (hs.inter hR)]
    refine measure_mono_null (fun q hq => ?_) measure_empty
    exfalso
    have h1 : T n ω < q.1 := hq.1.2.1.1
    have h2 : q.1 ≤ T (n + 1) ω := hq.1.2.1.2.trans (min_le_right _ _)
    have h3 : T k ω < q.1 := hq.2.1.1
    have h4 : q.1 ≤ T (k + 1) ω := hq.2.1.2
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact absurd (h1.trans_le (h4.trans (mppTime_le_of_mem_mppIncreasing hω
        (by omega : k + 1 ≤ n)))) (lt_irrefl _)
    · exact absurd (h3.trans_le (h2.trans (mppTime_le_of_mem_mppIncreasing hω
        (by omega : n + 1 ≤ k)))) (lt_irrefl _)

/-- The integral of a function supported by the stratum `(Tₙ, Tₙ₊₁] × E` against the
compensator on `[0, t] × E`. -/
theorem setIntegral_mppCompensator_stratum {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ)
    (t : ℝ≥0∞) (V : ℝ≥0∞ × E → ℝ) :
    ∫ q in Iic t ×ˢ univ, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator V q
        ∂(mppCompensator T Z P ω) =
      ∫ q in Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ univ, V q
        ∂(markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω))) := by
  have hset : (Iic t ×ˢ (univ : Set E)) ∩ (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ) =
      Ioc (T n ω) (min t (T (n + 1) ω)) ×ˢ univ := by
    rw [prod_inter_prod, univ_inter]
    congr 1
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), hset,
    mppCompensator_restrict_stratum hω n t]

end StratumIntegrals

section MPP

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

variable (T Z P) in
/-- The tail mean on the `n`-th stratum: `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | Yₙ, Tₙ₊₁ > t]`, computed with
the conditional law `Gₙ(Yₙ)` of the next point. -/
noncomputable def mppTailMean (n : ℕ) (g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ)
    (ω : Ω) (t : ℝ≥0∞) : ℝ :=
  markedTailMean (condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω))
    (fun q => g (mppHist T Z n ω, q)) t

/-- If `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` is integrable, `g` is integrable for the joint law `P_{Yₙ} ⊗ Gₙ` of
the history and the next point. -/
theorem integrable_compProd_condDistrib_mppNext (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ}
    (hg : Measurable g) (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P) :
    Integrable g (P.map (mppHist T Z n) ⊗ₘ condDistrib (mppNext T Z n) (mppHist T Z n) P) := by
  have hY := measurable_mppHist hT hZ n
  have hX := measurable_mppNext hT hZ n
  rw [compProd_map_condDistrib hY.aemeasurable hX.aemeasurable]
  exact (integrable_map_measure hg.aestronglyMeasurable (hY.prodMk hX).aemeasurable).2 hgi

/-- If `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` is integrable then, almost surely, `g(Yₙ, ·)` is integrable for the
conditional law `Gₙ(Yₙ)` of the next point. -/
theorem ae_integrable_condDistrib_mppNext (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ}
    (hg : Measurable g) (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P) :
    ∀ᵐ ω ∂P, Integrable (fun q => g (mppHist T Z n ω, q))
      (condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω)) :=
  ae_of_ae_map (measurable_mppHist hT hZ n).aemeasurable
    ((Measure.integrable_compProd_iff hg.aestronglyMeasurable).1
      (integrable_compProd_condDistrib_mppNext hT hZ n hg hgi)).1

omit [StandardBorelSpace E] [Nonempty E] in
/-- A bounded function of the history and next point is integrable under the finite path law. -/
private theorem integrable_mppNext_of_bound (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P :=
  ⟨(hg.comp ((measurable_mppHist hT hZ n).prodMk
    (measurable_mppNext hT hZ n))).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C)
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le
        (hC (mppHist T Z n ω, mppNext T Z n ω)))⟩

omit [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure P] in
/-- Under a joint law `μ ⊗ κ`, the tail mean at time `t` of an integrable `g`, restricted to
`D × ((t, ∞] × E)`, is integrable: its section at `y ∈ D` has integral
`|m(y)| κ(y)((t, ∞] × E) = |∫_{(t, ∞] × E} g(y, ·) dκ(y)|`. -/
theorem integrable_indicator_markedTailMean_compProd {β : Type*} [MeasurableSpace β]
    {μ : Measure β} [IsFiniteMeasure μ] {κ : Kernel β (ℝ≥0∞ × E)} [IsMarkovKernel κ]
    {g : β × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) (hgi : Integrable g (μ ⊗ₘ κ))
    {D : Set β} (hD : MeasurableSet D) (t : ℝ≥0∞) :
    Integrable ((D ×ˢ (Ioi t ×ˢ univ)).indicator
      fun x => markedTailMean (κ x.1) (fun q => g (x.1, q)) t) (μ ⊗ₘ κ) := by
  set B : Set (ℝ≥0∞ × E) := Ioi t ×ˢ univ with hBdef
  have hB : MeasurableSet B := measurableSet_Ioi.prod MeasurableSet.univ
  set m : β → ℝ := fun y => markedTailMean (κ y) (fun q => g (y, q)) t with hmdef
  have hm : Measurable m := measurable_markedTailMean_kernel κ hg t
  set F : β × (ℝ≥0∞ × E) → ℝ := (D ×ˢ B).indicator fun x => m x.1 with hFdef
  have hFm : Measurable F := (hm.comp measurable_fst).indicator (hD.prod hB)
  have hgi' := (Measure.integrable_compProd_iff hg.aestronglyMeasurable).1 hgi
  refine (Measure.integrable_compProd_iff hFm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun y => ?_, ?_⟩
  · exact Integrable.mono' (integrable_const |m y|)
      (hFm.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun q => (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_eq_abs _))
  · refine Integrable.mono' hgi'.2 (hFm.norm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := κ)).aestronglyMeasurable ?_
    filter_upwards [hgi'.1] with y hy
    have hnn : 0 ≤ ∫ q, ‖g (y, q)‖ ∂κ y := integral_nonneg fun q => norm_nonneg _
    by_cases hyD : y ∈ D
    · have e : (fun q => ‖F (y, q)‖) = B.indicator fun _ => |m y| := by
        funext q
        by_cases hq : q ∈ B
        · rw [indicator_of_mem hq, hFdef, indicator_of_mem (show (y, q) ∈ D ×ˢ B from ⟨hyD, hq⟩),
            Real.norm_eq_abs]
        · rw [indicator_of_notMem hq, hFdef,
            indicator_of_notMem (show (y, q) ∉ D ×ˢ B from fun h => hq h.2), norm_zero]
      rw [e, integral_indicator_const _ hB, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg measureReal_nonneg (abs_nonneg _)), measureReal_def,
        mul_comm, ← abs_of_nonneg (ENNReal.toReal_nonneg (a := κ y B)), ← abs_mul,
        hmdef, markedTailMean_mul_toReal]
      calc |∫ q in B, g (y, q) ∂κ y| ≤ ∫ q in B, |g (y, q)| ∂κ y := abs_integral_le_integral_abs
        _ ≤ ∫ q, |g (y, q)| ∂κ y :=
          setIntegral_le_integral hy.abs (ae_of_all _ fun q => abs_nonneg _)
        _ = ∫ q, ‖g (y, q)‖ ∂κ y := by simp only [Real.norm_eq_abs]
    · have e : (fun q => ‖F (y, q)‖) = fun _ => 0 := by
        funext q
        rw [hFdef, indicator_of_notMem (show (y, q) ∉ D ×ˢ B from fun h => hyD h.1), norm_zero]
      rw [e, integral_zero, norm_zero]
      exact hnn

/-- **Conditional expectation on a stratum, integrable case**. Let `g` be measurable with
`g(Yₙ, Tₙ₊₁, Zₙ₊₁)` integrable.
For every `F ∈ 𝓕_t`,
`E[g(Yₙ, Tₙ₊₁, Zₙ₊₁); F ∩ {Tₙ ≤ t < Tₙ₊₁}] = E[mₙ(t); F ∩ {Tₙ ≤ t < Tₙ₊₁}]`.

This identity follows by disintegrating the next-point law after reducing to the history trace
via `mppFiltration_le_comapOn`. For the trace argument, see the proof of
Jacod's Lemma 3.2 (1975). -/
theorem setIntegral_mppStratum_eq_mppTailMean_of_integrable (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P)
    (t : ℝ≥0∞) {F : Set Ω} (hF : MeasurableSet[mppFiltration hT hZ t] F) :
    ∫ ω in F ∩ mppStratum T n t, g (mppHist T Z n ω, mppNext T Z n ω) ∂P =
      ∫ ω in F ∩ mppStratum T n t, mppTailMean T Z P n g ω t ∂P := by
  obtain ⟨D, hD, hFD⟩ := mppFiltration_le_comapOn hT hZ n t F hF
  have hY := measurable_mppHist hT hZ n
  have hX := measurable_mppNext hT hZ n
  set κ := condDistrib (mppNext T Z n) (mppHist T Z n) P with hκ
  set μ := P.map (mppHist T Z n) with hμ
  set D' : Set (Fin (n + 1) → ℝ≥0∞ × E) := D ∩ {y | n = 0 ∨ (y (Fin.last n)).1 ≤ t} with hD'
  have hD'm : MeasurableSet D' := hD.inter (measurableSet_setOfPred.2 (Measurable.or
    measurable_const (measurableSet_setOfPred.1 (measurableSet_le
      (measurable_fst.comp (measurable_pi_apply _)) measurable_const))))
  set B : Set (ℝ≥0∞ × E) := Ioi t ×ˢ univ with hB
  have hBm : MeasurableSet B := measurableSet_Ioi.prod MeasurableSet.univ
  have hset : F ∩ mppStratum T n t =
      (fun ω => (mppHist T Z n ω, mppNext T Z n ω)) ⁻¹' (D' ×ˢ B) := by
    rw [hFD]
    ext ω
    simp only [mppStratum, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, hD', hB,
      mem_Ioi, mem_univ, and_true, mppNext, mppHist, Fin.val_last]
    exact ⟨fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, hinc ω, h.1.2, h.2⟩⟩
  set m : (Fin (n + 1) → ℝ≥0∞ × E) → ℝ := fun y => markedTailMean (κ y) (fun q => g (y, q)) t
    with hmdef
  have hm : Measurable m := measurable_markedTailMean_kernel κ hg t
  have hlaw : P.map (fun ω => (mppHist T Z n ω, mppNext T Z n ω)) = μ ⊗ₘ κ :=
    (compProd_map_condDistrib hY.aemeasurable hX.aemeasurable).symm
  have hYX : Measurable fun ω => (mppHist T Z n ω, mppNext T Z n ω) := hY.prodMk hX
  have hgint := integrable_compProd_condDistrib_mppNext hT hZ n hg hgi
  rw [hset, ← integral_indicator (hYX (hD'm.prod hBm)), ← integral_indicator (hYX (hD'm.prod hBm))]
  change ∫ ω, (D' ×ˢ B).indicator g (mppHist T Z n ω, mppNext T Z n ω) ∂P =
    ∫ ω, (D' ×ˢ B).indicator (fun x => m x.1) (mppHist T Z n ω, mppNext T Z n ω) ∂P
  rw [← integral_map hYX.aemeasurable (hg.indicator (hD'm.prod hBm)).aestronglyMeasurable,
    ← integral_map (f := (D' ×ˢ B).indicator (fun x => m x.1)) hYX.aemeasurable
      ((hm.comp measurable_fst).indicator (hD'm.prod hBm)).aestronglyMeasurable, hlaw,
    Measure.integral_compProd (hgint.indicator (hD'm.prod hBm)),
    Measure.integral_compProd (f := (D' ×ˢ B).indicator (fun x => m x.1))
      (integrable_indicator_markedTailMean_compProd hg hgint hD'm t)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  by_cases hy : y ∈ D'
  · have h1 : ∀ f : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ,
        (fun q => (D' ×ˢ B).indicator f (y, q)) = B.indicator fun q => f (y, q) := by
      intro f
      funext q
      by_cases hq : q ∈ B
      · rw [indicator_of_mem (show (y, q) ∈ D' ×ˢ B from ⟨hy, hq⟩), indicator_of_mem hq]
      · rw [indicator_of_notMem (show (y, q) ∉ D' ×ˢ B from fun h' => hq h'.2),
          indicator_of_notMem hq]
    rw [h1 g, h1 (fun x => m x.1)]
    rw [integral_indicator hBm, integral_indicator hBm]
    change _ = ∫ _ in B, m y ∂κ y
    rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm, hmdef,
      markedTailMean_mul_toReal]
  · have h1 : ∀ f : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ,
        (fun q => (D' ×ˢ B).indicator f (y, q)) = fun _ => 0 := by
      intro f
      funext q
      exact indicator_of_notMem (fun (h' : (y, q) ∈ D' ×ˢ B) => hy h'.1) _
    rw [h1 g, h1 (fun x => m x.1)]

/-- **Conditional expectation on a stratum**. On the event `{Tₙ ≤ t < Tₙ₊₁}` (`{t < T₁}` for
`n = 0`), the conditional expectation of `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` given `𝓕_t` is the tail mean
`E[g(Yₙ, ·) | Yₙ, Tₙ₊₁ > t]`: for every
`F ∈ 𝓕_t`, `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁); F ∩ {Tₙ ≤ t < Tₙ₊₁}] = E[mₙ(t); F ∩ {Tₙ ≤ t < Tₙ₊₁}]`.

This identity follows by disintegrating the next-point law after reducing to the history trace
via `mppFiltration_le_comapOn`. For the trace argument, see the proof of
Jacod's Lemma 3.2 (1975). -/
theorem setIntegral_mppStratum_eq_mppTailMean (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (t : ℝ≥0∞) {F : Set Ω} (hF : MeasurableSet[mppFiltration hT hZ t] F) :
    ∫ ω in F ∩ mppStratum T n t, g (mppHist T Z n ω, mppNext T Z n ω) ∂P =
      ∫ ω in F ∩ mppStratum T n t, mppTailMean T Z P n g ω t ∂P :=
  setIntegral_mppStratum_eq_mppTailMean_of_integrable hT hZ hinc n hg
    (integrable_mppNext_of_bound hT hZ n hg hC) t hF

theorem measurable_indicator_of_comapOn_id_real {m : MeasurableSpace Ω} {D : Set Ω}
    (hD : MeasurableSet[m] D) {f : Ω → ℝ} (hf : Measurable[@comapOn Ω Ω m id D] f) :
    Measurable[m] (D.indicator f) := by
  intro U hU
  rw [indicator_preimage]
  refine (measurableSet_inter_of_comapOn_id hD (hf hU)).union ?_
  exact ((@measurable_const ℝ Ω _ m 0) hU).diff hD

/-- **The martingale of the first jump** (Chou–Meyer 1975, in the natural filtration of a marked
point process). For a bounded measurable `g`, the conditional expectation of `g(Y₀, T₁, Z₁)` given
`𝓕_t`, `t < ∞`, is `g(Y₀, T₁, Z₁)` on `{T₁ ≤ t}` and the tail mean
`E[g(Y₀, ·) | Y₀, T₁ > t]` (`mppTailMean`) on `{t < T₁}`. -/
theorem condExp_mppFirstJump (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {g : (Fin 1 → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    (fun ω => if T 1 ω ≤ t then g (mppHist T Z 0 ω, mppNext T Z 0 ω)
      else mppTailMean T Z P 0 g ω t) =ᵐ[P]
      P[fun ω => g (mppHist T Z 0 ω, mppNext T Z 0 ω) | mppFiltration hT hZ t] := by
  set 𝓕 := mppFiltration hT hZ with h𝓕
  set D : Set Ω := {ω | T 1 ω ≤ t ∧ T 1 ω ≠ ⊤} with hDdef
  have hD : MeasurableSet[𝓕 t] D := measurableSet_mppFiltration_le_ne_top hT hZ hinc 1 le_rfl
  have hDeq : ∀ ω, T 1 ω ≤ t ↔ ω ∈ D := fun ω =>
    ⟨fun h => ⟨h, ne_top_of_le_ne_top ht h⟩, fun h => h.1⟩
  have hDc : Dᶜ = mppStratum T 0 t := by
    ext ω
    simp only [hDdef, mppStratum, mem_compl_iff, mem_ofPred_eq, not_and, not_not, true_or,
      true_and, zero_add]
    constructor
    · intro h
      refine ⟨hinc ω, lt_of_not_ge fun h' => ?_⟩
      exact absurd (h h') (ne_top_of_le_ne_top ht h')
    · rintro ⟨-, h⟩ h'
      exact absurd h (not_lt.2 h')
  have hY := measurable_mppHist hT hZ 0
  have hX := measurable_mppNext hT hZ 0
  set f : Ω → ℝ := fun ω => g (mppHist T Z 0 ω, mppNext T Z 0 ω) with hfdef
  have hfm : Measurable f := hg.comp (hY.prodMk hX)
  set m : (Fin 1 → ℝ≥0∞ × E) → ℝ := fun y => markedTailMean
    (condDistrib (mppNext T Z 0) (mppHist T Z 0) P y) (fun q => g (y, q)) t with hmdef
  have hm : Measurable m := measurable_markedTailMean_kernel _ hg t
  set M : Ω → ℝ := fun ω => if T 1 ω ≤ t then f ω else mppTailMean T Z P 0 g ω t with hMdef
  have hMeq : M = D.indicator f + Dᶜ.indicator (m ∘ mppHist T Z 0) := by
    funext ω
    simp only [hMdef, Pi.add_apply, indicator_apply, mem_compl_iff, hDeq ω, mppTailMean,
      Function.comp_apply, hmdef]
    split_ifs <;> simp
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => (0, Classical.arbitrary E),
    (0, Classical.arbitrary E)))
  -- measurability
  have hMm : Measurable[𝓕 t] M := by
    rw [hMeq]
    refine Measurable.add (measurable_indicator_of_comapOn_id_real hD ?_)
      (Measurable.indicator (hm.comp (measurable_mppHist_zero hT hZ t)) hD.compl)
    have h1 := measurable_comapOn_mppFiltration_mppHist hT hZ hinc 1 t
    have hfeq : f = (fun y : Fin 2 → ℝ≥0∞ × E => g ((fun _ : Fin 1 => y 0), y 1)) ∘
        mppHist T Z 1 := by
      funext ω
      simp only [hfdef, Function.comp_apply]
      congr 2
      funext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    rw [hfeq]
    exact (hg.comp ((Measurable.of_eval fun _ => measurable_pi_apply 0).prodMk
      (measurable_pi_apply 1))).comp h1
  have hMC : ∀ ω, |M ω| ≤ C := fun ω => by
    simp only [hMdef]
    split_ifs
    · exact hC _
    · exact abs_markedTailMean_le (fun q => hC _) hC0 t
  have hint : ∀ φ : Ω → ℝ, Measurable φ → (∀ ω, |φ ω| ≤ C) → Integrable φ P := fun φ hφ hφC =>
    ⟨hφ.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hφC x))⟩
  have hMi : Integrable M P := hint M (hMm.mono (𝓕.le t) le_rfl) hMC
  have hfi : Integrable f P := hint f hfm fun ω => hC _
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) hfi
    (fun s _ _ => hMi.integrableOn) (fun s hs _ => ?_) hMm.aestronglyMeasurable
  have hsm : MeasurableSet s := 𝓕.le t s hs
  have hDm : MeasurableSet D := 𝓕.le t D hD
  rw [← inter_union_compl s D, setIntegral_union (disjoint_compl_right.mono inter_subset_right
    inter_subset_right) (hsm.inter hDm.compl) hMi.integrableOn hMi.integrableOn,
    setIntegral_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
    (hsm.inter hDm.compl) hfi.integrableOn hfi.integrableOn]
  congr 1
  · refine setIntegral_congr_fun (hsm.inter hDm) fun ω hω => ?_
    simp only [hMdef, (hDeq ω).2 hω.2, ↓reduceIte]
  · rw [hDc, setIntegral_mppStratum_eq_mppTailMean hT hZ hinc 0 hg hC t hs]
    refine setIntegral_congr_fun (hsm.inter (hDc ▸ hDm.compl)) fun ω hω => ?_
    have : ¬ T 1 ω ≤ t := fun h => (hDc ▸ hω.2 : ω ∈ Dᶜ) ((hDeq ω).1 h)
    simp only [hMdef, this, ↓reduceIte]


variable (T Z P) in
/-- The integrand of the representation on the `n`-th stratum:
`Wₙ(s, z) = 1{Tₙ < s ≤ Tₙ₊₁} (g(Yₙ, s, z) - E[g(Yₙ, ·) | Yₙ, Tₙ₊₁ > s])`. -/
noncomputable def mppStratumIntegrand (n : ℕ) (g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ)
    (x : (ℝ≥0∞ × Ω) × E) : ℝ :=
  if T n x.1.2 < x.1.1 ∧ x.1.1 ≤ T (n + 1) x.1.2 then
    g (mppHist T Z n x.1.2, (x.1.1, x.2)) - mppTailMean T Z P n g x.1.2 x.1.1 else 0

/-- **The stratum integrand is predictable.** -/
theorem measurable_mppStratumIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) :
    Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      (mppStratumIntegrand T Z P n g) := by
  set mP := (mppFiltration hT hZ).predictable with hmP
  set y₀ : Fin (n + 1) → ℝ≥0∞ × E := fun _ => (0, Classical.arbitrary E) with hy₀
  set κ := condDistrib (mppNext T Z n) (mppHist T Z n) P with hκ
  set Φ : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ := fun x =>
    g (x.1, x.2) - markedTailMean (κ x.1) (fun q => g (x.1, q)) x.2.1 with hΦ
  have hΦm : Measurable Φ := hg.sub ((measurable_markedTailMean_kernel_uncurry κ hg).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hHistory := measurable_predictable_mppHist hT hZ hinc n y₀
  have hfst := measurable_predictable_fst (E := E) hT hZ
  have hmap : Measurable[mP.prod inferInstance] fun x : (ℝ≥0∞ × Ω) × E =>
      ((if T n x.1.2 < x.1.1 then mppHist T Z n x.1.2 else y₀), (x.1.1, x.2)) :=
    (hHistory.comp (@measurable_fst _ _ mP _)).prodMk
      ((hfst.comp (@measurable_fst _ _ mP _)).prodMk (@measurable_snd _ _ mP _))
  have hset : MeasurableSet[mP.prod inferInstance]
      {x : (ℝ≥0∞ × Ω) × E | T n x.1.2 < x.1.1 ∧ x.1.1 ≤ T (n + 1) x.1.2} := by
    have h1 := measurableSet_predictable_lt_mppTime (E := E) hT hZ hinc n
    have h2 := (measurableSet_predictable_lt_mppTime (E := E) hT hZ hinc (n + 1)).compl
    have := (@measurable_fst _ _ mP (inferInstance : MeasurableSpace E)) (h1.inter h2)
    convert this using 1
    ext x
    simp
  have heq : mppStratumIntegrand T Z P n g = fun x =>
      if T n x.1.2 < x.1.1 ∧ x.1.1 ≤ T (n + 1) x.1.2 then
        Φ ((if T n x.1.2 < x.1.1 then mppHist T Z n x.1.2 else y₀), (x.1.1, x.2)) else 0 := by
    funext x
    simp only [mppStratumIntegrand]
    split_ifs with h h'
    · rfl
    · exact absurd h.1 h'
    · rfl
  rw [heq]
  exact Measurable.ite hset (hΦm.comp hmap) measurable_const

omit [StandardBorelSpace E] [Nonempty E] in
/-- Almost surely, the next point lies where the conditional survival function is positive:
`Gₙ(Yₙ)([Tₙ₊₁, ∞] × E) > 0`. -/
theorem ae_condDistrib_markedSurvival_ne_zero {β : Type*} [MeasurableSpace β]
    [StandardBorelSpace E] [Nonempty E] {Y : Ω → β} {X : Ω → ℝ≥0∞ × E} (hY : Measurable Y)
    (hX : Measurable X) :
    ∀ᵐ ω ∂P, condDistrib X Y P (Y ω) (Ici (X ω).1 ×ˢ univ) ≠ 0 := by
  set κ := condDistrib X Y P with hκ
  set κ' : Kernel (β × (ℝ≥0∞ × E)) (ℝ≥0∞ × E) := κ.comap Prod.fst measurable_fst with hκ'
  have hjoint : Measurable fun x : β × (ℝ≥0∞ × E) => κ x.1 (Ici x.2.1 ×ˢ univ) := by
    have := Kernel.measurable_kernel_prodMk_left (κ := κ')
      (t := {x : (β × (ℝ≥0∞ × E)) × (ℝ≥0∞ × E) | x.1.2.1 ≤ x.2.1})
      (measurableSet_le ((measurable_fst.comp measurable_snd).comp measurable_fst)
        (measurable_fst.comp measurable_snd))
    have heq : ∀ x : β × (ℝ≥0∞ × E), Prod.mk x ⁻¹'
        {x : (β × (ℝ≥0∞ × E)) × (ℝ≥0∞ × E) | x.1.2.1 ≤ x.2.1} = Ici x.2.1 ×ˢ univ := fun x => by
      ext q; simp
    simp only [heq] at this
    exact this
  have hA : MeasurableSet {x : β × (ℝ≥0∞ × E) | κ x.1 (Ici x.2.1 ×ˢ univ) ≠ 0} :=
    (hjoint (measurableSet_singleton 0)).compl
  have h := Measure.ae_compProd_of_ae_ae (μ := P.map Y) (κ := κ) hA
    (ae_of_all _ fun y => ae_markedSurvival_ne_zero (κ y))
  rw [compProd_map_condDistrib hY.aemeasurable hX.aemeasurable] at h
  exact ae_of_ae_map (hY.prodMk hX).aemeasurable h

/-- **Representation on a stratum, pathwise, integrable case** (Chou–Meyer 1975; Jacod 1975, §4).
This identity applies to measurable `g` with `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` integrable. -/
theorem ae_mppStratum_representation_of_integrable (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P)
    (hatom : ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0) :
    ∀ᵐ ω ∂P, ∀ t, T n ω ≤ t → t ≠ ⊤ →
      (if T (n + 1) ω ≤ t then g (mppHist T Z n ω, mppNext T Z n ω)
        else mppTailMean T Z P n g ω t) =
      mppTailMean T Z P n g ω (T n ω) +
        mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω := by
  have hY := measurable_mppHist hT hZ n
  have hX := measurable_mppNext hT hZ n
  filter_upwards [hatom, ae_condDistrib_markedSurvival_ne_zero (P := P) hY hX,
    ae_integrable_condDistrib_mppNext hT hZ n hg hgi] with ω hω hgood hint t hnt ht
  set κ := condDistrib (mppNext T Z n) (mppHist T Z n) P with hκ
  set V : ℝ≥0∞ × E → ℝ := fun q => g (mppHist T Z n ω, q) -
    markedTailMean (κ (mppHist T Z n ω)) (fun q => g (mppHist T Z n ω, q)) q.1 with hV
  have hVm : Measurable V := (hg.comp measurable_prodMk_left).sub
    ((measurable_markedTailMean (hg.comp measurable_prodMk_left)).comp measurable_fst)
  have hw : (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2)) =
      (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator V := by
    funext q
    simp only [mppStratumIntegrand, indicator_apply, mem_prod, mem_Ioc, mem_univ, and_true,
      hV, mppTailMean, hκ]
  have hlt : T n ω < T (n + 1) ω := (hinc ω n).elim id fun h => h ▸
    lt_top_iff_ne_top.2 (ne_top_of_le_ne_top ht hnt)
  have key := markedTailMean_representation_of_integrable (G := κ (mppHist T Z n ω))
    (h := fun q => g (mppHist T Z n ω, q)) hω (hg.comp measurable_prodMk_left) hint
    (p := mppNext T Z n ω) hgood hlt hnt ht
  rw [mppCompensatedIntegral, hw, setIntegral_mppCounting_stratum (hinc ω) n t hVm,
    setIntegral_mppCompensator_stratum (hinc ω) n t V]
  simp only [mppTailMean, ← hκ]
  have hind : (if T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤ then V (mppNext T Z n ω) else 0) =
      (Ioc (T n ω) t ×ˢ univ).indicator V (mppNext T Z n ω) := by
    by_cases h1 : T (n + 1) ω ≤ t
    · rw [ite_eq_left ⟨h1, ne_top_of_le_ne_top ht h1⟩, indicator_of_mem]
      exact ⟨⟨hlt, h1⟩, trivial⟩
    · rw [ite_eq_right (fun h => h1 h.1), indicator_of_notMem]
      exact fun h => h1 h.1.2
  rw [hind]
  refine key.trans ?_
  simp only [hV, mppNext]
  ring

/-- **Representation on a stratum, pathwise** (Chou–Meyer 1975; Jacod 1975, §4). Assume the
conditional law `Gₙ(Yₙ)` of the next point has no atoms in time, almost surely. Then almost surely,
for every finite `t ≥ Tₙ`, the conditional expectation of `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` given `𝓕_t` on
`{Tₙ ≤ t}` (`g(Yₙ, Tₙ₊₁, Zₙ₊₁)` on `{Tₙ₊₁ ≤ t}`, the tail mean `mₙ(t)` on `{t < Tₙ₊₁}`) is
`mₙ(Tₙ) + ∫_{[0, t] × E} Wₙ d(ξ - ν)`, with the predictable integrand
`Wₙ(s, z) = 1{Tₙ < s ≤ Tₙ₊₁} (g(Yₙ, s, z) - mₙ(s))` (`mppStratumIntegrand`). -/
theorem ae_mppStratum_representation (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C)
    (hatom : ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0) :
    ∀ᵐ ω ∂P, ∀ t, T n ω ≤ t → t ≠ ⊤ →
      (if T (n + 1) ω ≤ t then g (mppHist T Z n ω, mppNext T Z n ω)
        else mppTailMean T Z P n g ω t) =
      mppTailMean T Z P n g ω (T n ω) +
        mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω :=
  ae_mppStratum_representation_of_integrable hT hZ hinc n hg
    (integrable_mppNext_of_bound hT hZ n hg hC) hatom

/-! ### Conditional expectations of functions of finitely many points -/

omit [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure P] in
/-- **Before `Tₙ₊₁`, the past is the history `Yₙ₊₁`**. For `F ∈ 𝓕_t`, the event
`F ∩ {t < Tₙ₊₁}` is `{Yₙ₊₁ ∈ D}` for a measurable `D`. The proof iterates the fixed-time trace
reduction in `mppFiltration_le_comapOn`, analogous to the argument in the proof of Jacod's
Lemma 3.2 (1975). -/
theorem exists_mppHist_preimage_eq_inter_lt (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (t : ℝ≥0∞) {F : Set Ω} (hF : MeasurableSet[mppFiltration hT hZ t] F) (n : ℕ) :
    ∃ D : Set (Fin (n + 2) → ℝ≥0∞ × E), MeasurableSet D ∧
      F ∩ {ω | t < T (n + 1) ω} = mppHist T Z (n + 1) ⁻¹' D := by
  induction n with
  | zero =>
    obtain ⟨C, hC, hFC⟩ := mppFiltration_le_comapOn hT hZ 0 t F hF
    refine ⟨{y | (fun i : Fin 1 => y (Fin.castLE (by omega) i)) ∈ C ∧ t < (y 1).1}, ?_, ?_⟩
    · exact ((Measurable.of_eval fun i => measurable_pi_apply _) hC).inter
        (measurableSet_lt measurable_const (measurable_fst.comp
          (measurable_pi_apply (X := fun _ : Fin (0 + 2) => ℝ≥0∞ × E) 1)))
    · have hS : mppStratum T 0 t = {ω | t < T 1 ω} := by
        ext ω
        simp only [mppStratum, true_or, true_and, mem_ofPred_eq, zero_add]
        exact ⟨fun h => h.2, fun h => ⟨hinc ω, h⟩⟩
      have := hFC
      rw [hS] at this
      rw [this]
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      rfl
  | succ n ih =>
    obtain ⟨D, hD, hFD⟩ := ih
    obtain ⟨C, hC, hFC⟩ := mppFiltration_le_comapOn hT hZ (n + 1) t F hF
    set init : (Fin (n + 3) → ℝ≥0∞ × E) → (Fin (n + 2) → ℝ≥0∞ × E) :=
      fun y i => y i.castSucc with hinit
    have hinitm : Measurable init := Measurable.of_eval fun i => measurable_pi_apply _
    have hYinit : ∀ ω, init (mppHist T Z (n + 2) ω) = mppHist T Z (n + 1) ω := fun ω => rfl
    refine ⟨init ⁻¹' D ∪ (init ⁻¹' C ∩
      ({y | (y ⟨n + 1, by omega⟩).1 ≤ t} ∩ {y | t < (y ⟨n + 2, by omega⟩).1})),
      (hinitm hD).union ((hinitm hC).inter (MeasurableSet.inter
        (measurableSet_le (measurable_fst.comp
          (measurable_pi_apply (X := fun _ : Fin (n + 1 + 2) => ℝ≥0∞ × E) _)) measurable_const)
        (measurableSet_lt measurable_const (measurable_fst.comp
          (measurable_pi_apply (X := fun _ : Fin (n + 1 + 2) => ℝ≥0∞ × E) _))))), ?_⟩
    have hS : mppStratum T (n + 1) t = {ω | T (n + 1) ω ≤ t ∧ t < T (n + 2) ω} := by
      ext ω
      simp only [mppStratum, mem_ofPred_eq, Nat.add_one_ne_zero, false_or]
      exact ⟨fun h => h.2, fun h => ⟨hinc ω, h⟩⟩
    rw [hS] at hFC
    ext ω
    have h1 := Set.ext_iff.1 hFD ω
    have h2 := Set.ext_iff.1 hFC ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq] at h1 h2
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq, hYinit]
    have e1 : (mppHist T Z (n + 2) ω ⟨n + 1, by omega⟩).1 = T (n + 1) ω := rfl
    have e2 : (mppHist T Z (n + 2) ω ⟨n + 2, by omega⟩).1 = T (n + 2) ω := rfl
    rw [e1, e2]
    constructor
    · rintro ⟨hF', hlt⟩
      by_cases h : t < T (n + 1) ω
      · exact Or.inl (h1.1 ⟨hF', h⟩)
      · exact Or.inr ⟨(h2.1 ⟨hF', not_lt.1 h, hlt⟩).1, not_lt.1 h, hlt⟩
    · rintro (h | ⟨hC', hle, hlt⟩)
      · obtain ⟨hF', hlt⟩ := h1.2 h
        exact ⟨hF', hlt.trans_le (mppTime_le_of_mem_mppIncreasing (hinc ω) (by omega))⟩
      · exact ⟨(h2.2 ⟨hC', hle, hlt⟩).1, hlt⟩

variable (T Z P) in
/-- The conditional mean `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | Yₙ = y]`, computed with the conditional law of the
next point. -/
noncomputable def mppMean (n : ℕ) (g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ)
    (y : Fin (n + 1) → ℝ≥0∞ × E) : ℝ :=
  ∫ q, g (y, q) ∂(condDistrib (mppNext T Z n) (mppHist T Z n) P y)

theorem measurable_mppMean (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ}
    (hg : Measurable g) : Measurable (mppMean T Z P n g) :=
  (hg.stronglyMeasurable.integral_kernel_prod_right'
    (κ := condDistrib (mppNext T Z n) (mppHist T Z n) P)).measurable

theorem abs_mppMean_le (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (y : Fin (n + 1) → ℝ≥0∞ × E) : |mppMean T Z P n g y| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := condDistrib (mppNext T Z n) (mppHist T Z n) P y)
    (f := fun q => g (y, q)) (C := C) (ae_of_all _ fun q => (Real.norm_eq_abs _).trans_le (hC _))
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [probReal_univ, mul_one]

/-- **Integrating out the next point, integrable case**: the conditional mean `mppMean` agrees
with `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` when integrated over events determined by `Yₙ`. -/
theorem setIntegral_preimage_mppHist_eq_mppMean_of_integrable (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P)
    {D : Set (Fin (n + 1) → ℝ≥0∞ × E)} (hD : MeasurableSet D) :
    ∫ ω in mppHist T Z n ⁻¹' D, g (mppHist T Z n ω, mppNext T Z n ω) ∂P =
      ∫ ω in mppHist T Z n ⁻¹' D, mppMean T Z P n g (mppHist T Z n ω) ∂P := by
  have hY := measurable_mppHist hT hZ n
  have hX := measurable_mppNext hT hZ n
  have hYX : Measurable fun ω => (mppHist T Z n ω, mppNext T Z n ω) := hY.prodMk hX
  set κ := condDistrib (mppNext T Z n) (mppHist T Z n) P with hκ
  have hlaw : P.map (fun ω => (mppHist T Z n ω, mppNext T Z n ω)) = P.map (mppHist T Z n) ⊗ₘ κ :=
    (compProd_map_condDistrib hY.aemeasurable hX.aemeasurable).symm
  have hgD : Measurable ((D ×ˢ univ).indicator g) :=
    hg.indicator (hD.prod MeasurableSet.univ)
  have hint : Integrable ((D ×ˢ (univ : Set (ℝ≥0∞ × E))).indicator g)
      (P.map (mppHist T Z n) ⊗ₘ κ) :=
    (integrable_compProd_condDistrib_mppNext hT hZ n hg hgi).indicator
      (hD.prod MeasurableSet.univ)
  rw [← integral_indicator (hY hD), ← integral_indicator (hY hD)]
  have e1 : (fun ω => (mppHist T Z n ⁻¹' D).indicator
      (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) ω) =
      fun ω => (D ×ˢ univ).indicator g (mppHist T Z n ω, mppNext T Z n ω) := by
    funext ω
    by_cases hω : mppHist T Z n ω ∈ D
    · rw [indicator_of_mem (show ω ∈ mppHist T Z n ⁻¹' D from hω),
        indicator_of_mem (show (mppHist T Z n ω, mppNext T Z n ω) ∈ D ×ˢ univ from ⟨hω, trivial⟩)]
    · rw [indicator_of_notMem (show ω ∉ mppHist T Z n ⁻¹' D from hω),
        indicator_of_notMem (show (mppHist T Z n ω, mppNext T Z n ω) ∉ D ×ˢ univ from
          fun h => hω h.1)]
  have e2 : (fun ω => (mppHist T Z n ⁻¹' D).indicator
      (fun ω => mppMean T Z P n g (mppHist T Z n ω)) ω) =
      fun ω => D.indicator (mppMean T Z P n g) (mppHist T Z n ω) := by
    funext ω
    by_cases hω : mppHist T Z n ω ∈ D
    · rw [indicator_of_mem (show ω ∈ mppHist T Z n ⁻¹' D from hω), indicator_of_mem hω]
    · rw [indicator_of_notMem (show ω ∉ mppHist T Z n ⁻¹' D from hω), indicator_of_notMem hω]
  rw [e1, e2, ← integral_map (f := (D ×ˢ univ).indicator g) hYX.aemeasurable
    hgD.aestronglyMeasurable, hlaw,
    Measure.integral_compProd hint, ← integral_map (f := D.indicator (mppMean T Z P n g))
      hY.aemeasurable
      ((measurable_mppMean n hg).indicator hD).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ D
  · simp only [indicator_of_mem hy, mppMean, ← hκ]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [indicator_of_mem (show (y, q) ∈ D ×ˢ (univ : Set (ℝ≥0∞ × E)) from ⟨hy, trivial⟩)]
  · simp only [indicator_of_notMem hy]
    refine (integral_eq_zero_of_ae (ae_of_all _ fun q => ?_))
    exact indicator_of_notMem (fun (h : (y, q) ∈ D ×ˢ (univ : Set (ℝ≥0∞ × E))) => hy h.1) _

/-- **Integrating out the next point**: `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁); Yₙ ∈ D] = E[g'(Yₙ); Yₙ ∈ D]`, with
`g'(y) = E[g(y, Tₙ₊₁, Zₙ₊₁) | Yₙ = y]`. -/
theorem setIntegral_preimage_mppHist_eq_mppMean (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {D : Set (Fin (n + 1) → ℝ≥0∞ × E)} (hD : MeasurableSet D) :
    ∫ ω in mppHist T Z n ⁻¹' D, g (mppHist T Z n ω, mppNext T Z n ω) ∂P =
      ∫ ω in mppHist T Z n ⁻¹' D, mppMean T Z P n g (mppHist T Z n ω) ∂P :=
  setIntegral_preimage_mppHist_eq_mppMean_of_integrable hT hZ n hg
    (integrable_mppNext_of_bound hT hZ n hg hC) hD

variable (T Z P) in
/-- The integrand obtained by integrating out the last point:
`g'(Yₘ, Tₘ₊₁, Zₘ₊₁) = E[g(Yₘ₊₁, Tₘ₊₂, Zₘ₊₂) | Yₘ₊₁]`. -/
noncomputable def mppPrevIntegrand (m : ℕ) (g : (Fin (m + 2) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ)
    (x : (Fin (m + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) : ℝ :=
  mppMean T Z P (m + 1) g (Fin.snoc (α := fun _ => ℝ≥0∞ × E) x.1 x.2)

theorem measurable_mppPrevIntegrand (m : ℕ)
    {g : (Fin (m + 2) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) :
    Measurable (mppPrevIntegrand T Z P m g) :=
  (measurable_mppMean (P := P) (m + 1) hg).comp (measurable_snoc_prod m)

variable (T Z P) in
/-- **The explicit martingale `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]`.** After `Tₙ₊₁` it is the terminal
value; on the stratum `{Tₙ ≤ t < Tₙ₊₁}` it is the tail mean; before `Tₙ` one integrates out the
last point and recurses. -/
noncomputable def mppCondExpProcess :
    (n : ℕ) → ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) → ℝ≥0∞ → Ω → ℝ
  | 0, g, t, ω => if T 1 ω ≤ t then g (mppHist T Z 0 ω, mppNext T Z 0 ω)
      else mppTailMean T Z P 0 g ω t
  | m + 1, g, t, ω => if T (m + 1) ω ≤ t then
      (if T (m + 2) ω ≤ t then g (mppHist T Z (m + 1) ω, mppNext T Z (m + 1) ω)
        else mppTailMean T Z P (m + 1) g ω t)
      else mppCondExpProcess m (mppPrevIntegrand T Z P m g) t ω

theorem abs_mppCondExpProcess_le (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ}
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (t : ℝ≥0∞) (ω : Ω) :
    |mppCondExpProcess T Z P n g t ω| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => (0, Classical.arbitrary E),
    (0, Classical.arbitrary E)))
  induction n with
  | zero =>
    simp only [mppCondExpProcess]
    split_ifs
    · exact hC _
    · exact abs_markedTailMean_le (fun q => hC _) hC0 t
  | succ m ih =>
    simp only [mppCondExpProcess]
    split_ifs
    · exact hC _
    · exact abs_markedTailMean_le (fun q => hC _) hC0 t
    · exact ih (g := mppPrevIntegrand T Z P m g) fun x => abs_mppMean_le (m + 1) hC _

theorem measurable_mppCondExpProcess (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    Measurable[mppFiltration hT hZ t] (mppCondExpProcess T Z P n g t) := by
  induction n with
  | zero =>
    set D : Set Ω := {ω | T 1 ω ≤ t ∧ T 1 ω ≠ ⊤} with hDdef
    have hD : MeasurableSet[mppFiltration hT hZ t] D :=
      measurableSet_mppFiltration_le_ne_top hT hZ hinc 1 le_rfl
    set m : (Fin 1 → ℝ≥0∞ × E) → ℝ := fun y => markedTailMean
      (condDistrib (mppNext T Z 0) (mppHist T Z 0) P y) (fun q => g (y, q)) t with hmdef
    have hm : Measurable m := measurable_markedTailMean_kernel _ hg t
    have hMeq : mppCondExpProcess T Z P 0 g t =
        D.indicator (fun ω => g (mppHist T Z 0 ω, mppNext T Z 0 ω)) +
          Dᶜ.indicator (m ∘ mppHist T Z 0) := by
      funext ω
      have hDeq : T 1 ω ≤ t ↔ ω ∈ D :=
        ⟨fun h => ⟨h, ne_top_of_le_ne_top ht h⟩, fun h => h.1⟩
      simp only [mppCondExpProcess, Pi.add_apply, indicator_apply, mem_compl_iff, ← hDeq,
        mppTailMean, Function.comp_apply, hmdef]
      split_ifs <;> simp
    rw [hMeq]
    refine Measurable.add (measurable_indicator_of_comapOn_id_real hD ?_)
      (Measurable.indicator (hm.comp (measurable_mppHist_zero hT hZ t)) hD.compl)
    have h1 := measurable_comapOn_mppFiltration_mppHist hT hZ hinc 1 t
    have hfeq : (fun ω => g (mppHist T Z 0 ω, mppNext T Z 0 ω)) =
        (fun y : Fin 2 → ℝ≥0∞ × E => g ((fun _ : Fin 1 => y 0), y 1)) ∘ mppHist T Z 1 := by
      funext ω
      simp only [Function.comp_apply]
      congr 2
      funext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    rw [hfeq]
    exact (hg.comp ((Measurable.of_eval fun _ => measurable_pi_apply 0).prodMk
      (measurable_pi_apply 1))).comp h1
  | succ m ih =>
    set 𝓕 := mppFiltration hT hZ with h𝓕
    set D : Set Ω := {ω | T (m + 1) ω ≤ t ∧ T (m + 1) ω ≠ ⊤} with hDdef
    set A : Set Ω := {ω | T (m + 2) ω ≤ t ∧ T (m + 2) ω ≠ ⊤} with hAdef
    have hD : MeasurableSet[𝓕 t] D := measurableSet_mppFiltration_le_ne_top hT hZ hinc _ le_rfl
    have hA : MeasurableSet[𝓕 t] A := measurableSet_mppFiltration_le_ne_top hT hZ hinc _ le_rfl
    set mt : (Fin (m + 2) → ℝ≥0∞ × E) → ℝ := fun y => markedTailMean
      (condDistrib (mppNext T Z (m + 1)) (mppHist T Z (m + 1)) P y) (fun q => g (y, q)) t
      with hmdef
    have hm : Measurable mt := measurable_markedTailMean_kernel _ hg t
    have hMeq : mppCondExpProcess T Z P (m + 1) g t =
        A.indicator (fun ω => g (mppHist T Z (m + 1) ω, mppNext T Z (m + 1) ω)) +
          D.indicator (Aᶜ.indicator (mt ∘ mppHist T Z (m + 1))) +
          Dᶜ.indicator (mppCondExpProcess T Z P m (mppPrevIntegrand T Z P m g) t) := by
      funext ω
      have hmono : T (m + 1) ω ≤ T (m + 2) ω :=
        (hinc ω (m + 1)).elim le_of_lt fun h => h ▸ le_top
      have hDeq : T (m + 1) ω ≤ t ↔ ω ∈ D :=
        ⟨fun h => ⟨h, ne_top_of_le_ne_top ht h⟩, fun h => h.1⟩
      have hAeq : T (m + 2) ω ≤ t ↔ ω ∈ A :=
        ⟨fun h => ⟨h, ne_top_of_le_ne_top ht h⟩, fun h => h.1⟩
      simp only [mppCondExpProcess, Pi.add_apply, indicator_apply, mem_compl_iff, ← hDeq,
        ← hAeq, mppTailMean, Function.comp_apply, hmdef]
      by_cases h1 : T (m + 1) ω ≤ t
      · by_cases h2 : T (m + 2) ω ≤ t
        · simp [h1, h2]
        · simp [h1, h2]
      · have h2 : ¬ T (m + 2) ω ≤ t := fun h => h1 (hmono.trans h)
        simp [h1, h2]
    rw [hMeq]
    refine Measurable.add (Measurable.add (measurable_indicator_of_comapOn_id_real hA ?_)
      (measurable_indicator_of_comapOn_id_real hD ?_))
      (Measurable.indicator (ih (measurable_mppPrevIntegrand m hg)) hD.compl)
    · have h1 := measurable_comapOn_mppFiltration_mppHist hT hZ hinc (m + 2) t
      have hfeq : (fun ω => g (mppHist T Z (m + 1) ω, mppNext T Z (m + 1) ω)) =
          (fun y : Fin (m + 3) → ℝ≥0∞ × E => g ((fun i : Fin (m + 2) => y i.castSucc),
            y (Fin.last _))) ∘ mppHist T Z (m + 2) := by
        funext ω
        rfl
      have hgm : Measurable (fun y : Fin (m + 3) → ℝ≥0∞ × E =>
          g ((fun i : Fin (m + 2) => y i.castSucc), y (Fin.last _))) :=
        hg.comp ((Measurable.of_eval fun i => measurable_pi_apply i.castSucc).prodMk
          (measurable_pi_apply (Fin.last _)))
      rw [hfeq]
      exact hgm.comp h1
    · have h1 := measurable_comapOn_mppFiltration_mppHist hT hZ hinc (m + 1) t
      refine Measurable.indicator (hm.comp h1) ⟨Aᶜ, hA.compl, ?_⟩
      rw [preimage_id]

/-- **Explicit conditional expectations of functions of finitely many points**. For bounded
measurable `g` and `t < ∞`, `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t] = mppCondExpProcess n g t` almost surely.
The proof iterates conditional expectations at earlier histories and uses
`setIntegral_mppStratum_eq_mppTailMean` on the stratum of the next point. -/
theorem condExp_mppCondExpProcess (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    mppCondExpProcess T Z P n g t =ᵐ[P]
      P[fun ω => g (mppHist T Z n ω, mppNext T Z n ω) | mppFiltration hT hZ t] := by
  induction n generalizing C with
  | zero => exact condExp_mppFirstJump hT hZ hinc hg hC ht
  | succ m ih =>
    set 𝓕 := mppFiltration hT hZ with h𝓕
    set g' := mppPrevIntegrand T Z P m g with hg'
    have hg'm : Measurable g' := measurable_mppPrevIntegrand m hg
    have hg'C : ∀ x, |g' x| ≤ C := fun x => abs_mppMean_le (m + 1) hC _
    have IH := ih hg'm hg'C
    set M := mppCondExpProcess T Z P (m + 1) g t with hMdef
    set f : Ω → ℝ := fun ω => g (mppHist T Z (m + 1) ω, mppNext T Z (m + 1) ω) with hfdef
    have hY := measurable_mppHist hT hZ (m + 1)
    have hX := measurable_mppNext hT hZ (m + 1)
    have hfm : Measurable f := hg.comp (hY.prodMk hX)
    have hMm : Measurable[𝓕 t] M := measurable_mppCondExpProcess hT hZ hinc (m + 1) hg ht
    have hint : ∀ φ : Ω → ℝ, Measurable φ → (∀ ω, |φ ω| ≤ C) → Integrable φ P := fun φ hφ hφC =>
      ⟨hφ.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hφC x))⟩
    have hMi : Integrable M P :=
      hint M (hMm.mono (𝓕.le t) le_rfl) (abs_mppCondExpProcess_le (m + 1) hC t)
    have hfi : Integrable f P := hint f hfm fun ω => hC _
    have hf'i : Integrable (fun ω => g' (mppHist T Z m ω, mppNext T Z m ω)) P :=
      hint _ (hg'm.comp ((measurable_mppHist hT hZ m).prodMk (measurable_mppNext hT hZ m)))
        fun ω => hg'C _
    refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) hfi
      (fun s _ _ => hMi.integrableOn) (fun s hs _ => ?_) hMm.aestronglyMeasurable
    have hsm : MeasurableSet s := 𝓕.le t s hs
    set A : Set Ω := {ω | t < T (m + 2) ω}ᶜ with hAdef
    set B : Set Ω := {ω | t < T (m + 1) ω} with hBdef
    have hAt : MeasurableSet[𝓕 t] A := (measurableSet_lt_mppFiltration hT hZ hinc _ t).compl
    have hBt : MeasurableSet[𝓕 t] B := measurableSet_lt_mppFiltration hT hZ hinc _ t
    have hAm : MeasurableSet A := 𝓕.le t A hAt
    have hBm : MeasurableSet B := 𝓕.le t B hBt
    have hmono : ∀ ω, T (m + 1) ω ≤ T (m + 2) ω := fun ω =>
      (hinc ω (m + 1)).elim le_of_lt fun h => h ▸ le_top
    have hS : s ∩ Aᶜ ∩ Bᶜ = s ∩ mppStratum T (m + 1) t := by
      ext ω
      simp only [hAdef, hBdef, mppStratum, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
        not_lt, Nat.add_one_ne_zero, false_or]
      exact ⟨fun h => ⟨h.1.1, hinc ω, h.2, not_le.1 h.1.2⟩,
        fun h => ⟨⟨h.1, not_le.2 h.2.2.2⟩, h.2.2.1⟩⟩
    have hB : s ∩ Aᶜ ∩ B = s ∩ B := by
      ext ω
      simp only [hAdef, hBdef, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_not]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le (hmono ω)⟩, h.2⟩⟩
    have hsplit : ∀ φ : Ω → ℝ, Integrable φ P → ∫ ω in s, φ ω ∂P =
        ∫ ω in s ∩ A, φ ω ∂P + (∫ ω in s ∩ mppStratum T (m + 1) t, φ ω ∂P +
          ∫ ω in s ∩ B, φ ω ∂P) := by
      intro φ hφ
      rw [← hS, ← hB]
      conv_lhs => rw [← inter_union_compl s A]
      rw [setIntegral_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
        (hsm.inter hAm.compl) hφ.integrableOn hφ.integrableOn]
      congr 1
      conv_lhs => rw [← inter_union_compl (s ∩ Aᶜ) B]
      rw [setIntegral_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
        ((hsm.inter hAm.compl).inter hBm.compl) hφ.integrableOn hφ.integrableOn, add_comm]
    rw [hsplit M hMi, hsplit f hfi]
    congr 1
    · refine setIntegral_congr_fun (hsm.inter hAm) fun ω hω => ?_
      have h2 : T (m + 2) ω ≤ t := not_lt.1 hω.2
      have h1 : T (m + 1) ω ≤ t := (hmono ω).trans h2
      simp only [hMdef, mppCondExpProcess, h1, h2, ↓reduceIte, hfdef]
    congr 1
    · rw [setIntegral_mppStratum_eq_mppTailMean hT hZ hinc (m + 1) hg hC t hs]
      refine setIntegral_congr_fun (hS ▸ (hsm.inter hAm.compl).inter hBm.compl)
        fun ω hω => ?_
      obtain ⟨-, -, h1, h2⟩ := hω
      have h1' : T (m + 1) ω ≤ t := h1.resolve_left (Nat.add_one_ne_zero m)
      simp only [hMdef, mppCondExpProcess, h1', not_le.2 h2, ↓reduceIte]
    · obtain ⟨D, hD, hsD⟩ := exists_mppHist_preimage_eq_inter_lt hT hZ hinc t hs m
      have e1 : ∫ ω in s ∩ B, M ω ∂P =
          ∫ ω in s ∩ B, (P[fun ω => g' (mppHist T Z m ω, mppNext T Z m ω) | 𝓕 t]) ω ∂P := by
        refine setIntegral_congr_ae (hsm.inter hBm) ?_
        filter_upwards [IH] with ω hω hωs
        have h1 : ¬ T (m + 1) ω ≤ t := not_le.2 hωs.2
        simp only [hMdef, mppCondExpProcess, h1, ↓reduceIte]
        exact hω
      rw [e1, setIntegral_condExp (𝓕.le t) hf'i (hs.inter hBt)]
      have e2 : ∀ ω, g' (mppHist T Z m ω, mppNext T Z m ω) =
          mppMean T Z P (m + 1) g (mppHist T Z (m + 1) ω) := fun ω => by
        rw [hg', mppPrevIntegrand, mppHist_succ]
      simp only [e2]
      rw [hsD, setIntegral_preimage_mppHist_eq_mppMean hT hZ (m + 1) hg hC hD]

/-! ### Assembling the strata -/

theorem mppCondExpProcess_of_le (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) (g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) {t : ℝ≥0∞} {ω : Ω}
    (h : T (n + 1) ω ≤ t) :
    mppCondExpProcess T Z P n g t ω = g (mppHist T Z n ω, mppNext T Z n ω) := by
  rcases n with _ | m
  · simp only [mppCondExpProcess, zero_add] at h ⊢
    simp only [h, ↓reduceIte]
  · have h1 : T (m + 1) ω ≤ t :=
      (mppTime_le_of_mem_mppIncreasing (hinc ω) (Nat.le_succ (m + 1))).trans h
    simp only [mppCondExpProcess, h1, h, ↓reduceIte]

theorem mppCondExpProcess_succ_of_lt (m : ℕ)
    (g : (Fin (m + 2) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) {t : ℝ≥0∞} {ω : Ω}
    (h : t < T (m + 1) ω) :
    mppCondExpProcess T Z P (m + 1) g t ω =
      mppCondExpProcess T Z P m (mppPrevIntegrand T Z P m g) t ω := by
  simp only [mppCondExpProcess, not_le.2 h, ↓reduceIte]

/-- Before the `n`-th point, the stratum integral vanishes. -/
theorem mppCompensatedIntegral_mppStratumIntegrand_of_le
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (n : ℕ)
    (g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) {t : ℝ≥0∞} {ω : Ω} (h : t ≤ T n ω)
    (hg : Measurable g) :
    mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω = 0 := by
  set V : ℝ≥0∞ × E → ℝ := fun q => g (mppHist T Z n ω, q) -
    mppTailMean T Z P n g ω q.1 with hV
  have hVm : Measurable V := (hg.comp measurable_prodMk_left).sub
    ((measurable_markedTailMean (hg.comp measurable_prodMk_left)).comp measurable_fst)
  have hw : (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2)) =
      (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator V := by
    funext q
    simp only [mppStratumIntegrand, indicator_apply, mem_prod, mem_Ioc, mem_univ, and_true, hV]
  rw [mppCompensatedIntegral, hw, setIntegral_mppCounting_stratum (hinc ω) n t hVm,
    setIntegral_mppCompensator_stratum (hinc ω) n t V]
  have h1 : ¬ (T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤) := fun h' =>
    ((hinc ω n).resolve_right h'.2).not_ge (h'.1.trans h)
  have h2 : Ioc (T n ω) (min t (T (n + 1) ω)) = ∅ :=
    Ioc_eq_empty (not_lt.2 ((min_le_left _ _).trans h))
  rw [ite_eq_right (fun h' => absurd h' h1), h2, empty_prod, Measure.restrict_empty,
    integral_zero_measure, sub_zero]

/-- Almost surely, the conditional law of the next point charges only times after the current
one, so the tail mean at the current time is the full conditional mean. -/
theorem ae_mppTailMean_mppTime_eq_mppMean (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (k : ℕ) (g : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) :
    ∀ᵐ ω ∂P, T k ω ≠ ⊤ →
      mppTailMean T Z P k g ω (T k ω) = mppMean T Z P k g (mppHist T Z k ω) := by
  have hY := measurable_mppHist hT hZ k
  have hX := measurable_mppNext hT hZ k
  set κ := condDistrib (mppNext T Z k) (mppHist T Z k) P with hκ
  set p : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → Prop := fun x =>
    (x.1 (Fin.last k)).1 = ⊤ ∨ (x.1 (Fin.last k)).1 < x.2.1 with hp
  have hpm : MeasurableSet {x | p x} := by
    have hl : Measurable fun x : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
        (x.1 (Fin.last k)).1 :=
      measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst)
    exact (hl (measurableSet_singleton ⊤)).union
      (measurableSet_lt hl (measurable_fst.comp measurable_snd))
  have hjoint : ∀ᵐ x ∂(P.map (mppHist T Z k) ⊗ₘ κ), p x := by
    rw [compProd_map_condDistrib hY.aemeasurable hX.aemeasurable,
      ae_map_iff (hY.prodMk hX).aemeasurable hpm]
    refine ae_of_all _ fun ω => ?_
    simp only [hp, mppHist, mppNext, Fin.val_last]
    rcases hinc ω k with h | h
    · exact Or.inr h
    · by_cases hk : T k ω = ⊤
      · exact Or.inl hk
      · exact Or.inr (h ▸ lt_top_iff_ne_top.2 hk)
  have h2 := Measure.ae_ae_of_ae_compProd hjoint
  filter_upwards [ae_of_ae_map hY.aemeasurable h2] with ω hω hk
  set y := mppHist T Z k ω with hy
  have hyk : (y (Fin.last k)).1 = T k ω := by simp [hy, mppHist]
  have hnull : κ y (Iic (T k ω) ×ˢ univ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hω] with q hq hmem
    rcases hq with hq | hq
    · exact hk (hyk ▸ hq)
    · exact absurd hmem.1 (not_le.2 (hyk ▸ hq))
  have hae : (Ioi (T k ω) ×ˢ (univ : Set E)) =ᵐ[κ y] univ := by
    rw [ae_eq_univ]
    have : (Ioi (T k ω) ×ˢ (univ : Set E))ᶜ = Iic (T k ω) ×ˢ univ := by
      ext q
      simp
    rw [this, hnull]
  simp only [mppTailMean, mppMean, markedTailMean, ← hκ, ← hy]
  rw [setIntegral_congr_set hae, setIntegral_univ, measure_congr hae, measure_univ,
    ENNReal.toReal_one, div_one]

variable (T Z P) in
/-- The sum of the stratum integrals `∑_{k ≤ n} ∫_{[0, t] × E} W_k d(ξ - ν)`, where `W_n` is the
stratum integrand of `g` and `W_k`, `k < n`, those of the integrands obtained by integrating out
the later points. -/
noncomputable def mppRepIntegral :
    (n : ℕ) → ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) → ℝ≥0∞ → Ω → ℝ
  | 0, g, t, ω => mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P 0 g) (Iic t ×ˢ univ) ω
  | m + 1, g, t, ω => mppRepIntegral m (mppPrevIntegrand T Z P m g) t ω +
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P (m + 1) g) (Iic t ×ˢ univ) ω

/-- **Martingale representation for functions of finitely many points, pathwise** (Jacod 1975,
Theorem 5.4, in the bounded case; Chou–Meyer 1975; Boel–Varaiya–Wong 1975). Assume that the
conditional laws of the points have no atoms in time. Then almost surely, for every finite
`t ≥ T₀`, the explicit version `M_t = mppCondExpProcess n g t` of `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]`
satisfies `M_t = M_{T₀} + ∑_{k ≤ n} ∫_{[0, t] × E} W_k d(ξ - ν)`, with predictable stratum
integrands `W_k` (`mppRepIntegral`). -/
theorem ae_mppCondExpProcess_representation (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, T 0 ω ≤ t → t ≠ ⊤ →
      mppCondExpProcess T Z P n g t ω =
        mppCondExpProcess T Z P n g (T 0 ω) ω + mppRepIntegral T Z P n g t ω := by
  induction n generalizing C with
  | zero =>
    filter_upwards [ae_mppStratum_representation hT hZ hinc 0 hg hC (hatom 0)] with ω hω t h0 ht
    have hT0 : T 0 ω ≠ ⊤ := ne_top_of_le_ne_top ht h0
    have h1 : ¬ T 1 ω ≤ T 0 ω := fun h => (hinc ω 0).elim (fun h' => h'.not_ge h)
      fun h' => hT0 (top_le_iff.1 (h' ▸ h))
    have := hω t h0 ht
    simp only [zero_add] at this
    simp only [mppCondExpProcess, h1, ↓reduceIte, mppRepIntegral]
    exact this
  | succ m ih =>
    set g' := mppPrevIntegrand T Z P m g with hg'
    have hg'm : Measurable g' := measurable_mppPrevIntegrand m hg
    have hg'C : ∀ x, |g' x| ≤ C := fun x => abs_mppMean_le (m + 1) hC _
    filter_upwards [ih hg'm hg'C, ae_mppStratum_representation hT hZ hinc (m + 1) hg hC
      (hatom (m + 1)), ae_mppTailMean_mppTime_eq_mppMean hT hZ hinc (m + 1) g]
      with ω hIH hS hM t h0 ht
    have hT0 : T 0 ω ≠ ⊤ := ne_top_of_le_ne_top ht h0
    have hlt0 : T 0 ω < T (m + 1) ω := by
      have h01 : T 0 ω < T 1 ω := (hinc ω 0).elim id fun h => h ▸ lt_top_iff_ne_top.2 hT0
      exact h01.trans_le (mppTime_le_of_mem_mppIncreasing (hinc ω) (by omega))
    rw [mppCondExpProcess_succ_of_lt m g hlt0]
    simp only [mppRepIntegral]
    by_cases h1 : T (m + 1) ω ≤ t
    · have hne : T (m + 1) ω ≠ ⊤ := ne_top_of_le_ne_top ht h1
      have hval : mppCondExpProcess T Z P (m + 1) g t ω =
          (if T (m + 2) ω ≤ t then g (mppHist T Z (m + 1) ω, mppNext T Z (m + 1) ω)
            else mppTailMean T Z P (m + 1) g ω t) := by
        simp only [mppCondExpProcess, h1, ↓reduceIte]
      have hprev : mppCondExpProcess T Z P m g' t ω =
          mppMean T Z P (m + 1) g (mppHist T Z (m + 1) ω) := by
        rw [mppCondExpProcess_of_le hinc m g' h1, hg', mppPrevIntegrand, mppHist_succ]
      rw [hval, hS t h1 ht, hM hne, ← hprev, hIH t h0 ht, add_assoc]
    · rw [mppCondExpProcess_succ_of_lt m g (not_le.1 h1), hIH t h0 ht,
        mppCompensatedIntegral_mppStratumIntegrand_of_le hinc (m + 1) g (le_of_not_ge h1) hg,
        add_zero]

/-- **Martingale representation of `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]`** (Jacod 1975, Theorem 5.4, in the
bounded case). Under the hypotheses of `ae_mppCondExpProcess_representation`, for every finite
`t`, almost surely on `{T₀ ≤ t}`,
`E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t] = M_{T₀} + ∑_{k ≤ n} ∫_{[0, t] × E} W_k d(ξ - ν)`. -/
theorem condExp_mppRepresentation (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ∀ᵐ ω ∂P, T 0 ω ≤ t →
      (P[fun ω => g (mppHist T Z n ω, mppNext T Z n ω) | mppFiltration hT hZ t]) ω =
        mppCondExpProcess T Z P n g (T 0 ω) ω + mppRepIntegral T Z P n g t ω := by
  filter_upwards [condExp_mppCondExpProcess hT hZ hinc n hg hC ht,
    ae_mppCondExpProcess_representation hT hZ hinc hatom n hg hC] with ω h1 h2 h0
  rw [← h1, h2 t h0 ht]

end MPP

end ProbabilityTheory.MarkedPointProcess
