/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMartingale
public import LeanPool.StochasticAnalysisToolkit.PoissonCompensatorSigned

/-!
# Integrals against a marked point process and its compensator

Let `T₀ ≤ T₁ ≤ ⋯` be points in `[0, ∞]`, strictly increasing while finite, with marks `Zₙ`,
counting measure `ξ = ∑ₙ δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}` (`mppCounting`), natural filtration `𝓕`
(`mppFiltration`) and Jacod's compensator `ν` (`mppCompensator`).

**The counting measure determines the points.** The ground process `X^g(t) = ξ([0, t] × E)`
(`mppGround`) equals `n` on `{Tₙ ≤ t < Tₙ₊₁}`, so `Tₙ₊₁ = inf {t : X^g(t) ≥ n + 1}`, and the
restriction of `ξ` to `{Tₙ₊₁} × E` is the Dirac mass at `(Tₙ₊₁, Zₙ₊₁)` when `Tₙ₊₁ < ∞`. Two
increasing marked sequences with the same counting measure therefore have the same finite points
and the same marks at them.

**Signed integrands.** For a real-valued `f` on `([0, ∞] × Ω) × E`, measurable for the
predictable σ-algebra times the marks, with `E ∫ |f| dν < ∞`: `E ∫ |f| dξ = E ∫ |f| dν`, `f` is
`ξ(ω)`- and `ν(ω)`-integrable for almost every `ω`, both integrals are `P`-integrable, and
`E ∫ f dξ = E ∫ f dν` (Bochner integrals). The same holds on `[0, t] × E`.

**Compensated integrals.** `mppCompensatedIntegral` is `∫_s f dξ - ∫_s f dν`, the integral
against the compensated measure `ξ - ν` written as a difference. It has mean zero on `[0, t] × E`,
and if `E ∫_{[0, t] × E} |f| dν < ∞` for every finite `t`, then `t ↦ ∫_{[0, t] × E} f d(ξ - ν)`
is a martingale for the natural filtration. Its adaptedness rests on the converse of Jacod's
Lemma 3.3 (`measurableSet_inter_mppStratum`): on `{Tₙ ≤ t, Tₙ < ∞}` the history `Yₙ` is
`𝓕_t`-measurable, and a predictable integrand is a function of `Yₙ` on `(Tₙ, Tₙ₊₁]`.

The difference form needs `f` integrable against both `ξ` and `ν`. Jacod's stochastic integral
against `ξ - ν` for integrands with only a square-integrability condition, which is not a
difference of two integrals in general, is not formalised.

## Main results

* `mppGround_eq_of_le_of_lt`, `mppGround_mppTime`: the ground process counts the points.
* `mppTime_succ_eq_sInf`: `Tₙ₊₁` is the first time the ground process reaches `n + 1`.
* `mppCounting_restrict_singleton_prod`, `mppCounting_singleton_prod`: `Zₙ₊₁` is the mark of
  the atom of `ξ` at `Tₙ₊₁`.
* `mppTime_eq_of_mppCounting_eq`, `mppMark_eq_of_mppCounting_eq`: the counting measure
  determines the points and the marks.
* `ae_integrable_mppCounting`, `integrable_integral_mppCounting`,
  `integral_integral_mppCounting_eq`: the compensator identity for signed predictable
  integrands; `integral_setIntegral_mppCounting_Iic_eq` on `[0, t] × E`.
* `mppCompensatedIntegral`, `integral_mppCompensatedIntegral_Iic`: the integral against
  `ξ - ν`, and its mean.
* `measurable_setIntegral_mppCounting_Iic`, `measurable_setIntegral_mppCompensator_Iic`: the
  integral processes are adapted.
* `martingale_mppCompensatedIntegral`: `t ↦ ∫_{[0, t] × E} f d(ξ - ν)` is a martingale.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Theorem 2.1, Lemma 3.3, Proposition 3.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### The counting measure determines the points -/

section Identification

variable {E Ω : Type*} [MeasurableSpace E] {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

variable (T Z) in
/-- The ground process `X^g(t) = ξ([0, t] × E)`: the number of points in `[0, t]`. -/
noncomputable def mppGround (ω : Ω) (t : ℝ≥0∞) : ℝ≥0∞ :=
  mppCounting T Z ω (Iic t ×ˢ univ)

/-- On increasing outcomes, a finite point is strictly after all the earlier ones. -/
theorem mppTime_lt_of_lt {ω : Ω} (hω : ω ∈ mppIncreasing T) {m k : ℕ} (hmk : m < k)
    (hk : T k ω ≠ ⊤) : T m ω < T k ω := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact (monotone_of_mem_mppIncreasing hω (Nat.lt_succ_iff.1 hmk)).trans_lt
    ((hω k).resolve_right hk)

/-- On increasing outcomes, the finite points are distinct. -/
theorem eq_of_mppTime_eq {ω : Ω} (hω : ω ∈ mppIncreasing T) {m k : ℕ}
    (h : T m ω = T k ω) (hk : T k ω ≠ ⊤) : m = k := by
  rcases lt_trichotomy m k with hmk | hmk | hmk
  · exact absurd h (mppTime_lt_of_lt hω hmk hk).ne
  · exact hmk
  · exact absurd h (mppTime_lt_of_lt hω hmk (h ▸ hk)).ne'

/-- **The ground process between two points.** On `{Tₙ ≤ t < Tₙ₊₁}` (`{t < T₁}` for `n = 0`),
`ξ([0, t] × E) = n`. -/
theorem mppGround_eq_of_le_of_lt {ω : Ω} (hω : ω ∈ mppIncreasing T) {n : ℕ} {t : ℝ≥0∞}
    (hle : n = 0 ∨ T n ω ≤ t) (hlt : t < T (n + 1) ω) : mppGround T Z ω t = n := by
  rw [mppGround, mppCounting_apply ω (measurableSet_Iic.prod MeasurableSet.univ)]
  have hm := monotone_of_mem_mppIncreasing hω
  have : (fun j => ((Iic t ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ)).indicator (1 : ℝ≥0∞ × E → ℝ≥0∞)
      (mppNext T Z j ω)) = (Iio n).indicator 1 := by
    funext j
    by_cases hj : j < n
    · rw [indicator_of_mem (show j ∈ Iio n from hj)]
      have h1 : T (j + 1) ω ≤ t := by
        rcases hle with rfl | hle
        · exact absurd hj (Nat.not_lt_zero _)
        · exact (hm (show j + 1 ≤ n by omega)).trans hle
      exact indicator_of_mem (⟨⟨h1, trivial⟩, h1.trans_lt (hlt.trans_le le_top), trivial⟩ :
        mppNext T Z j ω ∈ (Iic t ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ)) _
    · rw [indicator_of_notMem (show j ∉ Iio n from hj)]
      refine indicator_of_notMem (fun h => ?_) _
      have h1 : T (j + 1) ω ≤ t := h.1.1
      exact absurd (hlt.trans_le (hm (show n + 1 ≤ j + 1 by omega))) (not_lt.2 h1)
  rw [this, tsum_eq_sum (s := Finset.range n) fun j hj =>
    indicator_of_notMem (by simpa using hj) _]
  rw [Finset.sum_congr rfl fun j hj => indicator_of_mem (show j ∈ Iio n by simpa using hj) _]
  simp

/-- **The ground process at a point.** If `Tₙ₊₁ < ∞`, then `ξ([0, Tₙ₊₁] × E) = n + 1`. -/
theorem mppGround_mppTime {ω : Ω} (hω : ω ∈ mppIncreasing T) {n : ℕ} (hn : T (n + 1) ω ≠ ⊤) :
    mppGround T Z ω (T (n + 1) ω) = n + 1 := by
  have h := mppGround_eq_of_le_of_lt (Z := Z) hω (n := n + 1) (t := T (n + 1) ω)
    (Or.inr le_rfl) ((hω (n + 1)).elim id fun h => h ▸ lt_top_iff_ne_top.2 hn)
  rw [h]
  push_cast
  rfl

/-- **The points are hitting times of the ground process.** On increasing outcomes,
`Tₙ₊₁ = inf {t : ξ([0, t] × E) ≥ n + 1}` (with `inf ∅ = ∞`). -/
theorem mppTime_succ_eq_sInf {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ) :
    T (n + 1) ω = sInf {t | (n : ℝ≥0∞) + 1 ≤ mppGround T Z ω t} := by
  have : {t | (n : ℝ≥0∞) + 1 ≤ mppGround T Z ω t} =
      {t | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤} := by
    ext t
    exact natCast_add_one_le_mppCounting_iff hω n t
  rw [this]
  by_cases h : T (n + 1) ω = ⊤
  · simp [h]
  · have : {t | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤} = Ici (T (n + 1) ω) := by
      ext t
      simp [h]
    rw [this, csInf_Ici]

/-- **The mark is the mark of the atom.** If `Tₙ₊₁ < ∞`, the counting measure restricted to
`{Tₙ₊₁} × E` is the Dirac mass at `(Tₙ₊₁, Zₙ₊₁)`. -/
theorem mppCounting_restrict_singleton_prod {ω : Ω} (hω : ω ∈ mppIncreasing T) {n : ℕ}
    (hn : T (n + 1) ω ≠ ⊤) :
    (mppCounting T Z ω).restrict ({T (n + 1) ω} ×ˢ univ) = Measure.dirac (mppNext T Z n ω) := by
  ext s hs
  have hS : MeasurableSet ({T (n + 1) ω} ×ˢ (univ : Set E)) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  rw [Measure.restrict_apply hs, mppCounting_apply ω (hs.inter hS), Measure.dirac_apply' _ hs,
    tsum_eq_single n]
  · by_cases h : mppNext T Z n ω ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (⟨⟨h, rfl, trivial⟩, lt_top_iff_ne_top.2 hn,
        trivial⟩ : mppNext T Z n ω ∈ (s ∩ {T (n + 1) ω} ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ))]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' : mppNext T Z n ω ∈
        (s ∩ {T (n + 1) ω} ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ) => h h'.1.1]
  · intro j hj
    refine indicator_of_notMem (fun h => hj ?_) _
    have heq : T (j + 1) ω = T (n + 1) ω := h.1.2.1
    exact Nat.succ_injective (eq_of_mppTime_eq hω heq hn)

/-- If `Tₙ₊₁ < ∞`, then `ξ({Tₙ₊₁} × A) = 1_A(Zₙ₊₁)`. -/
theorem mppCounting_singleton_prod {ω : Ω} (hω : ω ∈ mppIncreasing T) {n : ℕ}
    (hn : T (n + 1) ω ≠ ⊤) {A : Set E} (hA : MeasurableSet A) :
    mppCounting T Z ω ({T (n + 1) ω} ×ˢ A) = A.indicator 1 (Z (n + 1) ω) := by
  have hS : MeasurableSet ({T (n + 1) ω} ×ˢ A) := (measurableSet_singleton _).prod hA
  have h := congrArg (fun μ : Measure (ℝ≥0∞ × E) => μ ({T (n + 1) ω} ×ˢ A))
    (mppCounting_restrict_singleton_prod (Z := Z) hω hn)
  simp only [Measure.restrict_apply hS, prod_inter_prod, inter_self, inter_univ] at h
  rw [h, Measure.dirac_apply' _ hS]
  by_cases hz : Z (n + 1) ω ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem (⟨rfl, hz⟩ : mppNext T Z n ω ∈ {T (n + 1) ω} ×ˢ A)]
    rfl
  · rw [indicator_of_notMem hz,
      indicator_of_notMem fun h' : mppNext T Z n ω ∈ {T (n + 1) ω} ×ˢ A => hz h'.2]

/-- **The counting measure determines the points.** Two increasing sequences of points with the
same counting measure have the same points `Tₙ₊₁`. -/
theorem mppTime_eq_of_mppCounting_eq {T' : ℕ → Ω → ℝ≥0∞} {Z' : ℕ → Ω → E} {ω : Ω}
    (hω : ω ∈ mppIncreasing T) (hω' : ω ∈ mppIncreasing T')
    (h : mppCounting T Z ω = mppCounting T' Z' ω) (n : ℕ) : T (n + 1) ω = T' (n + 1) ω := by
  rw [mppTime_succ_eq_sInf (Z := Z) hω, mppTime_succ_eq_sInf (Z := Z') hω']
  simp only [mppGround, h]

/-- **The counting measure determines the marks.** Two increasing marked sequences with the
same counting measure have the same marks `Zₙ₊₁` at the finite points. -/
theorem mppMark_eq_of_mppCounting_eq [MeasurableSingletonClass E] {T' : ℕ → Ω → ℝ≥0∞}
    {Z' : ℕ → Ω → E} {ω : Ω} (hω : ω ∈ mppIncreasing T) (hω' : ω ∈ mppIncreasing T')
    (h : mppCounting T Z ω = mppCounting T' Z' ω) {n : ℕ} (hn : T (n + 1) ω ≠ ⊤) :
    Z (n + 1) ω = Z' (n + 1) ω := by
  have ht := mppTime_eq_of_mppCounting_eq hω hω' h n
  have h1 := mppCounting_singleton_prod (Z := Z) hω hn
    (measurableSet_singleton (Z (n + 1) ω))
  have h2 := mppCounting_singleton_prod (Z := Z') hω' (ht ▸ hn)
    (measurableSet_singleton (Z (n + 1) ω))
  rw [h, ht, h2, indicator_of_mem (mem_singleton _)] at h1
  by_contra hne
  rw [indicator_of_notMem (fun h' => hne (mem_singleton_iff.1 h').symm)] at h1
  exact zero_ne_one h1

end Identification

/-! ### Integrals against the counting measure and the compensator -/

section Lintegral

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E}

/-- `∫ g dξ = ∑ₙ 1{Tₙ₊₁ < ∞} g(Tₙ₊₁, Zₙ₊₁)`. -/
theorem lintegral_mppCounting (ω : Ω) {g : ℝ≥0∞ × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂(mppCounting T Z ω) = ∑' n, (Iio ⊤ ×ˢ univ).indicator g (mppNext T Z n ω) := by
  rw [mppCounting, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [← lintegral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
    lintegral_dirac' _ (hg.indicator (measurableSet_Iio.prod MeasurableSet.univ))]

/-- `ω ↦ ∫ g(ω, ·) dξ(ω)` is measurable for every measurable `g ≥ 0`. -/
theorem measurable_lintegral_mppCounting (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) {g : Ω × (ℝ≥0∞ × E) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω => ∫⁻ q, g (ω, q) ∂(mppCounting T Z ω) := by
  have : (fun ω => ∫⁻ q, g (ω, q) ∂(mppCounting T Z ω)) = fun ω => ∑' n,
      {p : Ω × (ℝ≥0∞ × E) | p.2.1 < ⊤}.indicator g (ω, mppNext T Z n ω) := by
    funext ω
    rw [lintegral_mppCounting (g := fun q => g (ω, q)) ω (hg.comp measurable_prodMk_left)]
    refine tsum_congr fun n => ?_
    simp only [indicator_apply, mem_prod, mem_Iio, mem_univ, and_true, mem_ofPred_eq]
  rw [this]
  exact Measurable.tsum fun n => (hg.indicator (measurableSet_lt
    (measurable_fst.comp measurable_snd) measurable_const)).comp
    (measurable_id.prodMk (measurable_mppNext hT hZ n))

variable [StandardBorelSpace E] [Nonempty E]

/-- `∫ g dν = ∑ₙ ∫_{(Tₙ, Tₙ₊₁] × E} g dL_{Gₙ(Yₙ)}`. -/
theorem lintegral_mppCompensator (P : Measure Ω) [IsFiniteMeasure P] (ω : Ω)
    (g : ℝ≥0∞ × E → ℝ≥0∞) :
    ∫⁻ q, g q ∂(mppCompensator T Z P ω) = ∑' n, ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
      g q ∂(markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω))) := by
  rw [mppCompensator, lintegral_sum_measure]
  exact tsum_congr fun n =>
    (lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ) _).symm

/-- `ω ↦ ∫ g(ω, ·) dν(ω)` is measurable for every measurable `g ≥ 0`. -/
theorem measurable_lintegral_mppCompensator (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (P : Measure Ω) [IsFiniteMeasure P]
    {g : Ω × (ℝ≥0∞ × E) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω => ∫⁻ q, g (ω, q) ∂(mppCompensator T Z P ω) := by
  have : (fun ω => ∫⁻ q, g (ω, q) ∂(mppCompensator T Z P ω)) = fun ω => ∑' n,
      ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator (fun q => g (ω, q)) q
        ∂(markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω))) :=
    funext fun ω => lintegral_mppCompensator P ω _
  rw [this]
  refine Measurable.tsum fun n => ?_
  have h := measurable_lintegral_markedHazard ((condDistrib (mppNext T Z n) (mppHist T Z n)
    P).comap (mppHist T Z n) (measurable_mppHist hT hZ n)) (τ := T n) (hT n) hg
  have heq : (fun ω => ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator (fun q => g (ω, q)) q
      ∂(markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω)))) =
      (fun x : Ω × (ℝ≥0∞ × E) => ∫⁻ q, (Ioc (T n x.1) x.2.1 ×ˢ univ).indicator
        (fun q => g (x.1, q)) q ∂(markedHazard (((condDistrib (mppNext T Z n) (mppHist T Z n)
          P).comap (mppHist T Z n) (measurable_mppHist hT hZ n)) x.1))) ∘
        (fun ω => (ω, (T (n + 1) ω, Classical.arbitrary E))) := by
    funext ω
    simp only [Function.comp_apply, Kernel.comap_apply]
  rw [heq]
  exact h.comp (measurable_id.prodMk ((hT (n + 1)).prodMk measurable_const))

end Lintegral

/-! ### Signed predictable integrands -/

section Signed

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E}

/-- The σ-algebra `𝓟 ⊗ 𝓔` of a filtration indexed by `[0, ∞]` is coarser than the product
σ-algebra. -/
theorem predictable_prod_le_ennreal (𝓕 : Filtration ℝ≥0∞ mΩ) :
    𝓕.predictable.prod (inferInstance : MeasurableSpace E) ≤
      (inferInstance : MeasurableSpace ((ℝ≥0∞ × Ω) × E)) := by
  refine sup_le_sup_right (MeasurableSpace.comap_mono ?_) _
  exact measurableSpace_le_predictable_of_measurableSet
    (fun _ hA => (measurableSet_singleton _).prod (𝓕.le _ _ hA))
    (fun _ _ hA => measurableSet_Ioi.prod (𝓕.le _ _ hA))

/-- `[0, t] × Ω` is predictable. -/
theorem measurableSet_predictable_Iic_prod_univ (𝓕 : Filtration ℝ≥0∞ mΩ) (t : ℝ≥0∞) :
    MeasurableSet[𝓕.predictable] (Iic t ×ˢ (univ : Set Ω)) := by
  have : Iic t = {⊥} ∪ Ioc 0 t := by
    ext s
    simp only [mem_Iic, mem_union, mem_singleton_iff, mem_Ioc, bot_eq_zero]
    constructor
    · intro hs
      rcases eq_or_ne s 0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
    · rintro (rfl | ⟨-, hs⟩)
      · exact zero_le
      · exact hs
  rw [this, union_prod]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ)

/-- Measurability of `(ω, (t, z)) ↦ f((t, ω), z)`. -/
theorem measurable_uncurry_timeMark {β : Type*} [MeasurableSpace β]
    {f : (ℝ≥0∞ × Ω) × E → β} (hf : Measurable f) :
    Measurable fun p : Ω × (ℝ≥0∞ × E) => f ((p.2.1, p.1), p.2.2) :=
  hf.comp (by fun_prop)

omit [MeasurableSpace E] in
/-- Restricting an integrand to `(I × F) × E`. -/
theorem indicator_timeSet_apply {β : Type*} [Zero β] (I : Set ℝ≥0∞) (F : Set Ω)
    (f : (ℝ≥0∞ × Ω) × E → β) (ω : Ω) (q : ℝ≥0∞ × E) :
    ((I ×ˢ F) ×ˢ univ).indicator f ((q.1, ω), q.2) =
      F.indicator (fun ω => (I ×ˢ univ).indicator (fun q => f ((q.1, ω), q.2)) q) ω := by
  by_cases hω : ω ∈ F <;> by_cases hq : q.1 ∈ I <;> simp [mem_prod, hω, hq]

/-- The integral of an integrand restricted to `(I × F) × E`. -/
theorem integral_indicator_timeSet (M : Ω → Measure (ℝ≥0∞ × E)) {I : Set ℝ≥0∞}
    (hI : MeasurableSet I) (F : Set Ω) (f : (ℝ≥0∞ × Ω) × E → ℝ) (ω : Ω) :
    ∫ q, ((I ×ˢ F) ×ˢ univ).indicator f ((q.1, ω), q.2) ∂(M ω) =
      F.indicator (fun ω => ∫ q in I ×ˢ univ, f ((q.1, ω), q.2) ∂(M ω)) ω := by
  simp_rw [indicator_timeSet_apply]
  by_cases hω : ω ∈ F
  · simp only [indicator_of_mem hω]
    exact integral_indicator (hI.prod MeasurableSet.univ)
  · simp [indicator_of_notMem hω]

/-- The lower integral of the norm of an integrand restricted to `(I × F) × E`. -/
theorem lintegral_enorm_indicator_timeSet (M : Ω → Measure (ℝ≥0∞ × E)) {I : Set ℝ≥0∞}
    (hI : MeasurableSet I) (F : Set Ω) (f : (ℝ≥0∞ × Ω) × E → ℝ) (ω : Ω) :
    ∫⁻ q, ‖((I ×ˢ F) ×ˢ univ).indicator f ((q.1, ω), q.2)‖ₑ ∂(M ω) =
      F.indicator (fun ω => ∫⁻ q in I ×ˢ univ, ‖f ((q.1, ω), q.2)‖ₑ ∂(M ω)) ω := by
  simp_rw [indicator_timeSet_apply]
  by_cases hω : ω ∈ F
  · simp only [indicator_of_mem hω, eNorm_indicator_eq_indicator_eNorm]
    exact lintegral_indicator (hI.prod MeasurableSet.univ) _
  · simp [indicator_of_notMem hω]

/-- An integrand restricted to a predictable set `(I × F) × E` is predictable. -/
theorem measurable_indicator_timeSet {hT : ∀ n, Measurable (T n)} {hZ : ∀ n, Measurable (Z n)}
    {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f) {I : Set ℝ≥0∞}
    {F : Set Ω} (hS : MeasurableSet[(mppFiltration hT hZ).predictable] (I ×ˢ F)) :
    Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      (((I ×ˢ F) ×ˢ (univ : Set E)).indicator f) :=
  let _ : MeasurableSpace ((ℝ≥0∞ × Ω) × E) := (mppFiltration hT hZ).predictable.prod inferInstance
  hf.indicator (@MeasurableSet.prod _ _ (mppFiltration hT hZ).predictable _ _ _ hS
    MeasurableSet.univ)

/-- `∫_{[0, u] × E} = ∫_{[0, r] × E} + ∫_{(r, u] × E}` for an integrable function. -/
theorem setIntegral_Iic_prod_eq_add {M : Measure (ℝ≥0∞ × E)} {F : ℝ≥0∞ × E → ℝ} {r u : ℝ≥0∞}
    (hru : r ≤ u) (hF : IntegrableOn F (Iic u ×ˢ univ) M) :
    ∫ q in Iic u ×ˢ univ, F q ∂M =
      ∫ q in Iic r ×ˢ univ, F q ∂M + ∫ q in Ioc r u ×ˢ univ, F q ∂M := by
  have h : Iic u ×ˢ (univ : Set E) = Iic r ×ˢ univ ∪ Ioc r u ×ˢ univ := by
    rw [← union_prod, Iic_union_Ioc_eq_Iic hru]
  rw [h] at hF ⊢
  exact setIntegral_union ((Iic_disjoint_Ioc le_rfl).set_prod_left _ _)
    (measurableSet_Ioc.prod MeasurableSet.univ) (hF.mono_set subset_union_left)
    (hF.mono_set subset_union_right)

omit [MeasurableSpace E] in
/-- Restricting an integrand to `[0, t] × E`. -/
theorem indicator_Iic_prod_univ_apply {β : Type*} [Zero β] (t : ℝ≥0∞)
    (f : (ℝ≥0∞ × Ω) × E → β) (ω : Ω) :
    (fun q : ℝ≥0∞ × E => ((Iic t ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator f
      ((q.1, ω), q.2)) = (Iic t ×ˢ univ).indicator fun q => f ((q.1, ω), q.2) := by
  funext q
  rw [indicator_timeSet_apply, indicator_univ]

variable [StandardBorelSpace E] [Nonempty E] {P : Measure Ω} [IsFiniteMeasure P]

/-- **Compensator identity for `|f|`** (Jacod 1975, Theorem 2.1): for a real-valued predictable
`f`, `E ∫ |f| dξ = E ∫ |f| dν`. -/
theorem lintegral_lintegral_enorm_mppCounting_eq (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f) :
    ∫⁻ ω, ∫⁻ q, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCounting T Z ω) ∂P =
      ∫⁻ ω, ∫⁻ q, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P :=
  lintegral_mppCounting_eq_lintegral_mppCompensator_of_predictable hT hZ hmono
    (H := fun y => ‖f y‖ₑ) (measurable_eNorm.comp hf)

/-- The splitting lemma applied to `ν`. -/
private theorem split_mppCompensator (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f)
    (hfin : ∫⁻ ω, ∫⁻ q, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≠ ∞) :
    (∀ᵐ ω ∂P, Integrable (fun q => f ((q.1, ω), q.2)) (mppCompensator T Z P ω)) ∧
      Integrable (fun ω => ∫ q, f ((q.1, ω), q.2) ∂(mppCompensator T Z P ω)) P ∧
      ∫ ω, ∫ q, f ((q.1, ω), q.2) ∂(mppCompensator T Z P ω) ∂P =
        (∫⁻ ω, ∫⁻ q, ENNReal.ofReal (f ((q.1, ω), q.2)) ∂(mppCompensator T Z P ω) ∂P).toReal -
          (∫⁻ ω, ∫⁻ q, ENNReal.ofReal (-f ((q.1, ω), q.2))
            ∂(mppCompensator T Z P ω) ∂P).toReal :=
  integral_integral_eq_toReal_sub (F := fun p : Ω × (ℝ≥0∞ × E) => f ((p.2.1, p.1), p.2.2))
    (measurable_uncurry_timeMark (hf.mono (predictable_prod_le_ennreal _) le_rfl))
    (fun _ hg => (measurable_lintegral_mppCompensator hT hZ P hg).aemeasurable) hfin

/-- The splitting lemma applied to `ξ`. -/
private theorem split_mppCounting (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f)
    (hfin : ∫⁻ ω, ∫⁻ q, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≠ ∞) :
    (∀ᵐ ω ∂P, Integrable (fun q => f ((q.1, ω), q.2)) (mppCounting T Z ω)) ∧
      Integrable (fun ω => ∫ q, f ((q.1, ω), q.2) ∂(mppCounting T Z ω)) P ∧
      ∫ ω, ∫ q, f ((q.1, ω), q.2) ∂(mppCounting T Z ω) ∂P =
        (∫⁻ ω, ∫⁻ q, ENNReal.ofReal (f ((q.1, ω), q.2)) ∂(mppCounting T Z ω) ∂P).toReal -
          (∫⁻ ω, ∫⁻ q, ENNReal.ofReal (-f ((q.1, ω), q.2)) ∂(mppCounting T Z ω) ∂P).toReal :=
  integral_integral_eq_toReal_sub (F := fun p : Ω × (ℝ≥0∞ × E) => f ((p.2.1, p.1), p.2.2))
    (measurable_uncurry_timeMark (hf.mono (predictable_prod_le_ennreal _) le_rfl))
    (fun _ hg => (measurable_lintegral_mppCounting hT hZ hg).aemeasurable)
    ((lintegral_lintegral_enorm_mppCounting_eq hT hZ hmono hf).trans_ne hfin)

/-- **Signed compensator identity, integrability**: for a real-valued predictable `f` with
`E ∫ |f| dν < ∞`, `f(·, ω, ·)` is `ξ(ω)`-integrable for almost every `ω`. -/
theorem ae_integrable_mppCounting (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f)
    (hfin : ∫⁻ ω, ∫⁻ q, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun q => f ((q.1, ω), q.2)) (mppCounting T Z ω) :=
  (split_mppCounting hT hZ hmono hf hfin).1

/-- **Signed compensator identity, integrability**: if `E ∫ |f| dν < ∞`, then
`ω ↦ ∫ f(·, ω, ·) dξ(ω)` is `P`-integrable. -/
theorem integrable_integral_mppCounting (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f)
    (hfin : ∫⁻ ω, ∫⁻ q, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≠ ∞) :
    Integrable (fun ω => ∫ q, f ((q.1, ω), q.2) ∂(mppCounting T Z ω)) P :=
  (split_mppCounting hT hZ hmono hf hfin).2.1

/-- `f(·, ω, ·)` is `ν(ω)`-integrable for almost every `ω`. -/
theorem ae_integrable_mppCompensator (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f)
    (hfin : ∫⁻ ω, ∫⁻ q, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun q => f ((q.1, ω), q.2)) (mppCompensator T Z P ω) :=
  (split_mppCompensator hT hZ hf hfin).1

/-- `ω ↦ ∫ f(·, ω, ·) dν(ω)` is `P`-integrable. -/
theorem integrable_integral_mppCompensator (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f)
    (hfin : ∫⁻ ω, ∫⁻ q, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≠ ∞) :
    Integrable (fun ω => ∫ q, f ((q.1, ω), q.2) ∂(mppCompensator T Z P ω)) P :=
  (split_mppCompensator hT hZ hf hfin).2.1

/-- **Compensator of a marked point process, signed integrands** (Jacod 1975, Theorem 2.1).
For a real-valued `f` measurable for the predictable σ-algebra of the natural filtration times
the marks, with `E ∫ |f| dν < ∞`, `E ∫ f dξ = E ∫ f dν` (Bochner integrals). -/
theorem integral_integral_mppCounting_eq (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f)
    (hfin : ∫⁻ ω, ∫⁻ q, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≠ ∞) :
    ∫ ω, ∫ q, f ((q.1, ω), q.2) ∂(mppCounting T Z ω) ∂P =
      ∫ ω, ∫ q, f ((q.1, ω), q.2) ∂(mppCompensator T Z P ω) ∂P := by
  have h1 := lintegral_mppCounting_eq_lintegral_mppCompensator_of_predictable hT hZ hmono
    (H := fun y => ENNReal.ofReal (f y)) (ENNReal.measurable_ofReal.comp hf)
  have h2 := lintegral_mppCounting_eq_lintegral_mppCompensator_of_predictable hT hZ hmono
    (H := fun y => ENNReal.ofReal (-f y)) (ENNReal.measurable_ofReal.comp hf.neg)
  rw [(split_mppCounting hT hZ hmono hf hfin).2.2, (split_mppCompensator hT hZ hf hfin).2.2]
  exact congrArg₂ (fun a b => a.toReal - b.toReal) h1 h2

/-- **Signed compensator identity on a predictable set `(I × F) × E`.** If
`E[1_F ∫_{I × E} |f| dν] < ∞`, then `ω ↦ 1_F(ω) ∫_{I × E} f dξ(ω)` and
`ω ↦ 1_F(ω) ∫_{I × E} f dν(ω)` are integrable with the same mean. -/
theorem integral_indicator_setIntegral_mppCounting_eq (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f) {I : Set ℝ≥0∞}
    (hI : MeasurableSet I) {F : Set Ω}
    (hS : MeasurableSet[(mppFiltration hT hZ).predictable] (I ×ˢ F))
    (hfin : ∫⁻ ω, F.indicator (fun ω => ∫⁻ q in I ×ˢ univ, ‖f ((q.1, ω), q.2)‖ₑ
      ∂(mppCompensator T Z P ω)) ω ∂P ≠ ∞) :
    Integrable (F.indicator fun ω => ∫ q in I ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCounting T Z ω))
        P ∧
      Integrable (F.indicator fun ω => ∫ q in I ×ˢ univ, f ((q.1, ω), q.2)
        ∂(mppCompensator T Z P ω)) P ∧
      ∫ ω, F.indicator (fun ω => ∫ q in I ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCounting T Z ω)) ω
          ∂P =
        ∫ ω, F.indicator (fun ω => ∫ q in I ×ˢ univ, f ((q.1, ω), q.2)
          ∂(mppCompensator T Z P ω)) ω ∂P := by
  have hg := measurable_indicator_timeSet hf hS
  have hfin' : ∫⁻ ω, ∫⁻ q, ‖((I ×ˢ F) ×ˢ univ).indicator f ((q.1, ω), q.2)‖ₑ
      ∂(mppCompensator T Z P ω) ∂P ≠ ∞ := by
    simpa only [lintegral_enorm_indicator_timeSet (fun ω => mppCompensator T Z P ω) hI] using hfin
  have h1 := integrable_integral_mppCounting hT hZ hmono hg hfin'
  have h2 := integrable_integral_mppCompensator hT hZ hg hfin'
  have h3 := integral_integral_mppCounting_eq hT hZ hmono hg hfin'
  simp only [integral_indicator_timeSet (fun ω => mppCounting T Z ω) hI,
    integral_indicator_timeSet (fun ω => mppCompensator T Z P ω) hI] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

section Iic

variable (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
  (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) {f : (ℝ≥0∞ × Ω) × E → ℝ}
  (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f) (t : ℝ≥0∞)
  (hfin : ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≠ ∞)

include hf hfin

omit hf in
private theorem hfin_Iic :
    ∫⁻ ω, ∫⁻ q, ‖((Iic t ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator f ((q.1, ω), q.2)‖ₑ
      ∂(mppCompensator T Z P ω) ∂P ≠ ∞ := by
  simpa only [lintegral_enorm_indicator_timeSet (fun ω => mppCompensator T Z P ω)
    measurableSet_Iic, indicator_univ] using hfin

include hmono in
/-- **Signed compensator identity on `[0, t]`, integrability**: if
`E ∫_{[0, t] × E} |f| dν < ∞`, then `f(·, ω, ·)` is `ξ(ω)`-integrable on
`[0, t] × E` for almost every `ω`. -/
theorem ae_integrableOn_mppCounting_Iic :
    ∀ᵐ ω ∂P, IntegrableOn (fun q => f ((q.1, ω), q.2)) (Iic t ×ˢ univ) (mppCounting T Z ω) := by
  filter_upwards [ae_integrable_mppCounting hT hZ hmono
    (measurable_indicator_timeSet hf (measurableSet_predictable_Iic_prod_univ _ t))
    (hfin_Iic t hfin)] with ω hω
  rw [indicator_Iic_prod_univ_apply] at hω
  exact (integrable_indicator_iff (measurableSet_Iic.prod MeasurableSet.univ)).1 hω

/-- `f(·, ω, ·)` is `ν(ω)`-integrable on `[0, t] × E` for almost every `ω`. -/
theorem ae_integrableOn_mppCompensator_Iic :
    ∀ᵐ ω ∂P, IntegrableOn (fun q => f ((q.1, ω), q.2)) (Iic t ×ˢ univ)
      (mppCompensator T Z P ω) := by
  filter_upwards [ae_integrable_mppCompensator hT hZ
    (measurable_indicator_timeSet hf (measurableSet_predictable_Iic_prod_univ _ t))
    (hfin_Iic t hfin)] with ω hω
  rw [indicator_Iic_prod_univ_apply] at hω
  exact (integrable_indicator_iff (measurableSet_Iic.prod MeasurableSet.univ)).1 hω

include hmono in
/-- **Signed compensator identity on `[0, t]`, integrability**: `ω ↦ ∫_{[0, t] × E} f dξ(ω)` is
`P`-integrable. -/
theorem integrable_setIntegral_mppCounting_Iic :
    Integrable (fun ω => ∫ q in Iic t ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCounting T Z ω)) P := by
  have h := (integral_indicator_setIntegral_mppCounting_eq hT hZ hmono hf measurableSet_Iic
    (measurableSet_predictable_Iic_prod_univ _ t) (by simpa only [indicator_univ] using hfin)).1
  simpa only [indicator_univ] using h

include hmono in
/-- `ω ↦ ∫_{[0, t] × E} f dν(ω)` is `P`-integrable. -/
theorem integrable_setIntegral_mppCompensator_Iic :
    Integrable (fun ω => ∫ q in Iic t ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCompensator T Z P ω)) P := by
  have h := (integral_indicator_setIntegral_mppCounting_eq hT hZ hmono hf measurableSet_Iic
    (measurableSet_predictable_Iic_prod_univ _ t) (by simpa only [indicator_univ] using hfin)).2.1
  simpa only [indicator_univ] using h

include hmono in
/-- **Compensator of a marked point process, signed integrands on `[0, t]`** (Jacod 1975,
Theorem 2.1): for a real-valued predictable `f` with `E ∫_{[0, t] × E} |f| dν < ∞`,
`E ∫_{[0, t] × E} f dξ = E ∫_{[0, t] × E} f dν`. -/
theorem integral_setIntegral_mppCounting_Iic_eq :
    ∫ ω, ∫ q in Iic t ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCounting T Z ω) ∂P =
      ∫ ω, ∫ q in Iic t ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCompensator T Z P ω) ∂P := by
  have h := (integral_indicator_setIntegral_mppCounting_eq hT hZ hmono hf measurableSet_Iic
    (measurableSet_predictable_Iic_prod_univ _ t) (by simpa only [indicator_univ] using hfin)).2.2
  simpa only [indicator_univ] using h

end Iic

end Signed

/-! ### The integral against the compensated measure -/

section Compensated

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

variable (T Z) in
/-- The integral of `f` on `s` against the compensated measure `ξ - ν`, defined as the
difference `∫_s f dξ - ∫_s f dν` of the two Bochner integrals. It is meaningful when `f` is
integrable on `s` for both `ξ(ω)` and `ν(ω)`. -/
noncomputable def mppCompensatedIntegral (P : Measure Ω) [IsFiniteMeasure P]
    (f : (ℝ≥0∞ × Ω) × E → ℝ) (s : Set (ℝ≥0∞ × E)) (ω : Ω) : ℝ :=
  ∫ q in s, f ((q.1, ω), q.2) ∂(mppCounting T Z ω) -
    ∫ q in s, f ((q.1, ω), q.2) ∂(mppCompensator T Z P ω)

variable {P : Measure Ω} [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n))
  (hZ : ∀ n, Measurable (Z n)) (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
  {f : (ℝ≥0∞ × Ω) × E → ℝ}
  (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f) (t : ℝ≥0∞)
  (hfin : ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≠ ∞)

include hmono hf hfin

/-- The compensated integral on `[0, t] × E` is `P`-integrable. -/
theorem integrable_mppCompensatedIntegral_Iic :
    Integrable (mppCompensatedIntegral T Z P f (Iic t ×ˢ univ)) P :=
  (integrable_setIntegral_mppCounting_Iic hT hZ hmono hf t hfin).sub
    (integrable_setIntegral_mppCompensator_Iic hT hZ hmono hf t hfin)

/-- **The compensated integral is centred**: `E ∫_{[0, t] × E} f d(ξ - ν) = 0`. -/
theorem integral_mppCompensatedIntegral_Iic :
    ∫ ω, mppCompensatedIntegral T Z P f (Iic t ×ˢ univ) ω ∂P = 0 := by
  unfold mppCompensatedIntegral
  rw [integral_sub
    (integrable_setIntegral_mppCounting_Iic hT hZ hmono hf t hfin)
    (integrable_setIntegral_mppCompensator_Iic hT hZ hmono hf t hfin),
    integral_setIntegral_mppCounting_Iic_eq hT hZ hmono hf t hfin, sub_self]

end Compensated

/-! ### Adaptedness of the integral processes -/

section Adapted

/-- A Bochner integral `ω ↦ ∫ F(ω, ·) dM(ω)` is measurable as soon as the lower integrals of
its positive and negative parts are. -/
theorem measurable_integral_of_measurable_lintegral {Ω Y : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace Y] {M : Ω → Measure Y} {F : Ω → Y → ℝ}
    (hF : ∀ ω, AEStronglyMeasurable (F ω) (M ω))
    (hpos : Measurable fun ω => ∫⁻ y, ENNReal.ofReal (F ω y) ∂M ω)
    (hneg : Measurable fun ω => ∫⁻ y, ENNReal.ofReal (-F ω y) ∂M ω) :
    Measurable fun ω => ∫ y, F ω y ∂M ω := by
  have key : ∀ ω, ∫ y, F ω y ∂M ω =
      if (∫⁻ y, ENNReal.ofReal (F ω y) ∂M ω) ≠ ⊤ ∧ (∫⁻ y, ENNReal.ofReal (-F ω y) ∂M ω) ≠ ⊤
      then (∫⁻ y, ENNReal.ofReal (F ω y) ∂M ω).toReal -
        (∫⁻ y, ENNReal.ofReal (-F ω y) ∂M ω).toReal
      else 0 := by
    intro ω
    have hnorm : ∫⁻ y, ‖F ω y‖ₑ ∂M ω =
        ∫⁻ y, ENNReal.ofReal (F ω y) ∂M ω + ∫⁻ y, ENNReal.ofReal (-F ω y) ∂M ω := by
      rw [← lintegral_add_left' (f := fun y => ENNReal.ofReal (F ω y))
        (ENNReal.measurable_ofReal.comp_aemeasurable (hF ω).aemeasurable)]
      refine lintegral_congr fun y => ?_
      rcases le_total 0 (F ω y) with h | h
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero, Real.eNorm_eq_ofReal h]
      · rw [ENNReal.ofReal_of_nonpos h, zero_add, ← Real.eNorm_eq_ofReal (neg_nonneg.2 h),
          eNorm_neg]
    split_ifs with hc
    · refine integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hF ω, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, hnorm]
      exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hc.1, lt_top_iff_ne_top.2 hc.2⟩
    · refine integral_undef fun hi => hc ?_
      have h2 := hi.2
      rw [hasFiniteIntegral_iff_eNorm, hnorm] at h2
      exact ⟨(ENNReal.add_lt_top.1 h2).1.ne, (ENNReal.add_lt_top.1 h2).2.ne⟩
  simp_rw [key]
  refine Measurable.ite ?_ (hpos.ennreal_toReal.sub hneg.ennreal_toReal) measurable_const
  exact (hpos (measurableSet_singleton ⊤).compl).inter (hneg (measurableSet_singleton ⊤).compl)

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E} (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
  (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)

include hinc

/-- **The integral against `ξ` is adapted.** For `H ≥ 0` predictable,
`ω ↦ ∫_{[0, t] × E} H dξ(ω)` is `𝓕_t`-measurable. -/
theorem measurable_setLIntegral_mppCounting_Iic {H : (ℝ≥0∞ × Ω) × E → ℝ≥0∞}
    (hH : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] H) (t : ℝ≥0∞) :
    Measurable[mppFiltration hT hZ t] fun ω =>
      ∫⁻ q in Iic t ×ˢ univ, H ((q.1, ω), q.2) ∂(mppCounting T Z ω) := by
  choose h hh hHh using fun n => exists_measurable_eq_of_measurable_predictable hT hZ hH n
  have hHm : Measurable H := hH.mono (predictable_prod_le_ennreal _) le_rfl
  have hfun : (fun ω => ∫⁻ q in Iic t ×ˢ univ, H ((q.1, ω), q.2) ∂(mppCounting T Z ω)) =
      fun ω => ∑' n, {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤}.indicator
        (fun ω => h n (mppHist T Z n ω, mppNext T Z n ω)) ω := by
    funext ω
    rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ),
      lintegral_mppCounting (g := (Iic t ×ˢ univ).indicator fun q => H ((q.1, ω), q.2)) ω
        ((hHm.comp (by fun_prop :
        Measurable fun q : ℝ≥0∞ × E => ((q.1, ω), q.2))).indicator
        (measurableSet_Iic.prod MeasurableSet.univ))]
    refine tsum_congr fun n => ?_
    by_cases hD : T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤
    · have h1 : mppNext T Z n ω ∈ Iio ⊤ ×ˢ (univ : Set E) :=
        ⟨lt_top_iff_ne_top.2 hD.2, trivial⟩
      have h2 : mppNext T Z n ω ∈ Iic t ×ˢ (univ : Set E) := ⟨hD.1, trivial⟩
      rw [indicator_of_mem (show ω ∈ {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤} from hD),
        indicator_of_mem h1, indicator_of_mem h2]
      exact hHh n ω (hinc ω) (T (n + 1) ω) ⟨(hinc ω n).resolve_right hD.2, le_rfl⟩ (Z (n + 1) ω)
    · rw [indicator_of_notMem (show ω ∉ {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤} from hD)]
      by_cases hfin : T (n + 1) ω < ⊤
      · have h1 : mppNext T Z n ω ∈ Iio ⊤ ×ˢ (univ : Set E) := ⟨hfin, trivial⟩
        have h2 : mppNext T Z n ω ∉ Iic t ×ˢ (univ : Set E) :=
          fun h' => hD ⟨h'.1, hfin.ne⟩
        rw [indicator_of_mem h1, indicator_of_notMem h2]
      · have h1 : mppNext T Z n ω ∉ Iio ⊤ ×ˢ (univ : Set E) := fun h' => hfin h'.1
        rw [indicator_of_notMem h1]
  rw [hfun]
  refine @Measurable.tsum Ω ℝ≥0∞ ℕ (mppFiltration hT hZ t) _ _ _ _ _ _ _ _ _ _ _ _ fun n => ?_
  refine measurable_indicator_of_comapOn_id
    (measurableSet_mppFiltration_le_ne_top hT hZ hinc (n + 1) le_rfl) ?_
  have hY := measurable_comapOn_mppFiltration_mppHist hT hZ hinc (n + 1) t
  have hg : Measurable fun y : Fin (n + 1 + 1) → ℝ≥0∞ × E =>
      ((fun i : Fin (n + 1) => y i.castSucc), y (Fin.last (n + 1))) := by
    fun_prop
  exact (hh n).comp (hg.comp hY)

variable [StandardBorelSpace E] [Nonempty E]

/-- **The integral against `ν` is adapted.** For `H ≥ 0` predictable,
`ω ↦ ∫_{[0, t] × E} H dν(ω)` is `𝓕_t`-measurable. -/
theorem measurable_setLIntegral_mppCompensator_Iic (P : Measure Ω) [IsFiniteMeasure P]
    {H : (ℝ≥0∞ × Ω) × E → ℝ≥0∞}
    (hH : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] H) (t : ℝ≥0∞) :
    Measurable[mppFiltration hT hZ t] fun ω =>
      ∫⁻ q in Iic t ×ˢ univ, H ((q.1, ω), q.2) ∂(mppCompensator T Z P ω) := by
  choose h hh hHh using fun n => exists_measurable_eq_of_measurable_predictable hT hZ hH n
  set L : ℕ → Ω → Measure (ℝ≥0∞ × E) := fun n ω =>
    markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω)) with hL
  have hfun : (fun ω => ∫⁻ q in Iic t ×ˢ univ, H ((q.1, ω), q.2) ∂(mppCompensator T Z P ω)) =
      fun ω => ∑' n, {ω | T n ω ≤ t ∧ T n ω ≠ ⊤}.indicator (fun ω =>
        ∫⁻ q, (Ioc (T n ω) (min (T (n + 1) ω) t) ×ˢ univ).indicator
          (fun q => h n (mppHist T Z n ω, q)) q ∂(L n ω)) ω := by
    funext ω
    rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ),
      lintegral_mppCompensator P ω]
    refine tsum_congr fun n => ?_
    have hstep : ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
        ((Iic t ×ˢ univ).indicator fun q => H ((q.1, ω), q.2)) q ∂(L n ω) =
        ∫⁻ q, (Ioc (T n ω) (min (T (n + 1) ω) t) ×ˢ univ).indicator
          (fun q => h n (mppHist T Z n ω, q)) q ∂(L n ω) := by
      refine lintegral_congr fun q => ?_
      by_cases hq : q.1 ∈ Ioc (T n ω) (min (T (n + 1) ω) t)
      · have h1 : q ∈ Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E) :=
          ⟨⟨hq.1, hq.2.trans (min_le_left _ _)⟩, trivial⟩
        have h2 : q ∈ Iic t ×ˢ (univ : Set E) := ⟨hq.2.trans (min_le_right _ _), trivial⟩
        have h3 : q ∈ Ioc (T n ω) (min (T (n + 1) ω) t) ×ˢ (univ : Set E) := ⟨hq, trivial⟩
        rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem h3]
        exact hHh n ω (hinc ω) q.1 h1.1 q.2
      · have h3 : q ∉ Ioc (T n ω) (min (T (n + 1) ω) t) ×ˢ (univ : Set E) := fun h' => hq h'.1
        rw [indicator_of_notMem h3]
        by_cases hq1 : q.1 ∈ Ioc (T n ω) (T (n + 1) ω)
        · have h1 : q ∈ Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E) := ⟨hq1, trivial⟩
          have h2 : q ∉ Iic t ×ˢ (univ : Set E) := fun h' => hq ⟨hq1.1, le_min hq1.2 h'.1⟩
          rw [indicator_of_mem h1, indicator_of_notMem h2]
        · have h1 : q ∉ Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E) := fun h' => hq1 h'.1
          rw [indicator_of_notMem h1]
    rw [hstep]
    by_cases hD : T n ω ≤ t ∧ T n ω ≠ ⊤
    · rw [indicator_of_mem (show ω ∈ {ω | T n ω ≤ t ∧ T n ω ≠ ⊤} from hD)]
    · rw [indicator_of_notMem (show ω ∉ {ω | T n ω ≤ t ∧ T n ω ≠ ⊤} from hD), Ioc_eq_empty,
        empty_prod, indicator_empty, lintegral_zero]
      intro hlt
      exact hD ⟨hlt.le.trans (min_le_right _ _),
        (hlt.trans_le ((min_le_right _ _).trans le_top)).ne⟩
  rw [hfun]
  refine @Measurable.tsum Ω ℝ≥0∞ ℕ (mppFiltration hT hZ t) _ _ _ _ _ _ _ _ _ _ _ _ fun n => ?_
  refine measurable_indicator_of_comapOn_id
    (measurableSet_mppFiltration_le_ne_top hT hZ hinc n le_rfl) ?_
  have hY := measurable_comapOn_mppFiltration_mppHist hT hZ hinc n t
  have hmin := (measurable_min_mppFiltration hT hZ hinc (n + 1) t).mono
    (le_comapOn_id (mppFiltration hT hZ t) {ω | T n ω ≤ t ∧ T n ω ≠ ⊤}) le_rfl
  have hG := measurable_lintegral_markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P)
    (τ := fun y => (y (Fin.last n)).1) (measurable_fst.comp (measurable_pi_apply _)) (hh n)
  have hc := hG.comp (hY.prodMk (hmin.prodMk (measurable_const (a := Classical.arbitrary E))))
  convert hc using 1
  funext ω
  simp only [Function.comp_apply, hL]
  rfl

omit [StandardBorelSpace E] [Nonempty E] in
/-- **The signed integral against `ξ` is adapted.** For a real-valued predictable `f`,
`ω ↦ ∫_{[0, t] × E} f dξ(ω)` is `𝓕_t`-measurable. -/
theorem measurable_setIntegral_mppCounting_Iic {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f) (t : ℝ≥0∞) :
    Measurable[mppFiltration hT hZ t] fun ω =>
      ∫ q in Iic t ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCounting T Z ω) := by
  have hfm : Measurable f := hf.mono (predictable_prod_le_ennreal _) le_rfl
  exact measurable_integral_of_measurable_lintegral
    (M := fun ω => (mppCounting T Z ω).restrict (Iic t ×ˢ univ))
    (F := fun ω q => f ((q.1, ω), q.2))
    (fun ω => (hfm.comp (by fun_prop : Measurable fun q : ℝ≥0∞ × E => ((q.1, ω), q.2)))
      |>.aestronglyMeasurable)
    (measurable_setLIntegral_mppCounting_Iic hT hZ hinc
      (H := fun y => ENNReal.ofReal (f y)) (ENNReal.measurable_ofReal.comp hf) t)
    (measurable_setLIntegral_mppCounting_Iic hT hZ hinc
      (H := fun y => ENNReal.ofReal (-f y)) (ENNReal.measurable_ofReal.comp hf.neg) t)

/-- **The signed integral against `ν` is adapted.** For a real-valued predictable `f`,
`ω ↦ ∫_{[0, t] × E} f dν(ω)` is `𝓕_t`-measurable. -/
theorem measurable_setIntegral_mppCompensator_Iic (P : Measure Ω) [IsFiniteMeasure P]
    {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f) (t : ℝ≥0∞) :
    Measurable[mppFiltration hT hZ t] fun ω =>
      ∫ q in Iic t ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCompensator T Z P ω) := by
  have hfm : Measurable f := hf.mono (predictable_prod_le_ennreal _) le_rfl
  exact measurable_integral_of_measurable_lintegral
    (M := fun ω => (mppCompensator T Z P ω).restrict (Iic t ×ˢ univ))
    (F := fun ω q => f ((q.1, ω), q.2))
    (fun ω => (hfm.comp (by fun_prop : Measurable fun q : ℝ≥0∞ × E => ((q.1, ω), q.2)))
      |>.aestronglyMeasurable)
    (measurable_setLIntegral_mppCompensator_Iic hT hZ hinc P
      (H := fun y => ENNReal.ofReal (f y)) (ENNReal.measurable_ofReal.comp hf) t)
    (measurable_setLIntegral_mppCompensator_Iic hT hZ hinc P
      (H := fun y => ENNReal.ofReal (-f y)) (ENNReal.measurable_ofReal.comp hf.neg) t)

end Adapted

/-! ### The compensated integral process is a martingale -/

section Martingale

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- **The compensated integral process is a martingale** (Jacod 1975, Theorem 2.1). Let the
points be increasing for every outcome, marks in a standard Borel space, and `f` a real-valued
integrand, measurable for the predictable σ-algebra of the natural filtration times the marks,
with `E ∫_{[0, t] × E} |f| dν < ∞` for every finite `t`. Then
`t ↦ ∫_{[0, t] × E} f d(ξ - ν) = ∫_{[0, t] × E} f dξ - ∫_{[0, t] × E} f dν`, `t ∈ [0, ∞)`, is a
martingale with respect to the natural filtration. -/
theorem martingale_mppCompensatedIntegral (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {f : (ℝ≥0∞ × Ω) × E → ℝ}
    (hf : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] f)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, ∫⁻ q in Iic (t : ℝ≥0∞) ×ˢ univ, ‖f ((q.1, ω), q.2)‖ₑ
      ∂(mppCompensator T Z P ω) ∂P ≠ ∞) :
    Martingale (fun (t : ℝ≥0) ω => mppCompensatedIntegral T Z P f (Iic (t : ℝ≥0∞) ×ˢ univ) ω)
      (mppFiltrationNNReal hT hZ) P := by
  have hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤ := ae_of_all _ hinc
  set 𝓕 := mppFiltrationNNReal hT hZ with h𝓕
  have hXm : ∀ t : ℝ≥0, StronglyMeasurable[𝓕 t]
      (mppCompensatedIntegral T Z P f (Iic (t : ℝ≥0∞) ×ˢ univ)) := fun t =>
    ((measurable_setIntegral_mppCounting_Iic hT hZ hinc hf t).sub
      (measurable_setIntegral_mppCompensator_Iic hT hZ hinc P hf t)).stronglyMeasurable
  have hXi : ∀ t : ℝ≥0, Integrable
      (mppCompensatedIntegral T Z P f (Iic (t : ℝ≥0∞) ×ˢ univ)) P := fun t =>
    integrable_mppCompensatedIntegral_Iic hT hZ hmono hf t (hfin t)
  refine ⟨hXm, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le i) (hXi j)
    (fun s _ _ => (hXi i).integrableOn) (fun s hs _ => ?_) (hXm i).aestronglyMeasurable).symm
  have hsm : MeasurableSet s := 𝓕.le i s hs
  have hij' : (i : ℝ≥0∞) ≤ j := ENNReal.coe_le_coe.2 hij
  -- the increments on `(i, j]`, restricted to `s`
  have hS : MeasurableSet[(mppFiltration hT hZ).predictable] (Ioc (i : ℝ≥0∞) j ×ˢ s) :=
    measurableSet_predictable_Ioc_prod _ _ hs
  have hfinS : ∫⁻ ω, s.indicator (fun ω => ∫⁻ q in Ioc (i : ℝ≥0∞) j ×ˢ univ,
      ‖f ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω)) ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (hfin j) (lintegral_mono fun ω =>
      (indicator_le_self' (fun _ _ => zero_le) ω).trans
        (lintegral_mono_set (prod_mono Ioc_subset_Iic_self subset_rfl)))
  obtain ⟨hξ, hν, heq⟩ :=
    integral_indicator_setIntegral_mppCounting_eq hT hZ hmono hf measurableSet_Ioc hS hfinS
  have hξs := (integrable_indicator_iff hsm).1 hξ
  have hνs := (integrable_indicator_iff hsm).1 hν
  rw [integral_indicator hsm, integral_indicator hsm] at heq
  -- decomposition of `[0, j]` into `[0, i]` and `(i, j]`
  have hdec : ∀ᵐ ω ∂P, ω ∈ s → mppCompensatedIntegral T Z P f (Iic (j : ℝ≥0∞) ×ˢ univ) ω =
      mppCompensatedIntegral T Z P f (Iic (i : ℝ≥0∞) ×ˢ univ) ω +
        ((∫ q in Ioc (i : ℝ≥0∞) j ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCounting T Z ω)) -
          ∫ q in Ioc (i : ℝ≥0∞) j ×ˢ univ, f ((q.1, ω), q.2) ∂(mppCompensator T Z P ω)) := by
    filter_upwards [ae_integrableOn_mppCounting_Iic hT hZ hmono hf j (hfin j),
      ae_integrableOn_mppCompensator_Iic hT hZ hf j (hfin j)] with ω h1 h2 _
    simp only [mppCompensatedIntegral]
    rw [setIntegral_Iic_prod_eq_add hij' h1, setIntegral_Iic_prod_eq_add hij' h2]
    ring
  have hsum := integral_add (hXi i).integrableOn (hξs.sub hνs)
  simp only [Pi.sub_apply] at hsum
  rw [setIntegral_congr_ae hsm hdec, hsum, integral_sub hξs hνs, heq, sub_self, add_zero]

end Martingale

end ProbabilityTheory.MarkedPointProcess
