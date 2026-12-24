/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentation

/-!
# Martingale representation for marked point processes: all bounded variables, uniqueness

Continuation of `MarkedPointProcessRepresentation`, with the same setting: a marked point process
`(Tₙ, Zₙ)` with values in a standard Borel space `E`, increasing for every `ω`, its natural
filtration `𝓕`, counting measure `ξ`, compensator `ν`, histories `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`, and
conditional laws `Gₖ(Yₖ)` of the next point that have, almost surely, no atoms at finite times.

* **One integrand.** The sum `∑_{k ≤ n} ∫ W_k d(ξ - ν)` of the stratum integrals is the
  compensated integral of the single predictable integrand `∑_{k ≤ n} W_k` (`mppRepIntegrand`):
  each `W_k` is integrable on `[0, t] × E` for `ξ` (mass at most one on a stratum) and for `ν`
  (the hazard measure of a stratum cut at a finite time is finite).
* **All bounded variables, non-explosive case.** If `Tₙ → ∞` almost surely, then for every
  bounded measurable `h` there is a predictable integrand `W` with
  `E[h | 𝓕_t] = E[h | Y₀] + ∫_{[0, t] × E} W d(ξ - ν)` almost surely on `{T₀ ≤ t}`, for every
  finite `t`. No limit theorem is needed: on `{t < Tₙ₊₁}` one has
  `E[h | 𝓕_t] = E[E[h | Yₙ₊₁] | 𝓕_t]`, and `E[h | Yₙ₊₁] = gₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)` falls under the
  finite-dimensional case; the integrands of the successive `gₙ` are consistent (integrating out
  the last point of `gₙ₊₁` gives `gₙ` almost surely), so they glue into one integrand
  `W = ∑ₖ Wₖ(gₖ)` (`mppGluedIntegrand`).
* **Uniqueness.** Two predictable integrands with indistinguishable compensated integrals agree
  `ν`-almost everywhere: their difference `D` satisfies `∫_{[0, t]} D dξ = ∫_{[0, t]} D dν`; the
  left side jumps by `D(Tₙ₊₁, Zₙ₊₁)` at `Tₙ₊₁` and the right side does not, so `D` vanishes at
  the points, and the compensator identity applied to `|D|` gives `∫ |D| dν = 0`.

## Main results

* `ae_integrableOn_mppStratumIntegrand`: integrability of the stratum integrands on `[0, t] × E`.
* `ae_mppRepIntegral_eq_mppCompensatedIntegral`, `condExp_mppRepresentation_mppRepIntegrand`:
  representation of `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]` with one predictable integrand.
* `ae_condExp_eq_condExp_condExp_mppHist_of_lt`: on `{t < Tₙ₊₁}`,
  `E[h | 𝓕_t] = E[E[h | Yₙ₊₁] | 𝓕_t]`.
* `exists_condExp_mppRepresentation`: **martingale representation of `E[h | 𝓕_t]` for every
  bounded measurable `h`**, when the points do not explode.
* `setIntegral_Ioo_prod_eq_zero_of_forall_Ioc`, `apply_mppNext_eq_zero_of_setIntegral_eq`,
  `ae_ae_mppCompensator_eq_of_mppCompensatedIntegral_eq`: **uniqueness of the integrand**
  `ν`-almost everywhere.

## Hypotheses

* `E` is standard Borel and nonempty, `P` is finite.
* `hinc`: for every `ω`, the times are increasing (`Tₙ < Tₙ₊₁` or `Tₙ₊₁ = ∞`).
* `hatom`: the conditional laws `Gₖ(Yₖ)` have, almost surely, no atoms at finite times.
* For all bounded variables: `hexpl`, `Tₙ → ∞` almost surely.
* For uniqueness: the two compensated integrals agree almost surely for all finite `t`
  simultaneously, and both integrands are integrable on every `[0, t] × E`, `t < ∞`.

Local martingales (Jacod 1975, Theorem 5.4 in full) and the explosive case are not treated.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Theorem 5.4).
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

/-! ### Integrability of the stratum integrands -/

section Integrability

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem Ioc_prod_univ_inter_Iic_prod_univ (a b t : ℝ≥0∞) :
    (Ioc a b ×ˢ (univ : Set E)) ∩ (Iic t ×ˢ univ) = Ioc a (min t b) ×ˢ univ := by
  rw [prod_inter_prod, univ_inter]
  congr 1
  ext s
  simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
  tauto

/-- The section of the stratum integrand at `ω` is an indicator of the stratum. -/
theorem mppStratumIntegrand_eq_indicator (n : ℕ)
    (g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) (ω : Ω) :
    (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2)) =
      (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
        (fun q => g (mppHist T Z n ω, q) - mppTailMean T Z P n g ω q.1) := by
  funext q
  simp only [mppStratumIntegrand, indicator_apply, mem_prod, mem_Ioc, mem_univ, and_true]

theorem measurable_mppStratumIntegrand_section (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) (ω : Ω) :
    Measurable fun q : ℝ≥0∞ × E => g (mppHist T Z n ω, q) - mppTailMean T Z P n g ω q.1 :=
  (hg.comp measurable_prodMk_left).sub
    ((measurable_markedTailMean (hg.comp measurable_prodMk_left)).comp measurable_fst)

theorem abs_mppStratumIntegrand_section_le (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) (ω : Ω)
    (q : ℝ≥0∞ × E) : |g (mppHist T Z n ω, q) - mppTailMean T Z P n g ω q.1| ≤ 2 * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => (0, Classical.arbitrary E),
    (0, Classical.arbitrary E)))
  refine (abs_sub _ _).trans ?_
  have := abs_markedTailMean_le
    (G := condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω))
    (fun q => hC (mppHist T Z n ω, q)) hC0 q.1
  simp only [mppTailMean]
  linarith [hC (mppHist T Z n ω, q)]

theorem abs_mppStratumIntegrand_le (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ}
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (x : (ℝ≥0∞ × Ω) × E) :
    |mppStratumIntegrand T Z P n g x| ≤ 2 * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => (0, Classical.arbitrary E),
    (0, Classical.arbitrary E)))
  simp only [mppStratumIntegrand]
  split_ifs
  · exact abs_mppStratumIntegrand_section_le n hC x.1.2 (x.1.1, x.2)
  · rw [abs_zero]
    linarith

/-- On the counting measure, the stratum integrand is integrable on `[0, t] × E`: the counting
measure has mass at most one on a stratum. -/
theorem integrableOn_mppCounting_mppStratumIntegrand {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (t : ℝ≥0∞) :
    IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2))
      (Iic t ×ˢ univ) (mppCounting T Z ω) := by
  have hS : MeasurableSet (Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  rw [mppStratumIntegrand_eq_indicator]
  rw [IntegrableOn, integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS,
    Ioc_prod_univ_inter_Iic_prod_univ]
  refine Measure.integrableOn_of_bounded ?_
    (measurable_mppStratumIntegrand_section n hg ω).aestronglyMeasurable (M := 2 * C)
    (ae_of_all _ fun q => (Real.norm_eq_abs _).trans_le
      (abs_mppStratumIntegrand_section_le n hC ω q))
  rw [← Measure.restrict_apply_univ, mppCounting_restrict_stratum hω n t]
  split_ifs <;> simp

/-- On the compensator, the stratum integrand is integrable on `[0, t] × E`, `t < ∞`, as soon as
the conditional law `G` of the next point has no atoms in time and `G([Tₙ₊₁, ∞] × E) > 0`: the
hazard measure of `(Tₙ, Tₙ₊₁ ∧ t] × E` is then finite. -/
theorem integrableOn_mppCompensator_mppStratumIntegrand {ω : Ω} (hω : ω ∈ mppIncreasing T)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C)
    (hatom : ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0)
    (hpos : condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω)
      (Ici (mppNext T Z n ω).1 ×ˢ univ) ≠ 0) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2))
      (Iic t ×ˢ univ) (mppCompensator T Z P ω) := by
  set G := condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) with hG
  have hS : MeasurableSet (Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  rw [mppStratumIntegrand_eq_indicator]
  rw [IntegrableOn, integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS,
    Ioc_prod_univ_inter_Iic_prod_univ]
  refine Measure.integrableOn_of_bounded ?_
    (measurable_mppStratumIntegrand_section n hg ω).aestronglyMeasurable (M := 2 * C)
    (ae_of_all _ fun q => (Real.norm_eq_abs _).trans_le
      (abs_mppStratumIntegrand_section_le n hC ω q))
  rw [← Measure.restrict_apply_univ, mppCompensator_restrict_stratum hω n t,
    Measure.restrict_apply_univ]
  refine (markedHazard_Ioc_prod_lt_top hatom (ne_top_of_le_ne_top ht (min_le_left _ _)) ?_).ne
  change G (Ici (T (n + 1) ω) ×ˢ univ) ≠ 0 at hpos
  by_cases h : T (n + 1) ω ≤ t
  · rw [min_eq_right h, ← measure_Ici_prod_eq_Ioi_prod hatom (ne_top_of_le_ne_top ht h)]
    exact hpos
  · rw [min_eq_left (not_le.1 h).le]
    exact fun h0 => hpos (measure_mono_null (prod_mono (Ici_subset_Ioi.2 (not_le.1 h))
      subset_rfl) h0)

/-- **Integrability of the stratum integrands.** If the conditional law of the `n`-th next point
has almost surely no atoms in time, then almost surely, for every finite `t`, the stratum integrand
`Wₙ` is integrable on `[0, t] × E` for both the counting measure and the compensator. -/
theorem ae_integrableOn_mppStratumIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C)
    (hatom : ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
      IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCompensator T Z P ω) := by
  filter_upwards [hatom, ae_condDistrib_markedSurvival_ne_zero (P := P)
    (measurable_mppHist hT hZ n) (measurable_mppNext hT hZ n)] with ω hω hpos t ht
  exact ⟨integrableOn_mppCounting_mppStratumIntegrand (hinc ω) n hg hC t,
    integrableOn_mppCompensator_mppStratumIntegrand (hinc ω) n hg hC hω hpos ht⟩

end Integrability

/-! ### One predictable integrand -/

section OneIntegrand

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

variable (T Z P) in
/-- The integrand of the representation of `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]`: the sum
`∑_{k ≤ n} W_k` of the stratum integrands, `W_n` that of `g` and `W_k`, `k < n`, those of the
functions obtained by integrating out the later points (as in `mppRepIntegral`). -/
noncomputable def mppRepIntegrand :
    (n : ℕ) → ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) → (ℝ≥0∞ × Ω) × E → ℝ
  | 0, g, x => mppStratumIntegrand T Z P 0 g x
  | m + 1, g, x => mppRepIntegrand m (mppPrevIntegrand T Z P m g) x +
      mppStratumIntegrand T Z P (m + 1) g x

/-- **The representation integrand is predictable.** -/
theorem measurable_mppRepIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) :
    Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      (mppRepIntegrand T Z P n g) := by
  induction n with
  | zero => exact measurable_mppStratumIntegrand hT hZ hinc 0 hg
  | succ m ih =>
    exact (ih (measurable_mppPrevIntegrand m hg)).add
      (measurable_mppStratumIntegrand hT hZ hinc (m + 1) hg)

/-- Almost surely, the representation integrand is integrable on `[0, t] × E`, `t < ∞`, for both
the counting measure and the compensator. -/
theorem ae_integrableOn_mppRepIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
      IntegrableOn (fun q : ℝ≥0∞ × E => mppRepIntegrand T Z P n g ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => mppRepIntegrand T Z P n g ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCompensator T Z P ω) := by
  induction n generalizing C with
  | zero => exact ae_integrableOn_mppStratumIntegrand hT hZ hinc 0 hg hC (hatom 0)
  | succ m ih =>
    filter_upwards [ih (measurable_mppPrevIntegrand m hg)
      (fun x => abs_mppMean_le (T := T) (Z := Z) (P := P) (m + 1) hC _),
      ae_integrableOn_mppStratumIntegrand hT hZ hinc (m + 1) hg hC (hatom (m + 1))]
      with ω h1 h2 t ht
    exact ⟨(h1 t ht).1.add (h2 t ht).1, (h1 t ht).2.add (h2 t ht).2⟩

/-- **One integrand** (step A): almost surely, for every finite `t`, the sum of the stratum
integrals is the compensated integral of the single integrand `mppRepIntegrand`. -/
theorem ae_mppRepIntegral_eq_mppCompensatedIntegral (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ → mppRepIntegral T Z P n g t ω =
      mppCompensatedIntegral T Z P (mppRepIntegrand T Z P n g) (Iic t ×ˢ univ) ω := by
  induction n generalizing C with
  | zero => exact ae_of_all _ fun ω t _ => rfl
  | succ m ih =>
    have hg'm := measurable_mppPrevIntegrand (T := T) (Z := Z) (P := P) m hg
    have hg'C : ∀ x, |mppPrevIntegrand T Z P m g x| ≤ C := fun x => abs_mppMean_le (m + 1) hC _
    filter_upwards [ih hg'm hg'C, ae_integrableOn_mppRepIntegrand hT hZ hinc hatom m hg'm hg'C,
      ae_integrableOn_mppStratumIntegrand hT hZ hinc (m + 1) hg hC (hatom (m + 1))]
      with ω hIH h1 h2 t ht
    simp only [mppRepIntegral, hIH t ht, mppCompensatedIntegral, mppRepIntegrand]
    rw [integral_add (h1 t ht).1 (h2 t ht).1, integral_add (h1 t ht).2 (h2 t ht).2]
    ring

/-- **Martingale representation of `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]` with one predictable
integrand** (Jacod 1975, Theorem 5.4, in the bounded case). Under the hypotheses of
`condExp_mppRepresentation`, for every finite `t`, almost surely on `{T₀ ≤ t}`,
`E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t] = M_{T₀} + ∫_{[0, t] × E} W d(ξ - ν)` with the predictable
integrand `W = mppRepIntegrand n g`. -/
theorem condExp_mppRepresentation_mppRepIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ∀ᵐ ω ∂P, T 0 ω ≤ t →
      (P[fun ω => g (mppHist T Z n ω, mppNext T Z n ω) | mppFiltration hT hZ t]) ω =
        mppCondExpProcess T Z P n g (T 0 ω) ω +
          mppCompensatedIntegral T Z P (mppRepIntegrand T Z P n g) (Iic t ×ˢ univ) ω := by
  filter_upwards [condExp_mppRepresentation hT hZ hinc hatom n hg hC ht,
    ae_mppRepIntegral_eq_mppCompensatedIntegral hT hZ hinc hatom n hg hC] with ω h1 h2 h0
  rw [h1 h0, h2 t ht]

end OneIntegrand

/-! ### Conditional expectations given the history -/

section History

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

omit [StandardBorelSpace E] [Nonempty E] in
/-- The σ-algebras generated by the histories `Yₙ` increase with `n`. -/
theorem comap_mppHist_le_comap_mppHist {m n : ℕ} (hmn : m ≤ n) :
    MeasurableSpace.comap (mppHist T Z m) inferInstance ≤
      MeasurableSpace.comap (mppHist T Z n) inferInstance := by
  have : mppHist T Z m = (fun y : Fin (n + 1) → ℝ≥0∞ × E =>
      fun i : Fin (m + 1) => y (Fin.castLE (by omega) i)) ∘ mppHist T Z n := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval fun i => measurable_pi_apply _).comap_le

omit [StandardBorelSpace E] [Nonempty E] in
theorem comap_mppHist_le (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n)) (n : ℕ) :
    MeasurableSpace.comap (mppHist T Z n) inferInstance ≤ mΩ :=
  (measurable_mppHist hT hZ n).comap_le

/-- `g'(Yₙ) = E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | Yₙ]`, with `g' = mppMean n g`. -/
theorem mppMean_mppHist_ae_eq_condExp (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    (fun ω => mppMean T Z P n g (mppHist T Z n ω)) =ᵐ[P]
      P[fun ω => g (mppHist T Z n ω, mppNext T Z n ω) |
        MeasurableSpace.comap (mppHist T Z n) inferInstance] := by
  have hint : ∀ φ : Ω → ℝ, Measurable φ → (∀ ω, |φ ω| ≤ C) → Integrable φ P := fun φ hφ hφC =>
    ⟨hφ.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hφC x))⟩
  have hmeas : Measurable[MeasurableSpace.comap (mppHist T Z n) inferInstance]
      fun ω => mppMean T Z P n g (mppHist T Z n ω) :=
    (measurable_mppMean n hg).comp (comap_measurable _)
  refine ae_eq_condExp_of_forall_setIntegral_eq (comap_mppHist_le hT hZ n)
    (hint _ (hg.comp ((measurable_mppHist hT hZ n).prodMk (measurable_mppNext hT hZ n)))
      fun ω => hC _)
    (fun s _ _ => (hint _ (hmeas.mono (comap_mppHist_le hT hZ n) le_rfl)
      fun ω => abs_mppMean_le n hC _).integrableOn) (fun s hs _ => ?_) hmeas.aestronglyMeasurable
  obtain ⟨D, hD, rfl⟩ := hs
  exact (setIntegral_preimage_mppHist_eq_mppMean hT hZ n hg hC hD).symm

/-- **The value of the explicit martingale at the first time.** Almost surely on `{T₀ < ∞}`,
`mppCondExpProcess n g T₀ = E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | Y₀]`. -/
theorem ae_mppCondExpProcess_mppTime_zero_eq_condExp (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    ∀ᵐ ω ∂P, T 0 ω ≠ ⊤ → mppCondExpProcess T Z P n g (T 0 ω) ω =
      (P[fun ω => g (mppHist T Z n ω, mppNext T Z n ω) |
        MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω := by
  induction n generalizing C with
  | zero =>
    filter_upwards [ae_mppTailMean_mppTime_eq_mppMean hT hZ hinc 0 g,
      mppMean_mppHist_ae_eq_condExp (P := P) hT hZ 0 hg hC] with ω h1 h2 h0
    have hT1 : ¬ T 1 ω ≤ T 0 ω := fun h => (hinc ω 0).elim (fun h' => h'.not_ge h)
      fun h' => h0 (top_le_iff.1 (h' ▸ h))
    simp only [mppCondExpProcess, hT1, ↓reduceIte]
    rw [h1 h0, h2]
  | succ m ih =>
    set g' := mppPrevIntegrand T Z P m g with hg'
    have hg'm : Measurable g' := measurable_mppPrevIntegrand m hg
    have hg'C : ∀ x, |g' x| ≤ C := fun x => abs_mppMean_le (m + 1) hC _
    have e : (fun ω => g' (mppHist T Z m ω, mppNext T Z m ω)) =
        fun ω => mppMean T Z P (m + 1) g (mppHist T Z (m + 1) ω) := by
      funext ω
      rw [hg', mppPrevIntegrand, mppHist_succ]
    have h2 := condExp_congr_ae (m := MeasurableSpace.comap (mppHist T Z 0) inferInstance)
      (mppMean_mppHist_ae_eq_condExp (P := P) hT hZ (m + 1) hg hC)
    have h3 := condExp_condExp_of_le (μ := P)
      (f := fun ω => g (mppHist T Z (m + 1) ω, mppNext T Z (m + 1) ω))
      (comap_mppHist_le_comap_mppHist (T := T) (Z := Z) (Nat.zero_le (m + 1)))
      (comap_mppHist_le hT hZ (m + 1))
    filter_upwards [ih hg'm hg'C, h2, h3] with ω hIH h2 h3 h0
    have hlt0 : T 0 ω < T (m + 1) ω := by
      have h01 : T 0 ω < T 1 ω := (hinc ω 0).elim id fun h => h ▸ lt_top_iff_ne_top.2 h0
      exact h01.trans_le (mppTime_le_of_mem_mppIncreasing (hinc ω) (by omega))
    rw [mppCondExpProcess_succ_of_lt m g hlt0, hIH h0, e, h2, h3]

omit [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure P] in
/-- **Doob–Dynkin for the history**: `E[h | Yₙ₊₁] = gₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)` almost surely for a
measurable `gₙ` bounded by `max C 0` when `|h| ≤ C`. -/
theorem exists_condExp_mppHist_succ_eq {h : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |h ω| ≤ C) (n : ℕ) :
    ∃ g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ, Measurable g ∧
      (∀ x, |g x| ≤ max C 0) ∧
      (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) =ᵐ[P]
        P[h | MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance] := by
  obtain ⟨f, hf, hfeq⟩ := (stronglyMeasurable_condExp (μ := P) (f := h)
    (m := MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance)).measurable
    |>.exists_eq_measurable_comp
  set C' := max C 0 with hC'
  refine ⟨fun x => max (-C') (min C' (f (Fin.snoc (α := fun _ => ℝ≥0∞ × E) x.1 x.2))),
    (measurable_const.max (measurable_const.min (hf.comp (measurable_snoc_prod n)))),
    fun x => abs_le.2 ⟨le_max_left _ _, max_le (by linarith [le_max_right C 0])
      (min_le_left _ _)⟩, ?_⟩
  filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P)
    (m := MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance) (ae_of_all _ hC)]
    with ω hω
  rw [← mppHist_succ, ← Function.comp_apply (f := f), ← hfeq]
  have := abs_le.1 (hω.trans (le_max_left C 0))
  rw [min_eq_right this.2, max_eq_right this.1]

/-- **Consistency of the projections**: if `gₖ(Yₖ, Tₖ₊₁, Zₖ₊₁) = E[h | Yₖ₊₁]` for every `k`, then
integrating out the last point of `gₖ₊₁` gives back `gₖ`, almost surely. -/
theorem ae_mppPrevIntegrand_eq_of_condExp (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) {h : Ω → ℝ}
    {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hgm : ∀ k, Measurable (gs k))
    {C : ℝ} (hgC : ∀ k x, |gs k x| ≤ C)
    (hgeq : ∀ k, (fun ω => gs k (mppHist T Z k ω, mppNext T Z k ω)) =ᵐ[P]
      P[h | MeasurableSpace.comap (mppHist T Z (k + 1)) inferInstance]) (k : ℕ) :
    ∀ᵐ ω ∂P, mppPrevIntegrand T Z P k (gs (k + 1)) (mppHist T Z k ω, mppNext T Z k ω) =
      gs k (mppHist T Z k ω, mppNext T Z k ω) := by
  have h1 := mppMean_mppHist_ae_eq_condExp (P := P) hT hZ (k + 1) (hgm (k + 1)) (hgC (k + 1))
  have h2 := condExp_congr_ae (m := MeasurableSpace.comap (mppHist T Z (k + 1)) inferInstance)
    (hgeq (k + 1))
  have h3 := condExp_condExp_of_le (μ := P) (f := h)
    (comap_mppHist_le_comap_mppHist (T := T) (Z := Z) (Nat.le_succ (k + 1)))
    (comap_mppHist_le hT hZ (k + 1 + 1))
  filter_upwards [h1, h2, h3, hgeq k] with ω h1 h2 h3 h4
  rw [mppPrevIntegrand, ← mppHist_succ, h1, h2, h3, h4]

end History

/-! ### Changing the function on a null set -/

section Congr

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- A property of `(Yₙ, Tₙ₊₁, Zₙ₊₁)` holding almost surely holds, for almost every `ω`, at
`(Yₙ(ω), q)` for almost every `q` under the conditional law of the next point. -/
theorem ae_ae_condDistrib_mppNext_of_ae (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ)
    {p : Set ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E))} (hp : MeasurableSet p)
    (h : ∀ᵐ ω ∂P, (mppHist T Z n ω, mppNext T Z n ω) ∈ p) :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂(condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω)),
      (mppHist T Z n ω, q) ∈ p := by
  have hY := measurable_mppHist hT hZ n
  have hX := measurable_mppNext hT hZ n
  have hjoint : ∀ᵐ x ∂(P.map (mppHist T Z n) ⊗ₘ
      condDistrib (mppNext T Z n) (mppHist T Z n) P), x ∈ p := by
    rw [compProd_map_condDistrib hY.aemeasurable hX.aemeasurable]
    exact (ae_map_iff (hY.prodMk hX).aemeasurable hp).2 h
  exact ae_of_ae_map hY.aemeasurable (Measure.ae_ae_of_ae_compProd hjoint)

/-- The stratum integral only depends on `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` up to a null set. -/
theorem ae_mppCompensatedIntegral_mppStratumIntegrand_congr (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (n : ℕ)
    {g g' : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hg' : Measurable g')
    (hgg : ∀ᵐ ω ∂P, g (mppHist T Z n ω, mppNext T Z n ω) = g' (mppHist T Z n ω, mppNext T Z n ω)) :
    ∀ᵐ ω ∂P, ∀ t, mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω =
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g') (Iic t ×ˢ univ) ω := by
  filter_upwards [hgg, ae_ae_condDistrib_mppNext_of_ae hT hZ n (measurableSet_eq_fun hg hg') hgg]
    with ω h1 h2 t
  set G := condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) with hG
  have h2' : ∀ᵐ q ∂G, g (mppHist T Z n ω, q) = g' (mppHist T Z n ω, q) := h2
  have hm : ∀ s, mppTailMean T Z P n g ω s = mppTailMean T Z P n g' ω s := fun s => by
    simp only [mppTailMean, markedTailMean, ← hG]
    rw [integral_congr_ae (ae_restrict_of_ae h2')]
  have hV : (fun q => g (mppHist T Z n ω, q) - mppTailMean T Z P n g ω q.1) =ᵐ[markedHazard G]
      fun q => g' (mppHist T Z n ω, q) - mppTailMean T Z P n g' ω q.1 := by
    refine (withDensity_absolutelyContinuous G _).ae_le (h2'.mono fun q hq => ?_)
    simp only [hq, hm]
  rw [mppCompensatedIntegral, mppCompensatedIntegral, mppStratumIntegrand_eq_indicator,
    mppStratumIntegrand_eq_indicator,
    setIntegral_mppCounting_stratum (hinc ω) n t (measurable_mppStratumIntegrand_section n hg ω),
    setIntegral_mppCounting_stratum (hinc ω) n t (measurable_mppStratumIntegrand_section n hg' ω),
    setIntegral_mppCompensator_stratum (hinc ω) n t,
    setIntegral_mppCompensator_stratum (hinc ω) n t,
    integral_congr_ae (ae_restrict_of_ae hV), h1, hm]

/-- The sum of the stratum integrals only depends on `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` up to a null set. -/
theorem ae_mppRepIntegral_congr (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (n : ℕ)
    {g g' : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hg' : Measurable g')
    (hgg : ∀ᵐ ω ∂P, g (mppHist T Z n ω, mppNext T Z n ω) = g' (mppHist T Z n ω, mppNext T Z n ω)) :
    ∀ᵐ ω ∂P, ∀ t, mppRepIntegral T Z P n g t ω = mppRepIntegral T Z P n g' t ω := by
  induction n with
  | zero => exact ae_mppCompensatedIntegral_mppStratumIntegrand_congr hT hZ hinc 0 hg hg' hgg
  | succ m ih =>
    have hprev : ∀ᵐ ω ∂P, mppPrevIntegrand T Z P m g (mppHist T Z m ω, mppNext T Z m ω) =
        mppPrevIntegrand T Z P m g' (mppHist T Z m ω, mppNext T Z m ω) := by
      filter_upwards [ae_ae_condDistrib_mppNext_of_ae hT hZ (m + 1) (measurableSet_eq_fun hg hg')
        hgg] with ω hω
      rw [mppPrevIntegrand, mppPrevIntegrand, ← mppHist_succ, mppMean, mppMean]
      exact integral_congr_ae hω
    filter_upwards [ih (measurable_mppPrevIntegrand m hg) (measurable_mppPrevIntegrand m hg') hprev,
      ae_mppCompensatedIntegral_mppStratumIntegrand_congr hT hZ hinc (m + 1) hg hg' hgg]
      with ω h1 h2 t
    simp only [mppRepIntegral, h1 t, h2 t]

/-- For a consistent family `gₖ` (integrating out the last point of `gₖ₊₁` gives `gₖ`), the
sum of the stratum integrals of `gₙ` is `∑_{k ≤ n} ∫_{[0, t] × E} W_k(gₖ) d(ξ - ν)`. -/
theorem ae_mppRepIntegral_eq_sum (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hgm : ∀ k, Measurable (gs k))
    (hcons : ∀ k, ∀ᵐ ω ∂P,
      mppPrevIntegrand T Z P k (gs (k + 1)) (mppHist T Z k ω, mppNext T Z k ω) =
        gs k (mppHist T Z k ω, mppNext T Z k ω)) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t, mppRepIntegral T Z P n (gs n) t ω = ∑ k ∈ Finset.range (n + 1),
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k (gs k)) (Iic t ×ˢ univ) ω := by
  induction n with
  | zero => exact ae_of_all _ fun ω t => by simp [mppRepIntegral]
  | succ m ih =>
    filter_upwards [ih, ae_mppRepIntegral_congr hT hZ hinc m
      (measurable_mppPrevIntegrand m (hgm (m + 1))) (hgm m) (hcons m)] with ω h1 h2 t
    rw [Finset.sum_range_succ, ← h1 t, ← h2 t]
    rfl

end Congr

/-! ### The glued integrand -/

/-- A horizon strictly below infinity is exceeded by some successor time on a non-explosive path. -/
theorem exists_lt_mppTime_succ_of_tendsto {times : ℕ → ℝ≥0∞}
    (h : Tendsto times atTop (𝓝 ⊤)) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ∃ n, t < times (n + 1) := by
  obtain ⟨N, hN⟩ := (h.eventually_const_lt (lt_top_iff_ne_top.2 ht)).exists_forall_of_atTop
  exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩

section Glued

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

variable (T Z P) in
/-- The glued integrand `W = ∑ₖ Wₖ(gₖ)` of a family `gₖ`: on the stratum `(Tₖ, Tₖ₊₁] × E` it is
the stratum integrand of `gₖ` (at most one term of the sum is nonzero). -/
noncomputable def mppGluedIntegrand (gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ)
    (x : (ℝ≥0∞ × Ω) × E) : ℝ :=
  ∑' k, mppStratumIntegrand T Z P k (gs k) x

theorem mppStratumIntegrand_eq_zero_of_not {k : ℕ}
    {g : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} {x : (ℝ≥0∞ × Ω) × E}
    (h : ¬ (T k x.1.2 < x.1.1 ∧ x.1.1 ≤ T (k + 1) x.1.2)) :
    mppStratumIntegrand T Z P k g x = 0 := by
  simp only [mppStratumIntegrand, h, ↓reduceIte]

/-- At each point, at most one stratum integrand is nonzero. -/
theorem exists_mppStratumIntegrand_eq_zero_of_ne
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) (x : (ℝ≥0∞ × Ω) × E) :
    ∃ k, ∀ j ≠ k, mppStratumIntegrand T Z P j (gs j) x = 0 := by
  by_cases h : ∃ k, T k x.1.2 < x.1.1 ∧ x.1.1 ≤ T (k + 1) x.1.2
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, fun j hj => mppStratumIntegrand_eq_zero_of_not fun hj' =>
      hj (eq_of_mem_Ioc_of_mem_Ioc (monotone_of_mem_mppIncreasing (hinc x.1.2)) hk hj')⟩
  · exact ⟨0, fun j _ => mppStratumIntegrand_eq_zero_of_not fun hj => h ⟨j, hj⟩⟩

/-- **The glued integrand is predictable.** -/
theorem measurable_mppGluedIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hgm : ∀ k, Measurable (gs k)) :
    Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      (mppGluedIntegrand T Z P gs) := by
  have hf : ∀ N, Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      fun x => ∑ k ∈ Finset.range N, mppStratumIntegrand T Z P k (gs k) x := fun N =>
    Finset.measurable_sum _ fun k _ => measurable_mppStratumIntegrand hT hZ hinc k (hgm k)
  refine @measurable_of_tendsto_metrizable _ _
    ((mppFiltration hT hZ).predictable.prod inferInstance) _ _ _ _ _ _ hf
    (tendsto_pi_nhds.2 fun x => ?_)
  obtain ⟨k, hk⟩ := exists_mppStratumIntegrand_eq_zero_of_ne (P := P) hinc gs x
  rw [mppGluedIntegrand, (hasSum_single k hk).tsum_eq]
  exact (hasSum_single k hk).tendsto_sum_nat

/-- Before `Tₙ₊₁`, the glued integrand is the finite sum of the first `n + 1` stratum
integrands. -/
theorem mppGluedIntegrand_eq_sum (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) {n : ℕ} {x : (ℝ≥0∞ × Ω) × E}
    (hx : x.1.1 < T (n + 1) x.1.2) :
    mppGluedIntegrand T Z P gs x =
      ∑ k ∈ Finset.range (n + 1), mppStratumIntegrand T Z P k (gs k) x := by
  refine tsum_eq_sum fun k hk => mppStratumIntegrand_eq_zero_of_not fun h => ?_
  rw [Finset.mem_range, not_lt] at hk
  exact (h.1.trans hx).not_ge (mppTime_le_of_mem_mppIncreasing (hinc x.1.2) hk)

/-- Before `Tₙ₊₁`, the compensated integral of the glued integrand is the sum of the stratum
integrals. -/
theorem mppCompensatedIntegral_mppGluedIntegrand_eq_sum
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) {n : ℕ} {ω : Ω} {t : ℝ≥0∞}
    (ht : t < T (n + 1) ω)
    (hint : ∀ k ∈ Finset.range (n + 1),
      IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCompensator T Z P ω)) :
    mppCompensatedIntegral T Z P (mppGluedIntegrand T Z P gs) (Iic t ×ˢ univ) ω =
      ∑ k ∈ Finset.range (n + 1),
        mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k (gs k)) (Iic t ×ˢ univ) ω := by
  have hS : MeasurableSet (Iic t ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
  have hEq : EqOn (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2))
      (fun q => ∑ k ∈ Finset.range (n + 1), mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2))
      (Iic t ×ˢ univ) := fun q hq =>
    mppGluedIntegrand_eq_sum hinc gs (lt_of_le_of_lt hq.1 ht)
  simp only [mppCompensatedIntegral]
  rw [setIntegral_congr_fun hS hEq, setIntegral_congr_fun hS hEq,
    integral_finsetSum _ fun k hk => (hint k hk).1, integral_finsetSum _ fun k hk => (hint k hk).2,
    ← Finset.sum_sub_distrib]

/-- On a finite horizon, the glued integrand is integrable whenever its strata are integrable:
non-explosion makes it equal there to a finite sum of stratum integrands. -/
theorem ae_integrableOn_mppGluedIntegrand
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤))
    (hint : ∀ᵐ ω ∂P, ∀ k t, t ≠ ⊤ →
      IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCompensator T Z P ω)) :
    ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
      IntegrableOn (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCompensator T Z P ω) := by
  filter_upwards [hexpl, hint] with ω hω hI t ht
  obtain ⟨n, hn⟩ := exists_lt_mppTime_succ_of_tendsto hω ht
  have hS : MeasurableSet (Iic t ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
  have hEq : EqOn
      (fun q => ∑ k ∈ Finset.range (n + 1), mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2))
      (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2)) (Iic t ×ˢ univ) :=
    fun q hq => (mppGluedIntegrand_eq_sum hinc gs (lt_of_le_of_lt hq.1 hn)).symm
  exact ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (hI k t ht).1) hEq hS,
    IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (hI k t ht).2) hEq hS⟩

end Glued

/-! ### All bounded variables, non-explosive case -/

section Limit

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

omit [StandardBorelSpace E] [Nonempty E] in
/-- **Before `Tₙ₊₁`, conditioning on `𝓕_t` factors through `Yₙ₊₁`**: on `{t < Tₙ₊₁}`,
`E[h | 𝓕_t] = E[E[h | Yₙ₊₁] | 𝓕_t]` almost surely. -/
theorem ae_condExp_eq_condExp_condExp_mppHist_of_lt (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {h : Ω → ℝ} (hh : Integrable h P) (t : ℝ≥0∞) (n : ℕ) :
    ∀ᵐ ω ∂P, t < T (n + 1) ω →
      (P[h | mppFiltration hT hZ t]) ω =
        (P[P[h | MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance] |
          mppFiltration hT hZ t]) ω := by
  set 𝓕 := mppFiltration hT hZ with h𝓕
  set h' := P[h | MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance] with hh'
  have hB : MeasurableSet[𝓕 t] {ω | t < T (n + 1) ω} :=
    measurableSet_lt_mppFiltration hT hZ hinc _ t
  have hBm : MeasurableSet {ω | t < T (n + 1) ω} := 𝓕.le t _ hB
  have e1 := condExp_indicator (m := 𝓕 t) hh hB
  have e2 := condExp_indicator (m := 𝓕 t) (integrable_condExp (f := h) (μ := P)
    (m := MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance)) hB
  have e3 : P[{ω | t < T (n + 1) ω}.indicator h' | 𝓕 t] =ᵐ[P]
      P[{ω | t < T (n + 1) ω}.indicator h | 𝓕 t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) (hh.indicator hBm)
      (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [setIntegral_condExp (𝓕.le t) (integrable_condExp.indicator hBm) hs,
      setIntegral_indicator hBm, setIntegral_indicator hBm]
    obtain ⟨D, hD, hsD⟩ := exists_mppHist_preimage_eq_inter_lt hT hZ hinc t hs n
    rw [hsD, setIntegral_condExp (comap_mppHist_le hT hZ (n + 1)) hh ⟨D, hD, rfl⟩]
  filter_upwards [e1, e2, e3] with ω h1 h2 h3 hω
  have hmem : ω ∈ {ω | t < T (n + 1) ω} := hω
  rw [indicator_of_mem hmem] at h1 h2
  rw [← h1, ← h3, h2]

/-- **Martingale representation of every bounded variable, non-explosive case** (Jacod 1975,
Theorem 5.4, in the bounded case; Chou–Meyer 1975; Boel–Varaiya–Wong 1975). Let `(Tₙ, Zₙ)` be a
marked point process whose points are increasing and do not explode (`Tₙ → ∞` almost surely),
and whose conditional laws `Gₖ(Yₖ)` of the next point have, almost surely, no atoms at finite
times. For every bounded measurable `h` there is a predictable integrand `W`, integrable on
`[0, t] × E` for `ξ` and `ν` (almost surely, for every finite `t`), such that for every finite
`t`, almost surely on `{T₀ ≤ t}`,
`E[h | 𝓕_t] = E[h | Y₀] + ∫_{[0, t] × E} W d(ξ - ν)`. -/
theorem exists_condExp_mppRepresentation (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤))
    {h : Ω → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ ω, |h ω| ≤ C) :
    ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W ∧
      (∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCounting T Z ω) ∧
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCompensator T Z P ω)) ∧
      ∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P, T 0 ω ≤ t →
        (P[h | mppFiltration hT hZ t]) ω =
          (P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω +
            mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω := by
  choose gs hgm hgC hgeq using fun k => exists_condExp_mppHist_succ_eq (T := T) (Z := Z) (P := P)
    hC k
  have hcons := ae_mppPrevIntegrand_eq_of_condExp hT hZ hgm hgC hgeq
  have hhi : Integrable h P := ⟨hh.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC x))⟩
  have hint := ae_all_iff.2 fun k =>
    ae_integrableOn_mppStratumIntegrand hT hZ hinc k (hgm k) (hgC k) (hatom k)
  refine ⟨mppGluedIntegrand T Z P gs, measurable_mppGluedIntegrand hT hZ hinc hgm, ?_, ?_⟩
  · exact ae_integrableOn_mppGluedIntegrand hinc gs hexpl hint
  · intro t ht
    have hσ0 : ∀ n, MeasurableSpace.comap (mppHist T Z 0) inferInstance ≤
        MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance := fun n =>
      comap_mppHist_le_comap_mppHist (Nat.zero_le _)
    filter_upwards [hexpl, hint,
      ae_all_iff.2 fun n => condExp_mppRepresentation hT hZ hinc hatom n (hgm n) (hgC n) ht,
      ae_all_iff.2 fun n => ae_condExp_eq_condExp_condExp_mppHist_of_lt hT hZ hinc hhi t n,
      ae_all_iff.2 fun n => condExp_congr_ae (m := mppFiltration hT hZ t) (hgeq n),
      ae_all_iff.2 fun n => ae_mppCondExpProcess_mppTime_zero_eq_condExp hT hZ hinc n (hgm n)
        (hgC n),
      ae_all_iff.2 fun n => condExp_congr_ae
        (m := MeasurableSpace.comap (mppHist T Z 0) inferInstance) (hgeq n),
      ae_all_iff.2 fun n => condExp_condExp_of_le (μ := P) (f := h) (hσ0 n)
        (comap_mppHist_le hT hZ (n + 1)),
      ae_all_iff.2 fun n => ae_mppRepIntegral_eq_sum hT hZ hinc hgm hcons n]
      with ω hω hI hrep hB hF hM0 hσ hσσ hsum h0
    obtain ⟨n, hn⟩ := exists_lt_mppTime_succ_of_tendsto hω ht
    have hT0 : T 0 ω ≠ ⊤ := ne_top_of_le_ne_top ht h0
    rw [hB n hn, ← hF n, hrep n h0, hM0 n hT0, hσ n, hσσ n, hsum n t,
      mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs hn fun k _ => hI k t ht]

end Limit

/-! ### Uniqueness of the integrand -/

section Uniqueness

variable {E Ω : Type*} [MeasurableSpace E] {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

/-- If `∫_{(a, t] × E} D dν = 0` for every `t ∈ [a, b)`, then `∫_{(a, b) × E} D dν = 0`. -/
theorem setIntegral_Ioo_prod_eq_zero_of_forall_Ioc {ν : Measure (ℝ≥0∞ × E)} {D : ℝ≥0∞ × E → ℝ}
    {a b : ℝ≥0∞} (hab : a < b) (hD : IntegrableOn D (Ioo a b ×ˢ univ) ν)
    (h : ∀ t, a ≤ t → t < b → ∫ q in Ioc a t ×ˢ univ, D q ∂ν = 0) :
    ∫ q in Ioo a b ×ˢ univ, D q ∂ν = 0 := by
  obtain ⟨u, hu_mono, hu_mem, hu_lim⟩ := exists_seq_strictMono_tendsto' hab
  have hunion : (⋃ j, Ioc a (u j) ×ˢ (univ : Set E)) = Ioo a b ×ˢ univ := by
    ext q
    simp only [mem_iUnion, mem_prod, mem_Ioc, mem_Ioo, mem_univ, and_true]
    constructor
    · rintro ⟨j, h1, h2⟩
      exact ⟨h1, h2.trans_lt (hu_mem j).2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj⟩ := (hu_lim.eventually_const_lt h2).exists
      exact ⟨j, h1, hj.le⟩
  have hlim := tendsto_setIntegral_of_monotone (μ := ν) (f := D)
    (s := fun j => Ioc a (u j) ×ˢ (univ : Set E))
    (fun j => measurableSet_Ioc.prod MeasurableSet.univ)
    (fun i j hij => prod_mono (Ioc_subset_Ioc_right (hu_mono.monotone hij)) subset_rfl)
    (by rw [hunion]; exact hD)
  rw [hunion] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun j => ?_)
  exact (h (u j) (hu_mem j).1.le (hu_mem j).2).symm

/-- **The jumps of an integral against the counting measure, pathwise.** Let `ν` be a measure on
`[0, ∞] × E` without atoms in time and `D` a measurable function, integrable on every
`[0, t] × E`, `t < ∞`, for `ξ(ω)` and `ν`. If `∫_{[0, t] × E} D dξ(ω) = ∫_{[0, t] × E} D dν`
for every finite `t`, then `D` vanishes at every point `(Tₙ₊₁, Zₙ₊₁)` with `Tₙ₊₁ < ∞`: the
left side jumps by `D(Tₙ₊₁, Zₙ₊₁)` at `Tₙ₊₁`, the right side is continuous. -/
theorem apply_mppNext_eq_zero_of_setIntegral_eq {ω : Ω} (hω : ω ∈ mppIncreasing T)
    {ν : Measure (ℝ≥0∞ × E)} {D : ℝ≥0∞ × E → ℝ} (hD : Measurable D)
    (hξ : ∀ t, t ≠ ⊤ → IntegrableOn D (Iic t ×ˢ univ) (mppCounting T Z ω))
    (hν : ∀ t, t ≠ ⊤ → IntegrableOn D (Iic t ×ˢ univ) ν)
    (hatom : ∀ s, s ≠ ⊤ → ν ({s} ×ˢ univ) = 0)
    (heq : ∀ t, t ≠ ⊤ →
      ∫ q in Iic t ×ˢ univ, D q ∂(mppCounting T Z ω) = ∫ q in Iic t ×ˢ univ, D q ∂ν)
    {n : ℕ} (hn : T (n + 1) ω ≠ ⊤) : D (mppNext T Z n ω) = 0 := by
  have hab : T n ω < T (n + 1) ω := (hω n).resolve_right hn
  have ha : T n ω ≠ ⊤ := ne_top_of_lt hab
  -- On `(Tₙ, t] × E`, `Tₙ ≤ t < ∞`, both integrals agree.
  have hdiff : ∀ t, T n ω ≤ t → t ≠ ⊤ →
      ∫ q in Ioc (T n ω) t ×ˢ univ, D q ∂(mppCounting T Z ω) =
        ∫ q in Ioc (T n ω) t ×ˢ univ, D q ∂ν := fun t hat ht => by
    have h1 := setIntegral_Iic_prod_eq_add hat (hξ t ht)
    have h2 := setIntegral_Iic_prod_eq_add hat (hν t ht)
    have h3 := heq t ht
    have h4 := heq (T n ω) ha
    linarith
  -- Before `Tₙ₊₁`, there is no point in `(Tₙ, t]`.
  have hbefore : ∀ t, T n ω ≤ t → t < T (n + 1) ω →
      ∫ q in Ioc (T n ω) t ×ˢ univ, D q ∂ν = 0 := fun t hat htb => by
    rw [← hdiff t hat (ne_top_of_lt htb)]
    have : Ioc (T n ω) t = Ioc (T n ω) (min t (T (n + 1) ω)) := by rw [min_eq_left htb.le]
    have hc : ¬ (T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤) := fun h => (not_le.2 htb) h.1
    rw [this, mppCounting_restrict_stratum hω n t]
    simp only [hc, ↓reduceIte, integral_zero_measure]
  -- At `Tₙ₊₁`, the point `(Tₙ₊₁, Zₙ₊₁)`.
  have hat : D (mppNext T Z n ω) = ∫ q in Ioc (T n ω) (T (n + 1) ω) ×ˢ univ, D q ∂ν := by
    rw [← hdiff _ hab.le hn]
    have : Ioc (T n ω) (T (n + 1) ω) = Ioc (T n ω) (min (T (n + 1) ω) (T (n + 1) ω)) := by
      rw [min_self]
    have hc : T (n + 1) ω ≤ T (n + 1) ω ∧ T (n + 1) ω ≠ ⊤ := ⟨le_rfl, hn⟩
    rw [this, mppCounting_restrict_stratum hω n _, ite_eq_left_of_eq_true _ _ (eq_true hc),
      integral_dirac' _ _ hD.stronglyMeasurable]
  -- The integral on `(Tₙ, Tₙ₊₁) × E` is a limit of zeros.
  have hIoo := setIntegral_Ioo_prod_eq_zero_of_forall_Ioc hab
    ((hν _ hn).mono_set (prod_mono (fun x (hx : x ∈ Ioo (T n ω) (T (n + 1) ω)) => hx.2.le)
      subset_rfl)) hbefore
  have hdisj : Disjoint (Ioo (T n ω) (T (n + 1) ω)) {T (n + 1) ω} :=
    disjoint_singleton_right.2 fun h => lt_irrefl _ h.2
  have h1 : Ioo (T n ω) (T (n + 1) ω) ⊆ Iic (T (n + 1) ω) := fun x hx => hx.2.le
  have h2 : ({T (n + 1) ω} : Set ℝ≥0∞) ⊆ Iic (T (n + 1) ω) := fun x hx =>
    (mem_singleton_iff.1 hx).le
  rw [hat, ← Ioo_union_right hab, union_prod,
    setIntegral_union (hdisj.set_prod_left _ _)
      ((measurableSet_singleton _).prod MeasurableSet.univ)
      ((hν _ hn).mono_set (prod_mono h1 subset_rfl))
      ((hν _ hn).mono_set (prod_mono h2 subset_rfl)),
    hIoo, setIntegral_measure_zero _ (hatom _ hn), add_zero]

variable [StandardBorelSpace E] [Nonempty E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- If the conditional laws of the points have no atoms in time, neither has the compensator. -/
theorem ae_mppCompensator_singleton_prod_eq_zero
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0) :
    ∀ᵐ ω ∂P, ∀ s, s ≠ ⊤ → mppCompensator T Z P ω ({s} ×ˢ univ) = 0 := by
  filter_upwards [ae_all_iff.2 hatom] with ω hω s hs
  have hm : MeasurableSet ({s} ×ˢ (univ : Set E)) :=
    (measurableSet_singleton s).prod MeasurableSet.univ
  rw [mppCompensator, Measure.sum_apply _ hm]
  refine tsum_eq_zero_iff.2 fun k => ?_
  rw [Measure.restrict_apply hm]
  exact measure_mono_null inter_subset_left
    ((show markedHazard _ ≪ _ from withDensity_absolutelyContinuous _ _) (hω k s hs))

/-- **Uniqueness of the integrand** (Jacod 1975, §5). Assume the conditional laws of the points
have no atoms in time. If two predictable integrands `W`, `W'`, integrable on every `[0, t] × E`,
`t < ∞`, for `ξ` and `ν` (almost surely), have indistinguishable compensated integrals
(almost surely, `∫_{[0, t] × E} W d(ξ - ν) = ∫_{[0, t] × E} W' d(ξ - ν)` for every finite `t`),
then `W = W'` almost everywhere for `ν(ω)`, for almost every `ω`. -/
theorem ae_ae_mppCompensator_eq_of_mppCompensatedIntegral_eq (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    {W W' : (ℝ≥0∞ × Ω) × E → ℝ}
    (hW : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W)
    (hW' : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W')
    (hint : ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
      IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
        (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
        (mppCompensator T Z P ω))
    (hint' : ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
      IntegrableOn (fun q : ℝ≥0∞ × E => W' ((q.1, ω), q.2)) (Iic t ×ˢ univ)
        (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => W' ((q.1, ω), q.2)) (Iic t ×ˢ univ)
        (mppCompensator T Z P ω))
    (heq : ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ → mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω =
      mppCompensatedIntegral T Z P W' (Iic t ×ˢ univ) ω) :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂(mppCompensator T Z P ω), W ((q.1, ω), q.2) = W' ((q.1, ω), q.2) := by
  set D : (ℝ≥0∞ × Ω) × E → ℝ := fun x => W x - W' x with hDdef
  have hDp : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] D := hW.sub hW'
  have hDm : Measurable D := hDp.mono (predictable_prod_le_ennreal _) le_rfl
  have hsec : ∀ ω : Ω, Measurable fun q : ℝ≥0∞ × E => ((q.1, ω), q.2) := fun ω =>
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  -- Step 1: `D` vanishes at the points.
  have h1 : ∀ᵐ ω ∂P, ∀ n, T (n + 1) ω ≠ ⊤ →
      D (((mppNext T Z n ω).1, ω), (mppNext T Z n ω).2) = 0 := by
    filter_upwards [hint, hint', heq, ae_mppCompensator_singleton_prod_eq_zero hatom]
      with ω h1 h2 h3 h4 n hn
    refine apply_mppNext_eq_zero_of_setIntegral_eq (hinc ω) (D := fun q => D ((q.1, ω), q.2))
      (hDm.comp (hsec ω)) (fun t ht => (h1 t ht).1.sub (h2 t ht).1)
      (fun t ht => (h1 t ht).2.sub (h2 t ht).2) h4 (fun t ht => ?_) hn
    have := h3 t ht
    simp only [mppCompensatedIntegral] at this
    simp only [hDdef]
    rw [integral_sub (h1 t ht).1 (h2 t ht).1, integral_sub (h1 t ht).2 (h2 t ht).2]
    linarith
  -- Step 2: hence `∫ |D| dξ = 0`.
  have h2 : ∀ᵐ ω ∂P, ∫⁻ q, ‖D ((q.1, ω), q.2)‖ₑ ∂(mppCounting T Z ω) = 0 := by
    filter_upwards [h1] with ω hω
    rw [lintegral_mppCounting ω (g := fun q => ‖D ((q.1, ω), q.2)‖ₑ) (hDm.comp (hsec ω)).eNorm]
    refine tsum_eq_zero_iff.2 fun n => ?_
    by_cases hn : T (n + 1) ω = ⊤
    · refine indicator_of_notMem (fun h => ?_) _
      exact (show T (n + 1) ω < ⊤ from h.1).ne hn
    · rw [indicator_apply_eq_zero]
      intro _
      rw [eNorm_eq_zero]
      exact hω n hn
  -- Step 3: the compensator identity for the predictable `|D|`.
  have key := lintegral_mppCounting_eq_lintegral_mppCompensator_of_predictable (P := P) hT hZ
    (ae_of_all _ hinc) (H := fun x => ‖D x‖ₑ) (measurable_eNorm.comp hDp)
  rw [lintegral_congr_ae h2, lintegral_zero] at key
  have hmeas : Measurable fun ω => ∫⁻ q, ‖D ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) :=
    measurable_lintegral_mppCompensator hT hZ P
      (g := fun p : Ω × (ℝ≥0∞ × E) => ‖D ((p.2.1, p.1), p.2.2)‖ₑ)
      (hDm.eNorm.comp ((measurable_fst.comp measurable_snd |>.prodMk measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))
  have h3 := (lintegral_eq_zero_iff hmeas).1 key.symm
  filter_upwards [h3] with ω hω
  have := (lintegral_eq_zero_iff (hDm.comp (hsec ω)).eNorm).1 hω
  filter_upwards [this] with q hq
  have : ‖D ((q.1, ω), q.2)‖ₑ = 0 := hq
  rw [eNorm_eq_zero, hDdef, sub_eq_zero] at this
  exact this

end Uniqueness

end ProbabilityTheory.MarkedPointProcess
