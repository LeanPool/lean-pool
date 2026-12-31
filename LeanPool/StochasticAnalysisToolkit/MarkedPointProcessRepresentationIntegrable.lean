/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationLimit

/-!
# Martingale representation for marked point processes: integrable variables

Continuation of `MarkedPointProcessRepresentationLimit`, with the same setting: a marked point
process `(Tₙ, Zₙ)` with values in a standard Borel space `E`, increasing for every `ω`, its natural
filtration `𝓕`, counting measure `ξ`, compensator `ν`, histories `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`, and
conditional laws `Gₙ(Yₙ)` of the next point that have, almost surely, no atoms at finite times.
The bounded hypothesis of `exists_condExp_mppRepresentation` is replaced by integrability.

* **One point.** For `G`-integrable `h`, the one-jump identity
  `m(t) = m(c) - ∫_{(c, t] × E} (h - m) dL_G` still holds when `G((t, ∞] × E) > 0`: apply the
  identity in `[0, ∞]` (`setLIntegral_markedHazard_tailMean_add`) to `h⁺` and `h⁻`. Boundedness
  was only used for integrability against `L_G` on `(c, t] × E`; there `L_G ≤ G / G((t, ∞] × E)`
  and `|m| ≤ ∫ |h| dG / G((t, ∞] × E)`, which is enough.
* **Strata.** If `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` is integrable, then almost surely `g(Yₙ, ·)` is
  `Gₙ(Yₙ)`-integrable, the stratum integrand is integrable on `[0, t] × E` for `ξ` and `ν`, the
  pathwise representation on a stratum holds, and `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t]` is the tail mean
  on `{Tₙ ≤ t < Tₙ₊₁}`.
* **All integrable variables, non-explosive case.** With `gₙ(Yₙ, Tₙ₊₁, Zₙ₊₁) = E[h | Yₙ₊₁]`,
  the strata are telescoped directly (`mppStratum_telescope`) and glued by
  `mppGluedIntegrand`, as in the bounded case.
* **Martingales.** A martingale of `𝓕` indexed by `[0, ∞]` is closed by `M_∞ ∈ L¹`; if `T₀ = 0`,
  it is `M_t = M_0 + ∫_{[0, t] × E} W d(ξ - ν)`. This covers uniformly integrable martingales
  and density processes `Z_t = E[Z_∞ | 𝓕_t]`.

## Main results

* `markedTailMean_eq_sub_setIntegral_of_integrable`,
  `markedTailMean_representation_of_integrable`: the one-point identity for integrable `h`.
* `ae_integrableOn_mppStratumIntegrand_of_integrable`,
  `ae_mppStratum_representation_of_integrable`, `ae_condExp_eq_mppTailMean_of_integrable`:
  strata, integrable case.
* `exists_condExp_mppRepresentation_of_integrable`: **martingale representation of `E[h | 𝓕_t]`
  for every integrable `h`**, when the points do not explode.
* `exists_martingale_mppRepresentation`: **every martingale of the natural filtration indexed by
  `[0, ∞]` is `M_0` plus a compensated integral**, when moreover `T₀ = 0`.

## Hypotheses

* `E` is standard Borel and nonempty, `P` is finite.
* `hinc`: for every `ω`, the times are increasing (`Tₙ < Tₙ₊₁` or `Tₙ₊₁ = ∞`).
* `hatom`: the conditional laws `Gₖ(Yₖ)` have, almost surely, no atoms at finite times.
* `hexpl`: `Tₙ → ∞` almost surely. For martingales, `T₀ = 0` almost surely.

Not treated: the isometry `E ∫_{[0, t] × E} W² dν = E[(M_t - M_0)²]` for square-integrable
martingales, local martingales that are not closed, and the explosive case. The integrand is
only shown to be integrable on `[0, t] × E` pathwise, not `E ∫ |W| dν < ∞`.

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

/-! ### Integrable functions of finitely many points -/

section MPP

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- **Integrability of the stratum integrand, integrable case.** If `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` is
integrable and the conditional law of the next point has almost surely no atoms in time, then
almost surely, for every finite `t`, the stratum integrand `Wₙ` is integrable on `[0, t] × E` for
both the counting measure and the compensator. -/
theorem ae_integrableOn_mppStratumIntegrand_of_integrable (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P)
    (hatom : ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
      IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCompensator T Z P ω) := by
  filter_upwards [hatom, ae_condDistrib_markedSurvival_ne_zero (P := P)
    (measurable_mppHist hT hZ n) (measurable_mppNext hT hZ n),
    ae_integrable_condDistrib_mppNext hT hZ n hg hgi] with ω hω hpos hint t ht
  set G := condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) with hG
  have hS : MeasurableSet (Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hVm := measurable_mppStratumIntegrand_section (T := T) (Z := Z) (P := P) n hg ω
  rw [mppStratumIntegrand_eq_indicator]
  simp only [IntegrableOn, integrable_indicator_iff hS, Measure.restrict_restrict hS,
    Ioc_prod_univ_inter_Iic_prod_univ]
  constructor
  · rw [mppCounting_restrict_stratum (hinc ω) n t]
    split_ifs
    · exact integrable_dirac' hVm.stronglyMeasurable eNorm_lt_top
    · exact integrable_zero_measure
  · rw [mppCompensator_restrict_stratum (hinc ω) n t]
    have hS' : G (Ioi (min t (T (n + 1) ω)) ×ˢ univ) ≠ 0 := by
      change G (Ici (T (n + 1) ω) ×ˢ univ) ≠ 0 at hpos
      by_cases h : T (n + 1) ω ≤ t
      · rw [min_eq_right h, ← measure_Ici_prod_eq_Ioi_prod hω (ne_top_of_le_ne_top ht h)]
        exact hpos
      · rw [min_eq_left (not_le.1 h).le]
        exact fun h0 => hpos (measure_mono_null (prod_mono (Ici_subset_Ioi.2 (not_le.1 h))
          subset_rfl) h0)
    exact integrableOn_markedHazard_sub_markedTailMean hω (hg.comp measurable_prodMk_left) hint
      (ne_top_of_le_ne_top ht (min_le_left _ _)) hS'

/-! ### Conditional expectations on a stratum, integrable case -/

section CondExp

omit [StandardBorelSpace E] [Nonempty E] in
/-- The stratum `{Tₙ ≤ t < Tₙ₊₁}` belongs to `𝓕_t`. -/
theorem measurableSet_mppStratum (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) (t : ℝ≥0∞) : MeasurableSet[mppFiltration hT hZ t] (mppStratum T n t) := by
  have := measurableSet_inter_mppStratum hT hZ hinc n t (F := univ)
    ⟨univ, MeasurableSet.univ, by rw [preimage_univ]⟩
  rwa [univ_inter] at this

/-- The tail mean on the stratum `{Tₙ ≤ t < Tₙ₊₁}` (zero outside) is `𝓕_t`-measurable. -/
theorem measurable_indicator_mppStratum_mppTailMean (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) (t : ℝ≥0∞) :
    Measurable[mppFiltration hT hZ t]
      ((mppStratum T n t).indicator fun ω => mppTailMean T Z P n g ω t) := by
  have hm : Measurable fun y => markedTailMean
      (condDistrib (mppNext T Z n) (mppHist T Z n) P y) (fun q => g (y, q)) t :=
    measurable_markedTailMean_kernel _ hg t
  intro U hU
  rw [indicator_preimage]
  have h1 : MeasurableSet[mppFiltration hT hZ t]
      ((fun ω => mppTailMean T Z P n g ω t) ⁻¹' U ∩ mppStratum T n t) :=
    measurableSet_inter_mppStratum hT hZ hinc n t ⟨_, hm hU, rfl⟩
  exact h1.union (((@measurable_const ℝ Ω _ (mppFiltration hT hZ t) 0) hU).diff
    (measurableSet_mppStratum hT hZ hinc n t))

/-- The tail mean on the stratum `{Tₙ ≤ t < Tₙ₊₁}` (zero outside) is integrable when
`g(Yₙ, Tₙ₊₁, Zₙ₊₁)` is. -/
theorem integrable_indicator_mppStratum_mppTailMean (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P) (t : ℝ≥0∞) :
    Integrable ((mppStratum T n t).indicator fun ω => mppTailMean T Z P n g ω t) P := by
  have hY := measurable_mppHist hT hZ n
  have hX := measurable_mppNext hT hZ n
  set κ := condDistrib (mppNext T Z n) (mppHist T Z n) P with hκ
  set D' : Set (Fin (n + 1) → ℝ≥0∞ × E) := {y | n = 0 ∨ (y (Fin.last n)).1 ≤ t} with hD'
  have hD'm : MeasurableSet D' := measurableSet_setOfPred.2 (Measurable.or
    measurable_const (measurableSet_setOfPred.1 (measurableSet_le
      (measurable_fst.comp (measurable_pi_apply _)) measurable_const)))
  set Φ := (D' ×ˢ (Ioi t ×ˢ (univ : Set E))).indicator
    fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      markedTailMean (κ x.1) (fun q => g (x.1, q)) t with hΦ
  have hΦm : Measurable Φ := ((measurable_markedTailMean_kernel κ hg t).comp
    measurable_fst).indicator (hD'm.prod (measurableSet_Ioi.prod MeasurableSet.univ))
  have hΦi : Integrable Φ (P.map (fun ω => (mppHist T Z n ω, mppNext T Z n ω))) := by
    rw [← compProd_map_condDistrib hY.aemeasurable hX.aemeasurable]
    exact integrable_indicator_markedTailMean_compProd hg
      (integrable_compProd_condDistrib_mppNext hT hZ n hg hgi) hD'm t
  have e : ((mppStratum T n t).indicator fun ω => mppTailMean T Z P n g ω t) =
      Φ ∘ fun ω => (mppHist T Z n ω, mppNext T Z n ω) := by
    funext ω
    have hiff : ω ∈ mppStratum T n t ↔
        (mppHist T Z n ω, mppNext T Z n ω) ∈ D' ×ˢ (Ioi t ×ˢ (univ : Set E)) := by
      simp only [mppStratum, mem_ofPred_eq, mem_prod, hD', mem_Ioi, mem_univ, and_true,
        mppNext, mppHist, Fin.val_last]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hinc ω, h.1, h.2⟩⟩
    by_cases hω : ω ∈ mppStratum T n t
    · rw [indicator_of_mem hω, Function.comp_apply, hΦ, indicator_of_mem (hiff.1 hω)]
      rfl
    · rw [indicator_of_notMem hω, Function.comp_apply, hΦ,
        indicator_of_notMem (fun h => hω (hiff.2 h))]
  rw [e]
  exact (integrable_map_measure hΦm.aestronglyMeasurable (hY.prodMk hX).aemeasurable).1 hΦi

/-- **The conditional expectation on a stratum, integrable case.** Almost surely on
`{Tₙ ≤ t < Tₙ₊₁}`, `E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | 𝓕_t] = mₙ(t)`, the tail mean `mppTailMean`. -/
theorem ae_condExp_eq_mppTailMean_of_integrable (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P) (t : ℝ≥0∞) :
    ∀ᵐ ω ∂P, ω ∈ mppStratum T n t →
      (P[fun ω => g (mppHist T Z n ω, mppNext T Z n ω) | mppFiltration hT hZ t]) ω =
        mppTailMean T Z P n g ω t := by
  set 𝓕 := mppFiltration hT hZ with h𝓕
  have hSt := measurableSet_mppStratum hT hZ hinc n t
  have hSm : MeasurableSet (mppStratum T n t) := 𝓕.le t _ hSt
  have h1 : ((mppStratum T n t).indicator fun ω => mppTailMean T Z P n g ω t) =ᵐ[P]
      P[(mppStratum T n t).indicator (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) | 𝓕 t] :=
    ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) (hgi.indicator hSm)
      (fun s _ _ =>
        (integrable_indicator_mppStratum_mppTailMean hT hZ hinc n hg hgi t).integrableOn)
      (fun s hs _ => by
        rw [setIntegral_indicator hSm, setIntegral_indicator hSm]
        exact (setIntegral_mppStratum_eq_mppTailMean_of_integrable hT hZ hinc n hg hgi t hs).symm)
      (measurable_indicator_mppStratum_mppTailMean hT hZ hinc n hg t).aestronglyMeasurable
  have h2 := condExp_indicator (m := 𝓕 t) hgi hSt
  filter_upwards [h1, h2] with ω h1 h2 hω
  rw [indicator_of_mem hω] at h1 h2
  rw [← h2, ← h1]

end CondExp

/-! ### Projections on the histories, integrable case -/

section History

/-- `ω ↦ g'(Yₙ(ω))`, `g' = mppMean n g`, is integrable when `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` is. -/
theorem integrable_mppMean_mppHist (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P) :
    Integrable (fun ω => mppMean T Z P n g (mppHist T Z n ω)) P := by
  have h := integrable_compProd_condDistrib_mppNext hT hZ n hg hgi
  rw [Measure.compProd] at h
  have h2 := h.integral_compProd
  simp only [Kernel.prodMkLeft_apply, Kernel.const_apply] at h2
  exact (integrable_map_measure (measurable_mppMean n hg).aestronglyMeasurable
    (measurable_mppHist hT hZ n).aemeasurable).1 h2

/-- `g'(Yₙ) = E[g(Yₙ, Tₙ₊₁, Zₙ₊₁) | Yₙ]`, with `g' = mppMean n g`, for `g(Yₙ, Tₙ₊₁, Zₙ₊₁)`
integrable. -/
theorem mppMean_mppHist_ae_eq_condExp_of_integrable (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P) :
    (fun ω => mppMean T Z P n g (mppHist T Z n ω)) =ᵐ[P]
      P[fun ω => g (mppHist T Z n ω, mppNext T Z n ω) |
        MeasurableSpace.comap (mppHist T Z n) inferInstance] := by
  have hmeas : Measurable[MeasurableSpace.comap (mppHist T Z n) inferInstance]
      fun ω => mppMean T Z P n g (mppHist T Z n ω) :=
    (measurable_mppMean n hg).comp (comap_measurable _)
  refine ae_eq_condExp_of_forall_setIntegral_eq (comap_mppHist_le hT hZ n) hgi
    (fun s _ _ => (integrable_mppMean_mppHist hT hZ n hg hgi).integrableOn)
    (fun s hs _ => ?_) hmeas.aestronglyMeasurable
  obtain ⟨D, hD, rfl⟩ := hs
  exact (setIntegral_preimage_mppHist_eq_mppMean_of_integrable hT hZ n hg hgi hD).symm

omit [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure P] in
/-- **Doob–Dynkin for the history**: `E[h | Yₙ₊₁] = gₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)` for a measurable `gₙ`. -/
theorem exists_measurable_condExp_mppHist_succ_eq (h : Ω → ℝ) (n : ℕ) :
    ∃ g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ, Measurable g ∧
      (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) =ᵐ[P]
        P[h | MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance] := by
  obtain ⟨f, hf, hfeq⟩ := (stronglyMeasurable_condExp (μ := P) (f := h)
    (m := MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance)).measurable
    |>.exists_eq_measurable_comp
  refine ⟨fun x => f (Fin.snoc (α := fun _ => ℝ≥0∞ × E) x.1 x.2),
    hf.comp (measurable_snoc_prod n), ae_of_all _ fun ω => ?_⟩
  rw [hfeq, Function.comp_apply, mppHist_succ]

/-- **Consistency of the projections, integrable case**: if `gₖ(Yₖ, Tₖ₊₁, Zₖ₊₁) = E[h | Yₖ₊₁]`
for every `k`, then integrating out the last point of `gₖ₊₁` gives back `gₖ`, almost surely. -/
theorem ae_mppPrevIntegrand_eq_of_condExp_of_integrable (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) {h : Ω → ℝ}
    {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hgm : ∀ k, Measurable (gs k))
    (hgeq : ∀ k, (fun ω => gs k (mppHist T Z k ω, mppNext T Z k ω)) =ᵐ[P]
      P[h | MeasurableSpace.comap (mppHist T Z (k + 1)) inferInstance]) (k : ℕ) :
    ∀ᵐ ω ∂P, mppPrevIntegrand T Z P k (gs (k + 1)) (mppHist T Z k ω, mppNext T Z k ω) =
      gs k (mppHist T Z k ω, mppNext T Z k ω) := by
  have h1 := mppMean_mppHist_ae_eq_condExp_of_integrable (P := P) hT hZ (k + 1) (hgm (k + 1))
    (integrable_condExp.congr (hgeq (k + 1)).symm)
  have h2 := condExp_congr_ae (m := MeasurableSpace.comap (mppHist T Z (k + 1)) inferInstance)
    (hgeq (k + 1))
  have h3 := condExp_condExp_of_le (μ := P) (f := h)
    (comap_mppHist_le_comap_mppHist (T := T) (Z := Z) (Nat.le_succ (k + 1)))
    (comap_mppHist_le hT hZ (k + 1 + 1))
  filter_upwards [h1, h2, h3, hgeq k] with ω h1 h2 h3 h4
  rw [mppPrevIntegrand, ← mppHist_succ, h1, h2, h3, h4]

/-- **The starting value**: almost surely on `{T₀ < ∞}`, the tail mean of `g₀` at `T₀` is
`E[h | Y₀]` when `g₀(Y₀, T₁, Z₁) = E[h | Y₁]`. -/
theorem ae_mppTailMean_mppTime_zero_eq_condExp (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {h : Ω → ℝ} {g : (Fin 1 → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgeq : (fun ω => g (mppHist T Z 0 ω, mppNext T Z 0 ω)) =ᵐ[P]
      P[h | MeasurableSpace.comap (mppHist T Z 1) inferInstance]) :
    ∀ᵐ ω ∂P, T 0 ω ≠ ⊤ → mppTailMean T Z P 0 g ω (T 0 ω) =
      (P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω := by
  filter_upwards [ae_mppTailMean_mppTime_eq_mppMean hT hZ hinc 0 g,
    mppMean_mppHist_ae_eq_condExp_of_integrable (P := P) hT hZ 0 hg
      (integrable_condExp.congr hgeq.symm),
    condExp_congr_ae (m := MeasurableSpace.comap (mppHist T Z 0) inferInstance) hgeq,
    condExp_condExp_of_le (μ := P) (f := h)
      (comap_mppHist_le_comap_mppHist (T := T) (Z := Z) (Nat.zero_le 1))
      (comap_mppHist_le hT hZ 1)] with ω h1 h2 h3 h4 h0
  rw [h1 h0, h2, h3, h4]

end History

/-! ### All integrable variables, non-explosive case -/

section Limit

/-- **Telescoping the strata, pathwise.** If, on each stratum, the explicit martingale is its
value at `Tₖ` plus the stratum integral, if its value at `Tₖ₊₁` is the terminal value of the
previous stratum, and if it starts from `c₀`, then on `{Tₖ ≤ t}` it is `c₀` plus the sum of the
first `k + 1` stratum integrals. -/
theorem mppStratum_telescope {ω : Ω} (hω : ω ∈ mppIncreasing T)
    {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} {c₀ : ℝ} {t : ℝ≥0∞} (ht : t ≠ ⊤)
    (hR : ∀ k s, T k ω ≤ s → s ≠ ⊤ →
      (if T (k + 1) ω ≤ s then gs k (mppHist T Z k ω, mppNext T Z k ω)
        else mppTailMean T Z P k (gs k) ω s) =
      mppTailMean T Z P k (gs k) ω (T k ω) +
        mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k (gs k)) (Iic s ×ˢ univ) ω)
    (hM : ∀ k, T (k + 1) ω ≠ ⊤ → mppTailMean T Z P (k + 1) (gs (k + 1)) ω (T (k + 1) ω) =
      gs k (mppHist T Z k ω, mppNext T Z k ω))
    (h0 : mppTailMean T Z P 0 (gs 0) ω (T 0 ω) = c₀) (k : ℕ) (hk : T k ω ≤ t) :
    (if T (k + 1) ω ≤ t then gs k (mppHist T Z k ω, mppNext T Z k ω)
      else mppTailMean T Z P k (gs k) ω t) =
    c₀ + ∑ j ∈ Finset.range (k + 1),
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P j (gs j)) (Iic t ×ˢ univ) ω := by
  induction k with
  | zero => rw [hR 0 t hk ht, h0, Finset.sum_range_one]
  | succ k ih =>
    have hk' : T k ω ≤ t := (mppTime_le_of_mem_mppIncreasing hω (Nat.le_succ k)).trans hk
    have := ih hk'
    rw [ite_eq_left hk] at this
    rw [hR (k + 1) t hk ht, hM k (ne_top_of_le_ne_top ht hk), this,
      Finset.sum_range_succ _ (k + 1), add_assoc]

/-- **Martingale representation of every integrable variable, non-explosive case** (Jacod 1975,
Theorem 5.4; Chou–Meyer 1975; Boel–Varaiya–Wong 1975). Let `(Tₙ, Zₙ)` be a marked point process
whose points are increasing and do not explode (`Tₙ → ∞` almost surely), and whose conditional
laws `Gₖ(Yₖ)` of the next point have, almost surely, no atoms at finite times. For every
integrable `h` there is a predictable integrand `W`, integrable on `[0, t] × E` for `ξ` and `ν`
(almost surely, for every finite `t`), such that for every finite `t`, almost surely on
`{T₀ ≤ t}`, `E[h | 𝓕_t] = E[h | Y₀] + ∫_{[0, t] × E} W d(ξ - ν)`. -/
theorem exists_condExp_mppRepresentation_of_integrable (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤))
    {h : Ω → ℝ} (hh : Integrable h P) :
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
  choose gs hgm hgeq using fun k =>
    exists_measurable_condExp_mppHist_succ_eq (T := T) (Z := Z) (P := P) h k
  have hgi : ∀ k, Integrable (fun ω => gs k (mppHist T Z k ω, mppNext T Z k ω)) P := fun k =>
    integrable_condExp.congr (hgeq k).symm
  have hcons := ae_mppPrevIntegrand_eq_of_condExp_of_integrable hT hZ hgm hgeq
  have hint := ae_all_iff.2 fun k =>
    ae_integrableOn_mppStratumIntegrand_of_integrable hT hZ hinc k (hgm k) (hgi k) (hatom k)
  refine ⟨mppGluedIntegrand T Z P gs, measurable_mppGluedIntegrand hT hZ hinc hgm, ?_, ?_⟩
  · exact ae_integrableOn_mppGluedIntegrand hinc gs hexpl hint
  · intro t ht
    filter_upwards [hexpl, hint,
      ae_all_iff.2 fun n => ae_condExp_eq_condExp_condExp_mppHist_of_lt hT hZ hinc hh t n,
      ae_all_iff.2 fun n => condExp_congr_ae (m := mppFiltration hT hZ t) (hgeq n),
      ae_all_iff.2 fun n => ae_condExp_eq_mppTailMean_of_integrable hT hZ hinc n (hgm n)
        (hgi n) t,
      ae_all_iff.2 fun n => ae_mppStratum_representation_of_integrable hT hZ hinc n (hgm n)
        (hgi n) (hatom n),
      ae_all_iff.2 fun n => ae_mppTailMean_mppTime_eq_mppMean hT hZ hinc (n + 1) (gs (n + 1)),
      ae_all_iff.2 hcons,
      ae_mppTailMean_mppTime_zero_eq_condExp hT hZ hinc (hgm 0) (hgeq 0)]
      with ω hω hI hB hF hS hR hM hC h0 hT0le
    have hT0 : T 0 ω ≠ ⊤ := ne_top_of_le_ne_top ht hT0le
    classical
    have hex : ∃ n, t < T (n + 1) ω := exists_lt_mppTime_succ_of_tendsto hω ht
    have hn : t < T (Nat.find hex + 1) ω := Nat.find_spec hex
    have hnle : T (Nat.find hex) ω ≤ t := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0' | hpos
      · rw [h0']
        exact hT0le
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have := Nat.find_min hex (show k < Nat.find hex by omega)
        rw [hk]
        exact not_lt.1 this
    have hstr : ω ∈ mppStratum T (Nat.find hex) t := ⟨hinc ω, Or.inr hnle, hn⟩
    have htel := mppStratum_telescope (hinc ω) ht (fun k s hk hs => hR k s hk hs)
      (fun k hk => by rw [hM k hk, ← hC k, mppPrevIntegrand, ← mppHist_succ]) (h0 hT0)
      (Nat.find hex) hnle
    rw [ite_eq_right (not_le.2 hn)] at htel
    rw [hB _ hn, ← hF _, hS _ hstr, htel, mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs
      hn fun k _ => hI k t ht]

/-- The compensated integral on `[0, 0] × E` vanishes: neither `ξ` nor `ν` charges time `0`. -/
theorem mppCompensatedIntegral_Iic_zero {ω : Ω} (hω : ω ∈ mppIncreasing T)
    (W : (ℝ≥0∞ × Ω) × E → ℝ) :
    mppCompensatedIntegral T Z P W (Iic 0 ×ˢ univ) ω = 0 := by
  rw [mppCompensatedIntegral, Measure.restrict_eq_zero.2
      (mppCounting_Iic_zero hω MeasurableSet.univ),
    Measure.restrict_eq_zero.2 (mppCompensator_Iic_zero P ω MeasurableSet.univ),
    integral_zero_measure, sub_zero]

/-- **Martingale representation of every martingale of the natural filtration, non-explosive
case** (Jacod 1975, Theorem 5.4; Chou–Meyer 1975; Boel–Varaiya–Wong 1975). Under the hypotheses
of `exists_condExp_mppRepresentation_of_integrable`, if moreover `T₀ = 0` almost surely, every
martingale `M` of the natural filtration indexed by `[0, ∞]` (hence closed by the integrable
`M_∞`, `M_t = E[M_∞ | 𝓕_t]`; for instance a density process) is a compensated integral:
there is a predictable integrand `W`, integrable on `[0, t] × E` for `ξ` and `ν` (almost surely,
for every finite `t`), with `M_t = M_0 + ∫_{[0, t] × E} W d(ξ - ν)` almost surely, for every
finite `t`. -/
theorem exists_martingale_mppRepresentation (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤)) (hT0 : ∀ᵐ ω ∂P, T 0 ω = 0)
    {M : ℝ≥0∞ → Ω → ℝ} (hM : Martingale M (mppFiltration hT hZ) P) :
    ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W ∧
      (∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCounting T Z ω) ∧
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCompensator T Z P ω)) ∧
      ∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P,
        M t ω = M 0 ω + mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω := by
  obtain ⟨W, hWm, hWi, hrep⟩ :=
    exists_condExp_mppRepresentation_of_integrable hT hZ hinc hatom hexpl (hM.integrable ⊤)
  refine ⟨W, hWm, hWi, fun t ht => ?_⟩
  filter_upwards [hT0, hM.condExp_ae_eq (i := t) (j := ⊤) le_top,
    hM.condExp_ae_eq (i := 0) (j := ⊤) zero_le, hrep t ht,
    hrep 0 ENNReal.zero_ne_top] with ω h0 h1 h2 h3 h4
  rw [← h1, ← h2, h3 (h0 ▸ zero_le), h4 h0.le, mppCompensatedIntegral_Iic_zero (hinc ω), add_zero]

end Limit

end MPP

end ProbabilityTheory.MarkedPointProcess
