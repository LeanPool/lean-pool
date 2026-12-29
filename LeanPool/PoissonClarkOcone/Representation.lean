/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/PointProcess/ClarkOcone/Representation.lean
-/

public import LeanPool.PoissonClarkOcone.ShiftedDerivative

import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Atomless-Time `L¹` Malliavin Uniqueness and Poisson Clark–Ocone Representation

Establishes the atomless-time `L¹` Malliavin uniqueness theorem, the predictable Poisson
Clark–Ocone representation formula, a positive standard-Poisson witness on `(0, 1] × Unit`, and
the centered quadratic Charlier counterexample demonstrating that atomlessness of the time
intensity `μ_t` is sharp.

## Main declarations

* `TauCeti.Probability.ae_eq_zero_of_condExp_addOneDiff_eq_zero`:
  atomless-time `L¹` Malliavin uniqueness: if `μ_t` has no atoms (`[NullSingletonClass μ_t]`),
  `S ≥ 0`, `μ_t (Ioc 0 S) < ∞`, `F` is Giry-measurable and supported on `Ioc 0 S ×ˢ univ` with
  `Integrable F Π_Λ` and `∫ F ∂Π_Λ = 0`, and for `Λ`-a.e. `p ∈ Ioc 0 S ×ˢ univ` one has
  `Integrable (addOneDiff F p) Π_Λ` and
  `Π_Λ[addOneDiff F p | productLeftHistory Y p.1] =ᵐ[Π_Λ] 0`, then `F =ᵐ[Π_Λ] 0`.
* `TauCeti.Probability.ae_eq_integral_add_poissonKabanovInt`:
  predictable Poisson Clark–Ocone representation: under the same hypotheses (without assuming
  zero mean), if `Π_Λ[addOneDiff F p | productLeftHistory Y p.1] =ᵐ[Π_Λ] U (p, ·)` for a bounded
  integrable predictable `(0, S] × Y`-supported integrand `U`, then
  `F =ᵐ[Π_Λ] fun μ ↦ (∫ ν, F ν ∂Π_Λ) + poissonKabanovInt (μ_t.prod μ_y) U μ`.
* `TauCeti.Probability.exists_clarkOcone_witness_unit`:
  positive non-constant witness on `Y = Unit`, `μ_t = volume`, `μ_y = Measure.dirac ()`, `S = 1`.
* `TauCeti.Probability.exists_clarkOcone_atomic_time_counterexample`:
  atomic-time Charlier sharpness counterexample on `Y = Unit`, `μ_t = Measure.dirac 1`,
  `μ_y = Measure.dirac ()`, `S = 1`, where all hypotheses except `[NullSingletonClass μ_t]` hold
  while `∫ F² ∂Π_Λ = 2` and `Π_Λ {μ | F μ ≠ 0} ≥ ENNReal.ofReal (Real.exp (-1)) > 0`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace TauCeti.Probability

open ClarkOcone

/-! ### Resampling a configuration outside a set -/

/-- The average of `F` over configurations that agree with `μ` on `B` and are resampled outside `B`
by an independent copy of the Poisson law of intensity `Λ`. -/
private def resampleOutside {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ]
    (B : Set X) (F : Measure X → ℝ) (μ : Measure X) : ℝ :=
  ∫ η, F (μ.restrict B + η.restrict Bᶜ) ∂Λ.poissonLaw

/-- Gluing the restriction of one configuration to `B` and of another to `Bᶜ` is measurable. -/
private lemma measurable_restrict_add_restrict_compl {X : Type*} [MeasurableSpace X]
    {B : Set X} (hB : MeasurableSet B) :
    Measurable fun q : Measure X × Measure X ↦ q.1.restrict B + q.2.restrict Bᶜ :=
  ((Measure.measurable_restrict hB).comp measurable_fst).add
    ((Measure.measurable_restrict hB.compl).comp measurable_snd)

/-- `resampleOutside Λ B F` is measurable when `F` is. -/
private lemma measurable_resampleOutside {X : Type*} [MeasurableSpace X] {Λ : Measure X}
    [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) {F : Measure X → ℝ} (hFm : Measurable F) :
    Measurable (resampleOutside Λ B F) :=
  (hFm.comp (measurable_restrict_add_restrict_compl hB))
    |>.stronglyMeasurable.integral_prod_right'.measurable

/-- `resampleOutside Λ B F` only depends on the restriction of the configuration to `B`. -/
private lemma resampleOutside_restrict {X : Type*} [MeasurableSpace X] {Λ : Measure X}
    [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) (F : Measure X → ℝ) (μ : Measure X) :
    resampleOutside Λ B F (μ.restrict B) = resampleOutside Λ B F μ := by
  dsimp only [resampleOutside]
  rw [Measure.restrict_restrict hB, inter_self]

/-- `resampleOutside Λ B F` is integrable under the Poisson law when `F` is. -/
private lemma integrable_resampleOutside {X : Type*} [MeasurableSpace X] {Λ : Measure X}
    [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) {F : Measure X → ℝ}
    (hF_int : Integrable F Λ.poissonLaw) : Integrable (resampleOutside Λ B F) Λ.poissonLaw :=
  ((measurePreserving_restrict_split (Λ := Λ) hB).integrable_comp_of_integrable
    hF_int).integral_prod_left

/-- Resampling outside `B` preserves the mean under the Poisson law. -/
private lemma integral_resampleOutside {X : Type*} [MeasurableSpace X] {Λ : Measure X}
    [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) {F : Measure X → ℝ} (hFm : Measurable F)
    (hF_int : Integrable F Λ.poissonLaw) :
    ∫ μ, resampleOutside Λ B F μ ∂Λ.poissonLaw = ∫ μ, F μ ∂Λ.poissonLaw := by
  have hφ_mp := measurePreserving_restrict_split (Λ := Λ) hB
  have hm := integral_map hφ_mp.measurable.aemeasurable hFm.aestronglyMeasurable
    (μ := Λ.poissonLaw.prod Λ.poissonLaw)
  rw [hφ_mp.map_eq] at hm
  dsimp only [resampleOutside]
  exact hm.symm ▸ (integral_prod _ (hφ_mp.integrable_comp_of_integrable hF_int)).symm

/-- If `V` agrees almost surely with a functional `W` that ignores the resampled part of the
configuration, then resampling `V` outside `B` gives `W` almost surely. -/
private lemma resampleOutside_ae_eq {X : Type*} [MeasurableSpace X] {Λ : Measure X}
    [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) {V W : Measure X → ℝ}
    (hVW : V =ᵐ[Λ.poissonLaw] W)
    (hW : ∀ μ η : Measure X, W (μ.restrict B + η.restrict Bᶜ) = W μ) :
    resampleOutside Λ B V =ᵐ[Λ.poissonLaw] W := by
  have h_pull : ∀ᵐ q : Measure X × Measure X ∂(Λ.poissonLaw.prod Λ.poissonLaw),
      V (q.1.restrict B + q.2.restrict Bᶜ) = W (q.1.restrict B + q.2.restrict Bᶜ) :=
    (measurePreserving_restrict_split (Λ := Λ) hB).quasiMeasurePreserving.ae_eq_comp hVW
  filter_upwards [Measure.ae_ae_of_ae_prod h_pull] with μ hμ_eta
  dsimp only [resampleOutside]
  have hcongr : (∫ η, V (μ.restrict B + η.restrict Bᶜ) ∂Λ.poissonLaw) =
      ∫ _, W μ ∂Λ.poissonLaw :=
    integral_congr_ae (hμ_eta.mono fun η hη ↦ hη.trans (hW μ η))
  rw [hcongr, integral_const, probReal_univ, one_smul]

/-- The conditional expectation of `F` given the restriction of the configuration to `B` is
`resampleOutside Λ B F`. -/
private lemma condExp_comap_restrict_ae_eq_resampleOutside {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) {F : Measure X → ℝ}
    (hFm : Measurable F) (hF_int : Integrable F Λ.poissonLaw) :
    Λ.poissonLaw[F | MeasurableSpace.comap (fun μ : Measure X ↦ μ.restrict B) inferInstance]
      =ᵐ[Λ.poissonLaw] resampleOutside Λ B F := by
  have hind : Indep
      (MeasurableSpace.comap (fun μ : Measure X ↦ μ.restrict Bᶜ) inferInstance)
      (MeasurableSpace.comap (fun μ : Measure X ↦ μ.restrict B) inferInstance) Λ.poissonLaw :=
    (IndepFun_iff_Indep _ _ _).mp
      (indepFun_restrict_two (Λ := Λ) hB.compl hB disjoint_compl_left)
  have hX : Measurable[MeasurableSpace.comap (fun μ : Measure X ↦ μ.restrict B) inferInstance]
      (fun μ : Measure X ↦ μ.restrict B) :=
    comap_measurable _
  have hY : Measurable (fun μ : Measure X ↦ μ.restrict Bᶜ) :=
    Measure.measurable_restrict hB.compl
  have hsum : (fun μ : Measure X ↦ F (μ.restrict B + μ.restrict Bᶜ)) = F :=
    funext fun μ ↦ congrArg F (Measure.restrict_add_restrict_compl hB)
  have hc := condExp_comp_prodMk_ae_eq_integral_of_indep
    (Measure.measurable_restrict hB).comap_le hX hY hind
    (f := fun q : Measure X × Measure X ↦ F (q.1 + q.2))
    (hFm.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
    (hsum.symm ▸ hF_int)
  dsimp only at hc
  rw [hsum] at hc
  refine hc.mono fun μ hμ ↦ ?_
  rw [hμ]
  exact integral_map hY.aemeasurable
    (hFm.comp (measurable_const.add measurable_id)).aestronglyMeasurable

/-- A Dirac mass at a point of `B` is its own restriction to `B`. -/
private lemma dirac_restrict_eq_self_of_mem {X : Type*} [MeasurableSpace X] {B : Set X}
    (hB : MeasurableSet B) {p : X} (hpB : p ∈ B) :
    (Measure.dirac p).restrict B = Measure.dirac p := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter hB),
    Measure.dirac_apply' _ hs]
  by_cases hps : p ∈ s
  · have h_in : p ∈ s ∩ B := ⟨hps, hpB⟩
    rw [indicator_of_mem h_in, indicator_of_mem hps]
  · have h_not : p ∉ s ∩ B := fun h ↦ hps h.1
    rw [indicator_of_notMem h_not, indicator_of_notMem hps]

/-- For `p ∈ B`, resampling outside `B` commutes almost surely with the add-one difference. -/
private lemma addOneDiff_resampleOutside_ae_eq {X : Type*} [MeasurableSpace X] {Λ : Measure X}
    [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) {F : Measure X → ℝ}
    (hF_int : Integrable F Λ.poissonLaw) {p : X} (hpB : p ∈ B)
    (hDp_int : Integrable (addOneDiff F p) Λ.poissonLaw) :
    addOneDiff (resampleOutside Λ B F) p =ᵐ[Λ.poissonLaw]
      resampleOutside Λ B (addOneDiff F p) := by
  have hφ_mp := measurePreserving_restrict_split (Λ := Λ) hB
  have hφ_shift (μ η : Measure X) :
      (μ + Measure.dirac p).restrict B + η.restrict Bᶜ =
        μ.restrict B + η.restrict Bᶜ + Measure.dirac p := by
    rw [Measure.restrict_add, dirac_restrict_eq_self_of_mem hB hpB, add_right_comm]
  have hFp_int : Integrable (fun ν ↦ F (ν + Measure.dirac p)) Λ.poissonLaw :=
    (hF_int.add hDp_int).congr (ae_of_all _ fun ν ↦ by simp [addOneDiff_apply])
  filter_upwards [(hφ_mp.integrable_comp_of_integrable hFp_int).prod_right_ae,
    (hφ_mp.integrable_comp_of_integrable hF_int).prod_right_ae] with μ h1 h2
  rw [addOneDiff_apply]
  dsimp only [resampleOutside]
  simp_rw [hφ_shift, addOneDiff_apply]
  exact (integral_sub h1 h2).symm

/-- If the conditional expectation of `H` given the history strictly before `u` vanishes, so does
that of `H` resampled outside `B`. -/
private lemma condExp_productLeftHistory_resampleOutside_ae_eq_zero {Y : Type*}
    [MeasurableSpace Y] {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] {B : Set (ℝ × Y)}
    (hB : MeasurableSet B) {H : Measure (ℝ × Y) → ℝ} (hHm : Measurable H)
    (hH_int : Integrable H Λ.poissonLaw) (u : ℝ)
    (hH_ce : Λ.poissonLaw[H | productLeftHistory Y u] =ᵐ[Λ.poissonLaw] 0) :
    Λ.poissonLaw[resampleOutside Λ B H | productLeftHistory Y u] =ᵐ[Λ.poissonLaw] 0 := by
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  let φ : Measure (ℝ × Y) × Measure (ℝ × Y) → Measure (ℝ × Y) :=
    fun q ↦ q.1.restrict B + q.2.restrict Bᶜ
  have hφ_mp : MeasurePreserving φ (P₀.prod P₀) P₀ :=
    measurePreserving_restrict_split (Λ := Λ) hB
  have hφ_m : Measurable φ := measurable_restrict_add_restrict_compl hB
  have hIio : MeasurableSet (Iio u ×ˢ (univ : Set Y)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hIci : MeasurableSet (Ici u ×ˢ (univ : Set Y)) :=
    measurableSet_Ici.prod MeasurableSet.univ
  have hcompl : (Iio u ×ˢ (univ : Set Y))ᶜ = Ici u ×ˢ (univ : Set Y) := by
    ext ⟨t, y⟩; simp [not_lt]
  let g : Measure (ℝ × Y) → ℝ := fun μ ↦
    ∫ ω, H (μ.restrict (Iio u ×ˢ univ) + ω.restrict (Ici u ×ˢ univ)) ∂P₀
  have hg_m : Measurable g :=
    (hHm.comp (((Measure.measurable_restrict hIio).comp measurable_fst).add
      ((Measure.measurable_restrict hIci).comp measurable_snd)))
      |>.stronglyMeasurable.integral_prod_right'.measurable
  have hg_ae0 : g =ᵐ[P₀] 0 :=
    (condExp_productLeftHistory_eq_integral u hHm hH_int).symm.trans hH_ce
  have hg_comp_ae0 : (fun q : Measure (ℝ × Y) × Measure (ℝ × Y) ↦ g (φ q))
      =ᵐ[P₀.prod P₀] 0 :=
    (ae_map_iff hφ_m.aemeasurable
      (measurableSet_eq_fun hg_m measurable_const)).mp (hφ_mp.map_eq.symm ▸ hg_ae0)
  have hsplit : MeasurePreserving
      (fun r : Measure (ℝ × Y) × Measure (ℝ × Y) ↦
        r.1.restrict (Iio u ×ˢ univ) + r.2.restrict (Ici u ×ˢ univ))
      (P₀.prod P₀) P₀ := by
    have hs := measurePreserving_restrict_split (Λ := Λ) hIio
    simpa only [hcompl] using hs
  have h_recombine (μ ν η₁ η₂ : Measure (ℝ × Y)) :
      φ (μ.restrict (Iio u ×ˢ univ) + ν.restrict (Ici u ×ˢ univ),
          η₁.restrict (Iio u ×ˢ univ) + η₂.restrict (Ici u ×ˢ univ)) =
        (φ (μ, η₁)).restrict (Iio u ×ˢ univ) +
          (φ (ν, η₂)).restrict (Ici u ×ˢ univ) := by
    dsimp only [φ]
    simp only [Measure.restrict_add]
    rw [Measure.restrict_comm hB, Measure.restrict_comm hB,
      Measure.restrict_comm hB.compl, Measure.restrict_comm hB.compl]
    abel
  refine (condExp_productLeftHistory_eq_integral u (measurable_resampleOutside hB hHm)
    (integrable_resampleOutside hB hH_int)).trans ?_
  have h_tri_mp : MeasurePreserving
      (fun w : Measure (ℝ × Y) × (Measure (ℝ × Y) ×
          (Measure (ℝ × Y) × Measure (ℝ × Y))) ↦
        φ (w.1.restrict (Iio u ×ˢ univ) + w.2.1.restrict (Ici u ×ˢ univ),
          w.2.2.1.restrict (Iio u ×ˢ univ) + w.2.2.2.restrict (Ici u ×ˢ univ)))
      (P₀.prod (P₀.prod (P₀.prod P₀))) P₀ := by
    let τ : Measure (ℝ × Y) × (Measure (ℝ × Y) ×
        (Measure (ℝ × Y) × Measure (ℝ × Y))) ≃ᵐ
        (Measure (ℝ × Y) × Measure (ℝ × Y)) ×
        (Measure (ℝ × Y) × Measure (ℝ × Y)) :=
      MeasurableEquiv.prodAssoc.symm
    have hτ_mp : MeasurePreserving τ
        (P₀.prod (P₀.prod (P₀.prod P₀)))
        ((P₀.prod P₀).prod (P₀.prod P₀)) :=
      (MeasureTheory.measurePreserving_prodAssoc P₀ P₀ (P₀.prod P₀)).symm
    have h2_mp : MeasurePreserving
        (fun z : (Measure (ℝ × Y) × Measure (ℝ × Y)) ×
            (Measure (ℝ × Y) × Measure (ℝ × Y)) ↦
          (z.1.1.restrict (Iio u ×ˢ univ) + z.1.2.restrict (Ici u ×ˢ univ),
            z.2.1.restrict (Iio u ×ˢ univ) + z.2.2.restrict (Ici u ×ˢ univ)))
        ((P₀.prod P₀).prod (P₀.prod P₀)) (P₀.prod P₀) :=
      hsplit.prod hsplit
    exact hφ_mp.comp (h2_mp.comp hτ_mp)
  have h_quad_int := (h_tri_mp.integrable_comp_of_integrable hH_int).prod_right_ae
  have hg_ae_mu := Measure.ae_ae_of_ae_prod hg_comp_ae0
  filter_upwards [h_quad_int, hg_ae_mu] with μ hμ_int hμ_g0
  change (∫ ν, ∫ η, H
    (φ (μ.restrict (Iio u ×ˢ univ) + ν.restrict (Ici u ×ˢ univ), η)) ∂P₀ ∂P₀) = 0
  have h_step1 : (∫ ν, ∫ η, H
      (φ (μ.restrict (Iio u ×ˢ univ) + ν.restrict (Ici u ×ˢ univ), η)) ∂P₀ ∂P₀) =
      ∫ ν, ∫ q : Measure (ℝ × Y) × Measure (ℝ × Y), H
        (φ (μ.restrict (Iio u ×ˢ univ) + ν.restrict (Ici u ×ˢ univ),
          q.1.restrict (Iio u ×ˢ univ) + q.2.restrict (Ici u ×ˢ univ)))
        ∂(P₀.prod P₀) ∂P₀ := by
    refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
    have hm := integral_map hsplit.measurable.aemeasurable
      (hHm.comp (hφ_m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (μ := P₀.prod P₀) (f := fun η ↦ H
        (φ (μ.restrict (Iio u ×ˢ univ) + ν.restrict (Ici u ×ˢ univ), η)))
    rw [hsplit.map_eq] at hm
    exact hm
  rw [h_step1]
  simp_rw [h_recombine]
  have hμ_int' : Integrable
      (fun w : Measure (ℝ × Y) × (Measure (ℝ × Y) × Measure (ℝ × Y)) ↦
        H ((φ (μ, w.2.1)).restrict (Iio u ×ˢ univ) +
          (φ (w.1, w.2.2)).restrict (Ici u ×ˢ univ)))
      (P₀.prod (P₀.prod P₀)) :=
    hμ_int.congr (ae_of_all _ fun w ↦ congrArg (H)
      (h_recombine μ w.1 w.2.1 w.2.2))
  rw [← integral_prod _ hμ_int']
  let σ_swap : Measure (ℝ × Y) × (Measure (ℝ × Y) × Measure (ℝ × Y)) ≃ᵐ
      Measure (ℝ × Y) × (Measure (ℝ × Y) × Measure (ℝ × Y)) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
        MeasurableEquiv.prodAssoc)
  have hσ_mp : MeasurePreserving σ_swap
      (P₀.prod (P₀.prod P₀)) (P₀.prod (P₀.prod P₀)) :=
    (MeasureTheory.measurePreserving_prodAssoc P₀ P₀ P₀).comp
      (((MeasureTheory.Measure.measurePreserving_swap (μ := P₀) (ν := P₀)).prod
          (MeasurePreserving.id P₀)).comp
        (MeasureTheory.measurePreserving_prodAssoc P₀ P₀ P₀).symm)
  let f_target : Measure (ℝ × Y) × (Measure (ℝ × Y) × Measure (ℝ × Y)) → ℝ :=
    fun w ↦ H ((φ (μ, w.1)).restrict (Iio u ×ˢ univ) +
      (φ w.2).restrict (Ici u ×ˢ univ))
  have hf_target_eq (w : Measure (ℝ × Y) × (Measure (ℝ × Y) × Measure (ℝ × Y))) :
      f_target (σ_swap w) = H
        ((φ (μ, w.2.1)).restrict (Iio u ×ˢ univ) +
          (φ (w.1, w.2.2)).restrict (Ici u ×ˢ univ)) := rfl
  have hμ_int_swap : Integrable f_target (P₀.prod (P₀.prod P₀)) :=
    (hσ_mp.integrable_comp_emb σ_swap.measurableEmbedding).mp hμ_int'
  have h_swap_eq : (∫ w, H
      ((φ (μ, w.2.1)).restrict (Iio u ×ˢ univ) +
        (φ (w.1, w.2.2)).restrict (Ici u ×ˢ univ)) ∂(P₀.prod (P₀.prod P₀))) =
      ∫ w, f_target w ∂(P₀.prod (P₀.prod P₀)) :=
    hσ_mp.integral_comp' f_target
  rw [h_swap_eq, integral_prod _ hμ_int_swap]
  refine integral_eq_zero_of_ae (hμ_g0.mono fun η₁ hη₁0 ↦ ?_)
  have h_inner_φ : (∫ r : Measure (ℝ × Y) × Measure (ℝ × Y), H
      ((φ (μ, η₁)).restrict (Iio u ×ˢ univ) +
        (φ r).restrict (Ici u ×ˢ univ)) ∂(P₀.prod P₀)) = g (φ (μ, η₁)) := by
    have hm := integral_map hφ_m.aemeasurable
      (hHm.comp (measurable_const.add
        (Measure.measurable_restrict hIci))).aestronglyMeasurable
      (μ := P₀.prod P₀) (f := fun ω ↦ H
        ((φ (μ, η₁)).restrict (Iio u ×ˢ univ) + ω.restrict (Ici u ×ˢ univ)))
    rw [hφ_mp.map_eq] at hm
    exact hm.symm
  dsimp only [f_target]
  rw [h_inner_φ]
  exact hη₁0

/-- A functional supported on a countable increasing union of measurable sets `B n` is measurable
for the `σ`-algebra generated by all the restrictions of the configuration to `B n`. -/
private lemma measurable_iSup_comap_restrict {X : Type*} [MeasurableSpace X] {B : ℕ → Set X}
    (hB_mono : Monotone B) {F : Measure X → ℝ} (hFm : Measurable F)
    (hF_supp : ∀ μ, F (μ.restrict (⋃ n, B n)) = F μ) :
    Measurable[⨆ n : ℕ, MeasurableSpace.comap (fun μ : Measure X ↦ μ.restrict (B n))
      inferInstance] F := by
  have hm_res_all : Measurable[⨆ n : ℕ, MeasurableSpace.comap
      (fun μ : Measure X ↦ μ.restrict (B n)) inferInstance]
      (fun μ : Measure X ↦ μ.restrict (⋃ n, B n)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun μ : Measure X ↦ (μ.restrict (⋃ n, B n)) s) =
        fun μ ↦ ⨆ n : ℕ, (μ.restrict (B n)) s := by
      ext μ
      have hmono_s : Monotone fun n : ℕ ↦ s ∩ B n := fun a b hab ↦
        inter_subset_inter_right _ (hB_mono hab)
      rw [Measure.restrict_apply hs, inter_iUnion, hmono_s.measure_iUnion]
      exact iSup_congr fun _ ↦ (Measure.restrict_apply hs).symm
    rw [heq]
    refine Measurable.iSup fun n ↦ ?_
    have hm_n : Measurable[MeasurableSpace.comap (fun μ : Measure X ↦ μ.restrict (B n))
        inferInstance] (fun μ : Measure X ↦ (μ.restrict (B n)) s) :=
      (Measure.measurable_coe hs).comp (comap_measurable _)
    exact hm_n.mono (le_iSup (fun k ↦ MeasurableSpace.comap
      (fun μ : Measure X ↦ μ.restrict (B k)) inferInstance) n) le_rfl
  have hF_eq : F = F ∘ fun μ : Measure X ↦ μ.restrict (⋃ n, B n) :=
    funext fun μ ↦ (hF_supp μ).symm
  rw [hF_eq]
  exact hFm.comp hm_res_all

/-- The strip `s ×ˢ univ` is the union of the strips `s ×ˢ spanningSets ν n`. -/
private lemma prod_univ_eq_iUnion_prod_spanningSets {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] (s : Set X) :
    s ×ˢ (univ : Set Y) = ⋃ n : ℕ, s ×ˢ spanningSets ν n := by
  rw [← prod_iUnion, iUnion_spanningSets]

/-! ### Atomless-Time `L¹` Malliavin Uniqueness and Predictable Clark–Ocone Representation -/

section Representation

/-- **Atomless-time `L¹` Malliavin uniqueness on Poisson configuration space.**
Let `μ_t` be an atomless `σ`-finite measure on `ℝ` (`[NullSingletonClass μ_t]`) and `μ_y` a
`σ`-finite measure on `Y`, with `Λ = μ_t.prod μ_y` and canonical Poisson law `Π_Λ = Λ.poissonLaw`.
Suppose `0 ≤ S`, `μ_t (Ioc 0 S) < ∞`, and `F : Measure (ℝ × Y) → ℝ` is Giry-measurable, supported
on `Ioc 0 S ×ˢ univ`, integrable under `Π_Λ`, and centered (`∫ μ, F μ ∂Π_Λ = 0`). If for
`Λ`-almost every `p ∈ Ioc 0 S ×ˢ univ` one has `Integrable (addOneDiff F p) Π_Λ` and
`Π_Λ[addOneDiff F p | productLeftHistory Y p.1] =ᵐ[Π_Λ] 0`, then `F =ᵐ[Π_Λ] 0`. -/
theorem ae_eq_zero_of_condExp_addOneDiff_eq_zero {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    [NullSingletonClass μ_t] {S : ℝ} (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    {F : Measure (ℝ × Y) → ℝ} (hFm : Measurable F)
    (hF_supp : ∀ μ, F (μ.restrict (Ioc 0 S ×ˢ univ)) = F μ)
    (hF_int : Integrable F (μ_t.prod μ_y).poissonLaw)
    (hF_mean0 : ∫ μ, F μ ∂(μ_t.prod μ_y).poissonLaw = 0)
    (hDF : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ (univ : Set Y))),
      Integrable (addOneDiff F p) (μ_t.prod μ_y).poissonLaw ∧
      (μ_t.prod μ_y).poissonLaw[addOneDiff F p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) :
    F =ᵐ[(μ_t.prod μ_y).poissonLaw] 0 := by
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  let A : ℕ → Set Y := spanningSets μ_y
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_spanningSets μ_y n
  have hA_fin (n : ℕ) : μ_y (A n) < ∞ := measure_spanningSets_lt_top μ_y n
  let B : ℕ → Set (ℝ × Y) := fun n ↦ Ioc 0 S ×ˢ A n
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_Ioc.prod (hA n)
  let B_all : Set (ℝ × Y) := Ioc 0 S ×ˢ (univ : Set Y)
  let 𝒢_seq (n : ℕ) : MeasurableSpace (Measure (ℝ × Y)) :=
    MeasurableSpace.comap (fun μ : Measure (ℝ × Y) ↦ μ.restrict (B n)) inferInstance
  have h𝒢_le (n : ℕ) : 𝒢_seq n ≤ (inferInstance : MeasurableSpace (Measure (ℝ × Y))) :=
    (Measure.measurable_restrict (hB n)).comap_le
  have h𝒢_mono : Monotone 𝒢_seq := by
    intro a b hab
    have hsub : B a ⊆ B b := Set.prod_mono Subset.rfl (monotone_spanningSets μ_y hab)
    have hcomp : (fun μ : Measure (ℝ × Y) ↦ μ.restrict (B a)) =
        (fun ν : Measure (ℝ × Y) ↦ ν.restrict (B a)) ∘ fun μ ↦ μ.restrict (B b) := by
      funext μ; simp only [comp_apply]
      exact (Measure.restrict_restrict_of_subset hsub).symm
    dsimp only [𝒢_seq]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measure.measurable_restrict (hB a)).comap_le
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Measure (ℝ × Y))) :=
    { seq := 𝒢_seq, mono' := h𝒢_mono, le' := h𝒢_le }
  -- Step 3: show `P₀[F | 𝒢 n] =ᵐ[P₀] 0` for every `n : ℕ` via finite-mark projection `F_n`.
  have hce_n_zero (n : ℕ) : P₀[F | 𝒢 n] =ᵐ[P₀] 0 := by
    let Fn : Measure (ℝ × Y) → ℝ := resampleOutside Λ (B n) F
    have hFn_mean0 : ∫ μ, Fn μ ∂P₀ = 0 :=
      (integral_resampleOutside (hB n) hFm hF_int).trans hF_mean0
    have hDF_sub : ∀ᵐ p ∂(Λ.restrict (B n)),
        Integrable (addOneDiff F p) P₀ ∧
        P₀[addOneDiff F p | productLeftHistory Y p.1] =ᵐ[P₀] 0 := by
      have hsub : B n ⊆ B_all := Set.prod_mono Subset.rfl (subset_univ _)
      exact ae_restrict_of_ae_restrict_of_subset hsub hDF
    have hDFn : ∀ᵐ p ∂(Λ.restrict (B n)),
        Integrable (addOneDiff Fn p) P₀ ∧
        P₀[addOneDiff Fn p | productLeftHistory Y p.1] =ᵐ[P₀] 0 := by
      filter_upwards [ae_restrict_mem (hB n), hDF_sub] with p hpBn ⟨hDp_int, hDp_ce⟩
      have hDp_m : Measurable (addOneDiff F p) :=
        (Measurable.addOneDiff hFm).comp (measurable_const.prodMk measurable_id)
      have hDFn_ae := addOneDiff_resampleOutside_ae_eq (hB n) hF_int hpBn hDp_int
      exact ⟨(integrable_resampleOutside (hB n) hDp_int).congr hDFn_ae.symm,
        (condExp_congr_ae hDFn_ae).trans
          (condExp_productLeftHistory_resampleOutside_ae_eq_zero (hB n) hDp_m hDp_int p.1 hDp_ce)⟩
    have hFn_ae0 : Fn =ᵐ[P₀] 0 :=
      ae_eq_zero_of_supported_finite_mark hS hμ_t (hA n) (hA_fin n)
        (measurable_resampleOutside (hB n) hFm) (resampleOutside_restrict (hB n) F)
        (integrable_resampleOutside (hB n) hF_int) hFn_mean0 hDFn
    exact (condExp_comap_restrict_ae_eq_resampleOutside (hB n) hFm hF_int).trans hFn_ae0
  have hF_sup_m : Measurable[⨆ n : ℕ, 𝒢 n] F :=
    measurable_iSup_comap_restrict
      (fun _ _ hab ↦ Set.prod_mono Subset.rfl (monotone_spanningSets μ_y hab)) hFm
      (prod_univ_eq_iUnion_prod_spanningSets μ_y (Ioc 0 S) ▸ hF_supp)
  have hsup_le : (⨆ n : ℕ, 𝒢 n) ≤ (inferInstance : MeasurableSpace (Measure (ℝ × Y))) :=
    iSup_le h𝒢_le
  have hce_sup : P₀[F | ⨆ n : ℕ, 𝒢 n] = F :=
    condExp_of_stronglyMeasurable hsup_le hF_sup_m.stronglyMeasurable hF_int
  have htend := MeasureTheory.tendsto_ae_condExp (μ := P₀) (ℱ := 𝒢) F
  rw [hce_sup] at htend
  have hall_0 : ∀ᵐ μ ∂P₀, ∀ n : ℕ, P₀[F | 𝒢 n] μ = 0 := ae_all_iff.mpr hce_n_zero
  filter_upwards [htend, hall_0] with μ hμ_tend hμ0
  have hconst : Tendsto (fun n ↦ P₀[F | 𝒢 n] μ) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hμ0 n).symm)
  exact tendsto_nhds_unique hμ_tend hconst

/-- Resampling a predictable integrand outside a measurable set `B` keeps it predictable. -/
private lemma isPredictableConfigIntegrand_resampleOutside {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] {B : Set (ℝ × Y)} (hB : MeasurableSet B)
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U) :
    IsPredictableConfigIntegrand
      fun q ↦ resampleOutside Λ B (fun ν ↦ U (q.1, ν)) q.2 := by
  have hUa_m : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
      resampleOutside Λ B (fun ν ↦ U (q.1, ν)) q.2 :=
    (hU.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_restrict_add_restrict_compl hB).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
      |>.stronglyMeasurable.integral_prod_right'.measurable
  refine .mk hUa_m fun p ↦ ?_
  have hIio : MeasurableSet (Iio p.1 ×ˢ (univ : Set Y)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hUp_Iio : Measurable fun ν : Measure (ℝ × Y) ↦ U (p, ν) :=
    (hU.measurable_apply p).mono (productLeftHistory_le p.1) le_rfl
  have hUp_res (ν : Measure (ℝ × Y)) : U (p, ν.restrict (Iio p.1 ×ˢ univ)) = U (p, ν) :=
    eq_of_measurable_productLeftHistory (hU.measurable_apply p) fun r hr ↦
      Measure.restrict_restrict_of_subset (Set.prod_mono (Iic_subset_Iio.mpr hr) Subset.rfl)
  have hcomp_p : (fun μ : Measure (ℝ × Y) ↦ resampleOutside Λ B (fun ν ↦ U (p, ν)) μ) =
      resampleOutside Λ B (fun ν ↦ U (p, ν)) ∘
        fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio p.1 ×ˢ univ) := by
    ext μ; simp only [resampleOutside, comp_apply]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    have harg : (μ.restrict B + η.restrict Bᶜ).restrict (Iio p.1 ×ˢ univ) =
        ((μ.restrict (Iio p.1 ×ˢ univ)).restrict B + η.restrict Bᶜ).restrict
          (Iio p.1 ×ˢ univ) := by
      have h1 : (μ.restrict B).restrict (Iio p.1 ×ˢ univ) =
          μ.restrict (Iio p.1 ×ˢ univ ∩ B) := Measure.restrict_restrict hIio
      have h2 : ((μ.restrict (Iio p.1 ×ˢ univ)).restrict B).restrict (Iio p.1 ×ˢ univ) =
          μ.restrict (Iio p.1 ×ˢ univ ∩ B) := by
        rw [Measure.restrict_restrict hB, Measure.restrict_restrict hIio,
          inter_comm B, ← inter_assoc, inter_self]
      simp only [Measure.restrict_add, h1, h2]
    rw [← hUp_res (μ.restrict B + η.restrict Bᶜ), harg,
      hUp_res ((μ.restrict (Iio p.1 ×ˢ univ)).restrict B + η.restrict Bᶜ)]
  rw [productLeftHistory_eq_comap_restrict_Iio p.1, hcomp_p]
  exact (measurable_resampleOutside hB hUp_Iio).comp (comap_measurable _)

/-- If `F` is supported on `B` and `p ∈ B`, then a version `V` of the conditional expectation of
`addOneDiff F p` given the history strictly before `p.1` is almost surely unchanged by resampling
outside `B`. -/
private lemma resampleOutside_ae_eq_of_condExp_addOneDiff {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] {B : Set (ℝ × Y)} (hB : MeasurableSet B)
    {F : Measure (ℝ × Y) → ℝ} (hFm : Measurable F) (hF_supp : ∀ μ, F (μ.restrict B) = F μ)
    {p : ℝ × Y} (hpB : p ∈ B) (hDp_int : Integrable (addOneDiff F p) Λ.poissonLaw)
    {V : Measure (ℝ × Y) → ℝ}
    (hDp_ce : Λ.poissonLaw[addOneDiff F p | productLeftHistory Y p.1] =ᵐ[Λ.poissonLaw] V) :
    resampleOutside Λ B V =ᵐ[Λ.poissonLaw] V := by
  have hDp_m : Measurable (addOneDiff F p) :=
    (Measurable.addOneDiff hFm).comp (measurable_const.prodMk measurable_id)
  have hDp_supp (ν : Measure (ℝ × Y)) :
      addOneDiff F p (ν.restrict B) = addOneDiff F p ν := by
    simp only [addOneDiff_apply]
    have h1 : F (ν.restrict B + Measure.dirac p) = F (ν + Measure.dirac p) := by
      calc F (ν.restrict B + Measure.dirac p)
          = F (ν.restrict B + (Measure.dirac p).restrict B) := by
              rw [dirac_restrict_eq_self_of_mem hB hpB]
        _ = F ((ν + Measure.dirac p).restrict B) := by rw [Measure.restrict_add]
        _ = F (ν + Measure.dirac p) := hF_supp _
    rw [h1, hF_supp ν]
  let h_p : Measure (ℝ × Y) → ℝ := fun μ ↦
    ∫ ν, addOneDiff F p (μ.restrict (Iio p.1 ×ˢ univ) + ν.restrict (Ici p.1 ×ˢ univ)) ∂Λ.poissonLaw
  have hhp_supp (μ η : Measure (ℝ × Y)) : h_p (μ.restrict B + η.restrict Bᶜ) = h_p μ := by
    dsimp only [h_p]
    refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
    dsimp only
    rw [← hDp_supp ((μ.restrict B + η.restrict Bᶜ).restrict (Iio p.1 ×ˢ univ) +
        ν.restrict (Ici p.1 ×ˢ univ)),
      ← hDp_supp (μ.restrict (Iio p.1 ×ˢ univ) + ν.restrict (Ici p.1 ×ˢ univ))]
    congr 1
    simp only [Measure.restrict_add]
    have hIio : MeasurableSet (Iio p.1 ×ˢ (univ : Set Y)) :=
      measurableSet_Iio.prod MeasurableSet.univ
    have hcompl_zero :
        ((η.restrict Bᶜ).restrict (Iio p.1 ×ˢ univ)).restrict B = 0 := by
      rw [Measure.restrict_comm hB,
        Measure.restrict_restrict hB, inter_compl_self, Measure.restrict_empty,
        Measure.restrict_zero]
    rw [Measure.restrict_comm hIio, Measure.restrict_restrict hB, inter_self,
      hcompl_zero, add_zero]
  have h_eq_hp : h_p =ᵐ[Λ.poissonLaw] V :=
    (condExp_productLeftHistory_eq_integral p.1 hDp_m hDp_int).symm.trans hDp_ce
  exact (resampleOutside_ae_eq hB h_eq_hp.symm hhp_supp).trans h_eq_hp

/-- Almost everywhere equal integrable predictable integrands have almost surely equal
compensated Poisson integrals. -/
private lemma poissonKabanovInt_ae_eq_of_ae_eq {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] {V U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hV : IsPredictableConfigIntegrand V) (hU : IsPredictableConfigIntegrand U)
    (hV_L1 : Integrable V (Λ.prod Λ.poissonLaw)) (hU_L1 : Integrable U (Λ.prod Λ.poissonLaw))
    (hVU : V =ᵐ[Λ.prod Λ.poissonLaw] U) :
    poissonKabanovInt Λ V =ᵐ[Λ.poissonLaw] poissonKabanovInt Λ U := by
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hdiff_pred : IsPredictableConfigIntegrand (fun q ↦ V q - U q) :=
    hV.sub hU
  have hdiff_ae0 : (fun q ↦ V q - U q) =ᵐ[Λ.prod P₀] 0 :=
    hVU.mono fun q hq ↦ sub_eq_zero.mpr hq
  have hdiff_L1 : Integrable (fun q ↦ V q - U q) (Λ.prod P₀) := hV_L1.sub hU_L1
  have hdiff_L2 : MemLp (fun q ↦ V q - U q) 2 (Λ.prod P₀) :=
    (MemLp.zero (p := 2) (μ := Λ.prod P₀)).ae_eq hdiff_ae0.symm
  have hsq0 : ∫ μ, (poissonKabanovInt Λ (fun q ↦ V q - U q) μ) ^ 2 ∂P₀ = 0 := by
    have hiso := hp.integral_sq_poissonKabanovInt_of_predictable hdiff_pred hdiff_L1 hdiff_L2
    simp only [id_eq] at hiso
    rw [hiso]
    exact integral_eq_zero_of_ae (hdiff_ae0.mono fun q hq ↦ by
      dsimp only [Pi.zero_apply] at hq ⊢; rw [hq]; norm_num)
  have hδ_diff_L2 := hp.memLp_poissonKabanovInt_two hdiff_pred hdiff_L1 hdiff_L2
  simp only [id_eq] at hδ_diff_L2
  have hδ_diff_ae0 : (fun μ ↦ (poissonKabanovInt Λ (fun q ↦ V q - U q) μ) ^ 2)
      =ᵐ[P₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hδ_diff_L2.integrable_sq).mp hsq0
  have hU_mecke := hp.integral_mecke hU.measurable (hU_L1.congr (ae_of_all _ fun q ↦
    (eq_of_measurable_productLeftHistory_add_dirac le_rfl q.1.2 (hU.measurable_apply q.1)
      q.2).symm))
  have hV_mecke := hp.integral_mecke hV.measurable (hV_L1.congr (ae_of_all _ fun q ↦
    (eq_of_measurable_productLeftHistory_add_dirac le_rfl q.1.2 (hV.measurable_apply q.1)
      q.2).symm))
  filter_upwards [hδ_diff_ae0, hV_mecke.1, hU_mecke.1, hV_L1.prod_left_ae,
    hU_L1.prod_left_ae] with μ h0 h1 h2 h1Λ h2Λ
  simp only [id_eq] at h1 h2
  have hdiff0 : poissonKabanovInt Λ (fun q ↦ V q - U q) μ = 0 :=
    sq_eq_zero_iff.mp h0
  have hsub1 : (∫ p, V (p, μ) ∂μ) - ∫ p, U (p, μ) ∂μ =
      ∫ p, (V (p, μ) - U (p, μ)) ∂μ := (integral_sub h1 h2).symm
  have hsub2 : (∫ p, V (p, μ) ∂Λ) - ∫ p, U (p, μ) ∂Λ =
      ∫ p, (V (p, μ) - U (p, μ)) ∂Λ := (integral_sub h1Λ h2Λ).symm
  rw [poissonKabanovInt_of_predictable hdiff_pred, ← hsub1, ← hsub2] at hdiff0
  rw [poissonKabanovInt_of_predictable hV, poissonKabanovInt_of_predictable hU]
  linarith

/-- The compensated Poisson integral of a predictable integrand supported on `B`, in both the point
and the configuration, only depends on the restriction of the configuration to `B`. -/
private lemma poissonKabanovInt_restrict_eq {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} {B : Set (ℝ × Y)} (hB : MeasurableSet B)
    {V : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hV : IsPredictableConfigIntegrand V)
    (hV_supp : ∀ p μ, p ∉ B → V (p, μ) = 0)
    (hV_cfg : ∀ p μ, V (p, μ.restrict B) = V (p, μ)) (ν : Measure (ℝ × Y)) :
    poissonKabanovInt Λ V (ν.restrict B) = poissonKabanovInt Λ V ν := by
  rw [poissonKabanovInt_of_predictable hV, poissonKabanovInt_of_predictable hV]
  simp_rw [hV_cfg _ ν]
  congr 1
  have hind_eq : ∫ p, V (p, ν) ∂(ν.restrict B) =
      ∫ p, B.indicator (fun p ↦ V (p, ν)) p ∂ν :=
    (integral_indicator hB).symm
  rw [hind_eq]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  by_cases hp0 : p ∈ B
  · rw [indicator_of_mem hp0]
  · rw [indicator_of_notMem hp0]
    exact (hV_supp p ν hp0).symm

/-- **Predictable Poisson Clark–Ocone representation.**
Let `μ_t` be an atomless `σ`-finite measure on `ℝ` (`[NullSingletonClass μ_t]`) and `μ_y` a
`σ`-finite measure on `Y`, with `Λ = μ_t.prod μ_y` and canonical Poisson law `Π_Λ = Λ.poissonLaw`.
Suppose `0 ≤ S`, `μ_t (Ioc 0 S) < ∞`, and `F : Measure (ℝ × Y) → ℝ` is Giry-measurable, supported
on `Ioc 0 S ×ˢ univ`, and integrable under `Π_Λ`. If `U : (ℝ × Y) × Measure (ℝ × Y) → ℝ` satisfies
`IsPredictableConfigIntegrand U`, `|U (p, μ)| ≤ C`, vanishes outside `p.1 ∈ Ioc 0 S`, is
integrable under `Λ.prod Π_Λ`, and satisfies `Integrable (addOneDiff F p) Π_Λ` and
`Π_Λ[addOneDiff F p | productLeftHistory Y p.1] =ᵐ[Π_Λ] fun μ ↦ U (p, μ)` for `Λ`-a.e.
`p ∈ Ioc 0 S ×ˢ univ`, then
`F =ᵐ[Π_Λ] fun μ ↦ (∫ ν, F ν ∂Π_Λ) + poissonKabanovInt (μ_t.prod μ_y) U μ`. -/
theorem ae_eq_integral_add_poissonKabanovInt {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    [NullSingletonClass μ_t] {S C : ℝ} (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    {F : Measure (ℝ × Y) → ℝ} (hFm : Measurable F)
    (hF_supp : ∀ μ, F (μ.restrict (Ioc 0 S ×ˢ univ)) = F μ)
    (hF_int : Integrable F (μ_t.prod μ_y).poissonLaw)
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    (hU_bdd : ∀ p μ, |U (p, μ)| ≤ C)
    (hU_supp : ∀ p μ, p.1 ∉ Ioc 0 S → U (p, μ) = 0)
    (hU_L1 : Integrable U ((μ_t.prod μ_y).prod (μ_t.prod μ_y).poissonLaw))
    (hDF : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ (univ : Set Y))),
      Integrable (addOneDiff F p) (μ_t.prod μ_y).poissonLaw ∧
      (μ_t.prod μ_y).poissonLaw[addOneDiff F p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] fun μ ↦ U (p, μ)) :
    F =ᵐ[(μ_t.prod μ_y).poissonLaw]
      fun μ ↦ (∫ ν, F ν ∂(μ_t.prod μ_y).poissonLaw) +
        poissonKabanovInt (μ_t.prod μ_y) U μ := by
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let B_all : Set (ℝ × Y) := Ioc 0 S ×ˢ (univ : Set Y)
  have hB_all : MeasurableSet B_all := measurableSet_Ioc.prod MeasurableSet.univ
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hU_bdd' (p : ℝ × Y) (μ : Measure (ℝ × Y)) : |U (p, μ)| ≤ C' :=
    (hU_bdd p μ).trans (le_max_left C 0)
  -- Average `U` over `B_allᶜ` so `U_avg` is predictable, bounded, `B_all`-supported, and `=ᵐ U`.
  let U_avg : (ℝ × Y) × Measure (ℝ × Y) → ℝ :=
    fun q ↦ resampleOutside Λ B_all (fun ν ↦ U (q.1, ν)) q.2
  have hUa_pred : IsPredictableConfigIntegrand U_avg :=
    isPredictableConfigIntegrand_resampleOutside hB_all hU
  have hUa_m : Measurable U_avg := hUa_pred.measurable
  have hUa_bdd (p : ℝ × Y) (μ : Measure (ℝ × Y)) : |U_avg (p, μ)| ≤ C' := by
    let ψ : Measure (ℝ × Y) → Measure (ℝ × Y) := fun η ↦ μ.restrict B_all + η.restrict B_allᶜ
    change |∫ η, U (p, ψ η) ∂P₀| ≤ C'
    calc |∫ η, U (p, ψ η) ∂P₀|
        ≤ ∫ η, |U (p, ψ η)| ∂P₀ := abs_integral_le_integral_abs
      _ ≤ ∫ _, C' ∂P₀ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const C') (ae_of_all _ fun η ↦ hU_bdd' p (ψ η))
      _ = C' := by rw [integral_const, probReal_univ, one_smul]
  have hUa_supp (p : ℝ × Y) (μ : Measure (ℝ × Y)) (hp0 : p.1 ∉ Ioc 0 S) :
      U_avg (p, μ) = 0 := by
    dsimp only [U_avg, resampleOutside]
    simp_rw [hU_supp p _ hp0, integral_zero]
  have hUa_supp_cfg (p : ℝ × Y) (μ : Measure (ℝ × Y)) :
      U_avg (p, μ.restrict B_all) = U_avg (p, μ) :=
    resampleOutside_restrict hB_all _ μ
  have hUa_ae_slice : ∀ᵐ p ∂Λ, ∀ᵐ μ ∂P₀, U_avg (p, μ) = U (p, μ) := by
    have hDF' : ∀ᵐ p ∂Λ, p ∈ B_all →
        Integrable (addOneDiff F p) P₀ ∧
        P₀[addOneDiff F p | productLeftHistory Y p.1] =ᵐ[P₀] fun μ ↦ U (p, μ) :=
      (ae_restrict_iff' hB_all).mp hDF
    filter_upwards [hDF'] with p hp_imp
    by_cases hpB : p ∈ B_all
    · obtain ⟨hDp_int, hDp_ce⟩ := hp_imp hpB
      exact resampleOutside_ae_eq_of_condExp_addOneDiff hB_all hFm hF_supp hpB hDp_int hDp_ce
    · exact ae_of_all _ fun μ ↦ by
        have hp0 : p.1 ∉ Ioc 0 S := fun h ↦ hpB ⟨h, mem_univ p.2⟩
        rw [hUa_supp p μ hp0, hU_supp p μ hp0]
  have hUa_ae : U_avg =ᵐ[Λ.prod P₀] U :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hUa_m hU.measurable)).mpr hUa_ae_slice
  have hUa_L1 : Integrable U_avg (Λ.prod P₀) := hU_L1.congr hUa_ae.symm
  have hδ_ae_eq : poissonKabanovInt Λ U_avg =ᵐ[P₀] poissonKabanovInt Λ U :=
    poissonKabanovInt_ae_eq_of_ae_eq hUa_pred hU hUa_L1 hU_L1 hUa_ae
  obtain ⟨G₀, hG₀_m, hG₀_ae⟩ :=
    exists_measurable_ae_eq_poissonKabanovInt_of_predictable hUa_pred hUa_bdd hUa_L1
  have hUa_shift_L1 : Integrable
      (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦ U_avg (q.1, q.2 + Measure.dirac q.1))
      (Λ.prod P₀) :=
    hUa_L1.congr (ae_of_all _ fun q ↦
      (eq_of_measurable_productLeftHistory_add_dirac le_rfl q.1.2
        (hUa_pred.measurable_apply q.1) q.2).symm)
  have hG₀_int : Integrable G₀ P₀ :=
    (hp.integrable_poissonKabanovInt hUa_m hUa_shift_L1).congr hG₀_ae.symm
  have hδ_Ua_supp (μ η : Measure (ℝ × Y)) :
      poissonKabanovInt Λ U_avg (μ.restrict B_all + η.restrict B_allᶜ) =
        poissonKabanovInt Λ U_avg μ := by
    have hψ_res : (μ.restrict B_all + η.restrict B_allᶜ).restrict B_all = μ.restrict B_all := by
      rw [Measure.restrict_add, Measure.restrict_restrict hB_all, inter_self,
        Measure.restrict_restrict hB_all, inter_compl_self, Measure.restrict_empty, add_zero]
    have hsupp_one := poissonKabanovInt_restrict_eq (Λ := Λ) hB_all hUa_pred
      (fun p ν hp0 ↦ hUa_supp p ν fun h ↦ hp0 ⟨h, mem_univ p.2⟩) hUa_supp_cfg
    rw [← hsupp_one (μ.restrict B_all + η.restrict B_allᶜ), hψ_res, hsupp_one μ]
  let G : Measure (ℝ × Y) → ℝ := resampleOutside Λ B_all G₀
  have hGm : Measurable G := measurable_resampleOutside hB_all hG₀_m
  have hG_supp (μ : Measure (ℝ × Y)) : G (μ.restrict B_all) = G μ :=
    resampleOutside_restrict hB_all G₀ μ
  have hG_int : Integrable G P₀ := integrable_resampleOutside hB_all hG₀_int
  have hG_ae : G =ᵐ[P₀] poissonKabanovInt Λ U_avg :=
    resampleOutside_ae_eq hB_all hG₀_ae hδ_Ua_supp
  have hG_mean0 : ∫ μ, G μ ∂P₀ = 0 := by
    rw [integral_congr_ae hG_ae]
    exact hp.integral_poissonKabanovInt_eq_zero hUa_m hUa_shift_L1
  have hDG_int_ae : ∀ᵐ p ∂(Λ.restrict B_all), Integrable (addOneDiff G p) P₀ := by
    let A : ℕ → Set Y := spanningSets μ_y
    have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_spanningSets μ_y n
    have hA_fin (n : ℕ) : μ_y (A n) < ∞ := measure_spanningSets_lt_top μ_y n
    have hcov : B_all = ⋃ n : ℕ, Ioc 0 S ×ˢ A n :=
      prod_univ_eq_iUnion_prod_spanningSets μ_y (Ioc 0 S)
    rw [hcov, ae_restrict_iUnion_iff]
    intro n
    exact (integrable_prod_addOneDiff_of_ae_eq_poissonKabanovInt hμ_t hUa_pred hUa_bdd
      hUa_L1 hGm hG_ae (hA n) (hA_fin n)).prod_right_ae
  have hDG_ce_Ua := condExp_addOneDiff_ae_eq_of_predictable hμ_t hC'0 hUa_pred hUa_bdd
    hUa_supp hUa_L1 hGm hG_ae
  let cF : ℝ := ∫ ν, F ν ∂P₀
  let R : Measure (ℝ × Y) → ℝ := fun μ ↦ F μ - cF - G μ
  have hRm : Measurable R := (hFm.sub measurable_const).sub hGm
  have hR_supp (μ : Measure (ℝ × Y)) : R (μ.restrict B_all) = R μ := by
    dsimp only [R]
    rw [hF_supp μ, hG_supp μ]
  have hR_int : Integrable R P₀ := (hF_int.sub (integrable_const cF)).sub hG_int
  have hR_mean0 : ∫ μ, R μ ∂P₀ = 0 := by
    have h1 : ∫ μ, R μ ∂P₀ = ∫ μ, (F μ - cF) ∂P₀ - ∫ μ, G μ ∂P₀ :=
      integral_sub (hF_int.sub (integrable_const cF)) hG_int
    have h2 : ∫ μ, (F μ - cF) ∂P₀ = ∫ μ, F μ ∂P₀ - ∫ _, cF ∂P₀ :=
      integral_sub hF_int (integrable_const cF)
    rw [h1, h2, integral_const, probReal_univ, one_smul, hG_mean0]
    dsimp only [cF]
    ring
  have hUa_ae_B : ∀ᵐ p ∂(Λ.restrict B_all), ∀ᵐ μ ∂P₀, U_avg (p, μ) = U (p, μ) :=
    ae_restrict_of_ae hUa_ae_slice
  have hDR : ∀ᵐ p ∂(Λ.restrict B_all),
      Integrable (addOneDiff R p) P₀ ∧
      P₀[addOneDiff R p | productLeftHistory Y p.1] =ᵐ[P₀] 0 := by
    filter_upwards [hDF, hDG_int_ae, hDG_ce_Ua, hUa_ae_B] with
      p ⟨hDF_int, hDF_ce⟩ hDG_int hDG_ce hUa_p
    have hadd_R : addOneDiff R p = addOneDiff F p - addOneDiff G p := by
      ext μ
      simp only [R, addOneDiff_apply, Pi.sub_apply]
      ring
    rw [hadd_R]
    refine ⟨hDF_int.sub hDG_int, ?_⟩
    filter_upwards [condExp_sub hDF_int hDG_int (productLeftHistory Y p.1),
      hDF_ce, hDG_ce, hUa_p] with μ hsub h1 h2 h3
    dsimp only [Pi.zero_apply]
    rw [hsub, Pi.sub_apply, h1, h2, h3, sub_self]
  have hR_ae0 : R =ᵐ[P₀] 0 :=
    ae_eq_zero_of_condExp_addOneDiff_eq_zero hS hμ_t hRm hR_supp hR_int hR_mean0 hDR
  filter_upwards [hR_ae0, hG_ae, hδ_ae_eq] with μ hR0 hGμ hδμ
  dsimp only [R, cF, Pi.zero_apply] at hR0
  rw [← hδμ, ← hGμ]
  linarith

/-! ### Positive Witness and Atomic-Time Charlier Sharpness Counterexample -/

/-- **Positive Clark–Ocone witness on `(0, 1] × Unit`.**
For `Y = Unit`, `μ_t = volume`, `μ_y = Measure.dirac ()`, and `S = 1`, the non-constant counting
functional `F μ := μ.real (Ioc 0 1 ×ˢ univ)` and the deterministic predictable integrand
`U (p, _) := (Ioc 0 1).indicator 1 p.1` satisfy all hypotheses of the Poisson Clark–Ocone
representation with `∫ F ∂Π_Λ = 1`, `∫ (F μ - 1)² ∂Π_Λ = 1 > 0`, and
`F =ᵐ[Π_Λ] fun μ ↦ 1 + poissonKabanovInt (volume.prod (Measure.dirac ())) U μ`. -/
theorem exists_clarkOcone_witness_unit :
    let Λ : Measure (ℝ × Unit) := volume.prod (Measure.dirac ())
    let P₀ : Measure (Measure (ℝ × Unit)) := Λ.poissonLaw
    ∃ (F : Measure (ℝ × Unit) → ℝ) (U : (ℝ × Unit) × Measure (ℝ × Unit) → ℝ),
      Measurable F ∧
      (∀ μ, F (μ.restrict (Ioc 0 1 ×ˢ univ)) = F μ) ∧
      Integrable F P₀ ∧
      IsPredictableConfigIntegrand U ∧
      (∀ p μ, |U (p, μ)| ≤ 1) ∧
      (∀ p μ, p.1 ∉ Ioc 0 1 → U (p, μ) = 0) ∧
      Integrable U (Λ.prod P₀) ∧
      (∀ᵐ p ∂(Λ.restrict (Ioc 0 1 ×ˢ univ)),
        Integrable (addOneDiff F p) P₀ ∧
        P₀[addOneDiff F p | productLeftHistory Unit p.1] =ᵐ[P₀] fun μ ↦ U (p, μ)) ∧
      ∫ μ, F μ ∂P₀ = 1 ∧
      ∫ μ, (F μ - 1) ^ 2 ∂P₀ = 1 ∧
      (F =ᵐ[P₀] fun μ ↦ 1 + poissonKabanovInt Λ U μ) := by
  intro Λ P₀
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let B : Set (ℝ × Unit) := Ioc 0 1 ×ˢ (univ : Set Unit)
  have hB : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
  have hμ_t : (volume : Measure ℝ) (Ioc 0 1) < ∞ := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  have hΛB : Λ B = 1 := by
    dsimp only [Λ, B]
    rw [Measure.prod_prod, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ ())]
    simp
  have hΛB_lt : Λ B < ∞ := by rw [hΛB]; exact ENNReal.one_lt_top
  let F : Measure (ℝ × Unit) → ℝ := fun μ ↦ μ.real B
  let U : (ℝ × Unit) × Measure (ℝ × Unit) → ℝ :=
    fun q ↦ (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) q.1.1
  have hFm : Measurable F := (Measure.measurable_coe hB).ennreal_toReal
  have hF_supp (μ : Measure (ℝ × Unit)) : F (μ.restrict B) = F μ := by
    dsimp only [F, Measure.real]
    rw [Measure.restrict_apply hB, inter_self]
  have hlaw_floor : HasLaw (fun μ : Measure (ℝ × Unit) ↦ ⌊(μ B).toNNReal⌋₊)
      (poissonMeasure 1) P₀ := by
    have hl := hp.hasLaw_natFloor hB hΛB_lt
    simpa only [id_eq, hΛB, ENNReal.toNNReal_one] using hl
  have hF_ae_nat : F =ᵐ[P₀] fun μ ↦ (⌊(μ B).toNNReal⌋₊ : ℝ) := by
    filter_upwards [hp.ae_exists_eq_natCast hB hΛB_lt] with μ ⟨k, hk⟩
    dsimp only [F, Measure.real, id_eq] at hk ⊢
    simp [hk]
  have hlaw_F : HasLaw F ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) P₀ :=
    ((hasLaw_map (P := poissonMeasure 1) (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))
      |>.aemeasurable)).comp hlaw_floor).congr hF_ae_nat
  have hF_L2 : MemLp F 2 P₀ := by
    have hm2 := memLp_id_map_cast_poissonMeasure 1 2
    have heq : eLpNorm F 2 P₀ = eLpNorm id 2 ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) := by
      rw [← hlaw_F.map_eq]
      exact (eLpNorm_map_measure aestronglyMeasurable_id hlaw_F.aemeasurable).symm
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
      (heq.trans_lt ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mp hm2))
  have hF_int : Integrable F P₀ := hF_L2.integrable one_le_two
  have hF_mean : ∫ μ, F μ ∂P₀ = 1 := by
    have hm := integral_of_hasLaw_map_cast_poissonMeasure hlaw_F
    simpa using hm
  have hF_var : ∫ μ, (F μ - 1) ^ 2 ∂P₀ = 1 := by
    have hv := variance_of_hasLaw_map_cast_poissonMeasure hlaw_F
    rw [variance_eq_integral hFm.aemeasurable, hF_mean] at hv
    simpa using hv
  have hU_pred : IsPredictableConfigIntegrand U :=
    .mk ((measurable_const.indicator measurableSet_Ioc).comp (measurable_fst.comp measurable_fst))
      fun p ↦ @measurable_const ℝ (Measure (ℝ × Unit)) _ (productLeftHistory Unit p.1)
        ((Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) p.1)
  have hU_bdd (p : ℝ × Unit) (μ : Measure (ℝ × Unit)) : |U (p, μ)| ≤ 1 := by
    dsimp only [U]
    by_cases hp1 : p.1 ∈ Ioc (0 : ℝ) 1 <;> simp [hp1]
  have hU_supp (p : ℝ × Unit) (μ : Measure (ℝ × Unit)) (hp1 : p.1 ∉ Ioc 0 1) : U (p, μ) = 0 := by
    dsimp only [U]; exact indicator_of_notMem hp1 _
  have hU_eq_B : U = (B ×ˢ (univ : Set (Measure (ℝ × Unit)))).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨⟨t, u⟩, μ⟩
    dsimp only [U, B]
    by_cases hq : t ∈ Ioc (0 : ℝ) 1 <;> simp [hq]
  have hU_L1 : Integrable U (Λ.prod P₀) := by
    rw [hU_eq_B]
    refine (integrableOn_const (hs := ?_)).integrable_indicator (hB.prod MeasurableSet.univ)
    rw [Measure.prod_prod]
    exact (ENNReal.mul_lt_top hΛB_lt (measure_lt_top P₀ univ)).ne
  have hDF : ∀ᵐ p ∂(Λ.restrict B),
      Integrable (addOneDiff F p) P₀ ∧
      P₀[addOneDiff F p | productLeftHistory Unit p.1] =ᵐ[P₀] fun μ ↦ U (p, μ) := by
    filter_upwards [ae_restrict_mem hB] with p hpB
    have hDp_ae : addOneDiff F p =ᵐ[P₀] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hp.ae_lt_top hB hΛB_lt] with μ hμB
      dsimp only [id_eq] at hμB
      rw [addOneDiff_apply]
      dsimp only [F, Measure.real]
      rw [add_apply, Measure.dirac_apply' _ hB, indicator_of_mem hpB, Pi.one_apply,
        ENNReal.toReal_add hμB.ne ENNReal.one_ne_top, ENNReal.toReal_one]
      ring
    have hUp_eq : (fun μ ↦ U (p, μ)) = fun _ ↦ (1 : ℝ) := by
      ext _; dsimp only [U]; exact indicator_of_mem hpB.1 _
    rw [hUp_eq]
    refine ⟨(integrable_const (1 : ℝ)).congr hDp_ae.symm, ?_⟩
    exact (condExp_congr_ae hDp_ae).trans (EventuallyEq.of_eq (condExp_const
      (productLeftHistory_le p.1) (1 : ℝ)))
  have hrep := ae_eq_integral_add_poissonKabanovInt (by norm_num : (0 : ℝ) ≤ 1) hμ_t
    hFm hF_supp hF_int hU_pred hU_bdd hU_supp hU_L1 hDF
  rw [hF_mean] at hrep
  exact ⟨F, U, hFm, hF_supp, hF_int, hU_pred, hU_bdd, hU_supp, hU_L1, hDF, hF_mean, hF_var, hrep⟩

/-- The falling factorials of a Poisson variable of rate one are integrable, with mean one. -/
private lemma integrable_descFactorial_poissonMeasure_one (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k.descFactorial n : ℝ)) (poissonMeasure 1) ∧
      ∫ k : ℕ, (k.descFactorial n : ℝ) ∂poissonMeasure 1 = 1 := by
  constructor
  · simpa only [mixedPoissonMeasure_dirac] using
      (integrable_descFactorial_mixedPoissonMeasure_iff
        (ρ := Measure.dirac (1 : ℝ≥0)) n).2 (integrable_dirac (by simp))
  · have hv := integral_descFactorial_mixedPoissonMeasure (Measure.dirac (1 : ℝ≥0)) n
    simpa only [mixedPoissonMeasure_dirac, integral_dirac, NNReal.coe_one, one_pow] using hv

/-- The first four moments of a Poisson variable of rate one are finite and equal to
`1`, `2`, `5` and `15`. -/
private lemma moments_poissonMeasure_one :
    (Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1) ∧
      ∫ k : ℕ, (k : ℝ) ∂poissonMeasure 1 = 1) ∧
    (Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (poissonMeasure 1) ∧
      ∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure 1 = 2) ∧
    (Integrable (fun k : ℕ ↦ (k : ℝ) ^ 3) (poissonMeasure 1) ∧
      ∫ k : ℕ, (k : ℝ) ^ 3 ∂poissonMeasure 1 = 5) ∧
    (Integrable (fun k : ℕ ↦ (k : ℝ) ^ 4) (poissonMeasure 1) ∧
      ∫ k : ℕ, (k : ℝ) ^ 4 ∂poissonMeasure 1 = 15) := by
  have hdesc_int (n : ℕ) := (integrable_descFactorial_poissonMeasure_one n).1
  have hdesc_val (n : ℕ) := (integrable_descFactorial_poissonMeasure_one n).2
  have hdesc1_eq : (fun k : ℕ ↦ (k : ℝ)) = fun k ↦ (k.descFactorial 1 : ℝ) := by
    ext k; simp
  have hdesc2_eq : (fun k : ℕ ↦ (k : ℝ) ^ 2) =
      fun k ↦ (k.descFactorial 2 : ℝ) + (k.descFactorial 1 : ℝ) := by
    ext k
    rcases k with _ | k
    · norm_num
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel]
      push_cast; ring
  have hdesc3_eq : (fun k : ℕ ↦ (k : ℝ) ^ 3) =
      fun k ↦ (k.descFactorial 3 : ℝ) + 3 * (k.descFactorial 2 : ℝ) +
        (k.descFactorial 1 : ℝ) := by
    ext k
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel]
      push_cast; ring
  have hdesc4_eq : (fun k : ℕ ↦ (k : ℝ) ^ 4) =
      fun k ↦ (k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
        7 * (k.descFactorial 2 : ℝ) + (k.descFactorial 1 : ℝ) := by
    ext k
    rcases k with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel]
      push_cast; ring
  have hm1_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1) := by
    rw [hdesc1_eq]; exact hdesc_int 1
  have hm2_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (poissonMeasure 1) := by
    rw [hdesc2_eq]; exact (hdesc_int 2).add (hdesc_int 1)
  have hm3_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 3) (poissonMeasure 1) := by
    rw [hdesc3_eq]; exact ((hdesc_int 3).add ((hdesc_int 2).const_mul 3)).add (hdesc_int 1)
  have hm4_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 4) (poissonMeasure 1) := by
    rw [hdesc4_eq]
    exact (((hdesc_int 4).add ((hdesc_int 3).const_mul 6)).add
      ((hdesc_int 2).const_mul 7)).add (hdesc_int 1)
  have hm1_val : ∫ k : ℕ, (k : ℝ) ∂poissonMeasure 1 = 1 := by
    rw [hdesc1_eq, hdesc_val 1]
  have hm2_val : ∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure 1 = 2 := by
    rw [hdesc2_eq, integral_add (hdesc_int 2) (hdesc_int 1), hdesc_val 2, hdesc_val 1]
    norm_num
  have hm3_val : ∫ k : ℕ, (k : ℝ) ^ 3 ∂poissonMeasure 1 = 5 := by
    have h1 := integral_add (f := fun k : ℕ ↦ (k.descFactorial 3 : ℝ) +
        3 * (k.descFactorial 2 : ℝ)) (g := fun k : ℕ ↦ (k.descFactorial 1 : ℝ))
      ((hdesc_int 3).add ((hdesc_int 2).const_mul 3)) (hdesc_int 1)
    have h2 := integral_add (hdesc_int 3) ((hdesc_int 2).const_mul 3)
    rw [hdesc3_eq]
    change ∫ k : ℕ, ((k.descFactorial 3 : ℝ) + 3 * (k.descFactorial 2 : ℝ)) +
        (k.descFactorial 1 : ℝ) ∂poissonMeasure 1 = 5
    rw [h1, h2, integral_const_mul, hdesc_val 3, hdesc_val 2, hdesc_val 1]
    norm_num
  have hm4_val : ∫ k : ℕ, (k : ℝ) ^ 4 ∂poissonMeasure 1 = 15 := by
    have h1 := integral_add (f := fun k : ℕ ↦ (k.descFactorial 4 : ℝ) +
        6 * (k.descFactorial 3 : ℝ) + 7 * (k.descFactorial 2 : ℝ))
      (g := fun k : ℕ ↦ (k.descFactorial 1 : ℝ))
      (((hdesc_int 4).add ((hdesc_int 3).const_mul 6)).add ((hdesc_int 2).const_mul 7))
      (hdesc_int 1)
    have h2 := integral_add (f := fun k : ℕ ↦ (k.descFactorial 4 : ℝ) +
        6 * (k.descFactorial 3 : ℝ)) (g := fun k : ℕ ↦ 7 * (k.descFactorial 2 : ℝ))
      ((hdesc_int 4).add ((hdesc_int 3).const_mul 6)) ((hdesc_int 2).const_mul 7)
    have h3 := integral_add (hdesc_int 4) ((hdesc_int 3).const_mul 6)
    rw [hdesc4_eq]
    change ∫ k : ℕ, (((k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ)) +
        7 * (k.descFactorial 2 : ℝ)) + (k.descFactorial 1 : ℝ) ∂poissonMeasure 1 = 15
    rw [h1, h2, h3, integral_const_mul, integral_const_mul,
      hdesc_val 4, hdesc_val 3, hdesc_val 2, hdesc_val 1]
    norm_num
  exact ⟨⟨hm1_int, hm1_val⟩, ⟨hm2_int, hm2_val⟩, ⟨hm3_int, hm3_val⟩, ⟨hm4_int, hm4_val⟩⟩

/-- For a Poisson variable `k` of rate one, the quadratic `k ^ 2 - 3 * k + 1` is integrable and
centered, with second moment `2`. -/
private lemma charlier_poissonMeasure_one :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 - 3 * (k : ℝ) + 1) (poissonMeasure 1) ∧
      ∫ k : ℕ, ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 1) ∂poissonMeasure 1 = 0 ∧
      ∫ k : ℕ, ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 1) ^ 2 ∂poissonMeasure 1 = 2 := by
  obtain ⟨⟨hm1_int, hm1_val⟩, ⟨hm2_int, hm2_val⟩, ⟨hm3_int, hm3_val⟩, ⟨hm4_int, hm4_val⟩⟩ :=
    moments_poissonMeasure_one
  let gF : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 - 3 * (k : ℝ) + 1
  have hgF_int : Integrable gF (poissonMeasure 1) :=
    (hm2_int.sub (hm1_int.const_mul 3)).add (integrable_const 1)
  have hgF_mean0 : ∫ k, gF k ∂poissonMeasure 1 = 0 := by
    have h1 := integral_add (f := fun k : ℕ ↦ (k : ℝ) ^ 2 - 3 * (k : ℝ))
      (g := fun _ : ℕ ↦ (1 : ℝ)) (hm2_int.sub (hm1_int.const_mul 3)) (integrable_const 1)
    have h2 := integral_sub hm2_int (hm1_int.const_mul 3)
    change ∫ k : ℕ, ((k : ℝ) ^ 2 - 3 * (k : ℝ)) + 1 ∂poissonMeasure 1 = 0
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul, hm2_val, hm1_val]
    norm_num
  have hgF_sq_eq : (fun k : ℕ ↦ (gF k) ^ 2) =
      fun k : ℕ ↦ (k : ℝ) ^ 4 - 6 * (k : ℝ) ^ 3 + 11 * (k : ℝ) ^ 2 - 6 * (k : ℝ) + 1 := by
    ext k; dsimp only [gF]; ring
  have hgF_sq_val : ∫ k, (gF k) ^ 2 ∂poissonMeasure 1 = 2 := by
    have h1 := integral_add
      (f := fun k : ℕ ↦ (k : ℝ) ^ 4 - 6 * (k : ℝ) ^ 3 + 11 * (k : ℝ) ^ 2 - 6 * (k : ℝ))
      (g := fun _ : ℕ ↦ (1 : ℝ))
      (((hm4_int.sub (hm3_int.const_mul 6)).add (hm2_int.const_mul 11)).sub
        (hm1_int.const_mul 6))
      (integrable_const 1)
    have h2 := integral_sub
      (f := fun k : ℕ ↦ (k : ℝ) ^ 4 - 6 * (k : ℝ) ^ 3 + 11 * (k : ℝ) ^ 2)
      (g := fun k : ℕ ↦ 6 * (k : ℝ))
      ((hm4_int.sub (hm3_int.const_mul 6)).add (hm2_int.const_mul 11))
      (hm1_int.const_mul 6)
    have h3 := integral_add
      (f := fun k : ℕ ↦ (k : ℝ) ^ 4 - 6 * (k : ℝ) ^ 3)
      (g := fun k : ℕ ↦ 11 * (k : ℝ) ^ 2)
      (hm4_int.sub (hm3_int.const_mul 6)) (hm2_int.const_mul 11)
    have h4 := integral_sub hm4_int (hm3_int.const_mul 6)
    rw [hgF_sq_eq]
    change ∫ k : ℕ, ((((k : ℝ) ^ 4 - 6 * (k : ℝ) ^ 3) + 11 * (k : ℝ) ^ 2) - 6 * (k : ℝ)) + 1
        ∂poissonMeasure 1 = 2
    rw [h1, h2, h3, h4, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hm4_val, hm3_val, hm2_val, hm1_val]
    norm_num
  exact ⟨hgF_int, hgF_mean0, hgF_sq_val⟩

/-- If `Λ` does not charge the times before `u`, the history strictly before `u` is trivial under
the Poisson law of intensity `Λ`. -/
private lemma poissonLaw_eq_zero_or_one_of_measurableSet_productLeftHistory {Y : Type*}
    [MeasurableSpace Y] {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] {u : ℝ}
    (hΛ0 : Λ (Iio u ×ˢ (univ : Set Y)) = 0) {s : Set (Measure (ℝ × Y))}
    (hs : MeasurableSet[productLeftHistory Y u] s) :
    Λ.poissonLaw s = 0 ∨ Λ.poissonLaw s = 1 := by
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  rw [productLeftHistory_eq_comap_restrict_Iio u] at hs
  rcases hs with ⟨T, hT, rfl⟩
  have hIio : MeasurableSet (Iio u ×ˢ (univ : Set Y)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hv := (isPoissonRandomMeasure_poissonLaw Λ).voidProb_eq hIio
  rw [Measure.voidProb_def, hΛ0, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
  have h0_ae : ∀ᵐ μ ∂P₀, μ.restrict (Iio u ×ˢ univ) = 0 := by
    have hm0 : MeasurableSet {μ : Measure (ℝ × Y) | μ (Iio u ×ˢ univ) = 0} :=
      measurableSet_eq_fun (Measure.measurable_coe hIio) measurable_const
    have hae : ∀ᵐ μ ∂P₀, μ (Iio u ×ˢ univ) = 0 := by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff hm0).mpr hv
    exact hae.mono fun μ hμ ↦ Measure.restrict_eq_zero.mpr hμ
  by_cases h0T : (0 : Measure (ℝ × Y)) ∈ T
  · right
    have hall : ∀ᵐ μ ∂P₀, μ.restrict (Iio u ×ˢ univ) ∈ T :=
      h0_ae.mono fun μ hμ ↦ by rw [hμ]; exact h0T
    rw [← prob_compl_eq_zero_iff (hT.preimage (Measure.measurable_restrict hIio))]
    exact ae_iff.mp hall
  · left
    have hnone : ∀ᵐ μ ∂P₀, μ.restrict (Iio u ×ˢ univ) ∉ T :=
      h0_ae.mono fun μ hμ hmem ↦ h0T (hμ ▸ hmem)
    have h0 : P₀ {μ : Measure (ℝ × Y) | μ.restrict (Iio u ×ˢ univ) ∈ T} = 0 := by
      simpa only [not_not] using ae_iff.mp hnone
    exact h0

/-- Given a `σ`-algebra on which the probability `P` only takes the values `0` and `1`, a centered
integrable variable has zero conditional expectation. -/
private lemma condExp_ae_eq_zero_of_trivial {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    (htriv : ∀ s, MeasurableSet[m] s → P s = 0 ∨ P s = 1) {X : Ω → ℝ} (hX_int : Integrable X P)
    (hX_mean0 : ∫ ω, X ω ∂P = 0) : P[X | m] =ᵐ[P] 0 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hX_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  simp only [integral_zero]
  rcases htriv s hs with hs0 | hs1
  · rw [Measure.restrict_eq_zero.mpr hs0, integral_zero_measure]
  · have hsc : P sᶜ = 0 :=
      (prob_compl_eq_zero_iff (hm s hs)).mpr hs1
    have htot := integral_add_compl (hm s hs) hX_int
    have hsc_int : ∫ ω in sᶜ, X ω ∂P = 0 := by
      rw [Measure.restrict_eq_zero.mpr hsc, integral_zero_measure]
    linarith

/-- **Atomic-time Charlier sharpness counterexample on `(0, 1] × Unit`.**
Atomlessness of `μ_t` (`[NullSingletonClass μ_t]`) cannot be omitted in
`ae_eq_zero_of_condExp_addOneDiff_eq_zero`: for `Y = Unit`, `μ_t = Measure.dirac 1`,
`μ_y = Measure.dirac ()`, and `S = 1`, the centered quadratic Charlier functional
`F μ := K μ ^ 2 - 3 * K μ + 1` with `K μ := μ.real {(1, ())}` is Giry-measurable, supported on
`Ioc 0 1 ×ˢ univ`, integrable with `∫ F ∂Π_Λ = 0`, and satisfies `Integrable (addOneDiff F p) Π_Λ`
and `Π_Λ[addOneDiff F p | productLeftHistory Unit p.1] =ᵐ[Π_Λ] 0` for `Λ`-a.e.
`p ∈ Ioc 0 1 ×ˢ univ`, yet `∫ F² ∂Π_Λ = 2`, `Π_Λ {μ | F μ ≠ 0} ≥ ENNReal.ofReal (Real.exp (-1))`,
and `¬ (F =ᵐ[Π_Λ] 0)`. -/
theorem exists_clarkOcone_atomic_time_counterexample :
    let μ_t : Measure ℝ := Measure.dirac 1
    let μ_y : Measure Unit := Measure.dirac ()
    let Λ : Measure (ℝ × Unit) := μ_t.prod μ_y
    let P₀ : Measure (Measure (ℝ × Unit)) := Λ.poissonLaw
    μ_t (Ioc 0 1) < ∞ ∧
    ∃ F : Measure (ℝ × Unit) → ℝ,
      Measurable F ∧
      (∀ μ, F (μ.restrict (Ioc 0 1 ×ˢ univ)) = F μ) ∧
      Integrable F P₀ ∧
      ∫ μ, F μ ∂P₀ = 0 ∧
      (∀ᵐ p ∂(Λ.restrict (Ioc 0 1 ×ˢ univ)),
        Integrable (addOneDiff F p) P₀ ∧
        P₀[addOneDiff F p | productLeftHistory Unit p.1] =ᵐ[P₀] 0) ∧
      ∫ μ, (F μ) ^ 2 ∂P₀ = 2 ∧
      ENNReal.ofReal (Real.exp (-1)) ≤ P₀ {μ | F μ ≠ 0} ∧
      ¬ (F =ᵐ[P₀] 0) := by
  intro μ_t μ_y Λ P₀
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hμ_t_fin : μ_t (Ioc 0 1) < ∞ := by
    dsimp only [μ_t]
    have h1_mem : (1 : ℝ) ∈ Ioc 0 1 := mem_Ioc.mpr ⟨zero_lt_one, le_rfl⟩
    rw [Measure.dirac_apply' _ measurableSet_Ioc, indicator_of_mem h1_mem]
    exact ENNReal.one_lt_top
  refine ⟨hμ_t_fin, ?_⟩
  let pt : ℝ × Unit := (1, ())
  have hpt_m : MeasurableSet ({pt} : Set (ℝ × Unit)) := measurableSet_singleton pt
  have hpt_prod : ({pt} : Set (ℝ × Unit)) = ({(1 : ℝ)} : Set ℝ) ×ˢ ({()} : Set Unit) := by
    ext ⟨t, y⟩; simp [pt]
  have hΛ_pt : Λ {pt} = 1 := by
    rw [hpt_prod, Measure.prod_prod]
    dsimp only [μ_t, μ_y]
    simp
  have hΛ_pt_lt : Λ {pt} < ∞ := by rw [hΛ_pt]; exact ENNReal.one_lt_top
  let B : Set (ℝ × Unit) := Ioc 0 1 ×ˢ (univ : Set Unit)
  have hpt_sub_B : ({pt} : Set (ℝ × Unit)) ⊆ B := by
    rintro _ rfl; exact ⟨mem_Ioc.mpr ⟨zero_lt_one, le_rfl⟩, mem_univ ()⟩
  let K : Measure (ℝ × Unit) → ℝ := fun μ ↦ μ.real {pt}
  let F : Measure (ℝ × Unit) → ℝ := fun μ ↦ K μ ^ 2 - 3 * K μ + 1
  have hKm : Measurable K := (Measure.measurable_coe hpt_m).ennreal_toReal
  have hFm : Measurable F := ((hKm.pow_const 2).sub (hKm.const_mul 3)).add measurable_const
  have hF_supp (μ : Measure (ℝ × Unit)) : F (μ.restrict B) = F μ := by
    have hK_supp : K (μ.restrict B) = K μ := by
      dsimp only [K, Measure.real]
      rw [Measure.restrict_apply hpt_m, inter_eq_left.mpr hpt_sub_B]
    dsimp only [F]
    rw [hK_supp]
  have hlaw_N : HasLaw (fun μ : Measure (ℝ × Unit) ↦ ⌊(μ {pt}).toNNReal⌋₊)
      (poissonMeasure 1) P₀ := by
    have hl := hp.hasLaw_natFloor hpt_m hΛ_pt_lt
    simpa only [id_eq, hΛ_pt, ENNReal.toNNReal_one] using hl
  have hK_ae_nat : K =ᵐ[P₀] fun μ ↦ (⌊(μ {pt}).toNNReal⌋₊ : ℝ) := by
    filter_upwards [hp.ae_exists_eq_natCast hpt_m hΛ_pt_lt] with μ ⟨k, hk⟩
    dsimp only [K, Measure.real, id_eq] at hk ⊢
    simp [hk]
  let gF : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 - 3 * (k : ℝ) + 1
  obtain ⟨⟨hm1_int, hm1_val⟩, -⟩ := moments_poissonMeasure_one
  obtain ⟨hgF_int, hgF_mean0, hgF_sq_val⟩ := charlier_poissonMeasure_one
  have hF_ae_gF : F =ᵐ[P₀] fun μ ↦ gF ⌊(μ {pt}).toNNReal⌋₊ :=
    hK_ae_nat.mono fun μ hμ ↦ by dsimp only [F, gF]; rw [hμ]
  have hF_int : Integrable F P₀ := by
    have hc : Integrable (gF ∘ fun μ : Measure (ℝ × Unit) ↦ ⌊(μ {pt}).toNNReal⌋₊) P₀ := by
      rw [← hlaw_N.map_eq] at hgF_int
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        hlaw_N.aemeasurable).mp hgF_int
    exact hc.congr hF_ae_gF.symm
  have hF_mean0 : ∫ μ, F μ ∂P₀ = 0 := by
    rw [integral_congr_ae hF_ae_gF]
    have hi := integral_map hlaw_N.aemeasurable
      (Measurable.of_discrete (f := gF)).aestronglyMeasurable
    rw [hlaw_N.map_eq] at hi
    exact hi.symm.trans hgF_mean0
  have hF_sq_val : ∫ μ, (F μ) ^ 2 ∂P₀ = 2 := by
    have hsq_ae : (fun μ ↦ (F μ) ^ 2) =ᵐ[P₀] fun μ ↦ (gF ⌊(μ {pt}).toNNReal⌋₊) ^ 2 :=
      hF_ae_gF.mono fun μ hμ ↦ congrArg (· ^ 2) hμ
    rw [integral_congr_ae hsq_ae]
    have hi := integral_map hlaw_N.aemeasurable
      (Measurable.of_discrete (f := fun k ↦ (gF k) ^ 2)).aestronglyMeasurable
    rw [hlaw_N.map_eq] at hi
    exact hi.symm.trans hgF_sq_val
  -- Compute `addOneDiff F pt =ᵐ[P₀] fun μ ↦ 2 * K μ - 2` and verify `P₀[D_pt F | ℋ_{1-}] =ᵐ 0`.
  have hDF_pt_ae : addOneDiff F pt =ᵐ[P₀] fun μ ↦ 2 * K μ - 2 := by
    filter_upwards [hp.ae_lt_top hpt_m hΛ_pt_lt] with μ hμ_pt
    dsimp only [id_eq] at hμ_pt
    have hK_add : K (μ + Measure.dirac pt) = K μ + 1 := by
      dsimp only [K, Measure.real]
      rw [add_apply, Measure.dirac_apply' _ hpt_m, indicator_of_mem (mem_singleton pt),
        Pi.one_apply, ENNReal.toReal_add hμ_pt.ne ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [addOneDiff_apply]
    dsimp only [F]
    rw [hK_add]
    ring
  have hK_int : Integrable K P₀ := by
    have hc : Integrable ((fun k : ℕ ↦ (k : ℝ)) ∘
        fun μ : Measure (ℝ × Unit) ↦ ⌊(μ {pt}).toNNReal⌋₊) P₀ := by
      rw [← hlaw_N.map_eq] at hm1_int
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        hlaw_N.aemeasurable).mp hm1_int
    exact hc.congr hK_ae_nat.symm
  have hK_mean : ∫ μ, K μ ∂P₀ = 1 := by
    rw [integral_congr_ae hK_ae_nat]
    have hi := integral_map hlaw_N.aemeasurable
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
    rw [hlaw_N.map_eq] at hi
    exact hi.symm.trans hm1_val
  have hDF_pt_int : Integrable (addOneDiff F pt) P₀ :=
    ((hK_int.const_mul 2).sub (integrable_const 2)).congr hDF_pt_ae.symm
  have hDF_pt_mean0 : ∫ μ, addOneDiff F pt μ ∂P₀ = 0 := by
    rw [integral_congr_ae hDF_pt_ae, integral_sub (hK_int.const_mul 2) (integrable_const 2),
      integral_const_mul, integral_const, probReal_univ, one_smul, hK_mean]
    norm_num
  -- `productLeftHistory Unit 1` is `P₀`-trivial since `Λ (Iio 1 ×ˢ univ) = 0`.
  have hΛ_Iio0 : Λ (Iio (1 : ℝ) ×ˢ (univ : Set Unit)) = 0 := by
    dsimp only [Λ, μ_t, μ_y]
    rw [Measure.prod_prod, Measure.dirac_apply' _ measurableSet_Iio,
      indicator_of_notMem (not_lt.mpr le_rfl), zero_mul]
  have hDF_pt_ce0 : P₀[addOneDiff F pt | productLeftHistory Unit 1] =ᵐ[P₀] 0 :=
    condExp_ae_eq_zero_of_trivial (productLeftHistory_le 1)
      (fun _ ↦ poissonLaw_eq_zero_or_one_of_measurableSet_productLeftHistory hΛ_Iio0)
      hDF_pt_int hDF_pt_mean0
  have hΛ_eq_dirac : Λ = Measure.dirac pt := by
    dsimp only [Λ, μ_t, μ_y, pt]
    exact Measure.dirac_prod_dirac
  have hDF_ae : ∀ᵐ p ∂(Λ.restrict B),
      Integrable (addOneDiff F p) P₀ ∧
      P₀[addOneDiff F p | productLeftHistory Unit p.1] =ᵐ[P₀] 0 := by
    have h_all : ∀ᵐ p ∂Λ,
        Integrable (addOneDiff F p) P₀ ∧
        P₀[addOneDiff F p | productLeftHistory Unit p.1] =ᵐ[P₀] 0 := by
      rw [hΛ_eq_dirac, ae_dirac_eq, Filter.eventually_pure]
      exact ⟨hDF_pt_int, hDF_pt_ce0⟩
    exact ae_restrict_of_ae h_all
  -- Lower bound `P₀ {μ | F μ ≠ 0} ≥ e⁻¹` on the void event `{μ | μ {pt} = 0}` where `F μ = 1`.
  have hprob_ne0 : ENNReal.ofReal (Real.exp (-1)) ≤ P₀ {μ | F μ ≠ 0} := by
    have hv := hp.voidProb_eq hpt_m
    rw [Measure.voidProb_def, hΛ_pt] at hv
    have hexp_eq : (ENNReal.expNeg 1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-1)) := by
      rw [← ENNReal.coe_one, ENNReal.expNeg_coe]
      simp [ENNReal.ofReal]
    have hv' : P₀ {μ : Measure (ℝ × Unit) | μ {pt} = 0} = ENNReal.ofReal (Real.exp (-1)) := by
      simpa only [id_eq] using hv.trans hexp_eq
    have hsub_ne : {μ : Measure (ℝ × Unit) | μ {pt} = 0} ⊆ {μ | F μ ≠ 0} := by
      intro μ hμ0
      have hK0 : K μ = 0 := by
        dsimp only [K, Measure.real]
        rw [hμ0, ENNReal.toReal_zero]
      change F μ ≠ 0
      dsimp only [F]
      rw [hK0]
      norm_num
    exact hv'.symm.trans_le (measure_mono hsub_ne)
  have hF_not_ae0 : ¬ (F =ᵐ[P₀] 0) := by
    intro h0
    have hmeas0 : P₀ {μ | F μ ≠ 0} = 0 := ae_iff.mp h0
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-1)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos (-1))
    exact (hpos.trans_le (hprob_ne0.trans_eq hmeas0)).false
  exact ⟨F, hFm, hF_supp, hF_int, hF_mean0, hDF_ae, hF_sq_val, hprob_ne0, hF_not_ae0⟩

end Representation

end TauCeti.Probability
