/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/StochasticGeometry/CampbellMecke/Mecke.lean
-/

public import TauCeti.Probability.PointProcess.Poisson.Basic

import LeanPool.PoissonClarkOcone.Configurations
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Sampling.Mecke

/-!
# The Slivnyak–Mecke formula

## Main declarations

- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke`: the Slivnyak–Mecke formula for a
  Poisson random measure with σ-finite intensity and a nonnegative measurable integrand.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Forward and converse Slivnyak–Mecke characterization -/

namespace TauCeti.Probability

section Mecke

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private lemma lintegral_mecke_finitePoissonLaw (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q]
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, ∫⁻ y, g (y, ξ) ∂ξ ∂finitePoissonLaw r Q =
      (r : ℝ≥0∞) * ∫⁻ y, ∫⁻ ξ, g (y, ξ + Measure.dirac y) ∂finitePoissonLaw r Q ∂Q := by
  let Ψ : Measure X → ℝ≥0∞ := fun ξ ↦
    {ξ : Measure X | ξ univ < ∞}.indicator (fun ξ ↦ ∫⁻ y, g (y, ξ) ∂ξ) ξ
  have hΨ : Measurable Ψ := by
    simpa only [Ψ, Measure.restrict_univ] using
      Measure.measurable_indicator_lt_top_setLIntegral MeasurableSet.univ hg
  have hae : (fun ξ : Measure X ↦ ∫⁻ y, g (y, ξ) ∂ξ) =ᵐ[finitePoissonLaw r Q] Ψ := by
    filter_upwards [ae_isFiniteMeasure_finitePoissonLaw r Q] with ξ _
    simp [Ψ, measure_lt_top ξ univ]
  rw [lintegral_congr_ae hae, lintegral_finitePoissonLaw r Q hΨ]
  have hpref (n : ℕ) : (Measure.infinitePi fun _ : ℕ ↦ Q).map
      (fun x : ℕ → X ↦ fun i : Fin n ↦ x i) = Measure.pi (fun _ : Fin n ↦ Q) := by
    simpa only [ProbabilityMeasure.coe_mk] using
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨Q, inferInstance⟩ n
  have hstep (n : ℕ) :
      (∫⁻ x : ℕ → X, Ψ (∑ i ∈ Finset.range n, Measure.dirac (x i))
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) =
      ∫⁻ z : Fin n → X, ∫⁻ y, g (y, ∑ i, Measure.dirac (z i))
        ∂(∑ i, Measure.dirac (z i)) ∂Measure.pi (fun _ : Fin n ↦ Q) := by
    let F : (Fin n → X) → ℝ≥0∞ := fun z ↦
      ∫⁻ y, g (y, ∑ i, Measure.dirac (z i)) ∂(∑ i, Measure.dirac (z i))
    have hF : Measurable F := by
      dsimp [F]
      simp_rw [lintegral_finsetSum_dirac (f := fun y ↦ g (y, _)) _ _
        (hg.comp (measurable_id.prodMk measurable_const))]
      exact Finset.measurable_sum _ fun i _ ↦ hg.comp (by fun_prop)
    have hpt (x : ℕ → X) :
        Ψ (∑ i ∈ Finset.range n, Measure.dirac (x i)) = F (fun i : Fin n ↦ x i) := by
      simp [Ψ, F, (Fin.sum_univ_eq_sum_range _ n).symm]
    simp_rw [hpt]
    rw [← hpref n, lintegral_map hF (by fun_prop)]
  simp_rw [hstep]
  rw [Q.lintegral_finsetSum_dirac_poissonMeasure_pi r hg]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  have hg_y : Measurable fun ξ : Measure X ↦ g (y, ξ + Measure.dirac y) :=
    hg.comp (measurable_const.prodMk (measurable_id.add measurable_const))
  rw [lintegral_finitePoissonLaw r Q hg_y]
  refine lintegral_congr fun n ↦ ?_
  let G : (Fin n → X) → ℝ≥0∞ := fun z ↦
    g (y, Measure.dirac y + ∑ i : Fin n, Measure.dirac (z i))
  have hG : Measurable G := hg.comp (by fun_prop)
  rw [← hpref n, lintegral_map hG (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  dsimp [G]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (x i)) n, add_comm (Measure.dirac y)]

private lemma lintegral_mecke_finitePoissonLawOf (μ : Measure X) [IsFiniteMeasure μ]
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, ∫⁻ y, g (y, ξ) ∂ξ ∂μ.finitePoissonLawOf =
      ∫⁻ y, ∫⁻ ξ, g (y, ξ + Measure.dirac y) ∂μ.finitePoissonLawOf ∂μ := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [Measure.finitePoissonLawOf_zero, lintegral_zero_measure]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hset : MeasurableSet {ξ : Measure X | ξ univ = 0} :=
      measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
    have hae : ∀ᵐ ξ ∂Measure.dirac (0 : Measure X), ξ univ = 0 := by
      rw [ae_iff]
      change (Measure.dirac (0 : Measure X)) {ξ | ξ univ = 0}ᶜ = 0
      rw [Measure.dirac_apply' _ hset.compl]
      simp
    filter_upwards [hae] with ξ hξ
    rw [Measure.measure_univ_eq_zero.mp hξ, lintegral_zero_measure]
    rfl
  · let : NeZero μ := ⟨hμ⟩
    rw [Measure.finitePoissonLawOf_def, lintegral_mecke_finitePoissonLaw _ _ hg,
      ← smul_eq_mul, ← lintegral_smul_measure, smul_smul,
      ENNReal.coe_toNNReal (measure_ne_top μ univ),
      ENNReal.mul_inv_cancel (NeZero.ne (μ univ)) (measure_ne_top μ univ), one_smul]

private lemma sum_eq_add_domRestrict_compl (ξ : ℕ → Measure X) (k : ℕ) :
    Measure.sum ξ = ξ k + Measure.sum (({k}ᶜ : Set ℕ).domRestrict ξ) := by
  ext s hs
  rw [Measure.sum_apply _ hs, add_apply, Measure.sum_apply _ hs, tsum_eq_add_tsum_ite k]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := ({k}ᶜ : Set ℕ))
    (fun n hn ↦ by by_contra hnk; exact hn (by simp [show n = k by simpa using hnk]))]
  exact tsum_congr fun j ↦ by simp [show (j : ℕ) ≠ k from j.property, Set.domRestrict]

private def lintegralTruncParam {α : Type*} (Λ : Measure X) [SigmaFinite Λ]
    (h : α × X × Measure X → ℝ≥0∞) (p : α × Measure X) : ℝ≥0∞ :=
  ∑' n, {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
    (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) p

private lemma measurable_lintegralTruncParam {α : Type*} [MeasurableSpace α] (Λ : Measure X)
    [SigmaFinite Λ] {h : α × X × Measure X → ℝ≥0∞} (hh : Measurable h) :
    Measurable (lintegralTruncParam Λ h) :=
  Measurable.tsum fun n ↦ Measure.measurable_indicator_lt_top_setLIntegral_param
    (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n) hh

private lemma lintegralTruncParam_eq_of_lt_top {α : Type*} (Λ : Measure X)
    [SigmaFinite Λ] (h : α × X × Measure X → ℝ≥0∞) (a : α) (μ : Measure X)
    (hfin : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) :
    lintegralTruncParam Λ h (a, μ) = ∫⁻ y, h (a, y, μ) ∂μ := by
  have hterm (n : ℕ) :
      {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
        (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) (a, μ) =
        ∫⁻ y in disjointed (spanningSets Λ) n, h (a, y, μ) ∂μ := by simp [hfin n]
  dsimp [lintegralTruncParam]
  simp_rw [hterm]
  rw [← lintegral_sum_measure,
    ← Measure.restrict_iUnion (disjoint_disjointed _)
      (MeasurableSet.disjointed (measurableSet_spanningSets Λ)),
    iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

private lemma ae_disjointed_spanningSets_lt_top [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, ∀ n, N ω (disjointed (spanningSets Λ) n) < ∞ :=
  ae_all_iff.mpr fun n ↦ h.ae_lt_top (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n)
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))

private lemma lintegral_mecke_poissonLaw (Λ : Measure X) [SigmaFinite Λ]
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ν, ∫⁻ x, g (x, ν) ∂ν ∂Λ.poissonLaw =
      ∫⁻ x, ∫⁻ ν, g (x, ν + Measure.dirac x) ∂Λ.poissonLaw ∂Λ := by
  let M : ℕ → Measure (Measure X) := fun k ↦ (Λ.poissonPiece k).finitePoissonLawOf
  let P_pi : Measure (ℕ → Measure X) := Measure.infinitePi M
  let Ψ : Measure X → ℝ≥0∞ := fun ν ↦ lintegralTruncParam Λ (fun q : Unit × X × Measure X ↦
    g (q.2.1, q.2.2)) ((), ν)
  have hΨ : Measurable Ψ := (measurable_lintegralTruncParam Λ (hg.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)
  have hae_law := ae_disjointed_spanningSets_lt_top (isPoissonRandomMeasure_poissonLaw Λ)
  have hlhs_eq : ∫⁻ ν, ∫⁻ x, g (x, ν) ∂ν ∂Λ.poissonLaw = ∫⁻ ν, Ψ ν ∂Λ.poissonLaw :=
    lintegral_congr_ae (hae_law.mono fun ν hν ↦
      (lintegralTruncParam_eq_of_lt_top Λ (fun q : Unit × X × Measure X ↦ g (q.2.1, q.2.2))
        () ν hν).symm)
  rw [hlhs_eq, Measure.lintegral_poissonLaw Λ hΨ]
  let rest (k : ℕ) (ξ : ℕ → Measure X) : Measure X :=
    Measure.sum (({k}ᶜ : Set ℕ).domRestrict ξ)
  have hrest_meas (k : ℕ) : Measurable (rest k) :=
    Measure.measurable_sum.comp (Set.measurable_restrict ({k}ᶜ : Set ℕ))
  let Φ : Measure X × Measure X → ℝ≥0∞ := fun p ↦
    {μ : Measure X | μ univ < ∞}.indicator (fun μ ↦ ∫⁻ x, g (x, μ + p.2) ∂μ) p.1
  have hΦ_meas : Measurable Φ := by
    have h := Measure.measurable_indicator_lt_top_setLIntegral_param (α := Measure X)
      MeasurableSet.univ (g := fun q : Measure X × X × Measure X ↦ g (q.2.1, q.2.2 + q.1))
      (hg.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).add measurable_fst)))
    convert h.comp measurable_swap using 1
    ext ⟨μ, η⟩
    simp only [Φ, Function.comp_apply, Prod.swap_prod_mk, Measure.restrict_univ]
    rfl
  have hae_coord : ∀ᵐ ξ ∂P_pi, ∀ k, IsFiniteMeasure (ξ k) := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hset : MeasurableSet {μ : Measure X | IsFiniteMeasure μ} := by
      simpa only [isFiniteMeasure_iff] using
        measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const
    have hM_fin : ∀ᵐ μ ∂M k, IsFiniteMeasure μ := by
      dsimp [M]; rw [Measure.finitePoissonLawOf_def]
      exact ae_isFiniteMeasure_finitePoissonLaw _ _
    exact (ae_map_iff (measurable_pi_apply k).aemeasurable hset).mp
      ((Measure.infinitePi_map_eval M k).symm ▸ hM_fin)
  have hae_sum_D : ∀ᵐ ξ ∂P_pi, ∀ n, (Measure.sum ξ) (disjointed (spanningSets Λ) n) < ∞ := by
    have hset : MeasurableSet {ν : Measure X | ∀ n, ν (disjointed (spanningSets Λ) n) < ∞} := by
      have heq : {ν : Measure X | ∀ n, ν (disjointed (spanningSets Λ) n) < ∞} =
          ⋂ n, {ν | ν (disjointed (spanningSets Λ) n) < ∞} := by ext; simp
      rw [heq]
      exact MeasurableSet.iInter fun n ↦ measurableSet_lt
        (Measure.measurable_coe (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n))
        measurable_const
    rw [Measure.poissonLaw_def] at hae_law
    exact (ae_map_iff Measure.measurable_sum.aemeasurable hset).mp hae_law
  have hae_pi : (fun ξ : ℕ → Measure X ↦ Ψ (Measure.sum ξ)) =ᵐ[P_pi]
      fun ξ ↦ ∑' k, Φ (ξ k, rest k ξ) := by
    filter_upwards [hae_sum_D, hae_coord] with ξ hξD hξfin
    dsimp only [Ψ]
    rw [lintegralTruncParam_eq_of_lt_top Λ _ () (Measure.sum ξ) hξD, lintegral_sum_measure]
    refine tsum_congr fun k ↦ ?_
    let := hξfin k
    simp only [Φ, mem_ofPred_eq, measure_lt_top (ξ k) univ, indicator_of_mem]
    congr 1 with x
    rw [← sum_eq_add_domRestrict_compl ξ k]
  change ∫⁻ ξ, Ψ (Measure.sum ξ) ∂P_pi = _
  rw [lintegral_congr_ae hae_pi,
    lintegral_tsum (f := fun (k : ℕ) (ξ : ℕ → Measure X) ↦ Φ (ξ k, rest k ξ)) fun k ↦
      (hΦ_meas.comp ((measurable_pi_apply k).prodMk (hrest_meas k))).aemeasurable]
  have hpiece (k : ℕ) :
      ∫⁻ ξ, Φ (ξ k, rest k ξ) ∂P_pi =
        ∫⁻ x, ∫⁻ ν, g (x, ν + Measure.dirac x) ∂Λ.poissonLaw ∂Λ.poissonPiece k := by
    have hind : IndepFun (fun ξ : ℕ → Measure X ↦ ξ k) (rest k) P_pi := by
      have hdom := indepFun_domRestrict_infinitePi M (S := ({k} : Set ℕ)) (T := ({k}ᶜ : Set ℕ))
        disjoint_compl_right
      have h1 : Measurable fun y : ↥({k} : Set ℕ) → Measure X ↦ y ⟨k, rfl⟩ :=
        measurable_pi_apply _
      exact hdom.comp h1 Measure.measurable_sum
    have hpair : P_pi.map (fun ξ : ℕ → Measure X ↦ (ξ k, rest k ξ)) =
        (M k).prod (P_pi.map (rest k)) := by
      rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
        (hrest_meas k).aemeasurable, Measure.infinitePi_map_eval]
    rw [← lintegral_map hΦ_meas ((measurable_pi_apply k).prodMk (hrest_meas k)), hpair,
      lintegral_prod_symm _ hΦ_meas.aemeasurable]
    have dinner (η : Measure X) :
        ∫⁻ μ, Φ (μ, η) ∂M k =
          ∫⁻ x, ∫⁻ μ, g (x, μ + Measure.dirac x + η) ∂M k ∂Λ.poissonPiece k := by
      have hM_fin : ∀ᵐ μ ∂M k, IsFiniteMeasure μ := by
        dsimp [M]; rw [Measure.finitePoissonLawOf_def]
        exact ae_isFiniteMeasure_finitePoissonLaw _ _
      have haeM : (fun μ ↦ Φ (μ, η)) =ᵐ[M k] fun μ ↦ ∫⁻ x, g (x, μ + η) ∂μ :=
        hM_fin.mono fun μ _ ↦ by simp [Φ, measure_lt_top μ univ]
      rw [lintegral_congr_ae haeM]
      exact lintegral_mecke_finitePoissonLawOf (Λ.poissonPiece k)
        (hg.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))
    simp_rw [dinner]
    have hswap_m : Measurable fun q : Measure X × X ↦
        ∫⁻ μ, g (q.2, μ + Measure.dirac q.2 + q.1) ∂M k :=
      Measurable.lintegral_prod_right'
        (hg.comp ((measurable_snd.comp measurable_fst).prodMk
          (((measurable_snd.add (Measure.measurable_dirac.comp
            (measurable_snd.comp measurable_fst)))).add (measurable_fst.comp measurable_fst))))
    rw [lintegral_lintegral_swap (f := fun η x ↦
      ∫⁻ μ, g (x, μ + Measure.dirac x + η) ∂M k) hswap_m.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    let H : Measure X × Measure X → ℝ≥0∞ := fun p ↦ g (x, (p.1 + p.2) + Measure.dirac x)
    have hH : Measurable H :=
      hg.comp (measurable_const.prodMk (Measure.measurable_add_measure.add measurable_const))
    have hinner (η : Measure X) :
        (∫⁻ μ, g (x, μ + Measure.dirac x + η) ∂M k) = ∫⁻ μ, H (μ, η) ∂M k :=
      lintegral_congr fun μ ↦ by dsimp [H]; rw [add_right_comm]
    simp_rw [hinner]
    rw [← lintegral_prod_symm _ hH.aemeasurable, ← hpair,
      lintegral_map hH ((measurable_pi_apply k).prodMk (hrest_meas k)),
      Measure.lintegral_poissonLaw Λ (g := fun ν ↦ g (x, ν + Measure.dirac x))
        (hg.comp (measurable_const.prodMk (measurable_id.add measurable_const)))]
    exact lintegral_congr fun ξ ↦ by dsimp [H]; rw [← sum_eq_add_domRestrict_compl ξ k]
  simp_rw [hpiece]
  rw [← lintegral_sum_measure, Measure.sum_poissonPiece]

/-- **Forward Slivnyak–Mecke theorem.** For any Poisson random measure `N` with sigma-finite
intensity `Λ` and any jointly measurable `g : X × Measure X → ℝ≥0∞`, integrating `g (x, N ω)`
against `N ω` and `P` equals integrating `g (x, N ω + Measure.dirac x)` against `P` and `Λ`. -/
theorem IsPoissonRandomMeasure.lintegral_mecke [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P =
      ∫⁻ x, ∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P ∂Λ := by
  let Ψ : Measure X → ℝ≥0∞ := fun ν ↦ lintegralTruncParam Λ (fun q : Unit × X × Measure X ↦
    g (q.2.1, q.2.2)) ((), ν)
  have hΨ : Measurable Ψ := (measurable_lintegralTruncParam Λ (hg.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)
  have haeP : (fun ω ↦ ∫⁻ x, g (x, N ω) ∂N ω) =ᵐ[P] fun ω ↦ Ψ (N ω) :=
    (ae_disjointed_spanningSets_lt_top h).mono fun ω hω ↦
      (lintegralTruncParam_eq_of_lt_top Λ
        (fun q : Unit × X × Measure X ↦ g (q.2.1, q.2.2)) () (N ω) hω).symm
  have haeL : (fun ν : Measure X ↦ ∫⁻ x, g (x, ν) ∂ν) =ᵐ[Λ.poissonLaw] Ψ :=
    (ae_disjointed_spanningSets_lt_top (isPoissonRandomMeasure_poissonLaw Λ)).mono fun ν hν ↦
      (lintegralTruncParam_eq_of_lt_top Λ
        (fun q : Unit × X × Measure X ↦ g (q.2.1, q.2.2)) () ν hν).symm
  rw [lintegral_congr_ae haeP, ← lintegral_map hΨ h.measurable, h.map_eq_poissonLaw,
    ← lintegral_congr_ae haeL, lintegral_mecke_poissonLaw Λ hg]
  refine lintegral_congr fun x ↦ ?_
  have hg_x : Measurable fun ν : Measure X ↦ g (x, ν + Measure.dirac x) :=
    hg.comp (measurable_const.prodMk (measurable_id.add measurable_const))
  rw [← h.map_eq_poissonLaw, lintegral_map hg_x h.measurable]

end Mecke

end TauCeti.Probability
