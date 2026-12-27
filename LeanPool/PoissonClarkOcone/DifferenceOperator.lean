/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/PointProcess/DifferenceCalculus.lean
-/

public import LeanPool.PoissonClarkOcone.Configurations
public import LeanPool.PoissonClarkOcone.Mecke
public import Mathlib.MeasureTheory.Constructions.UnitInterval


/-!
# Add-one difference operator and compensated Poisson integral

## Main declarations

* `MeasureTheory.addOneDiff`: the difference operator `D_x F(μ) = F(μ + δ_x) - F(μ)`.
* `MeasureTheory.poissonKabanovInt`: the compensated Kabanov–Skorokhod integral.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_mecke`: the Slivnyak–Mecke formula for
  signed integrands.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_poissonKabanovInt_eq_zero`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_mul_poissonKabanovInt`: the compensated
  integral is centered, and it is dual to the difference operator.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Add-One and Second-Order Difference Operators on Configuration Space -/

section AddOneDifference

variable {X Y : Type*} [MeasurableSpace X]

/-- The **first-order add-one difference operator** `D_x F(μ) := F(μ + δ_x) - F(μ)`. -/
def addOneDiff (F : Measure X → ℝ) (x : X) (μ : Measure X) : ℝ := F (μ + Measure.dirac x) - F μ

/-- Pointwise evaluation of the first-order add-one difference operator `addOneDiff`. -/
@[simp, grind =] theorem addOneDiff_apply (F : Measure X → ℝ) (x : X) (μ : Measure X) :
    addOneDiff F x μ = F (μ + Measure.dirac x) - F μ := (rfl)

/-- Subtraction linearity of `addOneDiff`. -/
theorem addOneDiff_sub (F G : Measure X → ℝ) (x : X) (μ : Measure X) :
    addOneDiff (fun ν ↦ F ν - G ν) x μ = addOneDiff F x μ - addOneDiff G x μ := by
  simp only [addOneDiff_apply]; ring

/-- Joint Giry measurability of `(x, μ) ↦ addOneDiff F x μ` for measurable `F : Measure X → ℝ`. -/
@[fun_prop] theorem _root_.Measurable.addOneDiff {F : Measure X → ℝ} (hF : Measurable F) :
    Measurable fun p : X × Measure X ↦ addOneDiff F p.1 p.2 :=
  (hF.comp Measure.measurable_add_dirac).sub (hF.comp measurable_snd)

/-- The compensated **Kabanov–Skorokhod Poisson divergence**
`δ(u)(μ) := ∫ x, u (x, μ) ∂μ - ∫ x, u (x, μ + δ_x) ∂Λ` relative to intensity `Λ`. -/
def poissonKabanovInt (Λ : Measure X) (u : X × Measure X → ℝ) (μ : Measure X) : ℝ :=
  (∫ x, u (x, μ) ∂μ) - ∫ x, u (x, μ + Measure.dirac x) ∂Λ

/-- Pointwise evaluation of the compensated Kabanov–Skorokhod divergence `poissonKabanovInt`. -/
@[simp, grind =] theorem poissonKabanovInt_apply (Λ : Measure X) (u : X × Measure X → ℝ)
    (μ : Measure X) :
    poissonKabanovInt Λ u μ = (∫ x, u (x, μ) ∂μ) - ∫ x, u (x, μ + Measure.dirac x) ∂Λ := (rfl)

end AddOneDifference
end MeasureTheory

namespace TauCeti.Probability

/-! ### Signed Bochner Mecke Identity and Mecke–Kabanov Integration by Parts -/

section KabanovMecke

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private lemma aemeasurable_lintegral_mecke_lhs [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {u : X × Measure X → ℝ≥0∞} (hu : Measurable u) :
    AEMeasurable (fun ω ↦ ∫⁻ x, u (x, N ω) ∂N ω) P := by
  let B := disjointed (spanningSets Λ)
  have hB : ∀ n, MeasurableSet (B n) := MeasurableSet.disjointed (measurableSet_spanningSets Λ)
  let Ψ : Measure X → ℝ≥0∞ := fun ν ↦ ∑' n, {p : Unit × Measure X | p.2 (B n) < ∞}.indicator
    (fun p ↦ ∫⁻ x in B n, u (x, p.2) ∂p.2) ((), ν)
  have hΨ : Measurable Ψ := Measurable.tsum fun n ↦
    (Measure.measurable_indicator_lt_top_setLIntegral_param (α := Unit) (hB n)
      (hu.comp measurable_snd)).comp ((measurable_const (a := ())).prodMk measurable_id)
  have hae : ∀ᵐ ω ∂P, ∀ n, N ω (B n) < ∞ := ae_all_iff.mpr fun n ↦ hp.ae_lt_top (hB n)
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))
  refine (hΨ.comp hp.measurable).aemeasurable.congr (hae.mono fun ω hω ↦ ?_)
  dsimp only [Ψ, Function.comp_apply]
  have hind (n : ℕ) : {p : Unit × Measure X | p.2 (B n) < ∞}.indicator
      (fun p ↦ ∫⁻ x in B n, u (x, p.2) ∂p.2) ((), N ω) = ∫⁻ x in B n, u (x, N ω) ∂N ω :=
    indicator_of_mem (hω n) _
  simp_rw [hind]
  rw [← lintegral_sum_measure, ← Measure.restrict_iUnion (disjoint_disjointed _) hB,
    iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

/-- **Signed Bochner Slivnyak–Mecke identity.** For a Poisson random measure `N` with sigma-finite
intensity `Λ` and jointly measurable `u : X × Measure X → ℝ` with `(x, ω) ↦ u (x, N ω + δ_x)`
integrable on `Λ.prod P`, `u (·, N ω)` is a.s. `N ω`-integrable, `ω ↦ ∫ x, u (x, N ω) ∂N ω` is
`P`-integrable, and its expectation equals `∫ x, ∫ ω, u (x, N ω + δ_x) ∂P ∂Λ`. -/
theorem IsPoissonRandomMeasure.integral_mecke [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {u : X × Measure X → ℝ} (hu : Measurable u)
    (hint : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
    (∀ᵐ ω ∂P, Integrable (fun x ↦ u (x, N ω)) (N ω)) ∧
      Integrable (fun ω ↦ ∫ x, u (x, N ω) ∂N ω) P ∧
      ∫ ω, ∫ x, u (x, N ω) ∂N ω ∂P = ∫ x, ∫ ω, u (x, N ω + Measure.dirac x) ∂P ∂Λ := by
  let := hp.isProbabilityMeasure
  have hpart {v : X × Measure X → ℝ} (hv : Measurable v) (hv0 : ∀ q, 0 ≤ v q)
      (hvi : Integrable (fun p : X × Ω ↦ v (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
      (∀ᵐ ω ∂P, Integrable (fun x ↦ v (x, N ω)) (N ω)) ∧
        Integrable (fun ω ↦ ∫ x, v (x, N ω) ∂N ω) P ∧
        ∫ ω, ∫ x, v (x, N ω) ∂N ω ∂P = ∫ x, ∫ ω, v (x, N ω + Measure.dirac x) ∂P ∂Λ := by
    have hmecke := hp.lintegral_mecke hv.ennreal_ofReal
    have hen (q : X × Measure X) : ENNReal.ofReal (v q) = ‖v q‖ₑ := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hv0 q)]
    have hprod_eq : (∫⁻ x, ∫⁻ ω, ENNReal.ofReal (v (x, N ω + Measure.dirac x)) ∂P ∂Λ) =
        ∫⁻ p, ENNReal.ofReal (v (p.1, N p.2 + Measure.dirac p.1)) ∂(Λ.prod P) :=
      (lintegral_prod _ (hv.ennreal_ofReal.comp (measurable_fst.prodMk
        ((hp.measurable.comp measurable_snd).add
          (Measure.measurable_dirac.comp measurable_fst)))).aemeasurable).symm
    have hlhs_lt : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (v (x, N ω)) ∂N ω ∂P < ∞ :=
      hmecke.trans_lt (hprod_eq ▸ by simpa only [hasFiniteIntegral_def, hen] using hvi.2)
    have hL_aem := aemeasurable_lintegral_mecke_lhs hp hv.ennreal_ofReal
    have hL_fin := ae_lt_top' hL_aem hlhs_lt.ne
    have h_toReal : (fun ω ↦ ∫ x, v (x, N ω) ∂N ω) =ᵐ[P]
        fun ω ↦ (∫⁻ x, ENNReal.ofReal (v (x, N ω)) ∂N ω).toReal :=
      ae_of_all _ fun ω ↦ integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hv0 _)
        (hv.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    refine ⟨hL_fin.mono fun ω hω ↦
      ⟨(hv.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      by simpa only [hasFiniteIntegral_def, hen] using hω⟩,
      (integrable_toReal_of_lintegral_ne_top hL_aem hlhs_lt.ne).congr h_toReal.symm, ?_⟩
    rw [integral_congr_ae h_toReal, integral_toReal hL_aem hL_fin, hmecke, hprod_eq,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hv0 _) hvi.1, integral_prod _ hvi]
  let uPos : X × Measure X → ℝ := fun q ↦ max (u q) 0
  let uNeg : X × Measure X → ℝ := fun q ↦ max (-u q) 0
  have hiP : Integrable (fun p : X × Ω ↦ uPos (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    hint.pos_part
  have hiN : Integrable (fun p : X × Ω ↦ uNeg (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    hint.neg_part
  obtain ⟨haeP, hintP, heqP⟩ :=
    hpart (v := uPos) (hu.max measurable_const) (fun _ ↦ le_max_right _ _) hiP
  obtain ⟨haeN, hintN, heqN⟩ :=
    hpart (v := uNeg) ((measurable_neg.comp hu).max measurable_const) (fun _ ↦ le_max_right _ _) hiN
  have hdecomp (q : X × Measure X) : uPos q - uNeg q = u q := max_zero_sub_max_neg_zero_eq_self _
  have hae_sub : (fun ω ↦ ∫ x, u (x, N ω) ∂N ω) =ᵐ[P]
      fun ω ↦ (∫ x, uPos (x, N ω) ∂N ω) - ∫ x, uNeg (x, N ω) ∂N ω :=
    haeP.mp (haeN.mono fun ω h2 h1 ↦ by
      dsimp only; rw [← integral_sub h1 h2]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ (hdecomp _).symm))
  refine ⟨haeP.mp (haeN.mono fun ω h2 h1 ↦ (h1.sub h2).congr (ae_of_all _ fun _ ↦ hdecomp _)),
    (hintP.sub hintN).congr hae_sub.symm, ?_⟩
  rw [integral_congr_ae hae_sub, integral_sub hintP hintN, heqP, heqN,
    ← integral_prod _ hiP, ← integral_prod _ hiN, ← integral_sub hiP hiN, ← integral_prod _ hint]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ hdecomp _)

/-- Under `(Λ.prod P)`-integrability of `(x, ω) ↦ u (x, N ω + δ_x)`, the compensated
Kabanov–Skorokhod integral `ω ↦ poissonKabanovInt Λ u (N ω)` is `P`-integrable. -/
theorem IsPoissonRandomMeasure.integrable_poissonKabanovInt [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {u : X × Measure X → ℝ} (hu : Measurable u)
    (hint : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
    Integrable (fun ω ↦ poissonKabanovInt Λ u (N ω)) P := by
  let := hp.isProbabilityMeasure; exact (hp.integral_mecke hu hint).2.1.sub hint.integral_prod_right

/-- The compensated Kabanov–Skorokhod integral `poissonKabanovInt Λ u (N ω)` has zero mean. -/
theorem IsPoissonRandomMeasure.integral_poissonKabanovInt_eq_zero [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {u : X × Measure X → ℝ} (hu : Measurable u)
    (hint : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
    ∫ ω, poissonKabanovInt Λ u (N ω) ∂P = 0 := by
  let := hp.isProbabilityMeasure; have hm := hp.integral_mecke hu hint
  simp_rw [poissonKabanovInt_apply]
  rw [integral_sub hm.2.1 hint.integral_prod_right, hm.2.2,
    ← integral_prod _ hint, integral_prod_symm _ hint, sub_self]

/-- **Mecke–Kabanov integration-by-parts duality.** Under product integrability of `u`,
`F(N + δ_x) * u(x, N + δ_x)`, and `F(N) * u(x, N + δ_x)` on `Λ.prod P`:
`∫ ω, F (N ω) * poissonKabanovInt Λ u (N ω) ∂P =
  ∫ x, ∫ ω, addOneDiff F x (N ω) * u (x, N ω + δ_x) ∂P ∂Λ`. -/
theorem IsPoissonRandomMeasure.integral_mul_poissonKabanovInt [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    {u : X × Measure X → ℝ} (hu : Measurable u)
    (hu_int : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hFu_add : Integrable (fun p : X × Ω ↦
      F (N p.2 + Measure.dirac p.1) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hFu : Integrable (fun p : X × Ω ↦
      F (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
    Integrable (fun ω ↦ F (N ω) * poissonKabanovInt Λ u (N ω)) P ∧
      ∫ ω, F (N ω) * poissonKabanovInt Λ u (N ω) ∂P =
        ∫ x, ∫ ω, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂P ∂Λ := by
  let := hp.isProbabilityMeasure
  have hm_Fu := hp.integral_mecke (u := fun q ↦ F q.2 * u q) ((hF.comp measurable_snd).mul hu)
    hFu_add
  obtain ⟨hae_u, _, _⟩ := hp.integral_mecke hu hu_int
  have hae_term1 : (fun ω ↦ F (N ω) * ∫ x, u (x, N ω) ∂N ω) =ᵐ[P]
      fun ω ↦ ∫ x, F (N ω) * u (x, N ω) ∂N ω :=
    hae_u.mono fun ω _ ↦ (integral_const_mul (F (N ω)) _).symm
  have hae_term2 : (fun ω ↦ F (N ω) * ∫ x, u (x, N ω + Measure.dirac x) ∂Λ) =ᵐ[P]
      fun ω ↦ ∫ x, F (N ω) * u (x, N ω + Measure.dirac x) ∂Λ :=
    ae_of_all _ fun ω ↦ (integral_const_mul (F (N ω)) _).symm
  have hint_term1 := hm_Fu.2.1.congr hae_term1.symm
  have hint_term2 := hFu.integral_prod_right.congr hae_term2.symm
  have hprod_eq (ω : Ω) : F (N ω) * poissonKabanovInt Λ u (N ω) =
      F (N ω) * (∫ x, u (x, N ω) ∂N ω) - F (N ω) * ∫ x, u (x, N ω + Measure.dirac x) ∂Λ := by
    simp only [poissonKabanovInt_apply]; ring
  refine ⟨(hint_term1.sub hint_term2).congr (ae_of_all _ fun ω ↦ (hprod_eq ω).symm), ?_⟩
  have hdiff_int : Integrable (fun p : X × Ω ↦
      addOneDiff F p.1 (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    (hFu_add.sub hFu).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, addOneDiff_apply]; ring)
  rw [integral_congr_ae (ae_of_all _ hprod_eq), integral_sub hint_term1 hint_term2,
    integral_congr_ae hae_term1, hm_Fu.2.2, integral_congr_ae hae_term2,
    ← integral_prod_symm _ hFu, ← integral_prod _ hFu_add, ← integral_sub hFu_add hFu,
    ← integral_prod _ hdiff_int]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [addOneDiff_apply]; ring)

end KabanovMecke

end TauCeti.Probability
