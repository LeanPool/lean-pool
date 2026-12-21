/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Interp
import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# One exchange step in Dauvergne–Zhang's proof of Proposition 3.8

For a measurable `A` and a test function `φ` (bounded by `1`, `L`-Lipschitz),
`interpMean a P μ A φ y u = E[1_A(R) φ(M_u)]` under the independent coupling (23). Given any
coupling `γ` of `R, L, M` reproducing the laws of `(R, M_s)` and `(R, M_t)` and the tail bound of
Lemma 3.10, `|interpMean s - interpMean t| ≤ L τ P_γ[M_s ≠ M_t] + 2k C e^{-cM}` where
`τ = M (1 - log(t - s))² (t - s)^{1/3}` (`abs_interpMean_sub_le`).
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport PathLaws.DL.Draft

/-- `E[1_A(R) φ(M_u)]` under the independent coupling of DZ (23). -/
@[expose] noncomputable def interpMean {k : ℕ} (a : Fin k → ℝ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (μ : FieldLaw)
    (A : Set (Fin k → C(ℝ, ℝ))) (φ : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) (u : ℝ) : ℝ :=
  ∫ ω, A.indicator 1 ω.1 * φ (interpVec y u ω) ∂(tripleLaw a P μ)

/-- The pointwise exchange bound. -/
theorem abs_indicator_mul_sub_le {X : Type*} {k : ℕ} (A : Set X) {φ : (Fin k → ℝ) → ℝ}
    (hφ1 : ∀ m, |φ m| ≤ 1) {L : ℝ} (hL : 0 ≤ L) (hφL : ∀ m m', |φ m - φ m'| ≤ L * dist m m')
    {τ : ℝ} (hτ : 0 ≤ τ) (x : X) (v w : Fin k → ℝ) :
    |A.indicator 1 x * φ v - A.indicator 1 x * φ w| ≤
      (if v ≠ w then L * τ else 0) + (if ∃ i, τ < |v i - w i| then 2 else 0) := by
  have hind : |A.indicator (1 : X → ℝ) x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [hx]
  have hLτ : 0 ≤ L * τ := mul_nonneg hL hτ
  have hfac : |A.indicator 1 x * φ v - A.indicator 1 x * φ w| ≤ |φ v - φ w| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hind
  by_cases hvw : v = w
  · subst hvw
    simp only [sub_self, abs_zero, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    split_ifs <;> norm_num
  by_cases hbig : ∃ i, τ < |v i - w i|
  · simp only [hvw, hbig, ne_eq, not_false_eq_true, ↓reduceIte]
    have h2 : |φ v - φ w| ≤ 2 := (abs_sub _ _).trans (by linarith [hφ1 v, hφ1 w])
    linarith
  · simp only [hvw, hbig, ne_eq, not_false_eq_true, ↓reduceIte, add_zero]
    push Not at hbig
    have hd : dist v w ≤ τ := (dist_pi_le_iff hτ).mpr fun i => by
      rw [Real.dist_eq]; exact hbig i
    linarith [hφL v w, mul_le_mul_of_nonneg_left hd hL]

/-- The integrated exchange bound under an arbitrary probability measure. -/
theorem abs_integral_indicator_mul_sub_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (γ : Measure Ω) [IsProbabilityMeasure γ] {k : ℕ} {A : Set X} (hA : MeasurableSet A)
    {φ : (Fin k → ℝ) → ℝ} (hφm : Measurable φ) (hφ1 : ∀ m, |φ m| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hφL : ∀ m m', |φ m - φ m'| ≤ L * dist m m') {τ : ℝ} (hτ : 0 ≤ τ) {R : Ω → X}
    (hR : Measurable R) {V W : Ω → Fin k → ℝ} (hV : Measurable V) (hW : Measurable W) :
    |∫ ω, A.indicator 1 (R ω) * φ (V ω) ∂γ - ∫ ω, A.indicator 1 (R ω) * φ (W ω) ∂γ| ≤
      L * τ * γ.real {ω | V ω ≠ W ω} + 2 * ∑ i, γ.real {ω | τ < |V ω i - W ω i|} := by
  have hRi : Measurable fun ω => A.indicator (1 : X → ℝ) (R ω) :=
    (measurable_one.indicator hA).comp hR
  have hint : ∀ Z : Ω → Fin k → ℝ, Measurable Z →
      Integrable (fun ω => A.indicator 1 (R ω) * φ (Z ω)) γ := fun Z hZ =>
    Integrable.of_bound (hRi.mul (hφm.comp hZ)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        have h1 : |A.indicator (1 : X → ℝ) (R ω)| ≤ 1 := by
          by_cases hx : R ω ∈ A <;> simp [hx]
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hφ1 (Z ω), abs_nonneg (A.indicator (1 : X → ℝ) (R ω)), abs_nonneg (φ (Z ω))])
  have hS1 : MeasurableSet {ω | V ω ≠ W ω} := (measurableSet_eq_fun hV hW).compl
  have hS2i : ∀ i, MeasurableSet {ω | τ < |V ω i - W ω i|} := fun i =>
    measurableSet_lt measurable_const
      ((((measurable_pi_apply i).comp hV).sub ((measurable_pi_apply i).comp hW)).abs)
  have hS2eq : {ω | ∃ i, τ < |V ω i - W ω i|} = ⋃ i, {ω | τ < |V ω i - W ω i|} := by
    ext ω; simp
  have hS2 : MeasurableSet {ω | ∃ i, τ < |V ω i - W ω i|} := by
    rw [hS2eq]; exact MeasurableSet.iUnion hS2i
  rw [← integral_sub (hint V hV) (hint W hW)]
  calc _ ≤ ∫ ω, |A.indicator 1 (R ω) * φ (V ω) - A.indicator 1 (R ω) * φ (W ω)| ∂γ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, ({ω | V ω ≠ W ω}.indicator (fun _ => L * τ) ω +
          {ω | ∃ i, τ < |V ω i - W ω i|}.indicator (fun _ => (2 : ℝ)) ω) ∂γ := by
        refine integral_mono ((hint V hV).sub (hint W hW)).abs
          (((integrable_const _).indicator hS1).add ((integrable_const _).indicator hS2))
          fun ω => ?_
        have := abs_indicator_mul_sub_le A hφ1 hL hφL hτ (R ω) (V ω) (W ω)
        simp only [indicator_apply, mem_ofPred_eq]
        exact this
    _ = L * τ * γ.real {ω | V ω ≠ W ω} + 2 * γ.real {ω | ∃ i, τ < |V ω i - W ω i|} := by
        rw [integral_add ((integrable_const _).indicator hS1) ((integrable_const _).indicator hS2),
          integral_indicator_const _ hS1, integral_indicator_const _ hS2, smul_eq_mul,
          smul_eq_mul, mul_comm, mul_comm (γ.real _)]
    _ ≤ _ := by
        gcongr
        rw [hS2eq]
        exact measureReal_iUnion_fintype_le _

/-- Integrals of a function of `Ψ` only depend on the law of `Ψ`. -/
theorem integral_comp_eq_of_map_eq {Ω Ω' Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Z] {γ : Measure Ω} {ρ : Measure Ω'} {Ψ : Ω → Z} {Ψ' : Ω' → Z}
    (hΨ : Measurable Ψ) (hΨ' : Measurable Ψ') (h : γ.map Ψ = ρ.map Ψ') {g : Z → ℝ}
    (hg : Measurable g) : ∫ ω, g (Ψ ω) ∂γ = ∫ ω, g (Ψ' ω) ∂ρ := by
  rw [← integral_map hΨ.aemeasurable hg.aestronglyMeasurable, h,
    integral_map hΨ'.aemeasurable hg.aestronglyMeasurable]

/-- **One exchange step** (DZ, proof of Proposition 3.8). -/
theorem abs_interpMean_sub_le {k : ℕ} {a : Fin k → ℝ}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} {μ : FieldLaw} {y : Fin k → ℝ}
    {A : Set (Fin k → C(ℝ, ℝ))} (hA : MeasurableSet A) {φ : (Fin k → ℝ) → ℝ}
    (hφm : Measurable φ) (hφ1 : ∀ m, |φ m| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hφL : ∀ m m', |φ m - φ m'| ≤ L * dist m m') {Ct c : ℝ}
    (hT : ∀ γ : Measure ((Fin k → C(ℝ, ℝ)) × Field × Field), IsProbabilityMeasure γ →
      γ.map Prod.fst = horizonLaw a → γ.map (fun ω => ω.2.1) = (dovFieldLaw P : Measure Field) →
      γ.map (fun ω => ω.2.2) = (μ : Measure Field) →
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∀ (i : Fin k) (M : ℝ), 0 < M →
        γ.real {ω | M * (1 - Real.log (t - s)) ^ 2 * (t - s) ^ ((1 : ℝ) / 3) <
          |interpVec y s ω i - interpVec y t ω i|} ≤ Ct * Real.exp (-(c * M)))
    (γ : Measure ((Fin k → C(ℝ, ℝ)) × Field × Field)) [IsProbabilityMeasure γ]
    (h1 : γ.map Prod.fst = horizonLaw a)
    (h2 : γ.map (fun ω => ω.2.1) = (dovFieldLaw P : Measure Field))
    (h3 : γ.map (fun ω => ω.2.2) = (μ : Measure Field)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ 1)
    (hγs : γ.map (fun ω => (ω.1, interpVec y s ω)) =
      (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y s ω)))
    (hγt : γ.map (fun ω => (ω.1, interpVec y t ω)) =
      (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y t ω))) {M : ℝ} (hM : 0 < M) :
    |interpMean a P μ A φ y s - interpMean a P μ A φ y t| ≤
      L * (M * (1 - Real.log (t - s)) ^ 2 * (t - s) ^ ((1 : ℝ) / 3)) *
          γ.real {ω | interpVec y s ω ≠ interpVec y t ω} +
        2 * (k * (Ct * Real.exp (-(c * M)))) := by
  have hg : Measurable fun p : (Fin k → C(ℝ, ℝ)) × (Fin k → ℝ) => A.indicator 1 p.1 * φ p.2 :=
    ((measurable_one.indicator hA).comp measurable_fst).mul (hφm.comp measurable_snd)
  have hΨ : ∀ u, Measurable fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, interpVec y u ω) :=
    fun u => measurable_fst.prodMk (measurable_interpVec y u)
  have es : interpMean a P μ A φ y s = ∫ ω, A.indicator 1 ω.1 * φ (interpVec y s ω) ∂γ :=
    (integral_comp_eq_of_map_eq (hΨ s) (hΨ s) hγs hg).symm
  have et : interpMean a P μ A φ y t = ∫ ω, A.indicator 1 ω.1 * φ (interpVec y t ω) ∂γ :=
    (integral_comp_eq_of_map_eq (hΨ t) (hΨ t) hγt hg).symm
  have hτ : 0 ≤ M * (1 - Real.log (t - s)) ^ 2 * (t - s) ^ ((1 : ℝ) / 3) :=
    mul_nonneg (mul_nonneg hM.le (sq_nonneg _)) (Real.rpow_nonneg (by linarith) _)
  rw [es, et]
  refine (abs_integral_indicator_mul_sub_le γ hA hφm hφ1 hL hφL hτ measurable_fst
    (measurable_interpVec y s) (measurable_interpVec y t)).trans ?_
  gcongr
  calc ∑ i, γ.real _ ≤ ∑ _i : Fin k, Ct * Real.exp (-(c * M)) :=
        Finset.sum_le_sum fun i _ => hT γ inferInstance h1 h2 h3 s t hs hst ht i M hM
    _ = _ := by simp

end KPZIdentification.DZ

end
