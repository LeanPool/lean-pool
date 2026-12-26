/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.ShrinkingPyjamas.FejerTrapezoid
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Algebra.Order.Field

/-! # Planar averages of real-coefficient exponential expansions -/

@[expose] public section

namespace Li2611

/-- Square planar average `M_T(F) = (2T)^{-2} ∫_{-T}^T ∫_{-T}^T F(x + i y) dx dy`
(`PROOF.md`, Section 3). -/
noncomputable def planarAvg (T : ℝ) (F : ℂ → ℝ) : ℝ :=
  (1 / (2 * T)) * ∫ y in (-T)..T, (1 / (2 * T)) * ∫ x in (-T)..T, F ((x : ℂ) + (y : ℂ) * Complex.I)

/-- 1D symmetric cosine average `(2T)^{-1} ∫_{-T}^T cos(2π u x) dx` (`PROOF.md`, Lemma 5). -/
noncomputable def sincAvg (T u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.sin (2 * Real.pi * u * T) / (2 * Real.pi * u * T)

lemma integral_cos_symm {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (1 / (2 * T)) * (∫ x in (-T)..T, Real.cos (2 * Real.pi * u * x)) = sincAvg T u := by
  unfold sincAvg
  split_ifs with hu
  · subst hu
    simp only [mul_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    have hsub : T - -T = 2 * T := by ring
    rw [hsub]
    field_simp [ne_of_gt hT]
  · let ω : ℝ := 2 * Real.pi * u
    have hω_ne : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu
    let F : ℝ → ℝ := fun x ↦ Real.sin (ω * x) / ω
    have hdF : ∀ x ∈ Set.uIcc (-T) T, HasDerivAt F (Real.cos (ω * x)) x := by
      intro x _
      exact hasDerivAt_sin_mul_div ω x hω_ne
    change (1 / (2 * T)) * (∫ x in (-T)..T, Real.cos (ω * x)) = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    dsimp [F, ω]
    have hneg : 2 * Real.pi * u * (-T) = -(2 * Real.pi * u * T) := by ring
    rw [hneg, Real.sin_neg]
    field_simp [ne_of_gt hT, Real.pi_ne_zero, hu]
    ring

lemma integral_sin_symm (T u : ℝ) :
    ∫ x in (-T)..T, Real.sin (2 * Real.pi * u * x) = 0 := by
  let f : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * u * x)
  have hodd : ∀ x : ℝ, f (-x) = -f x := by
    intro x
    dsimp [f]
    have harg : 2 * Real.pi * u * (-x) = -(2 * Real.pi * u * x) := by ring
    rw [harg, Real.sin_neg]
  have hc := intervalIntegral.integral_comp_neg f (a := -T) (b := T)
  simp only [neg_neg] at hc
  have hlhs : ∫ x in (-T)..T, f (-x) = -∫ x in (-T)..T, f x := by
    have hcongr : ∫ x in (-T)..T, f (-x) = ∫ x in (-T)..T, -f x :=
      intervalIntegral.integral_congr (fun x _ ↦ hodd x)
    rw [hcongr, intervalIntegral.integral_neg]
  change ∫ x in (-T)..T, f x = 0
  linarith

lemma abs_sincAvg_le_one {T : ℝ} (hT : 0 < T) (u : ℝ) : |sincAvg T u| ≤ 1 := by
  unfold sincAvg
  split_ifs with hu
  · simp
  · have hden_ne : 2 * Real.pi * u * T ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu) (ne_of_gt hT)
    have habs_pos : 0 < |2 * Real.pi * u * T| := abs_pos.mpr hden_ne
    rw [abs_div]
    exact (div_le_one habs_pos).mpr Real.abs_sin_le_abs

lemma abs_sincAvg_le_inv {T : ℝ} (hT : 0 < T) {u : ℝ} (hu : u ≠ 0) :
    |sincAvg T u| ≤ (1 / (2 * Real.pi * |u|)) * T⁻¹ := by
  unfold sincAvg
  simp only [hu, ↓reduceIte, abs_div]
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hden_eq : |2 * Real.pi * u * T| = 2 * Real.pi * |u| * T := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, abs_of_pos hT]
  rw [hden_eq]
  calc
    |Real.sin (2 * Real.pi * u * T)| / (2 * Real.pi * |u| * T)
      ≤ 1 / (2 * Real.pi * |u| * T) :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ = (1 / (2 * Real.pi * |u|)) * T⁻¹ := by
        field_simp [Real.pi_ne_zero, ne_of_gt hu_pos, ne_of_gt hT]

lemma tendsto_sincAvg_mul (ω : ℂ) :
    Filter.Tendsto (fun T : ℝ ↦ sincAvg T ω.re * sincAvg T ω.im)
      Filter.atTop (nhds (if ω = 0 then 1 else 0)) := by
  split_ifs with hω
  · subst hω
    have heq : (fun T : ℝ ↦ sincAvg T (0 : ℂ).re * sincAvg T (0 : ℂ).im) = fun _ ↦ (1 : ℝ) := by
      funext T
      simp [sincAvg]
    rw [heq]
    exact tendsto_const_nhds
  · have hre_or_im : ω.re ≠ 0 ∨ ω.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hω (Complex.ext h.1 h.2)
    rcases hre_or_im with hre | him
    · refine squeeze_zero_norm'
        (a := fun T : ℝ ↦ (1 / (2 * Real.pi * |ω.re|)) * T⁻¹) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT1
        have hT0 : 0 < T := by linarith
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |sincAvg T ω.re| * |sincAvg T ω.im|
            ≤ |sincAvg T ω.re| * 1 :=
              mul_le_mul_of_nonneg_left (abs_sincAvg_le_one hT0 ω.im) (abs_nonneg _)
          _ = |sincAvg T ω.re| := mul_one _
          _ ≤ (1 / (2 * Real.pi * |ω.re|)) * T⁻¹ := abs_sincAvg_le_inv hT0 hre
      · have ht :=
          (tendsto_const_nhds (x := (1 / (2 * Real.pi * |ω.re|) : ℝ))).mul
            (tendsto_inv_atTop_zero (𝕜 := ℝ))
        simpa using ht
    · refine squeeze_zero_norm'
        (a := fun T : ℝ ↦ (1 / (2 * Real.pi * |ω.im|)) * T⁻¹) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT1
        have hT0 : 0 < T := by linarith
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |sincAvg T ω.re| * |sincAvg T ω.im|
            ≤ 1 * |sincAvg T ω.im| :=
              mul_le_mul_of_nonneg_right (abs_sincAvg_le_one hT0 ω.re) (abs_nonneg _)
          _ = |sincAvg T ω.im| := one_mul _
          _ ≤ (1 / (2 * Real.pi * |ω.im|)) * T⁻¹ := abs_sincAvg_le_inv hT0 him
      · have ht :=
          (tendsto_const_nhds (x := (1 / (2 * Real.pi * |ω.im|) : ℝ))).mul
            (tendsto_inv_atTop_zero (𝕜 := ℝ))
        simpa using ht

/-- Finite complex exponential representation with real coefficients of a real-valued
function `P : ℂ → ℝ` (`PROOF.md`, Lemma 5). The represented functions are finite cosine sums. -/
structure TrigRep (P : ℂ → ℝ) where
  /-- Index type of the frequency terms, allowing repeated frequencies. -/
  idx : Type
  /-- Finiteness of the index type. -/
  fintypeIdx : Fintype idx
  /-- Real coefficient attached to each term. -/
  a : idx → ℝ
  /-- Complex frequency for each term. -/
  ω : idx → ℂ
  /-- The finite exponential expansion represents the function pointwise. -/
  eval_eq : ∀ z : ℂ, (P z : ℂ) =
    @Finset.sum idx ℂ _ (@Finset.univ idx fintypeIdx) (fun α ↦
      (a α : ℂ) * Complex.exp (((2 * Real.pi * (ω α * z).re : ℝ) : ℂ) * Complex.I))

attribute [instance] TrigRep.fintypeIdx

/-- Zero-frequency coefficient sum `𝓜(P) = ∑_{ω(α) = 0} a(α)` (`PROOF.md`, Lemma 5). -/
noncomputable def TrigRep.mean {P : ℂ → ℝ} (R : TrigRep P) : ℝ :=
  ∑ α : R.idx, if R.ω α = 0 then R.a α else 0

/-- `ℓ¹` Fourier norm `∑_α |a(α)|` (`PROOF.md`, Step 2). -/
noncomputable def TrigRep.l1Norm {P : ℂ → ℝ} (R : TrigRep P) : ℝ :=
  ∑ α : R.idx, |R.a α|

lemma TrigRep.eval_cos {P : ℂ → ℝ} (R : TrigRep P) (z : ℂ) :
    P z = ∑ α : R.idx, R.a α * Real.cos (2 * Real.pi * (R.ω α * z).re) := by
  have h := congr_arg Complex.re (R.eval_eq z)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

lemma TrigRep.inner_integral {P : ℂ → ℝ} (R : TrigRep P) {T : ℝ} (hT : 0 < T) (y : ℝ) :
    (1 / (2 * T)) * (∫ x in (-T)..T, P ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ∑ α : R.idx,
        R.a α * sincAvg T (R.ω α).re * Real.cos (2 * Real.pi * (R.ω α).im * y) := by
  have hexp : (fun x : ℝ ↦ P ((x : ℂ) + (y : ℂ) * Complex.I)) =
      fun x : ℝ ↦ ∑ α : R.idx,
        R.a α * Real.cos (2 * Real.pi * (R.ω α * ((x : ℂ) + (y : ℂ) * Complex.I)).re) := by
    funext x
    exact R.eval_cos _
  rw [hexp, intervalIntegral.integral_finsetSum
    (f := fun (α : R.idx) (x : ℝ) ↦
      R.a α * Real.cos (2 * Real.pi * (R.ω α * ((x : ℂ) + (y : ℂ) * Complex.I)).re))
    (fun α _ ↦ by
      have hc : Continuous (fun x : ℝ ↦
          R.a α * Real.cos (2 * Real.pi * (R.ω α * ((x : ℂ) + (y : ℂ) * Complex.I)).re)) :=
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
          (Complex.continuous_re.comp (continuous_const.mul
            (Complex.continuous_ofReal.add continuous_const)))))
      exact hc.intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  have htrig : (fun x : ℝ ↦
      R.a α * Real.cos (2 * Real.pi * (R.ω α * ((x : ℂ) + (y : ℂ) * Complex.I)).re)) =
      fun x : ℝ ↦
        (R.a α * Real.cos (2 * Real.pi * (R.ω α).im * y)) *
          Real.cos (2 * Real.pi * (R.ω α).re * x) +
        (R.a α * Real.sin (2 * Real.pi * (R.ω α).im * y)) *
          Real.sin (2 * Real.pi * (R.ω α).re * x) := by
    funext x
    have hre : (R.ω α * ((x : ℂ) + (y : ℂ) * Complex.I)).re =
        (R.ω α).re * x - (R.ω α).im * y := by
      simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
    have harg : 2 * Real.pi * ((R.ω α).re * x - (R.ω α).im * y) =
        2 * Real.pi * (R.ω α).re * x - 2 * Real.pi * (R.ω α).im * y := by ring
    rw [harg, Real.cos_sub]
    ring
  rw [htrig]
  have hint_c : IntervalIntegrable
      (fun x : ℝ ↦ (R.a α * Real.cos (2 * Real.pi * (R.ω α).im * y)) *
        Real.cos (2 * Real.pi * (R.ω α).re * x))
      MeasureTheory.volume (-T) T :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint_s : IntervalIntegrable
      (fun x : ℝ ↦ (R.a α * Real.sin (2 * Real.pi * (R.ω α).im * y)) *
        Real.sin (2 * Real.pi * (R.ω α).re * x))
      MeasureTheory.volume (-T) T :=
    (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint_c hint_s,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_symm, mul_zero, add_zero]
  have hc_eq := integral_cos_symm hT (R.ω α).re
  calc
    1 / (2 * T) *
        (R.a α * Real.cos (2 * Real.pi * (R.ω α).im * y) *
          ∫ x in (-T)..T, Real.cos (2 * Real.pi * (R.ω α).re * x))
      = R.a α * Real.cos (2 * Real.pi * (R.ω α).im * y) *
          (1 / (2 * T) * ∫ x in (-T)..T, Real.cos (2 * Real.pi * (R.ω α).re * x)) := by ring
    _ = R.a α * Real.cos (2 * Real.pi * (R.ω α).im * y) * sincAvg T (R.ω α).re := by rw [hc_eq]
    _ = R.a α * sincAvg T (R.ω α).re * Real.cos (2 * Real.pi * (R.ω α).im * y) := by ring

lemma TrigRep.planarAvg_eq {P : ℂ → ℝ} (R : TrigRep P) {T : ℝ} (hT : 0 < T) :
    planarAvg T P = ∑ α : R.idx, R.a α * (sincAvg T (R.ω α).re * sincAvg T (R.ω α).im) := by
  unfold planarAvg
  have hinner : (fun y : ℝ ↦
      (1 / (2 * T)) * ∫ x in (-T)..T, P ((x : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ ↦ ∑ α : R.idx,
        (R.a α * sincAvg T (R.ω α).re) * Real.cos (2 * Real.pi * (R.ω α).im * y) := by
    funext y
    exact R.inner_integral hT y
  rw [hinner, intervalIntegral.integral_finsetSum
    (f := fun (α : R.idx) (y : ℝ) ↦
      (R.a α * sincAvg T (R.ω α).re) * Real.cos (2 * Real.pi * (R.ω α).im * y))
    (fun α _ ↦ (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  rw [intervalIntegral.integral_const_mul]
  have hc_eq := integral_cos_symm hT (R.ω α).im
  calc
    1 / (2 * T) *
        (R.a α * sincAvg T (R.ω α).re *
          ∫ y in (-T)..T, Real.cos (2 * Real.pi * (R.ω α).im * y))
      = R.a α * sincAvg T (R.ω α).re *
          (1 / (2 * T) * ∫ y in (-T)..T, Real.cos (2 * Real.pi * (R.ω α).im * y)) := by ring
    _ = R.a α * sincAvg T (R.ω α).re * sincAvg T (R.ω α).im := by rw [hc_eq]
    _ = R.a α * (sincAvg T (R.ω α).re * sincAvg T (R.ω α).im) := by ring

lemma TrigRep.tendsto_planarAvg {P : ℂ → ℝ} (R : TrigRep P) :
    Filter.Tendsto (fun T : ℝ ↦ planarAvg T P) Filter.atTop (nhds R.mean) := by
  have hsum : Filter.Tendsto
      (fun T : ℝ ↦ ∑ α : R.idx, R.a α * (sincAvg T (R.ω α).re * sincAvg T (R.ω α).im))
      Filter.atTop (nhds R.mean) := by
    have hm_eq : R.mean = ∑ α : R.idx, R.a α * (if R.ω α = 0 then (1 : ℝ) else 0) := by
      unfold TrigRep.mean
      refine Finset.sum_congr rfl (fun α _ ↦ ?_)
      split_ifs <;> ring
    rw [hm_eq]
    exact tendsto_finsetSum Finset.univ (fun α _ ↦
      tendsto_const_nhds.mul (tendsto_sincAvg_mul (R.ω α)))
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT1
  exact (R.planarAvg_eq (by linarith)).symm

lemma TrigRep.nonneg_mean {P : ℂ → ℝ} (R : TrigRep P) (hnn : ∀ z : ℂ, 0 ≤ P z) :
    0 ≤ R.mean := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds R.tendsto_planarAvg ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT1
  have hT0 : 0 < T := by linarith
  unfold planarAvg
  have hinner_nn : ∀ y : ℝ,
      0 ≤ (1 / (2 * T)) * ∫ x in (-T)..T, P ((x : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg (by linarith) (fun x _ ↦ hnn _)
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (by linarith) (fun y _ ↦ hinner_nn y)

/-- Constant trigonometric polynomial `z ↦ c`. -/
noncomputable def TrigRep.const (c : ℝ) : TrigRep (fun _ : ℂ ↦ c) where
  idx := Fin 1
  fintypeIdx := inferInstance
  a _ := c
  ω _ := 0
  eval_eq z := by simp

lemma TrigRep.const_mean (c : ℝ) : (TrigRep.const c).mean = c := by
  unfold TrigRep.mean TrigRep.const
  simp

lemma TrigRep.const_l1Norm (c : ℝ) : (TrigRep.const c).l1Norm = |c| := by
  unfold TrigRep.l1Norm TrigRep.const
  simp

/-- Negation `-P` of a represented trigonometric polynomial. -/
noncomputable def TrigRep.neg {P : ℂ → ℝ} (R : TrigRep P) : TrigRep (fun z : ℂ ↦ -P z) where
  idx := R.idx
  fintypeIdx := R.fintypeIdx
  a α := -R.a α
  ω := R.ω
  eval_eq z := by
    rw [Complex.ofReal_neg, R.eval_eq z, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun α _ ↦ ?_)
    push_cast
    ring

lemma TrigRep.neg_mean {P : ℂ → ℝ} (R : TrigRep P) : R.neg.mean = -R.mean := by
  unfold TrigRep.mean TrigRep.neg
  dsimp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  split_ifs <;> ring

/-- Sum `P₁ + P₂` of two represented trigonometric polynomials. -/
noncomputable def TrigRep.add {P₁ P₂ : ℂ → ℝ} (R₁ : TrigRep P₁) (R₂ : TrigRep P₂) :
    TrigRep (fun z : ℂ ↦ P₁ z + P₂ z) where
  idx := R₁.idx ⊕ R₂.idx
  fintypeIdx := inferInstance
  a := Sum.elim R₁.a R₂.a
  ω := Sum.elim R₁.ω R₂.ω
  eval_eq z := by
    rw [Complex.ofReal_add, R₁.eval_eq z, R₂.eval_eq z]
    symm
    exact Fintype.sum_sum_type _

lemma TrigRep.add_mean {P₁ P₂ : ℂ → ℝ} (R₁ : TrigRep P₁) (R₂ : TrigRep P₂) :
    (R₁.add R₂).mean = R₁.mean + R₂.mean := by
  unfold TrigRep.mean TrigRep.add
  dsimp
  exact Fintype.sum_sum_type _

/-- Difference `P₁ - P₂` of two represented trigonometric polynomials. -/
noncomputable def TrigRep.sub {P₁ P₂ : ℂ → ℝ} (R₁ : TrigRep P₁) (R₂ : TrigRep P₂) :
    TrigRep (fun z : ℂ ↦ P₁ z - P₂ z) where
  idx := (R₁.add R₂.neg).idx
  fintypeIdx := (R₁.add R₂.neg).fintypeIdx
  a := (R₁.add R₂.neg).a
  ω := (R₁.add R₂.neg).ω
  eval_eq z := by
    have h := (R₁.add R₂.neg).eval_eq z
    simpa [sub_eq_add_neg] using h

lemma TrigRep.sub_mean {P₁ P₂ : ℂ → ℝ} (R₁ : TrigRep P₁) (R₂ : TrigRep P₂) :
    (R₁.sub R₂).mean = R₁.mean - R₂.mean := by
  change (R₁.add R₂.neg).mean = R₁.mean - R₂.mean
  rw [TrigRep.add_mean, TrigRep.neg_mean, sub_eq_add_neg]

lemma TrigRep.mean_le_mean {P₁ P₂ : ℂ → ℝ} (R₁ : TrigRep P₁) (R₂ : TrigRep P₂)
    (hle : ∀ z : ℂ, P₁ z ≤ P₂ z) : R₁.mean ≤ R₂.mean := by
  have hnn : 0 ≤ (R₂.sub R₁).mean :=
    (R₂.sub R₁).nonneg_mean (fun z ↦ sub_nonneg.mpr (hle z))
  rw [TrigRep.sub_mean] at hnn
  linarith

lemma TrigRep.mean_le_const {P : ℂ → ℝ} (R : TrigRep P) {B : ℝ}
    (hle : ∀ z : ℂ, P z ≤ B) : R.mean ≤ B := by
  have h := TrigRep.mean_le_mean R (TrigRep.const B) hle
  rwa [TrigRep.const_mean] at h

/-- Sum over a list of represented trigonometric polynomials. -/
noncomputable def TrigRep.listSum {ι : Type} :
    (is : List ι) → (P : ι → ℂ → ℝ) → (∀ i : ι, TrigRep (P i)) →
      TrigRep (fun z : ℂ ↦ (is.map (fun i ↦ P i z)).sum)
  | [], _, _ => TrigRep.const 0
  | i :: tl, P, R => (R i).add (TrigRep.listSum tl P R)

lemma TrigRep.listSum_mean {ι : Type} (is : List ι) (P : ι → ℂ → ℝ)
    (R : ∀ i : ι, TrigRep (P i)) :
    (TrigRep.listSum is P R).mean = (is.map (fun i ↦ (R i).mean)).sum := by
  induction is with
  | nil =>
    exact TrigRep.const_mean 0
  | cons i tl ih =>
    change ((R i).add (TrigRep.listSum tl P R)).mean =
      (R i).mean + (tl.map (fun j ↦ (R j).mean)).sum
    rw [TrigRep.add_mean, ih]

/-- Product `P₁ * P₂` of two represented trigonometric polynomials (`PROOF.md`, Step 2). -/
noncomputable def TrigRep.mul {P₁ P₂ : ℂ → ℝ} (R₁ : TrigRep P₁) (R₂ : TrigRep P₂) :
    TrigRep (fun z : ℂ ↦ P₁ z * P₂ z) where
  idx := R₁.idx × R₂.idx
  fintypeIdx := inferInstance
  a p := R₁.a p.1 * R₂.a p.2
  ω p := R₁.ω p.1 + R₂.ω p.2
  eval_eq z := by
    rw [Complex.ofReal_mul, R₁.eval_eq z, R₂.eval_eq z, Fintype.sum_mul_sum]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun α _ ↦ Finset.sum_congr rfl (fun β _ ↦ ?_))
    have hre : ((R₁.ω α + R₂.ω β) * z).re = (R₁.ω α * z).re + (R₂.ω β * z).re := by
      rw [add_mul, Complex.add_re]
    rw [hre]
    have hexp : (((2 * Real.pi * ((R₁.ω α * z).re + (R₂.ω β * z).re) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * (R₁.ω α * z).re : ℝ) : ℂ) * Complex.I) +
          (((2 * Real.pi * (R₂.ω β * z).re : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add]
    push_cast
    ring

lemma TrigRep.mul_l1Norm {P₁ P₂ : ℂ → ℝ} (R₁ : TrigRep P₁) (R₂ : TrigRep P₂) :
    (R₁.mul R₂).l1Norm = R₁.l1Norm * R₂.l1Norm := by
  unfold TrigRep.l1Norm TrigRep.mul
  dsimp
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl (fun α _ ↦ Finset.sum_congr rfl (fun β _ ↦ ?_))
  exact abs_mul _ _

/-- `TrigRep` for `z ↦ u_{δ, L}(Re(ψ z))` (`PROOF.md`, Lemma 4(1) & Step 3). -/
noncomputable def uRep {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) (ψ : ℂ) :
    TrigRep (fun z : ℂ ↦ uSmooth δ L (ψ * z).re) where
  idx := ↥(Finset.Icc (-(L : ℤ)) (L : ℤ))
  fintypeIdx := inferInstance
  a k := uCoeff δ L k.val
  ω k := (k.val : ℂ) * ψ
  eval_eq z := by
    rw [uSmooth_eq_exp_sum hδ0 hδ L (ψ * z).re]
    symm
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.Icc (-(L : ℤ)) (L : ℤ))
      (fun k : ℤ ↦ (uCoeff δ L k : ℂ) *
        Complex.exp (((2 * Real.pi * (k : ℝ) * (ψ * z).re : ℝ) : ℂ) * Complex.I))]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hre : (((k.val : ℂ) * ψ) * z).re = (k.val : ℝ) * (ψ * z).re := by
      rw [mul_assoc, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    rw [hre]
    congr 2
    push_cast
    ring

/-- `TrigRep` for `z ↦ 1 - u_{δ, L}(Re(ψ z))` (`PROOF.md`, Lemma 4(1) & Step 2). -/
noncomputable def oneSubURep {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) (ψ : ℂ) :
    TrigRep (fun z : ℂ ↦ 1 - uSmooth δ L (ψ * z).re) where
  idx := ↥(Finset.Icc (-(L : ℤ)) (L : ℤ))
  fintypeIdx := inferInstance
  a k := uTildeCoeff δ L k.val
  ω k := (k.val : ℂ) * ψ
  eval_eq z := by
    rw [one_sub_uSmooth_eq_exp_sum hδ0 hδ L (ψ * z).re]
    symm
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.Icc (-(L : ℤ)) (L : ℤ))
      (fun k : ℤ ↦ (uTildeCoeff δ L k : ℂ) *
        Complex.exp (((2 * Real.pi * (k : ℝ) * (ψ * z).re : ℝ) : ℂ) * Complex.I))]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hre : (((k.val : ℂ) * ψ) * z).re = (k.val : ℝ) * (ψ * z).re := by
      rw [mul_assoc, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    rw [hre]
    congr 2
    push_cast
    ring

lemma oneSubURep_l1Norm_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) (ψ : ℂ) :
    (oneSubURep hδ0 hδ L ψ).l1Norm ≤ 9 := by
  unfold TrigRep.l1Norm oneSubURep
  dsimp
  rw [Finset.sum_attach (Finset.Icc (-(L : ℤ)) (L : ℤ))
    (fun k : ℤ ↦ |uTildeCoeff δ L k|)]
  exact sum_abs_uTildeCoeff_le hδ0 hδ L

lemma mul_uRep_mean {P : ℂ → ℝ} (R : TrigRep P) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48)
    (L : ℕ) (ψ : ℂ) :
    (R.mul (uRep hδ0 hδ L ψ)).mean =
      ∑ α : R.idx, ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        if R.ω α + (l : ℂ) * ψ = 0 then R.a α * uCoeff δ L l else 0 := by
  unfold TrigRep.mean TrigRep.mul uRep
  dsimp
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  dsimp only
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.Icc (-(L : ℤ)) (L : ℤ))
    (fun l : ℤ ↦ if R.ω α + (l : ℂ) * ψ = 0 then R.a α * uCoeff δ L l else 0)

end Li2611

end
