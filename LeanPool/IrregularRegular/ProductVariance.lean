/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Variance decomposition across one factor of a product probability space. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace IrregularRegular

/-- The variance is the sum of the average fiber variance and the variance of
the fiber means. The uniform bound is only an integrability convenience. -/
theorem variance_prod_decompose {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : A × B → ℝ) (hF : Measurable F) (M : ℝ) (hM : ∀ p, |F p| ≤ M) :
    variance F (μ.prod ν) =
      (∫ a, variance (fun b => F (a, b)) ν ∂μ) +
        variance (fun a => ∫ b, F (a, b) ∂ν) μ := by
  let g (a : A) := ∫ b, F (a, b) ∂ν
  let q (a : A) := ∫ b, F (a, b) ^ 2 ∂ν
  have ha (a : A) : Measurable (fun b => F (a, b)) := hF.comp (measurable_const.prodMk
    measurable_id)
  have hInt (a : A) : MemLp (fun b => F (a, b)) 2 ν :=
    memLp_of_bounded (Filter.Eventually.of_forall fun b => abs_le.mp (hM (a, b)))
      (ha a).aestronglyMeasurable 2
  have hAll : MemLp F 2 (μ.prod ν) :=
    memLp_of_bounded (Filter.Eventually.of_forall fun p => abs_le.mp (hM p)) hF.aestronglyMeasurable
      2
  have hgI : Integrable g μ := hAll.integrable (by norm_num) |>.integral_prod_left
  have hqI : Integrable q μ := hAll.integrable_sq.integral_prod_left
  have hgB (a : A) : |g a| ≤ M := by
    calc
      _ ≤ ∫ b, |F (a, b)| ∂ν := by
        simpa only [g, Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := ν) (fun b => F (a, b)))
      _ ≤ ∫ _ : B, M ∂ν := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
          (Filter.Eventually.of_forall fun b => hM (a, b))
      _ = M := by simp
  have hgLp : MemLp g 2 μ :=
    memLp_of_bounded (Filter.Eventually.of_forall fun a => abs_le.mp (hgB a))
      hgI.aestronglyMeasurable 2
  have hcenter : (∫ p, F p ∂μ.prod ν) = ∫ a, g a ∂μ := integral_prod F (hAll.integrable (by
    norm_num))
  have hsquare : (∫ p, F p ^ 2 ∂μ.prod ν) = ∫ a, q a ∂μ := integral_prod _ hAll.integrable_sq
  have hfiber (a : A) : variance (fun b => F (a, b)) ν = q a - g a ^ 2 := by
    rw [variance_eq_sub (hInt a)]
    rfl
  rw [variance_eq_sub hAll, variance_eq_sub hgLp]
  simp_rw [hfiber]
  rw [integral_sub hqI hgLp.integrable_sq]
  change (∫ p, F p ^ 2 ∂μ.prod ν) - (∫ p, F p ∂μ.prod ν) ^ 2 =
    (∫ a, q a ∂μ) - (∫ a, g a ^ 2 ∂μ) +
    ((∫ a, g a ^ 2 ∂μ) - (∫ a, g a ∂μ) ^ 2)
  rw [hcenter, hsquare]
  ring

/-- A random variable with pairwise oscillation bounded by `C` has variance
at most `C²/4`, by Popoviciu's inequality. -/
theorem variance_le_oscillation {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] [Nonempty A]
    (f : A → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ x y, |f x - f y| ≤ C) :
    variance f μ ≤ (C / 2) ^ 2 := by
  let z := Classical.choice (inferInstance : Nonempty A)
  have hb : BddBelow (Set.range f) := ⟨f z - C, by
    rintro _ ⟨x, rfl⟩
    have hh := (abs_le.mp (h x z)).1
    linarith only [hh]⟩
  let lo := sInf (Set.range f)
  have h₁ (x : A) : lo ≤ f x := csInf_le hb ⟨x, rfl⟩
  have h₂ (x : A) : f x ≤ lo + C := by
    have hl : f x - C ≤ lo := le_csInf (Set.range_nonempty f) (by
      rintro _ ⟨y, rfl⟩
      have hh := (abs_le.mp (h x y)).2
      linarith only [hh])
    linarith only [hl]
  have hv := variance_le_sq_of_bounded (μ := μ)
    (a := lo) (b := lo + C) (Filter.Eventually.of_forall fun x => ⟨h₁ x, h₂ x⟩) hf.aemeasurable
  simpa only [add_sub_cancel_left] using hv

/-- Averaging does not increase the uniform pairwise difference. -/
theorem integral_sub_abs_le {B : Type*} [MeasurableSpace B] (ν : Measure B)
    [IsProbabilityMeasure ν] {f g : B → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    {C : ℝ} (h : ∀ x, |f x - g x| ≤ C) :
    |(∫ x, f x ∂ν) - (∫ x, g x ∂ν)| ≤ C := by
  rw [← integral_sub hf hg]
  calc
    _ ≤ ∫ x, |f x - g x| ∂ν := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (norm_integral_le_integral_norm (μ := ν) (f - g))
    _ ≤ ∫ _ : B, C ∂ν := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
        (Filter.Eventually.of_forall h)
    _ = C := by simp

/-- Tensorization for the same one-coordinate oscillation bound on each
coordinate of a finite real product probability space. -/
theorem variance_fin_product_le (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (M C : ℝ) (hM : ∀ x, |F x| ≤ M)
    (hC : ∀ (i : Fin n) x y, (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ C) :
    variance F (Measure.pi fun _ : Fin n => μ) ≤ (n : ℝ) * (C / 2) ^ 2 := by
  induction n with
  | zero =>
    have he : F = fun _ => F (fun _ => 0) := by
      funext x
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he]
    simp [variance_eq_integral]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let ν := Measure.pi (fun _ : Fin n => μ)
    have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => μ) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    let f (p : ℝ × (Fin n → ℝ)) := F (e.symm p)
    have hf : Measurable f := hF.comp e.symm.measurable
    have hb (p : ℝ × (Fin n → ℝ)) : |f p| ≤ M := hM _
    have hmv : variance F (Measure.pi fun _ : Fin (n + 1) => μ) = variance f (μ.prod ν) := by
      have hh := (he.symm e).variance_fun_comp hF.aemeasurable
      exact hh.symm
    let g (a : ℝ) := ∫ b, f (a, b) ∂ν
    have hgm : Measurable g := hf.stronglyMeasurable.integral_prod_right'.measurable
    have hFm (a : ℝ) : Measurable (fun b => f (a, b)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hFi (a : ℝ) : Integrable (fun b => f (a, b)) ν :=
      (memLp_of_bounded (Filter.Eventually.of_forall fun b => abs_le.mp (hb (a, b)))
        (hFm a).aestronglyMeasurable 2).integrable (by norm_num)
    have hstep (a : ℝ) (b : Fin n → ℝ) : e.symm (a, b) = Fin.cons a b := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have htail (a : ℝ) : variance (fun b => f (a, b)) ν ≤ (n : ℝ) * (C / 2) ^ 2 := by
      refine ih (fun b => f (a, b)) (hFm a) (fun b => hb (a, b)) ?_
      intro i x y hxy
      change |F (e.symm (a, x)) - F (e.symm (a, y))| ≤ C
      rw [hstep, hstep]
      apply hC i.succ
      intro j hj
      refine Fin.cases ?_ (fun k => ?_) j hj
      · simp
      · intro hk
        simpa only [Fin.cons_succ] using hxy k (fun eq => hk (congrArg Fin.succ eq))
    have hhead : variance g μ ≤ (C / 2) ^ 2 := by
      apply variance_le_oscillation μ g hgm C
      intro a a'
      apply integral_sub_abs_le ν (hFi a) (hFi a')
      intro b
      change |F (e.symm (a, b)) - F (e.symm (a', b))| ≤ C
      rw [hstep, hstep]
      apply hC 0
      intro j hj
      refine Fin.cases ?_ (fun k => ?_) j hj
      · exact fun h => (h rfl).elim
      · intro _
        simp
    rw [hmv, variance_prod_decompose μ ν f hf M hb]
    change (∫ a, variance (fun b => f (a, b)) ν ∂μ) + variance g μ ≤ _
    have hmean : (∫ a, variance (fun b => f (a, b)) ν ∂μ) ≤ (n : ℝ) * (C / 2) ^ 2 := by
      calc
        _ ≤ ∫ _ : ℝ, ((n : ℝ) * (C / 2) ^ 2) ∂μ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => variance_nonneg _ _) (integrable_const _)
          (Filter.Eventually.of_forall htail)
        _ = _ := by simp
    push_cast
    linarith only [hmean, hhead]

/-- The finite-product variance bound for an arbitrary finite coordinate type. -/
theorem variance_product_le {V : Type*} [Fintype V] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : (V → ℝ) → ℝ) (hF : Measurable F) (M C : ℝ) (hM : ∀ x, |F x| ≤ M)
    (hC : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ C) :
    variance F (Measure.pi fun _ : V => μ) ≤ (Fintype.card V : ℝ) * (C / 2) ^ 2 := by
  let e := Fintype.equivFin V
  let f := MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) e.symm
  have hf : MeasurePreserving f (Measure.pi (fun _ : Fin (Fintype.card V) => μ))
      (Measure.pi (fun _ : V => μ)) := measurePreserving_piCongrLeft (fun _ : V => μ) e.symm
  rw [← hf.variance_fun_comp hF.aemeasurable]
  apply variance_fin_product_le _ μ (F ∘ f) (hF.comp f.measurable) M C (fun x => hM (f x))
  intro i x y hxy
  apply hC (e.symm i)
  intro j hj
  have hj' : e j ≠ i := fun h => hj (by rw [← h, e.symm_apply_apply])
  have hval (z : Fin (Fintype.card V) → ℝ) : f z j = z (e j) := by
    have hh := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : V => ℝ) z (e j)
    simpa only [e.symm_apply_apply] using hh
  rw [hval x, hval y, hxy _ hj']

end IrregularRegular
