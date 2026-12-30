/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.Ensemble
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Toda markov aux -/

@[expose] public section

/-! # Bounds and differentiation for the zero-drift Whittaker integral

Source: O'Connell 0910.0069, equation `if`.
The two oriented edges above every free entry control that entry by the
fixed last row and the total energy. This gives an integrable exponential
majorant on the space of free triangular coordinates.
The same tail controls derivatives of every order. General dominated
integration and exponential differentiation lemmas are stated independently
of the triangular model.
-/

open MeasureTheory Set
open scoped ContDiff Topology

universe u

namespace MeasureTheory

/-- Iterated partial derivatives of a smooth family remain jointly smooth.
Used in differentiating O'Connell's integral, equation `if`. -/
theorem contDiff_iteratedFDeriv_uncurry {U E F : Type u}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → U → F) (hc : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : E × U => iteratedFDeriv ℝ n (fun z => f z p.2) p.1) := by
  induction n with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.contDiff.comp hc
  | succ n ih =>
    have hcc : ContDiff ℝ ∞ (fun q : (E × U) × E =>
        iteratedFDeriv ℝ n (fun z => f z q.1.2) q.2) :=
      ih.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hd : ContDiff ℝ ∞ (fun p : E × U =>
        fderiv ℝ (iteratedFDeriv ℝ n (fun z => f z p.2)) p.1) :=
      hcc.fderiv contDiff_fst (by simp only [ENat.coe_top_add_one, le_refl])
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
    exact e.symm.toContinuousLinearEquiv.contDiff.comp hd

private theorem contDiff_nat_integral_of_locally_dominated {U E F : Type u}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (n : ℕ) (μ : Measure U) (f : E → U → F)
    (hc : ContDiff ℝ ∞ (Function.uncurry f)) (hi : ∀ x, Integrable (f x) μ)
    (hb : ∀ (m : ℕ) (x : E), ∃ g : U → ℝ, Integrable g μ ∧
      ∀ y ∈ Metric.ball x 1, ∀ v,
        ‖iteratedFDeriv ℝ m (fun z => f z v) y‖ ≤ g v) :
    ContDiff ℝ n (fun x => ∫ v, f x v ∂μ) := by
  induction n generalizing F with
  | zero =>
    change ContDiff ℝ 0 (fun x => ∫ v, f x v ∂μ)
    rw [contDiff_zero]
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨g, hg, hgb⟩ := hb 0 x
    apply continuousAt_of_dominated (bound := g)
    · exact Filter.Eventually.of_forall fun y => (hi y).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      exact ae_of_all _ fun v => by
        simpa only [norm_iteratedFDeriv_zero] using hgb y hy v
    · exact hg
    · exact ae_of_all _ fun v =>
        (hc.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  | succ n ih =>
    -- Take the partial derivative in the parameter, retaining the integration variable.
    let f' : E → U → E →L[ℝ] F := fun x v => fderiv ℝ (fun y => f y v) x
    have hcc : ContDiff ℝ ∞ (fun q : (E × U) × E => f q.2 q.1.2) :=
      hc.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hc' : ContDiff ℝ ∞ (Function.uncurry f') :=
      hcc.fderiv contDiff_fst (by simp only [ENat.coe_top_add_one, le_refl])
    have hi' (x) : Integrable (f' x) μ := by
      obtain ⟨g, hg, hgb⟩ := hb 1 x
      apply hg.mono' (hc'.continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      exact ae_of_all _ fun v => by
        change ‖fderiv ℝ (fun y => f y v) x‖ ≤ g v
        simpa only [norm_iteratedFDeriv_one] using hgb x (Metric.mem_ball_self zero_lt_one) v
    have hb' (m : ℕ) (x : E) : ∃ g : U → ℝ, Integrable g μ ∧
        ∀ y ∈ Metric.ball x 1, ∀ v,
          ‖iteratedFDeriv ℝ m (fun z => f' z v) y‖ ≤ g v := by
      obtain ⟨g, hg, hgb⟩ := hb (m + 1) x
      refine ⟨g, hg, fun y hy v => ?_⟩
      simpa only [f', norm_iteratedFDeriv_fderiv] using hgb y hy v
    -- The first derivative commutes with the integral by local domination.
    have hd (x) : HasFDerivAt (fun y => ∫ v, f y v ∂μ) (∫ v, f' x v ∂μ) x := by
      obtain ⟨g, hg, hgb⟩ := hb 1 x
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le
        (Metric.ball_mem_nhds x zero_lt_one)
        (Filter.Eventually.of_forall fun y => (hi y).aestronglyMeasurable)
        (hi x) (hi' x).aestronglyMeasurable
      · exact ae_of_all _ fun v y hy => by
          simpa only [norm_iteratedFDeriv_one] using hgb y hy v
      · exact hg
      · exact ae_of_all _ fun v y _ =>
          (((hc.comp (contDiff_id.prodMk contDiff_const)).differentiable
            (by simp) y).hasFDerivAt)
    -- Apply the induction hypothesis to the derivative, with its shifted bounds.
    exact contDiff_succ_iff_hasFDerivAt.mpr ⟨_, ih _ hc' hi' hb', hd⟩

/-- Smoothness under a parameter integral follows from local integrable bounds
on every iterated derivative. Used for O'Connell, equation `if`. -/
theorem contDiff_integral_of_locally_dominated {U E F : Type u}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure U) (f : E → U → F)
    (hc : ContDiff ℝ ∞ (Function.uncurry f)) (hi : ∀ x, Integrable (f x) μ)
    (hb : ∀ (m : ℕ) (x : E), ∃ g : U → ℝ, Integrable g μ ∧
      ∀ y ∈ Metric.ball x 1, ∀ v,
        ‖iteratedFDeriv ℝ m (fun z => f z v) y‖ ≤ g v) :
    ContDiff ℝ ∞ (fun x => ∫ v, f x v ∂μ) := by
  exact contDiff_infty.mpr fun n =>
    contDiff_nat_integral_of_locally_dominated n μ f hc hi hb

/-- Local domination permits every iterated derivative to pass under an
integral, with an integrability certificate at each order.
Used for O'Connell, equations `if` and `i1`. -/
theorem iteratedFDeriv_integral_of_locally_dominated {U E F : Type u}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure U) (f : E → U → F)
    (hc : ContDiff ℝ ∞ (Function.uncurry f)) (hi : ∀ x, Integrable (f x) μ)
    (hb : ∀ (m : ℕ) (x : E), ∃ g : U → ℝ, Integrable g μ ∧
      ∀ y ∈ Metric.ball x 1, ∀ v,
        ‖iteratedFDeriv ℝ m (fun z => f z v) y‖ ≤ g v) :
    (∀ (n : ℕ) (x : E), Integrable (fun v => iteratedFDeriv ℝ n (fun z => f z v) x) μ) ∧
      ∀ (n : ℕ) (x : E), iteratedFDeriv ℝ n (fun y => ∫ v, f y v ∂μ) x =
        ∫ v, iteratedFDeriv ℝ n (fun y => f y v) x ∂μ := by
  have hint (n : ℕ) (x : E) : Integrable
      (fun v => iteratedFDeriv ℝ n (fun z => f z v) x) μ := by
    obtain ⟨g, hg, hgb⟩ := hb n x
    apply hg.mono' (((contDiff_iteratedFDeriv_uncurry f hc n).continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact ae_of_all _ fun v => hgb x (Metric.mem_ball_self zero_lt_one) v
  have hd (n : ℕ) (x : E) :
      HasFDerivAt (fun y => ∫ v, iteratedFDeriv ℝ n (fun z => f z v) y ∂μ)
        (∫ v, fderiv ℝ (iteratedFDeriv ℝ n (fun z => f z v)) x ∂μ) x := by
    let : NormedAddCommGroup (E [×n]→L[ℝ] F) :=
      ContinuousMultilinearMap.normedAddCommGroup
    let : NormedSpace ℝ (E [×n]→L[ℝ] F) := inferInstance
    obtain ⟨g, hg, hgb⟩ := hb (n + 1) x
    have hdc : Continuous (fun v => fderiv ℝ (iteratedFDeriv ℝ n (fun z => f z v)) x) := by
      simp only [fderiv_iteratedFDeriv, Function.comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).continuous.comp
        ((contDiff_iteratedFDeriv_uncurry f hc (n + 1)).continuous.comp
          (continuous_const.prodMk continuous_id))
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (Metric.ball_mem_nhds x zero_lt_one)
      (Filter.Eventually.of_forall fun y => (hint n y).aestronglyMeasurable)
      (hint n x) hdc.aestronglyMeasurable
    · exact ae_of_all _ fun v y hy => by
        simpa only [norm_fderiv_iteratedFDeriv] using hgb y hy v
    · exact hg
    · exact ae_of_all _ fun v y _ =>
        (((hc.comp (contDiff_id.prodMk contDiff_const)).differentiable_iteratedFDeriv
          (show (n : WithTop ℕ∞) < ∞ by exact_mod_cast ENat.natCast_lt_top n) y).hasFDerivAt)
  refine ⟨hint, ?_⟩
  intro n
  induction n with
  | zero =>
    intro x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let e := continuousMultilinearCurryFin0 ℝ E F
    exact (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (hi x)).symm
  | succ n ih =>
    intro x
    let : NormedAddCommGroup (E [×n]→L[ℝ] F) :=
      ContinuousMultilinearMap.normedAddCommGroup
    let : NormedSpace ℝ (E [×n]→L[ℝ] F) := inferInstance
    have heq : iteratedFDeriv ℝ n (fun y => ∫ v, f y v ∂μ) =
        fun y => ∫ v, iteratedFDeriv ℝ n (fun z => f z v) y ∂μ := funext ih
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq, (hd n x).fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
    exact (e.symm.toContinuousLinearEquiv.integral_comp_comm _).symm

end MeasureTheory

namespace PathLaws

/-- The exponential of an affine functional with linear part of norm at most
one bounds all its own derivatives. Used for O'Connell, equation `if`. -/
theorem norm_iteratedFDeriv_exp_affine_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (b : ℝ) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => Real.exp (L y + b)) x‖ ≤ Real.exp (L x + b) := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (t + b)) := by fun_prop
  change ‖iteratedFDeriv ℝ n ((fun t : ℝ => Real.exp (t + b)) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hc x (by exact_mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_add_const,
    iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (pow_le_one₀ (norm_nonneg L) hL)

/-- Polynomial factors can be absorbed into half an exponential tail.
Used for differentiation of O'Connell's integral, equation `if`. -/
theorem pow_add_one_mul_exp_neg_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (1 + t) ^ n * Real.exp (-t) ≤
      (2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2)) * Real.exp (-(1 / 2 : ℝ) * t) := by
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hpow := Real.pow_div_factorial_le_exp ((1 + t) / 2)
    (show 0 ≤ (1 + t) / 2 by positivity) n
  have hpow' : (1 + t) ^ n ≤ (2 ^ n * (n.factorial : ℝ)) * Real.exp ((1 + t) / 2) := by
    rw [div_pow] at hpow
    have htwo : (0 : ℝ) < 2 ^ n := by positivity
    have h := (div_le_iff₀ hfac).mp hpow
    have h' := (div_le_iff₀ htwo).mp h
    nlinarith only [h']
  calc
    _ ≤ ((2 ^ n * (n.factorial : ℝ)) * Real.exp ((1 + t) / 2)) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hpow' (Real.exp_nonneg _)
    _ = _ := by
      have he : (1 + t) / 2 + -t = (1 / 2 : ℝ) + -(1 / 2 : ℝ) * t := by ring
      rw [mul_assoc, ← Real.exp_add, he, Real.exp_add]
      ring

/-- The diagonal Hessian of an exponential with affine exponential potential.
This is the differentiation calculation for O'Connell, equation `i1`. -/
theorem exp_affine_sub_sum_exp_hessian {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (L : E →L[ℝ] ℝ) (A : ι → E →L[ℝ] ℝ)
    (b : ℝ) (c : ι → ℝ) (x v : E) :
    let q : E → ℝ := fun y => Real.exp (L y + b - ∑ j, Real.exp (A j y + c j))
    fderiv ℝ (fun y => fderiv ℝ q y v) x v =
      q x * ((L v - ∑ j, Real.exp (A j x + c j) * A j v) ^ 2 -
        ∑ j, Real.exp (A j x + c j) * (A j v) ^ 2) := by
  classical
  intro q
  have hq (y) : HasFDerivAt q
      (q y • (L - ∑ j, Real.exp (A j y + c j) • A j)) y := by
    apply HasFDerivAt.exp
    exact (L.hasFDerivAt.add_const b).sub
      (HasFDerivAt.fun_sum fun j _ => ((A j).hasFDerivAt.add_const (c j)).exp)
  have heq : (fun y => fderiv ℝ q y v) =
      fun y => q y * (L v - ∑ j, Real.exp (A j y + c j) * A j v) := by
    funext y
    rw [(hq y).fderiv]
    simp only [smul_apply, smul_eq_mul, sub_apply, sum_apply]
  have hr : HasFDerivAt
      (fun y => L v - ∑ j, Real.exp (A j y + c j) * A j v)
      (-(∑ j, (A j v) • (Real.exp (A j x + c j) • A j))) x := by
    apply HasFDerivAt.const_sub
    apply HasFDerivAt.fun_sum
    intro j _
    exact ((A j).hasFDerivAt.add_const (c j)).exp.mul_const (A j v)
  rw [heq]
  have hd := (hq x).mul hr
  change fderiv ℝ (q * (fun y => L v - ∑ j, Real.exp (A j y + c j) * A j v)) x v = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, sub_apply, neg_apply, sum_apply]
  have hs : (∑ j, A j v * (Real.exp (A j x + c j) * A j v)) =
      ∑ j, Real.exp (A j x + c j) * (A j v) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  ring

/-- Diagonal second derivatives commute with an affine change of variables.
Used to express O'Connell's equation `i1` in its two row variables. -/
theorem hessian_affine_pullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F → ℝ) (hf : ContDiff ℝ ∞ f)
    (A : E →L[ℝ] F) (b : F) (x v : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => f (A z + b)) y v) x v =
      fderiv ℝ (fun y => fderiv ℝ f y (A v)) (A x + b) (A v) := by
  have hg (y) : HasFDerivAt (fun z => A z + b) A y := A.hasFDerivAt.add_const b
  have hd (y) : fderiv ℝ (fun z => f (A z + b)) y = (fderiv ℝ f (A y + b)).comp A :=
    (((hf.differentiable (by simp) (A y + b)).hasFDerivAt).comp y (hg y)).fderiv
  have heq : (fun y => fderiv ℝ (fun z => f (A z + b)) y v) =
      fun y => fderiv ℝ f (A y + b) (A v) := by
    funext y
    rw [hd]
    rfl
  rw [heq]
  have hh : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (A v)) :=
    (hf.fderiv_right (by simp only [ENat.coe_top_add_one, le_refl])).clm_apply contDiff_const
  have hder := (hh.differentiable (by simp) (A x + b)).hasFDerivAt.comp x (hg x)
  change fderiv ℝ ((fun z => fderiv ℝ f z (A v)) ∘ (fun z => A z + b)) x v = _
  rw [hder.fderiv]
  rfl

/-- Twice integrating by parts moves a diagonal second derivative to a
smooth compactly supported test. Used for O'Connell, equation `i1`. -/
theorem integral_hessian_mul_eq_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (v : E) :
    Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v * g x) μ ∧
      Integrable (fun x => f x * fderiv ℝ (fun y => fderiv ℝ g y v) x v) μ ∧
      (∫ x, fderiv ℝ (fun y => fderiv ℝ f y v) x v * g x ∂μ) =
        ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y v) x v ∂μ := by
  let df := fun x => fderiv ℝ f x v
  let dg := fun x => fderiv ℝ g x v
  have hder {h : E → ℝ} (hh : ContDiff ℝ ∞ h) :
      ContDiff ℝ ∞ (fun x => fderiv ℝ h x v) :=
    (hh.fderiv_right (by simp only [ENat.coe_top_add_one, le_refl])).clm_apply contDiff_const
  have hdf : ContDiff ℝ ∞ df := hder hf
  have hdg : ContDiff ℝ ∞ dg := hder hg
  have hdgc : HasCompactSupport dg := hgc.fderiv_apply ℝ v
  have h1 : Integrable (fun x => df x * g x) μ :=
    (hdf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have h2 : Integrable (fun x => f x * dg x) μ :=
    (hf.continuous.mul hdg.continuous).integrable_of_hasCompactSupport hdgc.mul_left
  have hmix : Integrable (fun x => df x * dg x) μ :=
    (hdf.continuous.mul hdg.continuous).integrable_of_hasCompactSupport hdgc.mul_left
  have hff : Integrable (fun x => fderiv ℝ df x v * g x) μ :=
    ((hder hdf).continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hgg : Integrable (fun x => f x * fderiv ℝ dg x v) μ :=
    (hf.continuous.mul (hder hdg).continuous).integrable_of_hasCompactSupport
      (hdgc.fderiv_apply ℝ v).mul_left
  have hfirst := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hff hmix h1
    (fun x _ => hdf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  have hsecond := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hmix hgg h2
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hdg.differentiable (by simp) x)
  refine ⟨hff, hgg, ?_⟩
  change (∫ x, fderiv ℝ df x v * g x ∂μ) = ∫ x, f x * fderiv ℝ dg x v ∂μ
  rw [hfirst, neg_neg] at hsecond
  exact hsecond.symm

end PathLaws

namespace PathLaws.Polymer.OCY

/-- O'Connell, equation `if`: the triangular energy is nonnegative. -/
theorem whittaker_energy_nonneg (N : ℕ) (x : TodaState N)
    (u : TriangleCoordinates N) : 0 ≤ whittakerEnergy N x u := by
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
    add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

/-- O'Connell, equation `if`: either oriented edge is bounded by the full
triangular energy. -/
theorem whittaker_energy_edge_le (N : ℕ) (x : TodaState N)
    (u : TriangleCoordinates N) (k : Fin N) (i : Fin (k.val + 1)) :
    Real.exp (u ⟨k, i⟩ - triangleEntry N x u k.succ i.castSucc) ≤
        whittakerEnergy N x u ∧
      Real.exp (triangleEntry N x u k.succ i.succ - u ⟨k, i⟩) ≤
        whittakerEnergy N x u := by
  have hrow :
      (∑ j : Fin (k.val + 1),
        (Real.exp (u ⟨k, j⟩ - triangleEntry N x u k.succ j.castSucc) +
          Real.exp (triangleEntry N x u k.succ j.succ - u ⟨k, j⟩))) ≤
        whittakerEnergy N x u := by
    unfold whittakerEnergy
    apply Finset.single_le_sum (f := fun q : Fin N =>
      ∑ j : Fin (q.val + 1),
        (Real.exp (u ⟨q, j⟩ - triangleEntry N x u q.succ j.castSucc) +
          Real.exp (triangleEntry N x u q.succ j.succ - u ⟨q, j⟩)))
    · intro q _
      exact Finset.sum_nonneg fun j _ =>
        add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    · exact Finset.mem_univ k
  have hedge :
      Real.exp (u ⟨k, i⟩ - triangleEntry N x u k.succ i.castSucc) +
        Real.exp (triangleEntry N x u k.succ i.succ - u ⟨k, i⟩) ≤
      ∑ j : Fin (k.val + 1),
        (Real.exp (u ⟨k, j⟩ - triangleEntry N x u k.succ j.castSucc) +
          Real.exp (triangleEntry N x u k.succ j.succ - u ⟨k, j⟩)) := by
    apply Finset.single_le_sum (f := fun j : Fin (k.val + 1) =>
      Real.exp (u ⟨k, j⟩ - triangleEntry N x u k.succ j.castSucc) +
        Real.exp (triangleEntry N x u k.succ j.succ - u ⟨k, j⟩))
    · intro j _
      exact add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    · exact Finset.mem_univ i
  exact ⟨(le_add_of_nonneg_right (Real.exp_nonneg _)).trans (hedge.trans hrow),
    (le_add_of_nonneg_left (Real.exp_nonneg _)).trans (hedge.trans hrow)⟩

/-- O'Connell, equation `if`: a triangular entry is controlled by the boundary
norm plus one copy of the energy for each remaining row. -/
theorem triangle_entry_abs_le (N : ℕ) (x : TodaState N)
    (u : TriangleCoordinates N) (k : Fin (N + 1)) (i : Fin (k.val + 1)) :
    |triangleEntry N x u k i| ≤ ‖x‖ + (N - k.val : ℕ) * whittakerEnergy N x u := by
  have hrows : ∀ (r : ℕ) (hr : r ≤ N) (j : Fin (r + 1)),
      |triangleEntry N x u ⟨r, Nat.lt_succ_of_le hr⟩ j| ≤
        ‖x‖ + (N - r : ℕ) * whittakerEnergy N x u := by
    intro r hr
    induction hr using Nat.decreasingInduction with
    | self =>
      intro j
      simpa only [triangleEntry, lt_self_iff_false, dite_false, Nat.sub_self,
        Nat.cast_zero, zero_mul, add_zero, Real.norm_eq_abs] using
        norm_le_pi_norm x ⟨j.val, j.isLt⟩
    | @of_succ r hr ih =>
      intro j
      -- Follow the two edges to the next row, using the induction bounds there.
      have hleft := ih j.castSucc
      have hright := ih j.succ
      change |triangleEntry N x u (Fin.succ ⟨r, hr⟩) j.castSucc| ≤
        ‖x‖ + (N - (r + 1) : ℕ) * whittakerEnergy N x u at hleft
      change |triangleEntry N x u (Fin.succ ⟨r, hr⟩) j.succ| ≤
        ‖x‖ + (N - (r + 1) : ℕ) * whittakerEnergy N x u at hright
      have hedge := whittaker_energy_edge_le N x u ⟨r, hr⟩ j
      have hl : u ⟨⟨r, hr⟩, j⟩ -
          triangleEntry N x u (Fin.succ ⟨r, hr⟩) j.castSucc ≤
          whittakerEnergy N x u :=
        (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)).trans hedge.1
      have hr' : triangleEntry N x u (Fin.succ ⟨r, hr⟩) j.succ -
          u ⟨⟨r, hr⟩, j⟩ ≤ whittakerEnergy N x u :=
        (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)).trans hedge.2
      have hcount : N - r = (N - (r + 1)) + 1 := by omega
      rw [triangleEntry, dite_eq_left hr, hcount, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      rw [abs_le] at hleft hright ⊢
      constructor <;> dsimp only [Fin.val_mk] at * <;> linarith only
        [hleft.2, hright.1, hl, hr']
  exact hrows k.val (Nat.le_of_lt_succ k.isLt) i

/-- O'Connell, equation `if`: every free triangular coordinate is controlled
uniformly by the boundary norm and the triangular energy. -/
theorem whittaker_coordinate_abs_le (N : ℕ) (x : TodaState N)
    (u : TriangleCoordinates N) (a : Σ k : Fin N, Fin (k.val + 1)) :
    |u a| ≤ ‖x‖ + (N : ℝ) * whittakerEnergy N x u := by
  have h := triangle_entry_abs_le N x u a.1.castSucc a.2
  simp only [triangleEntry, Fin.val_castSucc, dite_eq_left a.1.isLt] at h
  have hcoeff : ((N - a.1.val : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.sub_le N a.1.val
  exact h.trans (add_le_add (le_refl ‖x‖)
    (mul_le_mul_of_nonneg_right hcoeff (whittaker_energy_nonneg N x u)))

/-- O'Connell, equation `if`: the sum of the absolute free coordinates has a
linear bound in the energy, with a positive constant depending only on rank. -/
theorem whittaker_sum_abs_le (N : ℕ) (x : TodaState N)
    (u : TriangleCoordinates N) :
    (∑ a, |u a|) ≤
      ((Fintype.card (Σ k : Fin N, Fin (k.val + 1)) + 1 : ℕ) : ℝ) *
        (N + 1 : ℕ) * (‖x‖ + whittakerEnergy N x u) := by
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    whittaker_coordinate_abs_le N x u a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hE := whittaker_energy_nonneg N x u
  have hx := norm_nonneg x
  have hd : (0 : ℝ) ≤ Fintype.card (Σ k : Fin N, Fin (k.val + 1)) := by positivity
  have hN : (0 : ℝ) ≤ N := by positivity
  push_cast
  nlinarith only [hs, hE, hx, hd, hN, mul_nonneg hd hx, mul_nonneg hN hx,
    mul_nonneg hd hE, mul_nonneg hN hE, mul_nonneg (mul_nonneg hd hN) hx]

/-- O'Connell, equation `if`: the triangular weight is bounded by a product
of exponential tails, locally uniformly in its fixed last row. -/
theorem whittaker_weight_le (N : ℕ) (x : TodaState N)
    (u : TriangleCoordinates N) (a : ℝ) (ha : 0 ≤ a) :
    Real.exp (-a * whittakerEnergy N x u) ≤
      Real.exp (a * ‖x‖) * ∏ i,
        Real.exp (-(a /
          (((Fintype.card (Σ k : Fin N, Fin (k.val + 1)) + 1 : ℕ) : ℝ) *
            (N + 1 : ℕ))) * |u i|) := by
  let C : ℝ := ((Fintype.card (Σ k : Fin N, Fin (k.val + 1)) + 1 : ℕ) : ℝ) *
    (N + 1 : ℕ)
  have hC : 0 < C := by dsimp only [C]; positivity
  change Real.exp (-a * whittakerEnergy N x u) ≤
    Real.exp (a * ‖x‖) * ∏ i, Real.exp (-(a / C) * |u i|)
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  have hbound := whittaker_sum_abs_le N x u
  change (∑ i, |u i|) ≤ C * (‖x‖ + whittakerEnergy N x u) at hbound
  have hscale := mul_le_mul_of_nonneg_left hbound (div_nonneg ha hC.le)
  rw [← mul_assoc, div_mul_cancel₀ a hC.ne'] at hscale
  linarith only [hscale]

/-- O'Connell, equation `if`: the triangular energy is smooth jointly in its
last row and free coordinates. -/
theorem contDiff_whittaker_energy (N : ℕ) :
    ContDiff ℝ ∞ (fun p : TodaState N × TriangleCoordinates N =>
      whittakerEnergy N p.1 p.2) := by
  have hentry (k : Fin (N + 1)) (i : Fin (k.val + 1)) :
      ContDiff ℝ ∞ (fun p : TodaState N × TriangleCoordinates N =>
        triangleEntry N p.1 p.2 k i) := by
    unfold triangleEntry
    split <;> fun_prop
  unfold whittakerEnergy
  apply ContDiff.sum
  intro k _
  apply ContDiff.sum
  intro i _
  have hcoord : ContDiff ℝ ∞ (fun p : TodaState N × TriangleCoordinates N => p.2 ⟨k, i⟩) :=
    (contDiff_apply ℝ (fun _ : Σ j : Fin N, Fin (j.val + 1) => ℝ) ⟨k, i⟩).comp contDiff_snd
  exact (hcoord.sub (hentry k.succ i.castSucc)).exp.add
    ((hentry k.succ i.succ).sub hcoord).exp

/-- O'Connell, equation `if`: derivatives in the last row of every order
are bounded by the triangular energy itself. -/
theorem norm_iteratedFDeriv_whittaker_energy_le (N : ℕ) (u : TriangleCoordinates N)
    (n : ℕ) (x : TodaState N) :
    ‖iteratedFDeriv ℝ n (fun y => whittakerEnergy N y u) x‖ ≤ whittakerEnergy N x u := by
  have hproj (j : Fin (N + 1)) : ‖(ContinuousLinearMap.proj j : TodaState N →L[ℝ] ℝ)‖ ≤ 1 := by
    apply (ContinuousLinearMap.proj j : TodaState N →L[ℝ] ℝ).opNorm_le_bound zero_le_one
    intro y
    simpa only [one_mul, ContinuousLinearMap.proj_apply] using norm_le_pi_norm y j
  have hleft (k : Fin N) (i : Fin (k.val + 1)) :
      ‖iteratedFDeriv ℝ n (fun y =>
        Real.exp (u ⟨k, i⟩ - triangleEntry N y u k.succ i.castSucc)) x‖ ≤
        Real.exp (u ⟨k, i⟩ - triangleEntry N x u k.succ i.castSucc) := by
    unfold triangleEntry
    split
    · simpa only [zero_apply, zero_add] using
        PathLaws.norm_iteratedFDeriv_exp_affine_le (0 : TodaState N →L[ℝ] ℝ)
          (by simp only [norm_zero, zero_le_one]) _ n x
    · simpa only [neg_apply, ContinuousLinearMap.proj_apply,
        neg_add_eq_sub, add_comm, Fin.val_castSucc] using
        PathLaws.norm_iteratedFDeriv_exp_affine_le
          (-(ContinuousLinearMap.proj ⟨i.val, by omega⟩ : TodaState N →L[ℝ] ℝ))
          (by rw [norm_neg]; exact hproj _) (u ⟨k, i⟩) n x
  have hright (k : Fin N) (i : Fin (k.val + 1)) :
      ‖iteratedFDeriv ℝ n (fun y =>
        Real.exp (triangleEntry N y u k.succ i.succ - u ⟨k, i⟩)) x‖ ≤
        Real.exp (triangleEntry N x u k.succ i.succ - u ⟨k, i⟩) := by
    unfold triangleEntry
    split
    · simpa only [zero_apply, zero_add] using
        PathLaws.norm_iteratedFDeriv_exp_affine_le (0 : TodaState N →L[ℝ] ℝ)
          (by simp only [norm_zero, zero_le_one]) _ n x
    · simpa only [ContinuousLinearMap.proj_apply, sub_eq_add_neg, Fin.val_succ] using
        PathLaws.norm_iteratedFDeriv_exp_affine_le
          (ContinuousLinearMap.proj ⟨i.val + 1, by omega⟩ : TodaState N →L[ℝ] ℝ)
          (hproj _) (-u ⟨k, i⟩) n x
  have hcl (k : Fin N) (i : Fin (k.val + 1)) : ContDiff ℝ ∞ (fun y : TodaState N =>
      Real.exp (u ⟨k, i⟩ - triangleEntry N y u k.succ i.castSucc)) := by
    unfold triangleEntry
    split <;> fun_prop
  have hcr (k : Fin N) (i : Fin (k.val + 1)) : ContDiff ℝ ∞ (fun y : TodaState N =>
      Real.exp (triangleEntry N y u k.succ i.succ - u ⟨k, i⟩)) := by
    unfold triangleEntry
    split <;> fun_prop
  unfold whittakerEnergy
  rw [iteratedFDeriv_fun_sum_apply (fun k _ =>
    (ContDiff.sum fun i _ => (hcl k i).add (hcr k i)).contDiffAt.of_le (by exact_mod_cast le_top))]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
    ((hcl k i).add (hcr k i)).contDiffAt.of_le (by exact_mod_cast le_top))]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [fun_iteratedFDeriv_add_apply ((hcl k i).contDiffAt.of_le (by exact_mod_cast le_top))
    ((hcr k i).contDiffAt.of_le (by exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans (add_le_add (hleft k i) (hright k i))

/-- O'Connell, equation `if`: each derivative of the triangular weight is
bounded by a polynomial in the energy times that weight. -/
theorem norm_iteratedFDeriv_whittaker_weight_le (N : ℕ) (u : TriangleCoordinates N)
    (n : ℕ) (x : TodaState N) :
    ‖iteratedFDeriv ℝ n (fun y => Real.exp (-whittakerEnergy N y u)) x‖ ≤
      (n.factorial : ℝ) * Real.exp (-whittakerEnergy N x u) *
        (1 + whittakerEnergy N x u) ^ n := by
  have hc : ContDiff ℝ ∞ (fun y => -whittakerEnergy N y u) :=
    ((contDiff_whittaker_energy N).comp (contDiff_id.prodMk contDiff_const)).neg
  apply norm_iteratedFDeriv_comp_le Real.contDiff_exp hc (by exact_mod_cast le_top) x
  · intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · intro i hi _
    rw [show (fun y => -whittakerEnergy N y u) = -(fun y => whittakerEnergy N y u) from rfl,
      iteratedFDeriv_neg_apply, norm_neg]
    apply (norm_iteratedFDeriv_whittaker_energy_le N u i x).trans
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (whittaker_energy_nonneg N x u)) (by omega))

/-- O'Connell, equation `if`: any order of differentiation of the triangular
weight retains an exponential tail in the energy. -/
theorem norm_iteratedFDeriv_whittaker_weight_exp_bound (N : ℕ) (u : TriangleCoordinates N)
    (n : ℕ) (x : TodaState N) :
    ‖iteratedFDeriv ℝ n (fun y => Real.exp (-whittakerEnergy N y u)) x‖ ≤
      ((n.factorial : ℝ) * (2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2))) *
        Real.exp (-(1 / 2 : ℝ) * whittakerEnergy N x u) := by
  apply (norm_iteratedFDeriv_whittaker_weight_le N u n x).trans
  have h := mul_le_mul_of_nonneg_left
    (PathLaws.pow_add_one_mul_exp_neg_le (whittakerEnergy N x u)
      (whittaker_energy_nonneg N x u) n) (show (0 : ℝ) ≤ n.factorial by positivity)
  convert h using 1 <;> ring

end PathLaws.Polymer.OCY

end
