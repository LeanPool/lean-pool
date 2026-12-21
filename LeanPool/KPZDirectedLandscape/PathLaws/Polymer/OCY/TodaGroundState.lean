/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaWhittaker
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaIntertwining
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Toda ground state -/

@[expose] public section

/-! # The zero-drift Toda ground state

Source: O'Connell 0910.0069, Section 2, equations `ior`, `i1`, and the
eigenvalue equation following them.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace PathLaws.Polymer.OCY

private noncomputable def zeroLink (N : ℕ) (x : TodaState (N + 1))
    (y : TodaState N) : ℝ :=
  Real.exp (-(∑ i : Fin (N + 1),
    (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))))

private theorem zeroLink_smooth (N : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (zeroLink N)) := by
  unfold zeroLink Function.uncurry
  fun_prop

private theorem weight_split (N : ℕ) (x : TodaState (N + 1))
    (u : TriangleCoordinates N) (y : TodaState N) :
    Real.exp (-whittakerEnergy (N + 1) x (triangleCoordinatesEquiv N (u, y))) =
      Real.exp (-whittakerEnergy N y u) * zeroLink N x y := by
  rw [whittaker_energy_succ_split, neg_add, Real.exp_add]
  rfl

private theorem scaled_weight_section_integrable (N : ℕ) (x : TodaState (N + 1))
    (y : TodaState N) (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : TriangleCoordinates N => Real.exp
      (-a * whittakerEnergy (N + 1) x (triangleCoordinatesEquiv N (u, y)))) := by
  have h := (whittaker_weight_integrable N y a ha).mul_const
    (Real.exp (-a * ∑ i : Fin (N + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))))
  convert h using 1
  funext u
  rw [whittaker_energy_succ_split, mul_add, Real.exp_add]

private theorem energy_nearby (N : ℕ) (x₀ x : TodaState (N + 1))
    (hx : x ∈ Metric.ball x₀ 1) (u : TriangleCoordinates N) (y : TodaState N) :
    Real.exp (-1) * whittakerEnergy (N + 1) x₀ (triangleCoordinatesEquiv N (u, y)) ≤
      whittakerEnergy (N + 1) x (triangleCoordinatesEquiv N (u, y)) := by
  have hnorm : ‖x - x₀‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hcoord (j : Fin (N + 2)) : |x j - x₀ j| ≤ 1 :=
    (norm_le_pi_norm (x - x₀) j).trans hnorm.le
  rw [whittaker_energy_succ_split, whittaker_energy_succ_split, mul_add]
  apply add_le_add
  · exact mul_le_of_le_one_left (whittaker_energy_nonneg N y u)
      (Real.exp_le_one_iff.mpr (by norm_num))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    apply add_le_add <;> apply Real.exp_le_exp.mpr
    · have h := (abs_le.mp (hcoord i.castSucc)).2
      linarith only [h]
    · have h := (abs_le.mp (hcoord i.succ)).1
      linarith only [h]

-- A fraction of the full triangular weight controls all lower-row terms.
private theorem link_lower_weight_locally_dominated (N : ℕ) (x₀ : TodaState (N + 1)) :
    ∃ g : TodaState N → ℝ, Integrable g ∧ (∀ y, 0 ≤ g y) ∧
      ∀ x ∈ Metric.ball x₀ 1, ∀ y,
        (∫ u : TriangleCoordinates N, Real.exp
          (-(1 / 2 : ℝ) * whittakerEnergy (N + 1) x
            (triangleCoordinatesEquiv N (u, y)))) ≤ g y := by
  let a : ℝ := Real.exp (-1) / 2
  have ha : 0 < a := div_pos (Real.exp_pos _) (by norm_num)
  let G : TriangleCoordinates N × TodaState N → ℝ := fun p =>
    Real.exp (-a * whittakerEnergy (N + 1) x₀ (triangleCoordinatesEquiv N p))
  have hi : Integrable G := (triangleCoordinatesEquiv_measurePreserving
    N).integrable_comp_of_integrable
    (whittaker_weight_integrable (N + 1) x₀ a ha)
  refine ⟨fun y => ∫ u, G (u, y), hi.integral_prod_right,
    fun y => integral_nonneg (fun u => Real.exp_nonneg _), ?_⟩
  intro x hx y
  apply integral_mono
    (scaled_weight_section_integrable N x y (1 / 2) (by norm_num))
    (scaled_weight_section_integrable N x₀ y a ha)
  intro u
  apply Real.exp_le_exp.mpr
  have h := energy_nearby N x₀ x hx u y
  dsimp only [a]
  linarith only [h]

-- The forward derivatives are derivatives of the same triangular integral.
private theorem link_forward_derivatives_locally_dominated (N : ℕ)
    (ψ : TodaState N → ℝ) (hψ : ∀ y, whittaker_value N y (ψ y))
    (m : ℕ) (x₀ : TodaState (N + 1)) :
    ∃ g : TodaState N → ℝ, Integrable g ∧
      ∀ x ∈ Metric.ball x₀ 1, ∀ y,
        ‖iteratedFDeriv ℝ m (fun z => zeroLink N z y * ψ y) x‖ ≤ g y := by
  obtain ⟨g, hg, _, hgb⟩ := link_lower_weight_locally_dominated N x₀
  let A : ℝ := (m.factorial : ℝ) * (2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 2))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨fun y => A * g y, hg.const_mul A, ?_⟩
  intro x hx y
  have hq : ContDiff ℝ ∞ (fun z => zeroLink N z y) :=
    (zeroLink_smooth N).comp (contDiff_id.prodMk contDiff_const)
  let W : TriangleCoordinates N → TodaState (N + 1) → ℝ := fun u z =>
    Real.exp (-whittakerEnergy (N + 1) z (triangleCoordinatesEquiv N (u, y)))
  have hnorm (u : TriangleCoordinates N) :
      ‖iteratedFDeriv ℝ m (W u) x‖ = Real.exp (-whittakerEnergy N y u) *
        ‖iteratedFDeriv ℝ m (fun z => zeroLink N z y) x‖ := by
    have heq : W u = fun z => Real.exp (-whittakerEnergy N y u) • zeroLink N z y :=
      funext fun z => weight_split N z u y
    rw [heq, iteratedFDeriv_const_smul_apply' (hq.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hi : Integrable (fun u => ‖iteratedFDeriv ℝ m (W u) x‖) := by
    simpa only [hnorm] using (hψ y).1.mul_const
      ‖iteratedFDeriv ℝ m (fun z => zeroLink N z y) x‖
  have heq : ‖iteratedFDeriv ℝ m (fun z => zeroLink N z y * ψ y) x‖ =
      ∫ u : TriangleCoordinates N, ‖iteratedFDeriv ℝ m (W u) x‖ := by
    have hf : (fun z => zeroLink N z y * ψ y) = fun z => ψ y • zeroLink N z y :=
      funext fun z => mul_comm _ _
    rw [hf, iteratedFDeriv_const_smul_apply' (hq.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (hψ y).2.1]
    simp_rw [hnorm]
    rw [integral_mul_const, ← (hψ y).2.2]
  rw [heq]
  calc
    _ ≤ ∫ u : TriangleCoordinates N, A * Real.exp (-(1 / 2 : ℝ) *
        whittakerEnergy (N + 1) x (triangleCoordinatesEquiv N (u, y))) := by
      apply integral_mono hi
        ((scaled_weight_section_integrable N x y (1 / 2) (by norm_num)).const_mul A)
      intro u
      exact norm_iteratedFDeriv_whittaker_weight_exp_bound (N + 1)
        (triangleCoordinatesEquiv N (u, y)) m x
    _ = A * ∫ u : TriangleCoordinates N, Real.exp (-(1 / 2 : ℝ) *
        whittakerEnergy (N + 1) x (triangleCoordinatesEquiv N (u, y))) := integral_const_mul _ _
    _ ≤ A * g y := mul_le_mul_of_nonneg_left (hgb x hx y) hA

-- The lower derivatives also retain half of the full triangular energy.
private theorem link_lower_derivatives_locally_dominated (N : ℕ)
    (ψ : TodaState N → ℝ) (hψ : ∀ y, whittaker_value N y (ψ y))
    (m : ℕ) (x₀ : TodaState (N + 1)) :
    ∃ g : TodaState N → ℝ, Integrable g ∧ (∀ y, 0 ≤ g y) ∧
      ∀ x ∈ Metric.ball x₀ 1, ∀ y,
        zeroLink N x y * ‖iteratedFDeriv ℝ m ψ y‖ ≤ g y := by
  obtain ⟨g, hg, hgn, hgb⟩ := link_lower_weight_locally_dominated N x₀
  let A : ℝ := (m.factorial : ℝ) * (2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 2))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨fun y => A * g y, hg.const_mul A, fun y => mul_nonneg hA (hgn y), ?_⟩
  intro x hx y
  have hD := (whittaker_values_iteratedFDeriv N ψ hψ).2 m y
  have hb : ‖iteratedFDeriv ℝ m ψ y‖ ≤ A *
      ∫ u : TriangleCoordinates N, Real.exp (-(1 / 2 : ℝ) * whittakerEnergy N y u) := by
    rw [hD, ← integral_const_mul]
    apply norm_integral_le_of_norm_le
      ((whittaker_weight_integrable N y (1 / 2) (by norm_num)).const_mul A)
    exact ae_of_all _ fun u => norm_iteratedFDeriv_whittaker_weight_exp_bound N u m y
  have hL : 0 ≤ ∑ i : Fin (N + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hweight : zeroLink N x y *
      (∫ u : TriangleCoordinates N, Real.exp (-(1 / 2 : ℝ) * whittakerEnergy N y u)) ≤
      ∫ u : TriangleCoordinates N, Real.exp (-(1 / 2 : ℝ) *
        whittakerEnergy (N + 1) x (triangleCoordinatesEquiv N (u, y))) := by
    rw [← integral_const_mul]
    apply integral_mono
      ((whittaker_weight_integrable N y (1 / 2) (by norm_num)).const_mul _)
      (scaled_weight_section_integrable N x y (1 / 2) (by norm_num))
    intro u
    dsimp only
    unfold zeroLink
    rw [← Real.exp_add, whittaker_energy_succ_split]
    apply Real.exp_le_exp.mpr
    linarith only [hL]
  calc
    _ ≤ zeroLink N x y * (A * ∫ u : TriangleCoordinates N,
        Real.exp (-(1 / 2 : ℝ) * whittakerEnergy N y u)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ = A * (zeroLink N x y * ∫ u : TriangleCoordinates N,
        Real.exp (-(1 / 2 : ℝ) * whittakerEnergy N y u)) := by ring
    _ ≤ A * g y := mul_le_mul_of_nonneg_left (hweight.trans (hgb x hx y)) hA

private theorem diagonal_hessian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x v : E) :
    iteratedFDeriv ℝ 2 f x (fun _ => v) =
      fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hd := hf.differentiable_iteratedFDeriv
    (show (1 : WithTop ℕ∞) < ∞ by exact_mod_cast ENat.natCast_lt_top 1) x
  simpa only [iteratedFDeriv_one_apply, Fin.tail] using
    (hd.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin 2 => v))

private theorem exists_smooth_cutoffs (N : ℕ) :
    ∃ (χ : ℕ → TodaState N → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ k, ContDiff ℝ ∞ (χ k) ∧ HasCompactSupport (χ k)) ∧
      (∀ k y, |χ k y| ≤ 1) ∧
      (∀ k m, m ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ m (χ k) y‖ ≤ C) ∧
      ∀ y, ∀ᶠ k in atTop, χ k =ᶠ[𝓝 y] 1 := by
  let b : ContDiffBump (0 : TodaState N) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let B (k : ℕ) : ContDiffBump (0 : TodaState N) :=
    ⟨k + 1, 2 * (k + 1), by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩
  obtain ⟨C, hC, hb⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff 2
  refine ⟨fun k => B k, C, hC, fun k => ⟨(B k).contDiff, (B k).hasCompactSupport⟩,
    fun k y => ?_, ?_, ?_⟩
  · exact (abs_of_nonneg (B k).nonneg).trans_le (B k).le_one
  · intro k m hm y
    let A : TodaState N →L[ℝ] TodaState N := (k + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ _
    have hA : ‖A‖ ≤ 1 := by
      apply A.opNorm_le_bound zero_le_one
      intro z
      simp only [A, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos (show (0 : ℝ) < k + 1 by positivity), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg z) ((inv_le_one₀ (by positivity)).2
        (le_add_of_nonneg_left (Nat.cast_nonneg k)))
    have heq : (B k : TodaState N → ℝ) = (b : TodaState N → ℝ) ∘ A := by
      funext z
      simp only [ContDiffBump.apply, B, b, Function.comp_apply, A,
        smul_apply, ContinuousLinearMap.id_apply, sub_zero, inv_one, one_smul]
      congr 1
      field_simp
    change ‖iteratedFDeriv ℝ m (B k : TodaState N → ℝ) y‖ ≤ C
    rw [heq, A.iteratedFDeriv_comp_right b.contDiff y (by exact_mod_cast le_top)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    apply (mul_le_mul_of_nonneg_left
      (show (∏ _ : Fin m, ‖A‖) ≤ 1 from Finset.prod_le_one₀ (fun _ _ => norm_nonneg A)
        (fun _ _ => hA))
        (norm_nonneg _)).trans
    rw [mul_one]
    exact hb m hm (A y)
  · intro y
    filter_upwards [eventually_gt_atTop (⌈‖y‖⌉₊)] with k hk
    apply (B k).eventuallyEq_one_of_mem_ball
    rw [Metric.mem_ball, dist_zero_right]
    change ‖y‖ < (k : ℝ) + 1
    have h := (Nat.cast_le (α := ℝ)).mpr hk.le
    exact lt_of_le_of_lt ((Nat.le_ceil ‖y‖).trans h) (lt_add_one _)

private noncomputable def todaOperator (N : ℕ) (f : TodaState N → ℝ)
    (_hf : ContDiff ℝ ∞ f) (x : TodaState N) : ℝ :=
  (∑ i : Fin (N + 1), fderiv ℝ
    (fun z => fderiv ℝ f z (Pi.single i 1)) x (Pi.single i 1)) -
      2 * (∑ i : Fin N, Real.exp (x i.succ - x i.castSucc)) * f x

private theorem hessian_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => f w * g w) z v) x v =
      g x * fderiv ℝ (fun z => fderiv ℝ f z v) x v +
        2 * fderiv ℝ f x v * fderiv ℝ g x v +
          f x * fderiv ℝ (fun z => fderiv ℝ g z v) x v := by
  have hdf : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (by simp only [ENat.coe_top_add_one, le_refl])).clm_apply contDiff_const
  have hdg : ContDiff ℝ ∞ (fun z => fderiv ℝ g z v) :=
    (hg.fderiv_right (by simp only [ENat.coe_top_add_one, le_refl])).clm_apply contDiff_const
  have hd (z) : fderiv ℝ (fun w => f w * g w) z v =
      f z * fderiv ℝ g z v + g z * fderiv ℝ f z v := by
    rw [fderiv_fun_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
    rfl
  simp_rw [hd]
  rw [fderiv_fun_add (f := fun z => f z * fderiv ℝ g z v)
    (g := fun z => g z * fderiv ℝ f z v)
    ((hf.differentiable (by simp) x).mul (hdg.differentiable (by simp) x))
    ((hg.differentiable (by simp) x).mul (hdf.differentiable (by simp) x)),
    fderiv_fun_mul (hf.differentiable (by simp) x) (hdg.differentiable (by simp) x),
    fderiv_fun_mul (hg.differentiable (by simp) x) (hdf.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem todaOperator_mul (N : ℕ) (f g : TodaState N → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : TodaState N) :
    todaOperator N (fun y => f y * g y) (hf.mul hg) x = g x * todaOperator N f hf x +
      ∑ i : Fin (N + 1), (2 * fderiv ℝ f x (Pi.single i 1) *
        fderiv ℝ g x (Pi.single i 1) +
          f x * fderiv ℝ (fun z => fderiv ℝ g z (Pi.single i 1)) x (Pi.single i 1)) := by
  unfold todaOperator
  simp_rw [hessian_mul f g hf hg, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem coordinate_hessian_bound (N : ℕ) (f : TodaState N → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : TodaState N) (i : Fin (N + 1)) :
    ‖fderiv ℝ (fun z => fderiv ℝ f z (Pi.single i 1)) x (Pi.single i 1)‖ ≤
      ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← diagonal_hessian f hf]
  simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ 2 f x).le_opNorm (fun _ => Pi.single i 1)

-- Local envelopes justify the actual upper-row second derivatives in `ior`.
private theorem link_hessian_integral (N : ℕ) (ψ : TodaState N → ℝ)
    (hψ : ∀ y, whittaker_value N y (ψ y)) (hs : ContDiff ℝ ∞ ψ)
    (Ψ : TodaState (N + 1) → ℝ) (hΨ : ∀ x, whittaker_value (N + 1) x (Ψ x))
    (hS : ContDiff ℝ ∞ Ψ) (x : TodaState (N + 1)) (v : TodaState (N + 1)) :
    Integrable (fun y => fderiv ℝ
      (fun z => fderiv ℝ (fun w => zeroLink N w y) z v) x v * ψ y) ∧
      fderiv ℝ (fun z => fderiv ℝ Ψ z v) x v =
        ∫ y, fderiv ℝ (fun z => fderiv ℝ (fun w => zeroLink N w y) z v) x v * ψ y := by
  let F : TodaState (N + 1) → TodaState N → ℝ := fun z y => zeroLink N z y * ψ y
  have hc : ContDiff ℝ ∞ (Function.uncurry F) :=
    (zeroLink_smooth N).mul (hs.comp contDiff_snd)
  have hi (z) : Integrable (F z) := (whittaker_value_succ_integral N z ψ hψ (Ψ z) (hΨ z)).1
  obtain ⟨hdi, hd⟩ := MeasureTheory.iteratedFDeriv_integral_of_locally_dominated volume F hc hi
    (link_forward_derivatives_locally_dominated N ψ hψ)
  have heq : Ψ = fun z => ∫ y, F z y := funext fun z =>
    (whittaker_value_succ_integral N z ψ hψ (Ψ z) (hΨ z)).2
  have heval := (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin 2 => TodaState (N + 1)) ℝ (fun _ => v)).integrable_comp (hdi 2 x)
  have hmul (y) : iteratedFDeriv ℝ 2 (fun z => F z y) x (fun _ => v) =
      fderiv ℝ (fun z => fderiv ℝ (fun w => zeroLink N w y) z v) x v * ψ y := by
    have hq : ContDiff ℝ ∞ (fun z => zeroLink N z y) :=
      (zeroLink_smooth N).comp (contDiff_id.prodMk contDiff_const)
    have hf : (fun z => F z y) = fun z => ψ y • zeroLink N z y :=
      funext fun z => mul_comm _ _
    rw [hf, iteratedFDeriv_const_smul_apply' (hq.contDiffAt.of_le (by norm_num))]
    simp only [smul_apply, smul_eq_mul]
    rw [diagonal_hessian _ hq]
    exact mul_comm _ _
  refine ⟨heval.congr (ae_of_all _ hmul), ?_⟩
  have h := congrArg (fun A => A (fun _ : Fin 2 => v)) (hd 2 x)
  rw [ContinuousMultilinearMap.integral_apply (hdi 2 x), ← heq, diagonal_hessian Ψ hS] at h
  exact h.trans (integral_congr_ae (ae_of_all _ hmul))

private theorem compact_link_hessian_integral (N : ℕ) (f : TodaState N → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (x : TodaState (N + 1)) (v : TodaState (N + 1)) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => ∫ y, zeroLink N w y * f y) z v) x v =
      ∫ y, fderiv ℝ (fun z => fderiv ℝ (fun w => zeroLink N w y) z v) x v * f y := by
  let F : TodaState (N + 1) → TodaState N → ℝ := fun z y => zeroLink N z y * f y
  have hc : ContDiff ℝ ∞ (Function.uncurry F) :=
    (zeroLink_smooth N).mul (hf.comp contDiff_snd)
  obtain ⟨hi, hb⟩ := MeasureTheory.compact_family_derivatives_locally_dominated volume F hc
    (tsupport f) hfc (fun z y hy => by
      dsimp only [F]
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])
  have hG := MeasureTheory.contDiff_integral_of_locally_dominated volume F hc hi hb
  obtain ⟨hdi, hd⟩ := MeasureTheory.iteratedFDeriv_integral_of_locally_dominated volume F hc hi hb
  have h := congrArg (fun A => A (fun _ : Fin 2 => v)) (hd 2 x)
  rw [ContinuousMultilinearMap.integral_apply (hdi 2 x), diagonal_hessian _ hG] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  have hq : ContDiff ℝ ∞ (fun z => zeroLink N z y) :=
    (zeroLink_smooth N).comp (contDiff_id.prodMk contDiff_const)
  have heq : (fun z => F z y) = fun z => f y • zeroLink N z y :=
    funext fun z => mul_comm _ _
  dsimp only
  rw [heq, iteratedFDeriv_const_smul_apply' (hq.contDiffAt.of_le (by norm_num))]
  simp only [smul_apply, smul_eq_mul]
  rw [diagonal_hessian _ hq]
  exact mul_comm _ _

private theorem integral_mul_cutoff_tendsto (N : ℕ) (f : TodaState N → ℝ)
    (hi : Integrable f) (χ : ℕ → TodaState N → ℝ) (hc : ∀ k, Continuous (χ k))
    (hb : ∀ k y, |χ k y| ≤ 1) (he : ∀ y, ∀ᶠ k in atTop, χ k =ᶠ[𝓝 y] 1) :
    Tendsto (fun k => ∫ y, f y * χ k y) atTop (𝓝 (∫ y, f y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
  · exact Eventually.of_forall fun k => hi.aestronglyMeasurable.mul (hc k).aestronglyMeasurable
  · exact Eventually.of_forall fun k => ae_of_all _ fun y => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb k y)
  · exact hi.norm
  · apply ae_of_all
    intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [he y] with k hk
    rw [show χ k y = 1 from hk.eq_of_nhds, mul_one]

private theorem coordinate_derivative_bound (N : ℕ) (f : TodaState N → ℝ)
    (x : TodaState N) (i : Fin (N + 1)) :
    ‖fderiv ℝ f x (Pi.single i 1)‖ ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  simpa only [norm_iteratedFDeriv_one, Pi.norm_single, norm_one, mul_one] using
    (fderiv ℝ f x).le_opNorm (Pi.single i 1)

-- Both kinds of cutoff error vanish: the gradient cross terms and the cutoff Hessians.
private theorem cutoff_operator_integral_tendsto_zero (N : ℕ) (ψ : TodaState N → ℝ)
    (hψ : ∀ y, whittaker_value N y (ψ y)) (hs : ContDiff ℝ ∞ ψ)
    (hz : ∀ y, todaOperator N ψ hs y = 0) (χ : ℕ → TodaState N → ℝ) (C : ℝ)
    (hc : ∀ k, ContDiff ℝ ∞ (χ k) ∧ HasCompactSupport (χ k))
    (hb : ∀ k m, m ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ m (χ k) y‖ ≤ C)
    (he : ∀ y, ∀ᶠ k in atTop, χ k =ᶠ[𝓝 y] 1) (x : TodaState (N + 1)) :
    Tendsto (fun k => ∫ y, zeroLink N x y *
      todaOperator N (fun z => ψ z * χ k z) (hs.mul (hc k).1) y)
      atTop (𝓝 0) := by
  obtain ⟨g₀, hg₀, hn₀, hb₀⟩ := link_lower_derivatives_locally_dominated N ψ hψ 0 x
  obtain ⟨g₁, hg₁, hn₁, hb₁⟩ := link_lower_derivatives_locally_dominated N ψ hψ 1 x
  let bound : TodaState N → ℝ := fun y =>
    ∑ _ : Fin (N + 1), (2 * g₁ y * C + g₀ y * C)
  have hbound : Integrable bound := integrable_finsetSum Finset.univ fun _ _ =>
    ((hg₁.const_mul 2).mul_const C).add (hg₀.mul_const C)
  have hmem : x ∈ Metric.ball x 1 := Metric.mem_ball_self zero_lt_one
  have hbi (k y) : ‖zeroLink N x y *
      todaOperator N (fun z => ψ z * χ k z) (hs.mul (hc k).1) y‖ ≤ bound y := by
    rw [todaOperator_mul N ψ (χ k) hs (hc k).1, hz y, mul_zero, zero_add, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have h₀ : zeroLink N x y * ‖ψ y‖ ≤ g₀ y := by
      simpa only [norm_iteratedFDeriv_zero] using hb₀ x hmem y
    have h₁ : zeroLink N x y * ‖fderiv ℝ ψ y (Pi.single i 1)‖ ≤ g₁ y :=
      (mul_le_mul_of_nonneg_left (coordinate_derivative_bound N ψ y i)
        (show 0 ≤ zeroLink N x y from Real.exp_nonneg _)).trans (hb₁ x hmem y)
    have hc₁ := (coordinate_derivative_bound N (χ k) y i).trans (hb k 1 (by omega) y)
    have hc₂ := (coordinate_hessian_bound N (χ k) (hc k).1 y i).trans (hb k 2 le_rfl y)
    calc
      _ ≤ 2 * (zeroLink N x y * ‖fderiv ℝ ψ y (Pi.single i 1)‖) *
          ‖fderiv ℝ (χ k) y (Pi.single i 1)‖ +
            (zeroLink N x y * ‖ψ y‖) *
              ‖fderiv ℝ (fun z => fderiv ℝ (χ k) z (Pi.single i 1)) y (Pi.single i 1)‖ := by
        rw [mul_add]
        apply (norm_add_le _ _).trans
        simp only [norm_mul, Real.norm_of_nonneg (show 0 ≤ zeroLink N x y from Real.exp_nonneg _),
          Real.norm_two]
        ring_nf
        exact le_rfl
      _ ≤ 2 * g₁ y * C + g₀ y * C :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hc₁
          (norm_nonneg _) (mul_nonneg (by norm_num) (hn₁ y)))
          (mul_le_mul h₀ hc₂ (norm_nonneg _) (hn₀ y))
  have hmeas (k) : AEStronglyMeasurable
      (fun y => zeroLink N x y *
        todaOperator N (fun z => ψ z * χ k z) (hs.mul (hc k).1) y) volume := by
    have h := (toda_link_operator_intertwining N 0 (fun z => ψ z * χ k z)
      (hs.mul (hc k).1) (hc k).2.mul_left).2.1 x
    simpa only [zero_mul, zero_sub, zeroLink, todaOperator] using h.aestronglyMeasurable
  have hlim (y) : Tendsto
      (fun k => zeroLink N x y *
        todaOperator N (fun z => ψ z * χ k z) (hs.mul (hc k).1) y) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he y] with k hk
    have heq : (fun z => ψ z * χ k z) =ᶠ[𝓝 y] ψ :=
      hk.mono fun z hzk => by
        change ψ z * χ k z = ψ z
        simp only [Pi.one_apply] at hzk
        rw [hzk, mul_one]
    have hd (i : Fin (N + 1)) :
        fderiv ℝ (fun z => fderiv ℝ (fun w => ψ w * χ k w) z (Pi.single i 1)) y (Pi.single i 1) =
          fderiv ℝ (fun z => fderiv ℝ ψ z (Pi.single i 1)) y (Pi.single i 1) := by
      rw [← diagonal_hessian _ (hs.mul (hc k).1), ← diagonal_hessian ψ hs,
        (heq.iteratedFDeriv ℝ 2).eq_of_nhds]
    simp only [todaOperator, heq.eq_of_nhds, hd]
    exact ((congrArg (fun r => zeroLink N x y * r) (hz y)).trans (mul_zero _)).symm
  have h := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas) (Eventually.of_forall fun k => ae_of_all _ (hbi k))
    hbound (ae_of_all _ hlim)
  simpa only [integral_zero] using h

private theorem whittaker_zero_equation (N : ℕ) :
    ∀ (Ψ : TodaState N → ℝ), (∀ x, whittaker_value N x (Ψ x)) →
      ∀ hS : ContDiff ℝ ∞ Ψ, ∀ x, todaOperator N Ψ hS x = 0 := by
  induction N with
  | zero =>
    intro Ψ hΨ _ x
    -- The one-coordinate zero-drift function in `if` is the constant one.
    have heq : Ψ = fun _ => 1 := funext fun y => (whittaker_value_zero_iff y (Ψ y)).mp (hΨ y)
    simp only [heq, todaOperator, fderiv_const_apply, zero_apply,
      Finset.sum_const_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_mul, sub_zero]
  | succ N ih =>
    intro Ψ hΨ hS x
    obtain ⟨ψ, hψ, hs⟩ := exists_smooth_whittaker_values N
    have hz := ih ψ hψ hs
    obtain ⟨χ, C, _, hc, hb, hdb, he⟩ := exists_smooth_cutoffs N
    let G : ℕ → TodaState (N + 1) → ℝ := fun k z => ∫ y, zeroLink N z y * (ψ y * χ k y)
    have hG (k) : ContDiff ℝ ∞ (G k) := by
      have h := (toda_link_operator_intertwining N 0 (fun z => ψ z * χ k z)
        (hs.mul (hc k).1) (hc k).2.mul_left).2.2.1
      simpa only [zero_mul, zero_sub, zeroLink, G] using h
    -- Differentiation under `ior` identifies each actual upper-row Hessian.
    have hj (j : Fin (N + 2)) := link_hessian_integral N ψ hψ hs Ψ hΨ hS x (Pi.single j 1)
    -- Each cutoff Hessian converges to the corresponding Whittaker Hessian.
    have hesslim (j : Fin (N + 2)) :
        Tendsto (fun k => fderiv ℝ (fun z => fderiv ℝ (G k) z (Pi.single j 1)) x (Pi.single j 1))
          atTop (𝓝 (fderiv ℝ (fun z => fderiv ℝ Ψ z (Pi.single j 1)) x (Pi.single j 1))) := by
      have h := integral_mul_cutoff_tendsto N _ (hj j).1 χ (fun k => (hc k).1.continuous) hb he
      simp only [G, compact_link_hessian_integral N _ (hs.mul (hc _).1) (hc _).2.mul_left,
        (hj j).2, mul_assoc] at h ⊢
      exact h
    have hvalue : Tendsto (fun k => G k x) atTop (𝓝 (Ψ x)) := by
      obtain ⟨hi, hv⟩ := whittaker_value_succ_integral N x ψ hψ (Ψ x) (hΨ x)
      have h := integral_mul_cutoff_tendsto N _ hi χ (fun k => (hc k).1.continuous) hb he
      simpa only [G, hv, zeroLink, mul_assoc] using h
    have hleft : Tendsto (fun k => todaOperator (N + 1) (G k) (hG k) x)
        atTop (𝓝 (todaOperator (N + 1) Ψ hS x)) :=
      (tendsto_finsetSum Finset.univ (fun j _ => hesslim j)).sub
        (tendsto_const_nhds.mul hvalue)
    -- Apply compact-test `i1`; the lower equation leaves only cutoff errors.
    have hid (k) : todaOperator (N + 1) (G k) (hG k) x =
        ∫ y, zeroLink N x y * todaOperator N (fun z => ψ z * χ k z) (hs.mul (hc k).1) y := by
      have h := (toda_link_operator_intertwining N 0 (fun z => ψ z * χ k z)
        (hs.mul (hc k).1) (hc k).2.mul_left).2.2.2 x
      simpa only [zero_mul, zero_sub, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
        zeroLink, todaOperator, G] using h
    have hright := cutoff_operator_integral_tendsto_zero N ψ hψ hs hz χ C hc hdb he x
    have hzero : Tendsto (fun k => todaOperator (N + 1) (G k) (hG k) x) atTop (𝓝 0) :=
      hright.congr' (Eventually.of_forall fun k => (hid k).symm)
    exact tendsto_nhds_unique hleft hzero

/-- O'Connell, Section 2, the eigenvalue equation following `ior` and `i1`:
at zero drift the smooth positive guarded Whittaker function is annihilated
by the Toda Hamiltonian. Lean rank `N` has `N + 1` coordinates. -/
theorem exists_smooth_whittaker_ground_state (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ x, whittaker_value N x (ψ x)) ∧
      ∀ x, (∑ i : Fin (N + 1), fderiv ℝ
        (fun z => fderiv ℝ ψ z (Pi.single i 1)) x (Pi.single i 1)) -
          2 * (∑ i : Fin N, Real.exp (x i.succ - x i.castSucc)) * ψ x = 0 := by
  obtain ⟨ψ, hψ, hs⟩ := exists_smooth_whittaker_values N
  exact ⟨ψ, hs, hψ, whittaker_zero_equation N ψ hψ hs⟩

end PathLaws.Polymer.OCY

end
