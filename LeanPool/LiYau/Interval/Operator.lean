/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Contraction
public import LeanPool.LiYau.Interval.Basis

/-! # The Neumann heat semigroup on L² -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval
noncomputable section

lemma norm_sq (f : H) : ‖f‖^2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp [pow_two]

lemma int_data (f : H) : Integrable f volume := (Lp.memLp f).integrable (by norm_num)

/-- View the positive-time heat integral of an L² function as an L² element. -/
def applyHeat (t : ℝ) (ht : 0 < t) (f : H) : H :=
  (heat_memLp ht (int_data f)).toLp (heat t f)

private lemma applyHeat_ae (t : ℝ) (ht : 0 < t) (f : H) :
    ⇑(applyHeat t ht f) =ᵐ[volume] heat t f :=
  (heat_memLp ht (int_data f)).coeFn_toLp

/-- The integral heat operator on L² at strictly positive time, as a linear map. -/
def linearHeat (t : ℝ) (ht : 0 < t) : H →ₗ[ℝ] H where
  toFun := applyHeat t ht
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [applyHeat_ae t ht (f+g),applyHeat_ae t ht f,applyHeat_ae t ht g,
      Lp.coeFn_add (applyHeat t ht f) (applyHeat t ht g)] with x he hf hg ha
    rw [he,ha,Pi.add_apply,hf,hg]
    unfold heat
    rw [← integral_add (row_integrable ht (int_data f) x) (row_integrable ht (int_data g) x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy,Pi.add_apply,mul_add]
  map_smul' := by
    intro a f
    apply Lp.ext
    change ⇑(applyHeat t ht (a • f)) =ᵐ[volume] ⇑(a • applyHeat t ht f)
    filter_upwards [applyHeat_ae t ht (a • f),applyHeat_ae t ht f,
      Lp.coeFn_smul a (applyHeat t ht f)] with x he hf ha
    rw [he,ha,Pi.smul_apply,smul_eq_mul,hf]
    unfold heat
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a f] with y hy
    rw [hy,Pi.smul_apply,smul_eq_mul,mul_left_comm]

lemma linearHeat_bound (t : ℝ) (ht : 0 < t) (f : H) :
    ‖linearHeat t ht f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq,norm_sq]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (heat_contraction ht (Lp.memLp f))
  exact (applyHeat_ae t ht f).mono fun x hx => congrArg (· ^ 2) hx

/-- The nonnegative-time semigroup, extended by the identity for t ≤ 0. -/
def P (t : ℝ) : H →L[ℝ] H :=
  if ht : 0 < t then (linearHeat t ht).mkContinuous 1 (linearHeat_bound t ht)
  else ContinuousLinearMap.id ℝ H

@[simp] theorem P_zero (f : H) : P 0 f = f := by simp [P]

theorem P_ae {t : ℝ} (ht : 0 < t) (f : H) : ⇑(P t f) =ᵐ[volume] heat t f := by
  rw [P,dite_eq_left ht]
  exact applyHeat_ae t ht f

theorem P_norm_le (t : ℝ) (f : H) : ‖P t f‖ ≤ ‖f‖ := by
  unfold P
  split
  · rename_i ht
    exact (linearHeat_bound t ht f).trans_eq (one_mul _)
  exact le_rfl

theorem P_dist_le (t : ℝ) (f g : H) : dist (P t f) (P t g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact P_norm_le _ _

theorem P_mode {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    P t (form.j (mode n)) = decay n t • form.j (mode n) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [decay]
  have he (x : X) : heat t (form.j (mode n)) x = wave n t x := by
    rw [← kernel_mode ht x n]
    apply integral_congr_ae
    filter_upwards [mode_value n] with y hy
    rw [hy]
  apply Lp.ext
  filter_upwards [P_ae ht (form.j (mode n)),Lp.coeFn_smul (decay n t) (form.j (mode n)),
    mode_value n] with x hx hs hv
  rw [hx,he,hs,Pi.smul_apply,smul_eq_mul,hv]
  rfl

theorem P_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P (s+t) = (P s).comp (P t) := by
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr mode_complete)
  rintro _ ⟨n,rfl⟩
  rw [ContinuousLinearMap.comp_apply,P_mode (add_nonneg hs ht),P_mode ht,map_smul,
    P_mode hs,decay_add,mul_comm, mul_smul]

end
end LiYau.Interval
