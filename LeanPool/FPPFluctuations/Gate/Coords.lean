/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry

/-! # Euclidean geometry in the gate coordinates -/

public section

open IsotropicVariance IsotropicVariance.Paper
open IsotropicVariance.Paper.Proofs.Labels

namespace FPPFluctuations.Gate

open Strip

@[simp] theorem gate_lon_pt (u v : ℝ) : Pt.lon (pt u v) = u := rfl

theorem gate_trv_pt (u v : ℝ) : trv (pt u v) = v := by
  simp [trv, pt]

theorem gate_pt_ext {x y : Pt 1} (h₁ : Pt.lon x = Pt.lon y) (h₂ : trv x = trv y) :
    x = y := by
  apply WithLp.ofLp_injective
  apply Prod.ext h₁
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact h₂

theorem gate_dist_sq_lon_trv (x y : Pt 1) :
    dist x y ^ 2 = (Pt.lon x - Pt.lon y) ^ 2 + (trv x - trv y) ^ 2 := by
  rw [dist_sq_eq_lon_tr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rfl

theorem gate_abs_lon_sub_le_dist (x y : Pt 1) : |Pt.lon x - Pt.lon y| ≤ dist x y := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp
  rw [sq_abs, gate_dist_sq_lon_trv]
  exact le_add_of_nonneg_right (sq_nonneg _)

@[simp] theorem xi_gatePt (p : Pt 1) (θ u v : ℝ) : xi p θ (gatePt p θ u v) = u := by
  simp only [xi, gatePt, gate_lon_pt, gate_trv_pt]
  linear_combination u * Real.sin_sq_add_cos_sq θ

@[simp] theorem eta_gatePt (p : Pt 1) (θ u v : ℝ) : eta p θ (gatePt p θ u v) = v := by
  simp only [eta, gatePt, gate_lon_pt, gate_trv_pt]
  linear_combination v * Real.sin_sq_add_cos_sq θ

theorem gatePt_xi_eta (p : Pt 1) (θ : ℝ) (x : Pt 1) : gatePt p θ (xi p θ x) (eta p θ x) = x := by
  apply gate_pt_ext
  · simp only [gatePt, xi, eta, gate_lon_pt]
    linear_combination (Pt.lon x - Pt.lon p) * Real.sin_sq_add_cos_sq θ
  · simp only [gatePt, xi, eta, gate_trv_pt]
    linear_combination (trv x - trv p) * Real.sin_sq_add_cos_sq θ

@[simp] theorem xi_self (p : Pt 1) (θ : ℝ) : xi p θ p = 0 := by simp [xi]

@[simp] theorem eta_self (p : Pt 1) (θ : ℝ) : eta p θ p = 0 := by simp [eta]

/-- The coordinates `(ξ, η)` are Euclidean. -/
theorem dist_sq_eq_xi_eta (p : Pt 1) (θ : ℝ) (x y : Pt 1) :
    dist x y ^ 2 = (xi p θ x - xi p θ y) ^ 2 + (eta p θ x - eta p θ y) ^ 2 := by
  rw [gate_dist_sq_lon_trv]
  unfold xi eta
  linear_combination -((Pt.lon x - Pt.lon y) ^ 2 + (trv x - trv y) ^ 2) *
    Real.sin_sq_add_cos_sq θ

theorem gate_abs_xi_le_dist (p : Pt 1) (θ : ℝ) (x : Pt 1) : |xi p θ x| ≤ dist x p := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp
  rw [sq_abs, dist_sq_eq_xi_eta p θ, xi_self, eta_self, sub_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem gatePt_axis (p : Pt 1) (θ u : ℝ) : gatePt p θ u 0 = p + u • dirVec θ := by
  apply gate_pt_ext
  · simp [gatePt, dirVec]
  · have ht : trv (p + u • dirVec θ) = trv p + u * trv (dirVec θ) := rfl
    rw [ht]
    simp [gatePt, dirVec, gate_trv_pt]

end FPPFluctuations.Gate
