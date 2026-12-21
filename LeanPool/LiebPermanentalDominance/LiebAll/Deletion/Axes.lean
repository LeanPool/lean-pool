/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Slice

/-! # Orthogonal directions for a pair of unit linear forms -/

public section

namespace Lieb.Deletion

open Gaussian Matrix
open scoped ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] {a b : ι → ℂ} {r s : ℝ}

/-- Normalizing a direction with prescribed norm, including the zero case. -/
@[expose] noncomputable def axis (a : ι → ℂ) (r : ℝ) : ι → ℂ := (r : ℂ)⁻¹ • a

theorem reverse_dot (a b : ι → ℂ) : b ⬝ᵥ star a = conj (a ⬝ᵥ star b) := by
  simp [dotProduct, map_sum, map_mul, mul_comm]

theorem axis_dot (a b : ι → ℂ) (r : ℝ) :
    b ⬝ᵥ star (axis a r) = (r : ℂ)⁻¹ * (b ⬝ᵥ star a) := by
  rw [axis, star_smul, dotProduct_smul, smul_eq_mul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal]

theorem axis_self (ha : a ⬝ᵥ star a = (r : ℂ) ^ 2) :
    a ⬝ᵥ star (axis a r) = r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [axis]
  rw [axis_dot, ha, sq, inv_mul_cancel_left₀ (by exact_mod_cast hr)]

theorem axis_unit (ha : a ⬝ᵥ star a = (r : ℂ) ^ 2) :
    axis a r ⬝ᵥ star (axis a r) = 1 ∨ axis a r = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · right
    simp [axis]
  · left
    have h := axis_self ha
    rw [axis, smul_dotProduct, smul_eq_mul, ← axis, h, inv_mul_cancel₀
      (by exact_mod_cast hr)]

theorem axis_perp (ha : a ⬝ᵥ star a = (r : ℂ) ^ 2) (z : ι → ℂ) :
    a ⬝ᵥ perp (axis a r) z = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · have h : a = 0 := dotProduct_star_self_eq_zero.mp (by rw [dotProduct_comm, ha]; simp)
    rw [h, zero_dotProduct]
  · rw [perp, dotProduct_sub, dotProduct_smul, axis_self ha, axis, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    field_simp
    ring

theorem axis_orthogonal (hab : b ⬝ᵥ star a = 0) (s r : ℝ) :
    axis b s ⬝ᵥ star (axis a r) = 0 := by
  rw [axis_dot, axis, smul_dotProduct, hab, smul_zero, mul_zero]

theorem plane_apply (ha : a ⬝ᵥ star a = (r : ℂ) ^ 2) (hb : b ⬝ᵥ star b = (s : ℂ) ^ 2)
    (hab : b ⬝ᵥ star a = 0) (z : ι → ℂ) (w : Plane) :
    a ⬝ᵥ plane (axis a r) (axis b s) z w = w.1 * r ∧
    b ⬝ᵥ plane (axis a r) (axis b s) z w = w.2 * s := by
  have hba : a ⬝ᵥ star b = 0 := by rw [reverse_dot, hab, map_zero]
  have h₁ : a ⬝ᵥ star (axis b s) = 0 := by rw [axis_dot, hba, mul_zero]
  have h₂ : b ⬝ᵥ star (axis a r) = 0 := by rw [axis_dot, hab, mul_zero]
  have h₃ : a ⬝ᵥ perp (axis b s) (perp (axis a r) z) = 0 := by
    rw [perp, dotProduct_sub, axis_perp ha, dotProduct_smul, h₁, smul_zero, sub_zero]
  simp only [plane, dotProduct_add, dotProduct_smul, axis_self ha, axis_self hb, axis_perp hb,
    h₁, h₂, h₃, smul_eq_mul, mul_zero, zero_add, add_zero, and_self]

theorem phase (x : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ conj u * x = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, by simp⟩
  refine ⟨x / ‖x‖, ?_, ?_⟩
  · simp [div_self (norm_ne_zero_iff.mpr hx)]
  · rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (conj x),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hx)]

theorem aligned (ha : a ⬝ᵥ star a = 1) (hb : b ⬝ᵥ star b = 1) :
    ∃ b' : ι → ℂ, (∀ z, ‖b' ⬝ᵥ z‖ = ‖b ⬝ᵥ z‖) ∧ b' ⬝ᵥ star b' = 1 ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a ⬝ᵥ star b' = t := by
  obtain ⟨u,hu,hx⟩ := phase (a ⬝ᵥ star b)
  let b' := u • b
  let t := ‖a ⬝ᵥ star b‖
  have hb' : b' ⬝ᵥ star b' = 1 := by
    simp only [b', star_smul, smul_dotProduct, dotProduct_smul, hb, smul_eq_mul, mul_one,
      Complex.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
      Complex.ofReal_one]
  have ht : a ⬝ᵥ star b' = t := by
    rw [show b' = u • b from rfl, star_smul, dotProduct_smul, smul_eq_mul, Complex.star_def]
    exact hx
  refine ⟨b', ?_, hb', t, norm_nonneg _, ?_, ht⟩
  · intro z
    simp [b', smul_dotProduct, hu]
  · have h' : b' ⬝ᵥ star a = t := by rw [reverse_dot, ht, Complex.conj_ofReal]
    have he := dot_norm (a-b')
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ha, ht, h', hb'] at he
    have hf : 1-t-(t-1) = ∑ i, ‖(a-b') i‖^2 := by exact_mod_cast he
    linarith only [hf, Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg ‖(a-b') i‖)]

end Lieb.Deletion
