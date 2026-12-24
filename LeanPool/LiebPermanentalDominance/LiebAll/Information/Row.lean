/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Cost
public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Principal
import Mathlib.Tactic.FieldSimp

/-! # The per-row information estimate with a free tangent parameter -/

public section
namespace Lieb.Information
open Matrix Finset MeasureTheory Gaussian
open scoped ComplexOrder

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {t m v θ : ℝ}

omit [DecidableEq κ] in
theorem Model.cost_estimate {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {V : Matrix (Fin (n + 1)) κ ℂ}
    (h : Model (1 - t) (scaled t V) D)
    (ht : 0 < t) (hu : t < 1) (hv : ∀ i, V i ⬝ᵥ star (V i) = 1)
    (hg : Radial (test t m v)) (u : Fin (n + 1) → ℂ)
    (hθ : 0 ≤ θ) (hs : θ ≤ t * (1 - t)) :
    Integrable (fun z => correction (1-t) (scaled t V *ᵥ z) u) (stdComplexGaussian κ) ∧
    t*θ * (∑ j, ‖u j‖^2 * ((m+v)*(delMat j D).permanent.re - v*D.permanent.re)) ≤
      t^2 * (∫ z, correction (1-t) (scaled t V *ᵥ z) u ∂stdComplexGaussian κ) := by
  let T := fun j z => term (1-t) (scaled t V *ᵥ z) j
  have hc := sub_pos.mpr hu
  have hi (j) : Integrable (T j) (stdComplexGaussian κ) := h.term_int hc j
  have hj (j) := (hi j).const_mul (‖u j‖^2)
  have hsum := integrable_finsetSum univ (fun j _ => hj j)
  refine ⟨hsum.const_mul (1-t), ?_⟩
  change _ ≤ t^2 * (∫ z, (1-t) * ∑ j, ‖u j‖^2 * T j z ∂stdComplexGaussian κ)
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hj j]
  simp_rw [integral_const_mul]
  rw [← mul_assoc (t^2)]
  refine mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h.term_lower ht hu hv hg j)
      (sq_nonneg (‖u j‖))) (mul_nonneg ht.le hθ) |>.trans ?_
  apply mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hs ht.le])
  apply sum_nonneg
  intro j _
  refine mul_nonneg (sq_nonneg _) (integral_nonneg fun z => ?_)
  exact div_nonneg (weight_nonneg hc _) (sq_nonneg _)

theorem scaled_row {P B K a : ℝ} (hp : 0 < P) (ht : 0 < t)
    (h : t * θ * K ≤ (1 - 2 * (t * a)) * (P - B) + (t * a) ^ 2 * (P - (1 - t) * B)) :
    θ * (K/P) + (2*a*(1-B/P) - a^2*t*(t+(1-t)*(1-B/P))) ≤ (1-B/P)/t := by
  apply le_of_mul_le_mul_left _ (mul_pos ht hp)
  field_simp
  linarith

/-- One minus the single-deletion permanent ratio. -/
@[expose] noncomputable def deficit (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (t : ℝ) (i : Fin (n + 1)) := 1 - pathDelRatio A i t

theorem row {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ} (ha : A.PosSemidef)
    (hd : ∀ i, A i i = 1) (ht : 0 < t) (hu : t < 1) (hg : Radial (test t m v))
    (hθ : 0 ≤ θ) (hs : θ ≤ t * (1 - t)) (i : Fin (n + 2)) (a : ℝ) :
    θ * (∑ j, ‖offCol A i j‖^2 *
      ((m+v)*pathDelRatio₂ A i j t - v * pathDelRatio A i t)) +
    (2*a*deficit A t i - a^2*t*(t+(1-t)*deficit A t i)) ≤ deficit A t i / t := by
  obtain ⟨V,rfl⟩ := Frame.gram_repr ha
  let B := V * Vᴴ
  have hm := scaled_model ht V
  have hv (j) : erase V i j ⬝ᵥ star (erase V i j) = 1 := hd (i.succAbove j)
  have hdrop : Model (1-t) (scaled t (erase V i)) (delMat i (pathMat B t)) := hm.drop i
  obtain ⟨hi,he⟩ := hdrop.cost_estimate ht hu hv hg (offCol B i) hθ hs
  have h := he.trans (hm.square_integral (sub_pos.mpr hu) ha.isHermitian hd i hi a)
  have hp := one_pos.trans_le (one_le_permanent_pathMat ha hd ht.le hu.le)
  have hs' := scaled_row hp ht h
  rw [sum_div] at hs'
  simp_rw [mul_div_assoc, sub_div, mul_div_assoc] at hs'
  rw [← sub_div] at hs'
  exact hs'

end Lieb.Information
