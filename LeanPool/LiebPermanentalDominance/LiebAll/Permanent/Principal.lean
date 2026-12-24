/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Thin

/-! # Principal-set expansion and monotonicity under thinning -/

public section

namespace Lieb.Frame
open Matrix Finset MeasureTheory
open scoped ComplexOrder
variable {n : ℕ} {V A : Mat n} {p q : Fin n → ℝ}

/-- The real permanent of the principal submatrix indexed by S. -/
@[expose] noncomputable def principal (A : Mat n) (S : Finset (Fin n)) :=
  (A.submatrix (Subtype.val : S → Fin n) Subtype.val).permanent.re

/-- The independent selection probability of the subset S under coordinate probabilities q. -/
@[expose] noncomputable def subsetWeight (q : Fin n → ℝ) (S : Finset (Fin n)) :=
  (∏ i ∈ S, q i) * ∏ i ∈ univ \ S, (1 - q i)

theorem principal_le (ha : A.PosSemidef) (hd : ∀ i, A i i = 1) (S : Finset (Fin n)) :
    principal A S ≤ A.permanent.re := by
  let e := (Fintype.equivFin S).symm
  unfold principal
  rw [← permanent_submatrix_equiv e]
  exact permanent_submatrix_le_of_corr ha hd e

theorem subsetWeight_sum (q : Fin n → ℝ) : ∑ S, subsetWeight q S = 1 := by
  have h := prod_add q (fun i => 1 - q i) univ
  simpa [subsetWeight] using h.symm

theorem integrand_expand (V : Mat n) (q : Fin n → ℝ) (z : Fin n → ℂ) :
    integrand V q z = ∑ S, subsetWeight q S * ∏ i ∈ S, ‖(V *ᵥ z) i‖^2 := by
  unfold integrand
  simp_rw [fun i => add_comm (1 - q i) (q i * ‖(V *ᵥ z) i‖^2)]
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, subsetWeight, mul_right_comm]

theorem principal_integral (V : Mat n) (S : Finset (Fin n)) :
    Integrable (fun z => ∏ i ∈ S, ‖(V *ᵥ z) i‖^2) (stdComplexGaussian (Fin n)) ∧
    ∫ z, ∏ i ∈ S, ‖(V *ᵥ z) i‖^2 ∂stdComplexGaussian (Fin n) =
      principal (V * Vᴴ) S := by
  let u := fun i : S => V i
  simp_rw [prod_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)]
  constructor
  · refine (integrable_wick u u).re.congr (ae_of_all _ fun z => ?_)
    have he : (∏ i, (∑ r, u i r * z r) * star (∑ r, u i r * z r)) =
        (↑(∏ i : S, ‖(V *ᵥ z) i‖^2) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine prod_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rfl
    exact (congrArg Complex.re he).trans (Complex.ofReal_re _)
  · exact integral_prod_norm_sq_eq_permanent_re u (fun _ _ => rfl)

theorem thin_eq_sum (V : Mat n) (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 1) :
    (thin (V * Vᴴ) q).permanent.re = ∑ S, subsetWeight q S * principal (V * Vᴴ) S := by
  rw [← (integral_thin V hq hu).2]
  simp_rw [integrand_expand]
  rw [integral_finsetSum _ (fun S _ => (principal_integral V S).1.const_mul _)]
  exact sum_congr rfl fun S _ => by rw [integral_const_mul, (principal_integral V S).2]

theorem gram_repr (ha : A.PosSemidef) : ∃ V : Mat n, A = V * Vᴴ := by
  obtain ⟨v,hv⟩ := exists_gram_of_posSemidef ha
  exact ⟨Matrix.of v, Matrix.ext hv⟩

theorem thin_le (ha : A.PosSemidef) (hd : ∀ i, A i i = 1) (hq : ∀ i, 0 ≤ q i)
    (hu : ∀ i, q i ≤ 1) : (thin A q).permanent.re ≤ A.permanent.re := by
  obtain ⟨V,rfl⟩ := gram_repr ha
  rw [thin_eq_sum V hq hu]
  calc
    _ ≤ ∑ S, subsetWeight q S * (V * Vᴴ).permanent.re := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (principal_le ha hd S) ?_
      exact mul_nonneg (prod_nonneg fun i _ => hq i)
        (prod_nonneg fun i _ => sub_nonneg.mpr (hu i))
    _ = _ := by rw [← sum_mul, subsetWeight_sum, one_mul]


theorem thin_twice (hd : ∀ i, A i i = 1) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) :
    thin (thin A q) p = thin A (fun i => q i * p i) := by
  ext i j : 1
  by_cases hij : i = j
  · subst j
    rw [thin_diag (thin_diag hd hq) hp, thin_diag hd (fun l => mul_nonneg (hq l) (hp l))]
  · simp only [thin, Matrix.add_apply, diagonal_apply_ne _ hij, add_zero, Phase.scale,
      of_apply, Real.sqrt_mul (hq _), Complex.ofReal_mul]
    ring

theorem thin_mono (ha : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ q i) (hu : ∀ i, q i ≤ 1) :
    (thin A p).permanent.re ≤ (thin A q).permanent.re := by
  obtain ⟨V,rfl⟩ := gram_repr ha
  have hq (i) := (hp i).trans (hle i)
  let t := fun i => p i / q i
  have ht (i) : 0 ≤ t i := div_nonneg (hp i) (hq i)
  have hu' (i) : t i ≤ 1 := div_le_one_of_le₀ (hle i) (hq i)
  have he : (fun i => q i * t i) = p := by
    funext i
    rcases (hq i).eq_or_lt with h|h
    · have hi := le_antisymm ((hle i).trans_eq h.symm) (hp i)
      simp [← h, hi]
    · exact mul_div_cancel₀ _ h.ne'
  have h := thin_le (thin_psd V hu) (thin_diag hd hq) ht hu'
  rwa [thin_twice hd ht hq, he] at h

theorem rowSq_thin (A : Mat n) (hq : ∀ i, 0 ≤ q i) (i : Fin n) :
    (∑ j, off (thin A q) i j) = rowSq A q i := by
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [off, h]
  · simp only [off, ite_eq_right h, thin, Matrix.add_apply, diagonal_apply_ne _ h, add_zero,
      Phase.scale, of_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq _)]
    ring

end Lieb.Frame
