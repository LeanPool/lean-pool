/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Diagonal
public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.CauchyInterlacing

/-! # Spectral coordinates for the covariance bound -/

public section

namespace Lieb.Frame
open Matrix Finset
open scoped ComplexOrder

variable {n : ℕ} {V X Y : Mat n} {p : Fin n → ℝ}

/-- The unitary eigenvector basis associated with a Hermitian matrix. -/
noncomputable abbrev basis {X : Mat n} (hX : X.IsHermitian) : Mat n := hX.eigenvectorUnitary

theorem basis_right (hX : X.IsHermitian) : basis hX * (basis hX)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

theorem basis_left (hX : X.IsHermitian) : (basis hX)ᴴ * basis hX = 1 := by
  rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

theorem spectral (hX : X.IsHermitian) :
    X = basis hX * diagonal (fun j => (hX.eigenvalues j : ℂ)) * (basis hX)ᴴ := by
  conv_lhs => rw [hX.spectral_theorem]
  simp [basis, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]

theorem rotate_gram (V : Mat n) (hX : X.IsHermitian) :
    (V * basis hX) * (V * basis hX)ᴴ = V * Vᴴ := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (basis hX), basis_right, one_mul]

theorem row_spectral (V : Mat n) (hX : X.IsHermitian) (i : Fin n) :
    row V X i = ∑ j, ‖(V * basis hX) i j‖^2 * hX.eigenvalues j := by
  have he : V * X * Vᴴ = V * basis hX * diagonal (fun j => (hX.eigenvalues j : ℂ)) *
      (V * basis hX)ᴴ := by
    conv_lhs => rw [spectral hX]
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [row, he, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply, mul_right_comm, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem eigen_mono (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : (Y - X).PosSemidef)
    (i : Fin n) : hX.eigenvalues i ≤ hY.eigenvalues i := by
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i
  obtain ⟨S,hdim,hs⟩ := exists_submodule_eigenvalues₀_le_reQuadForm hX k
  obtain ⟨x,hxs,hx,hy⟩ := exists_reQuadForm_le_eigenvalues₀ hY k S hdim
  have hp : 0 < ∑ j, ‖x j‖^2 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ j,pow_pos (norm_pos_iff.mpr hj) _⟩
  have hm := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hm
  exact le_of_mul_le_mul_right ((hs x hxs).trans ((sub_nonneg.mp hm).trans hy)) hp

/-- The log-volume bound given by summing the logarithms of one plus each eigenvalue. -/
@[expose] noncomputable def logVolume (hX : X.IsHermitian) :=
  ∑ j, Real.log (1 + hX.eigenvalues j)

theorem logVolume_le (hX : X.PosSemidef) (hY : Y.PosSemidef) (h : (Y - X).PosSemidef) :
    logVolume hX.isHermitian ≤ logVolume hY.isHermitian := by
  refine sum_le_sum fun j _ => Real.log_le_log ?_
    (add_le_add_right (eigen_mono _ _ h j) _)
  exact add_pos_of_pos_of_nonneg one_pos (hX.eigenvalues_nonneg j)

theorem covariance_lower (hd : ∀ i, (V * Vᴴ) i i = 1) (hX : X.PosSemidef)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) :
    logVolume hX.isHermitian - X.trace.re +
      (∑ i, gain (p i) (1 + row V X i)) ≤ Real.log (V * Vᴴ).permanent.re := by
  let h := hX.isHermitian
  let W := V * basis h
  have hw : W * Wᴴ = V * Vᴴ := rotate_gram V h
  have hd' (i) : (W * Wᴴ) i i = 1 := by rw [hw, hd]
  have hdiag := diagonal_lower hd' (x := fun j => 1 + h.eigenvalues j)
    (fun j => le_add_of_nonneg_right (hX.eigenvalues_nonneg j)) hp hu
  have he (i : Fin n) : (∑ j, ‖W i j‖^2 * (1 + h.eigenvalues j)) = 1 + row V X i := by
    have hn : (∑ j, ‖W i j‖^2) = 1 := by rw [← Phase.energy, row_energy W, hd', Complex.one_re]
    simp only [mul_add, mul_one, sum_add_distrib, hn, row_spectral V h]
    rfl
  have ht : X.trace.re = ∑ j, h.eigenvalues j := by
    simpa [Complex.re_sum] using congrArg Complex.re h.trace_eq_sum_eigenvalues
  simp only [he, hw, add_sub_cancel_left, sum_sub_distrib] at hdiag
  rw [ht]
  exact hdiag

end Lieb.Frame
