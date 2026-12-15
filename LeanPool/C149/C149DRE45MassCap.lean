/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45NormalizedPair

/-! DRE45 PROOF.md §4 C3/C4. The condition-four cap is derived from
ambient marginal order bounds and the actual normalized weighted pair.
No comparison C₀,C₁ or global support certificate is assumed. -/

@[expose] public section



noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE45MassCap

variable {k n : Type*} [Fintype k] [DecidableEq k]
  [Fintype n] [DecidableEq n]

/-- Orthonormal compression preserves both literal quadratic-form bounds;
therefore every genuine Hermitian eigenvalue remains in [m,4m]. -/
theorem compressed_spectral_interval
    (tau : Matrix k k ℂ) (F : Matrix k n ℂ) (m : ℝ)
    (hTau : tau.IsHermitian) (hF : Fᴴ * F = 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (4 * m) • (1 : Matrix k k ℂ)) :
    let hA := Matrix.isHermitian_conjTranspose_mul_mul F hTau
    ∀ i, m ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 4*m := by
  dsimp only
  let A : Matrix n n ℂ := Fᴴ * tau * F
  let hA : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul F hTau
  have hAlo : m • (1 : Matrix n n ℂ) ≤ A := by
    have hp := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same F
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hF] using hp
  have hAhi : A ≤ (4*m) • (1 : Matrix n n ℂ) := by
    have hp := (Matrix.le_iff.mp hhi).conjTranspose_mul_mul_same F
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hF] using hp
  intro i
  constructor
  · have hs := (algebraMap_le_iff_le_spectrum (a := A)
        hA.isSelfAdjoint).mp
        (by simpa only [Algebra.algebraMap_eq_smul_one] using hAlo)
    exact hs _ (hA.eigenvalues_mem_spectrum_real i)
  · have hs := (le_algebraMap_iff_spectrum_le (a := A)
        hA.isSelfAdjoint).mp
        (by simpa only [Algebra.algebraMap_eq_smul_one] using hAhi)
    exact hs _ (hA.eigenvalues_mem_spectrum_real i)


/-- C3 for the two actual eigenvalues, including the source factorization.
No order is imposed on the two eigenvalue labels. -/
theorem condition_four_C3
    (A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ)
    (hA : A.IsHermitian) (m : ℝ)
    (heig : ∀ i, m ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 4 * m) :
    (∀ i j, hA.eigenvalues i ≤ 4*hA.eigenvalues j) ∧
    25*A.det.re - 4*A.trace.re^2 =
      (4*hA.eigenvalues (.inl ()) - hA.eigenvalues (.inr ())) *
      (4*hA.eigenvalues (.inr ()) - hA.eigenvalues (.inl ())) ∧
    4*A.trace.re^2 ≤ 25*A.det.re := by
  have hratio : ∀ i j, hA.eigenvalues i ≤ 4*hA.eigenvalues j := by
    intro i j
    nlinarith [(heig i).2, (heig j).1]
  have ht : A.trace.re = hA.eigenvalues (.inl ()) + hA.eigenvalues (.inr ()) := by
    rw [hA.trace_eq_sum_eigenvalues]
    simp [Fintype.sum_sum_type]
  have hd : A.det.re = hA.eigenvalues (.inl ()) * hA.eigenvalues (.inr ()) := by
    rw [hA.det_eq_prod_eigenvalues]
    simp [Fintype.prod_sum_type]
  have hfactor : 25*A.det.re - 4*A.trace.re^2 =
      (4*hA.eigenvalues (.inl ()) - hA.eigenvalues (.inr ())) *
      (4*hA.eigenvalues (.inr ()) - hA.eigenvalues (.inl ())) := by
    rw [ht, hd]
    ring
  refine ⟨hratio, hfactor, ?_⟩
  have hp := mul_nonneg (sub_nonneg.mpr (hratio (.inr ()) (.inl ())))
    (sub_nonneg.mpr (hratio (.inl ()) (.inr ())))
  linarith


/-- Literal C4 scalar join. The product lower bound is an input here only;
the weighted-pair theorem below discharges it from ambient condition four. -/
theorem scalar_C4 (z x y : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hsum : x + y = z) (hprod : 4 * z / 25 ≤ x * y) :
    16/25 ≤ z ∧ z ≤ 1 ∧
    x ≤ (z + Real.sqrt (z*(z-16/25)))/2 ∧
    y ≤ (z + Real.sqrt (z*(z-16/25)))/2 := by
  have hquad : 4*x*y ≤ z^2 := by nlinarith [sq_nonneg (x-y)]
  have hzz : (16/25)*z ≤ z*z := by nlinarith
  have hd : 16/25 ≤ z := (mul_le_mul_iff_left₀ hz).mp (by simpa only [mul_comm] using hzz)
  have hxq : (2*x-z)^2 ≤ z*(z-16/25) := by
    have hid : (2*x-z)^2 = z^2-4*x*y := by rw [← hsum]; ring
    rw [hid]
    nlinarith
  have hyq : (2*y-z)^2 ≤ z*(z-16/25) := by
    have hid : (2*y-z)^2 = z^2-4*x*y := by rw [← hsum]; ring
    rw [hid]
    nlinarith
  have hxroot := Real.le_sqrt_of_sq_le hxq
  have hyroot := Real.le_sqrt_of_sq_le hyq
  exact ⟨hd, hz1, by linarith, by linarith⟩


/-- DRE45 C3/C4 for the actual normalized pair. m is any positive ambient
lower bound and the upper bound is exactly 4m. The conclusion proves, rather
than assumes, the normalized determinant/product cap and both oriented mass
caps. Only the source's pair and real-mass identities are supplied. -/
theorem weighted_pair_C3_C4
    (tau : Matrix k k ℂ) (U V : Matrix k Unit ℂ)
    (sigma t0 t1 omega x y m : ℝ)
    (hTau : tau.IsHermitian)
    (hUU : Uᴴ * U = 1) (hVV : Vᴴ * V = 1)
    (hUV : Uᴴ * V = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hWUV : Uᴴ * tau * V = 0)
    (hA : Uᴴ * tau * U = (t0 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hB : Vᴴ * tau * V = (t1 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hσ0 : 0 ≤ sigma) (hσ1 : sigma < 1)
    (hm : 0 < m)
    (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (4 * m) • (1 : Matrix k k ℂ))
    (hω : omega = (t0 + t1) / (1 - sigma ^ 2))
    (hx : x = t0 / omega) (hy : y = t1 / omega) :
    0 < t0 ∧ 0 < t1 ∧ 0 < omega ∧
    x+y = 1-sigma^2 ∧
    4/25 ≤ (x*y)/(1-sigma^2) ∧
    4*(1-sigma^2)/25 ≤ x*y ∧
    16/25 ≤ 1-sigma^2 ∧ 1-sigma^2 ≤ 1 ∧
    x ≤ ((1-sigma^2) + Real.sqrt ((1-sigma^2)*((1-sigma^2)-16/25)))/2 ∧
    y ≤ ((1-sigma^2) + Real.sqrt ((1-sigma^2)*((1-sigma^2)-16/25)))/2 := by
  let F := C149.DRE45NormalizedPair.pairOrthoFrame U V sigma
  let A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ := Fᴴ * tau * F
  let hAH : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul F hTau
  have hF : Fᴴ * F = 1 :=
    (C149.DRE45NormalizedPair.weighted_pair_C1 tau U V sigma t0 t1
      hTau hUU hVV hUV hWUV hA hB hσ0 hσ1).1
  have heig := compressed_spectral_interval tau F m hTau hF hlo hhi
  have hc3 := (condition_four_C3 A hAH m heig).2.2
  have ht0 : 0 < t0 := by
    have hp := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same U
    have hdiag := hp.diag_nonneg (i := ())
    have hr : 0 ≤ t0-m := by
      have hh : (0 : ℂ) ≤ (t0-m : ℝ) := by
        simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hUU, hA,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.real_smul] using hdiag
      exact_mod_cast hh
    linarith
  have ht1 : 0 < t1 := by
    have hp := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same V
    have hdiag := hp.diag_nonneg (i := ())
    have hr : 0 ≤ t1-m := by
      have hh : (0 : ℂ) ≤ (t1-m : ℝ) := by
        simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hVV, hB,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.real_smul] using hdiag
      exact_mod_cast hh
    linarith
  have hz : 0 < 1-sigma^2 := by nlinarith
  have hωpos : 0 < omega := by rw [hω]; exact div_pos (add_pos ht0 ht1) hz
  have hC2 := C149.DRE45NormalizedPair.weighted_pair_C2 tau U V sigma t0 t1
    hTau hUU hVV hUV hWUV hA hB hσ0 hσ1
  change A.trace = (((t0+t1)/(1-sigma^2) : ℝ) : ℂ) ∧
    A.det = (((t0*t1)/(1-sigma^2) : ℝ) : ℂ) at hC2
  have htrace : A.trace.re = omega := by rw [hC2.1]; simp only [Complex.ofReal_re, hω]
  have hdet : A.det.re = (t0*t1)/(1-sigma^2) := by rw [hC2.2]; rfl
  rw [htrace, hdet] at hc3
  have hC2n := C149.DRE45NormalizedPair.weighted_pair_C2_normalized tau U V
    sigma t0 t1 omega x y hTau hUU hVV hUV hWUV hA hB hσ0 hσ1
    ht0 ht1 hω hx hy
  change x+y = 1-sigma^2 ∧ _ at hC2n
  have hnorm : 4/25 ≤ (x*y)/(1-sigma^2) := by
    have hnum : x*y/(1-sigma^2) = ((t0*t1)/(1-sigma^2))/omega^2 := by
      rw [hx, hy]
      field_simp
    rw [hnum]
    apply (le_div_iff₀ (sq_pos_of_pos hωpos)).2
    nlinarith
  have hprod : 4*(1-sigma^2)/25 ≤ x*y := by
    have hh := (le_div_iff₀ hz).mp hnorm
    nlinarith
  have hcap := scalar_C4 (1-sigma^2) x y hz (by nlinarith [sq_nonneg sigma])
    hC2n.1 hprod
  exact ⟨ht0, ht1, hωpos, hC2n.1, hnorm, hprod, hcap⟩


end C149.DRE45MassCap
