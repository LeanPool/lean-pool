/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45NormalizedPair

/-! Generalization of DRE45 PROOF.md §4 C3/C4. The spectral-ratio cap is derived from
ambient marginal order bounds and the actual normalized weighted pair.
No comparison C₀,C₁ or global support certificate is assumed. -/

@[expose] public section



noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.GeneralEarlyMassCap

variable {k n : Type*} [Fintype k] [DecidableEq k]
  [Fintype n] [DecidableEq n]

/-- Orthonormal compression preserves both literal quadratic-form bounds;
therefore every genuine Hermitian eigenvalue remains in [lo,hi]. -/
theorem compressed_spectral_interval
    (tau : Matrix k k ℂ) (F : Matrix k n ℂ) (lo hi : ℝ)
    (hTau : tau.IsHermitian) (hF : Fᴴ * F = 1)
    (hlo : lo • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ hi • (1 : Matrix k k ℂ)) :
    let hA := Matrix.isHermitian_conjTranspose_mul_mul F hTau
    ∀ i, lo ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ hi := by
  dsimp only
  let A : Matrix n n ℂ := Fᴴ * tau * F
  let hA : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul F hTau
  have hAlo : lo • (1 : Matrix n n ℂ) ≤ A := by
    have hp := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same F
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hF] using hp
  have hAhi : A ≤ hi • (1 : Matrix n n ℂ) := by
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


/-- Two actual compressed eigenvalues satisfy the normalized qubit determinant bound. -/
theorem spectral_pair_det
    (A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ)
    (hA : A.IsHermitian) (p q scale : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : p + q = 1)
    (heig : ∀ i, q * scale ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ p * scale) :
    p*q*A.trace.re^2 ≤ A.det.re := by
  have hratio : ∀ i j, q*hA.eigenvalues i ≤ p*hA.eigenvalues j := by
    intro i j
    have h1 := mul_le_mul_of_nonneg_left (heig i).2 hq
    have h2 := mul_le_mul_of_nonneg_left (heig j).1 hp
    nlinarith
  have ht : A.trace.re = hA.eigenvalues (.inl ()) + hA.eigenvalues (.inr ()) := by
    rw [hA.trace_eq_sum_eigenvalues]
    simp [Fintype.sum_sum_type]
  have hd : A.det.re = hA.eigenvalues (.inl ()) * hA.eigenvalues (.inr ()) := by
    rw [hA.det_eq_prod_eigenvalues]
    simp [Fintype.prod_sum_type]
  have hfactor : A.det.re-p*q*A.trace.re^2 =
      (p*hA.eigenvalues (.inl ())-q*hA.eigenvalues (.inr ()))*
      (p*hA.eigenvalues (.inr ())-q*hA.eigenvalues (.inl ())) := by
    rw [ht,hd]
    calc
      _ = (p + q) ^ 2 * (hA.eigenvalues (.inl ()) * hA.eigenvalues (.inr ())) -
          p * q * (hA.eigenvalues (.inl ()) + hA.eigenvalues (.inr ())) ^ 2 := by
        rw [hsum]; ring
      _ = _ := by ring
  have hn := mul_nonneg (sub_nonneg.mpr (hratio (.inr ()) (.inl ())))
    (sub_nonneg.mpr (hratio (.inl ()) (.inr ())))
  linarith


/-- Literal C4 scalar join. The product lower bound is an input here only;
the weighted-pair theorem below discharges it from the ambient spectral interval. -/
theorem scalar_C4 (d z x y : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hsum : x + y = z) (hprod : d * z / 4 ≤ x * y) :
    d ≤ z ∧ z ≤ 1 ∧
    x ≤ (z + Real.sqrt (z*(z-d)))/2 ∧
    y ≤ (z + Real.sqrt (z*(z-d)))/2 := by
  have hquad : 4*x*y ≤ z^2 := by nlinarith [sq_nonneg (x-y)]
  have hzz : d*z ≤ z*z := by nlinarith
  have hd : d ≤ z := (mul_le_mul_iff_left₀ hz).mp (by simpa only [mul_comm] using hzz)
  have hxq : (2*x-z)^2 ≤ z*(z-d) := by
    have hid : (2*x-z)^2 = z^2-4*x*y := by rw [← hsum]; ring
    rw [hid]
    nlinarith
  have hyq : (2*y-z)^2 ≤ z*(z-d) := by
    have hid : (2*y-z)^2 = z^2-4*x*y := by rw [← hsum]; ring
    rw [hid]
    nlinarith
  have hxroot := Real.le_sqrt_of_sq_le hxq
  have hyroot := Real.le_sqrt_of_sq_le hyq
  exact ⟨hd, hz1, by linarith, by linarith⟩


/-- General C3/C4 for the actual normalized pair. The ambient interval is
[q*scale,p*scale], with positive p,q,scale and p+q=1. The conclusion proves, rather
than assumes, the normalized determinant/product cap and both oriented mass
caps. Only the source's pair and real-mass identities are supplied. -/
theorem weighted_pair_C3_C4
    (tau : Matrix k k ℂ) (U V : Matrix k Unit ℂ)
    (sigma t0 t1 omega x y p q scale : ℝ)
    (hTau : tau.IsHermitian)
    (hUU : Uᴴ * U = 1) (hVV : Vᴴ * V = 1)
    (hUV : Uᴴ * V = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hWUV : Uᴴ * tau * V = 0)
    (hA : Uᴴ * tau * U = (t0 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hB : Vᴴ * tau * V = (t1 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hσ0 : 0 ≤ sigma) (hσ1 : sigma < 1)
    (hp : 0 < p) (hq : 0 < q) (hscale : 0 < scale) (hsum : p + q = 1)
    (hlo : (q * scale) • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (p * scale) • (1 : Matrix k k ℂ))
    (hω : omega = (t0 + t1) / (1 - sigma ^ 2))
    (hx : x = t0 / omega) (hy : y = t1 / omega) :
    0 < t0 ∧ 0 < t1 ∧ 0 < omega ∧
    x+y = 1-sigma^2 ∧
    p*q ≤ (x*y)/(1-sigma^2) ∧
    p*q*(1-sigma^2) ≤ x*y ∧
    4*p*q ≤ 1-sigma^2 ∧ 1-sigma^2 ≤ 1 ∧
    x ≤ ((1-sigma^2) + Real.sqrt ((1-sigma^2)*((1-sigma^2)-4*p*q)))/2 ∧
    y ≤ ((1-sigma^2) + Real.sqrt ((1-sigma^2)*((1-sigma^2)-4*p*q)))/2 := by
  let F := C149.DRE45NormalizedPair.pairOrthoFrame U V sigma
  let A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ := Fᴴ * tau * F
  let hAH : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul F hTau
  have hF : Fᴴ * F = 1 :=
    (C149.DRE45NormalizedPair.weighted_pair_C1 tau U V sigma t0 t1
      hTau hUU hVV hUV hWUV hA hB hσ0 hσ1).1
  have heig := compressed_spectral_interval tau F (q*scale) (p*scale) hTau hF hlo hhi
  have hc3 := spectral_pair_det A hAH p q scale hp.le hq.le hsum heig
  have ht0 : 0 < t0 := by
    have hp := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same U
    have hdiag := hp.diag_nonneg (i := ())
    have hr : 0 ≤ t0-q*scale := by
      have hh : (0 : ℂ) ≤ (t0-q*scale : ℝ) := by
        simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hUU, hA,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.real_smul] using hdiag
      exact_mod_cast hh
    nlinarith [mul_pos hq hscale]
  have ht1 : 0 < t1 := by
    have hp := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same V
    have hdiag := hp.diag_nonneg (i := ())
    have hr : 0 ≤ t1-q*scale := by
      have hh : (0 : ℂ) ≤ (t1-q*scale : ℝ) := by
        simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hVV, hB,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.real_smul] using hdiag
      exact_mod_cast hh
    nlinarith [mul_pos hq hscale]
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
  have hnorm : p*q ≤ (x*y)/(1-sigma^2) := by
    have hnum : x*y/(1-sigma^2) = ((t0*t1)/(1-sigma^2))/omega^2 := by
      rw [hx, hy]
      field_simp
    rw [hnum]
    apply (le_div_iff₀ (sq_pos_of_pos hωpos)).2
    nlinarith
  have hprod : p*q*(1-sigma^2) ≤ x*y := by
    have hh := (le_div_iff₀ hz).mp hnorm
    nlinarith
  have hcap := scalar_C4 (4*p*q) (1-sigma^2) x y hz (by nlinarith [sq_nonneg sigma])
    hC2n.1 (by nlinarith [hprod])
  exact ⟨ht0, ht1, hωpos, hC2n.1, hnorm, hprod, hcap⟩


end C149.GeneralEarlyMassCap
