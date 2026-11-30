/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45PairCompression

/-!
The orthonormal frame and weighted comparison matrices of one normalized singular pair.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE45NormalizedPair

variable {k : Type*} [Fintype k]

/-- Squared norm of the second singular vector after subtracting its first component. -/
def z (sigma : ℝ) : ℝ := 1 - sigma ^ 2
/-- Norm of the orthogonal component of the second singular vector. -/
def s (sigma : ℝ) : ℝ := Real.sqrt (z sigma)
/-- Reciprocal normalization factor, represented as a complex scalar. -/
def q (sigma : ℝ) : ℂ := ((s sigma)⁻¹ : ℝ)

/-- The actual orthonormal frame e=u, f=(v-sigma*u)/sqrt(1-sigma²). -/
def pairOrthoFrame (U V : Matrix k Unit ℂ) (sigma : ℝ) :
    Matrix k (Unit ⊕ Unit) ℂ :=
  fromCols U ((q sigma) • (V - (sigma : ℂ) • U))

private lemma sq_s (sigma : ℝ) (hσ0 : 0 ≤ sigma) (hσ1 : sigma < 1) :
    (s sigma)^2 = z sigma := by
  apply Real.sq_sqrt
  dsimp [z]
  nlinarith

private lemma s_pos (sigma : ℝ) (hσ0 : 0 ≤ sigma) (hσ1 : sigma < 1) :
    0 < s sigma := by
  apply Real.sqrt_pos.2
  dsimp [z]
  nlinarith

private lemma qsq_z (sigma : ℝ) (hσ0 : 0 ≤ sigma) (hσ1 : sigma < 1) :
    (q sigma)^2 * (1-(sigma : ℂ)^2) = 1 := by
  have hs := s_pos sigma hσ0 hσ1
  have hs2 := sq_s sigma hσ0 hσ1
  have hq : (q sigma)^2 * ((z sigma : ℝ) : ℂ) = 1 := by
    dsimp [q]
    push_cast
    field_simp
    exact_mod_cast hs2.symm
  calc
    (q sigma)^2 * (1-(sigma : ℂ)^2) = (q sigma)^2 * ((z sigma : ℝ) : ℂ) := by
      congr 1
      simp [z, Complex.ofReal_sub, Complex.ofReal_pow]
    _ = 1 := hq

/-- C1's normalized weighted compression, with real diagonal masses supplied
as identities; Hermiticity makes those identities available for an actual pair. -/
theorem weighted_pair_C1
    (tau : Matrix k k ℂ) (U V : Matrix k Unit ℂ) (sigma t0 t1 : ℝ)
    (hTau : tau.IsHermitian)
    (hUU : Uᴴ * U = 1) (hVV : Vᴴ * V = 1)
    (hUV : Uᴴ * V = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hWUV : Uᴴ * tau * V = 0)
    (hA : Uᴴ * tau * U = (t0 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hB : Vᴴ * tau * V = (t1 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hσ0 : 0 ≤ sigma) (hσ1 : sigma < 1) :
    (pairOrthoFrame U V sigma)ᴴ * pairOrthoFrame U V sigma = 1 ∧
    (pairOrthoFrame U V sigma)ᴴ * tau * pairOrthoFrame U V sigma =
      fromBlocks ((t0 : ℂ) • (1 : Matrix Unit Unit ℂ))
        (-((sigma : ℂ) * q sigma * (t0 : ℂ)) • (1 : Matrix Unit Unit ℂ))
        (-((sigma : ℂ) * q sigma * (t0 : ℂ)) • (1 : Matrix Unit Unit ℂ))
        ((((t1 + sigma^2*t0 : ℝ) : ℂ) * (q sigma)^2) • (1 : Matrix Unit Unit ℂ)) := by
  let D : Matrix k Unit ℂ := V - (sigma : ℂ) • U
  let E : Matrix k Unit ℂ := (q sigma) • D
  have hpre := C149.DRE45PairCompression.weighted_pair_precompression
    tau U V sigma hTau hUU hVV hUV hWUV
  have hUD : Uᴴ * D = 0 := by
    have he := congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ =>
      M (Sum.inl ()) (Sum.inr ())) hpre.1
    ext i j
    cases i; cases j
    simpa [C149.DRE45PairCompression.pairFrame, D,
      conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols] using he
  have hDU : Dᴴ * U = 0 := by
    have he := congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ =>
      M (Sum.inr ()) (Sum.inl ())) hpre.1
    ext i j
    cases i; cases j
    simpa [C149.DRE45PairCompression.pairFrame, D,
      conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols] using he
  have hDD : Dᴴ * D = (1-(sigma : ℂ)^2) • (1 : Matrix Unit Unit ℂ) := by
    have he := congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ =>
      M (Sum.inr ()) (Sum.inr ())) hpre.1
    ext i j
    cases i; cases j
    simpa [C149.DRE45PairCompression.pairFrame, D,
      conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols] using he
  have hUτD : Uᴴ * tau * D = -((sigma : ℂ) • (Uᴴ * tau * U)) := by
    have he := congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ =>
      M (Sum.inl ()) (Sum.inr ())) hpre.2
    ext i j
    cases i; cases j
    simpa [C149.DRE45PairCompression.pairFrame, D,
      conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols, Matrix.mul_assoc] using he
  have hDτU : Dᴴ * tau * U = -((sigma : ℂ) • (Uᴴ * tau * U)) := by
    have he := congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ =>
      M (Sum.inr ()) (Sum.inl ())) hpre.2
    ext i j
    cases i; cases j
    simpa [C149.DRE45PairCompression.pairFrame, D,
      conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols, Matrix.mul_assoc] using he
  have hDτD : Dᴴ * tau * D = Vᴴ * tau * V + (sigma : ℂ)^2 • (Uᴴ * tau * U) := by
    have he := congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ =>
      M (Sum.inr ()) (Sum.inr ())) hpre.2
    ext i j
    cases i; cases j
    simpa [C149.DRE45PairCompression.pairFrame, D,
      conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols, Matrix.mul_assoc] using he
  have hE_star : Eᴴ = (q sigma) • Dᴴ := by
    simp [E, q, conjTranspose_smul]
  have hUE : Uᴴ * E = 0 := by simp [E, Matrix.mul_smul, hUD]
  have hEU : Eᴴ * U = 0 := by simp [hE_star, Matrix.smul_mul, hDU]
  have hEE : Eᴴ * E = 1 := by
    calc
      Eᴴ * E = ((q sigma)^2 * (1-(sigma : ℂ)^2)) •
          (1 : Matrix Unit Unit ℂ) := by
        rw [hE_star]
        simp only [E, Matrix.smul_mul, Matrix.mul_smul, hDD, smul_smul]
        congr 1
        ring
      _ = 1 := by rw [qsq_z sigma hσ0 hσ1]; simp
  have hUτE : Uᴴ * tau * E =
      (-((sigma : ℂ) * q sigma * (t0 : ℂ))) • (1 : Matrix Unit Unit ℂ) := by
    simp [E, Matrix.mul_smul, hUτD, hA]
    module
  have hEτU : Eᴴ * tau * U =
      (-((sigma : ℂ) * q sigma * (t0 : ℂ))) • (1 : Matrix Unit Unit ℂ) := by
    simp [hE_star, Matrix.smul_mul, hDτU, hA]
    module
  have hEτE : Eᴴ * tau * E =
      (((t1 + sigma^2*t0 : ℝ) : ℂ) * (q sigma)^2) • (1 : Matrix Unit Unit ℂ) := by
    rw [hE_star]
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, hDτD, hA, hB]
    module
  constructor
  · change (fromCols U E)ᴴ * fromCols U E = _
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols, hUU, hUE, hEU, hEE]
    ext (i | i) (j | j) <;> cases i <;> cases j <;> simp
  · change (fromCols U E)ᴴ * tau * fromCols U E = _
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose]
    rw [Matrix.mul_assoc, mul_fromCols, fromRows_mul_fromCols]
    simp only [← Matrix.mul_assoc, hUτE, hEτU, hEτE, hA]


private def pairIndex : (Unit ⊕ Unit) ≃ Fin 2 where
  toFun := fun | .inl _ => 0 | .inr _ => 1
  invFun := fun i => if i = 0 then .inl () else .inr ()
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro i; fin_cases i <;> simp

private theorem trace_pair_blocks (a b c d : ℂ) :
    (fromBlocks (a • (1 : Matrix Unit Unit ℂ))
      (b • (1 : Matrix Unit Unit ℂ))
      (c • (1 : Matrix Unit Unit ℂ))
      (d • (1 : Matrix Unit Unit ℂ))).trace = a + d := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem det_pair_blocks (a b c d : ℂ) :
    (fromBlocks (a • (1 : Matrix Unit Unit ℂ))
      (b • (1 : Matrix Unit Unit ℂ))
      (c • (1 : Matrix Unit Unit ℂ))
      (d • (1 : Matrix Unit Unit ℂ))).det = a*d-b*c := by
  let M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
    fromBlocks (a • (1 : Matrix Unit Unit ℂ))
      (b • (1 : Matrix Unit Unit ℂ))
      (c • (1 : Matrix Unit Unit ℂ))
      (d • (1 : Matrix Unit Unit ℂ))
  change M.det = _
  rw [← Matrix.det_reindex_self pairIndex M, Matrix.det_fin_two]
  simp [M, pairIndex, Matrix.reindex_apply]

/-- The literal C2 trace and determinant of the actual normalized pair. -/
theorem weighted_pair_C2
    (tau : Matrix k k ℂ) (U V : Matrix k Unit ℂ) (sigma t0 t1 : ℝ)
    (hTau : tau.IsHermitian)
    (hUU : Uᴴ * U = 1) (hVV : Vᴴ * V = 1)
    (hUV : Uᴴ * V = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hWUV : Uᴴ * tau * V = 0)
    (hA : Uᴴ * tau * U = (t0 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hB : Vᴴ * tau * V = (t1 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hσ0 : 0 ≤ sigma) (hσ1 : sigma < 1) :
    ((pairOrthoFrame U V sigma)ᴴ * tau * pairOrthoFrame U V sigma).trace =
        (((t0+t1) / z sigma : ℝ) : ℂ) ∧
    ((pairOrthoFrame U V sigma)ᴴ * tau * pairOrthoFrame U V sigma).det =
        (((t0*t1) / z sigma : ℝ) : ℂ) := by
  have hC1 := (weighted_pair_C1 tau U V sigma t0 t1 hTau hUU hVV hUV
    hWUV hA hB hσ0 hσ1).2
  have hzpos : 0 < z sigma := by dsimp [z]; nlinarith
  have hzcomplex : (1-(sigma : ℂ)^2) ≠ 0 := by
    have hz : ((z sigma : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hzpos
    simpa [z, Complex.ofReal_sub, Complex.ofReal_pow] using hz
  have hq2 : (q sigma)^2 = 1 / (1-(sigma : ℂ)^2) := by
    apply (eq_div_iff hzcomplex).2
    exact qsq_z sigma hσ0 hσ1
  have hzc : ((z sigma : ℝ) : ℂ) = 1-(sigma : ℂ)^2 := by
    simp [z, Complex.ofReal_sub, Complex.ofReal_pow]
  have hratio (r : ℝ) :
      (r : ℂ) * (q sigma)^2 = ((r / z sigma : ℝ) : ℂ) := by
    rw [hq2, ← hzc]
    push_cast
    ring
  have htrace_scalar :
      (t0 : ℂ) + (((t1 + sigma^2*t0 : ℝ) : ℂ) * (q sigma)^2) =
        (((t0+t1 : ℝ) : ℂ) * (q sigma)^2) := by
    push_cast
    calc
      (t0 : ℂ) + ((t1 : ℂ) + (sigma : ℂ)^2*(t0 : ℂ)) * (q sigma)^2 =
        (t0 : ℂ) * ((q sigma)^2 * (1-(sigma : ℂ)^2)) +
          ((t1 : ℂ) + (sigma : ℂ)^2*(t0 : ℂ)) * (q sigma)^2 := by
            rw [qsq_z sigma hσ0 hσ1]
            ring
      _ = ((t0 : ℂ) + (t1 : ℂ)) * (q sigma)^2 := by ring
  have hdet_scalar :
      (t0 : ℂ) * (((t1+sigma^2*t0 : ℝ) : ℂ) * (q sigma)^2) -
        (-(sigma : ℂ) * q sigma * (t0 : ℂ)) *
          (-(sigma : ℂ) * q sigma * (t0 : ℂ)) =
        (((t0*t1 : ℝ) : ℂ) * (q sigma)^2) := by
    push_cast
    ring
  constructor
  · rw [hC1, trace_pair_blocks]
    exact htrace_scalar.trans (hratio (t0+t1))
  · rw [hC1, det_pair_blocks]
    simpa only [neg_mul, mul_assoc] using hdet_scalar.trans (hratio (t0*t1))


/-- The remaining C2 identities for source weights omega,x,y. Positivity
only ensures division by omega; C₀ and C₁ are arbitrary and absent. -/
theorem weighted_pair_C2_normalized
    (tau : Matrix k k ℂ) (U V : Matrix k Unit ℂ)
    (sigma t0 t1 omega x y : ℝ)
    (hTau : tau.IsHermitian)
    (hUU : Uᴴ * U = 1) (hVV : Vᴴ * V = 1)
    (hUV : Uᴴ * V = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hWUV : Uᴴ * tau * V = 0)
    (hA : Uᴴ * tau * U = (t0 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hB : Vᴴ * tau * V = (t1 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hσ0 : 0 ≤ sigma) (hσ1 : sigma < 1)
    (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hω : omega = (t0 + t1) / z sigma)
    (hx : x = t0 / omega) (hy : y = t1 / omega) :
    x + y = z sigma ∧
    (((omega : ℂ)⁻¹) •
      ((pairOrthoFrame U V sigma)ᴴ * tau * pairOrthoFrame U V sigma)).det =
        (((x*y)/(z sigma) : ℝ) : ℂ) := by
  have hzpos : 0 < z sigma := by dsimp [z]; nlinarith
  have hωpos : 0 < omega := by rw [hω]; exact div_pos (add_pos ht0 ht1) hzpos
  have hdet := (weighted_pair_C2 tau U V sigma t0 t1 hTau hUU hVV hUV
    hWUV hA hB hσ0 hσ1).2
  constructor
  · rw [hx, hy, ← add_div, hω]
    field_simp [ne_of_gt hzpos, ne_of_gt (add_pos ht0 ht1)]
  · rw [Matrix.det_smul]
    simp only [Fintype.card_sum, Fintype.card_unit]
    norm_num
    rw [hdet]
    have hr : omega⁻¹ ^ 2 * (t0*t1/z sigma) = x*y/z sigma := by
      rw [hx, hy]
      field_simp [ne_of_gt hωpos, ne_of_gt hzpos]
    have hr' : (omega^2)⁻¹ * (t0*t1/z sigma) = x*y/z sigma := by
      simpa only [inv_pow] using hr
    exact_mod_cast hr'


end C149.DRE45NormalizedPair
