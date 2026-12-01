/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ProjectionOrder

/-! Finite spectral projection bounds from input and inverse-dual output cutoffs. -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.SpectralGap

/-- The finite spectral-subspace distance consequence of a positive output floor.
The floor is still to be derived from the input cutoff and the inverse Gram
bound; this lemma handles the exact output spectral projection and operator norm. -/
theorem projection_gap_of_floor
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {T W Q : Matrix n n ℂ} {g t : ℝ}
    (hW : W.IsHermitian) (hW2 : W * W = W)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hg : 0 < g) (ht : 0 ≤ t)
    (hfloor : g • (1 - W) ≤ T)
    (hupper : Q * T * Q ≤ t • Q) :
    ‖(1 - W) * Q‖ ^ 2 ≤ t / g := by
  let E : Matrix n n ℂ := (1 - W) * Q
  have hE : Eᴴ * E = Q * (1 - W) * Q := by
    dsimp [E]
    rw [conjTranspose_mul, hQ.eq]
    have hwc : (1 - W)ᴴ = 1 - W := by simp [hW.eq]
    rw [hwc]
    have hwc2 : (1 - W) * (1 - W) = 1 - W := by
      noncomm_ring [hW2]
    rw [Matrix.mul_assoc Q (1 - W) ((1 - W) * Q), ← Matrix.mul_assoc (1 - W) (1 - W) Q, hwc2]
    rw [Matrix.mul_assoc]
  have hcomp : g • (Q * (1 - W) * Q) ≤ Q * T * Q := by
    have hh := (Matrix.le_iff.mp hfloor).conjTranspose_mul_mul_same Q
    change Qᴴ * (T - g • (1 - W)) * Q |>.PosSemidef at hh
    apply Matrix.le_iff.mpr
    convert hh using 1
    simp only [hQ.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hQle : Q ≤ (1 : Matrix n n ℂ) := by
    exact Matrix.le_iff.mpr (C003B.BlockGap.complement_projection_posSemidef hQ hQ2)
  have htQ : t • Q ≤ t • (1 : Matrix n n ℂ) :=
    smul_le_smul_of_nonneg_left hQle ht
  have hEt : g • (Eᴴ * E) ≤ t • (1 : Matrix n n ℂ) := by
    rw [hE]
    exact hcomp.trans (hupper.trans htQ)
  have hEpos : (Eᴴ * E).PosSemidef := posSemidef_conjTranspose_mul_self E
  have hEn : ‖g • (Eᴴ * E)‖ ≤ ‖t • (1 : Matrix n n ℂ)‖ :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg hEt (hEpos.smul hg.le).nonneg
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hg, abs_of_nonneg ht,
    norm_one, mul_one, Matrix.l2_opNorm_conjTranspose_mul_self] at hEn
  change g * (‖E‖ * ‖E‖) ≤ t at hEn
  have hEn' : ‖E‖ ^ 2 * g ≤ t := by nlinarith [hEn]
  exact (le_div_iff₀ hg).mpr hEn'

/-- The inverse-dual cutoff transport that supplies the output floor.  The
orthogonal projector `W` contains the range of `D P`; `D` is the inverse
adjoint of `Z`.  These are the exact finite dual-space conditions. -/
theorem dual_output_floor
    {n : Type*} [Fintype n] [DecidableEq n]
    {S Z D P W : Matrix n n ℂ} {eps k : ℝ}
    (hP : P.IsHermitian) (hP2 : P * P = P)
    (hW : W.IsHermitian) (hW2 : W * W = W)
    (heps : 0 < eps) (hk : 0 < k)
    (hS : eps • (1 - P) ≤ S)
    (hDinv : D * Zᴴ = 1)
    (hWrange : (1 - W) * D * P = 0)
    (hDnorm : ‖D‖ ^ 2 ≤ k) :
    (eps / k) • (1 - W) ≤ Z * S * Zᴴ := by
  let C : Matrix n n ℂ := 1 - W
  let F : Matrix n n ℂ := 1 - P
  have hC : C.IsHermitian := by dsimp [C]; exact isHermitian_one.sub hW
  have hC2 : C*C=C := by dsimp [C]; noncomm_ring [hW2]
  have hF : F.IsHermitian := by dsimp [F]; exact isHermitian_one.sub hP
  have hF2 : F*F=F := by dsimp [F]; noncomm_ring [hP2]
  have hCle : C ≤ (1 : Matrix n n ℂ) := by
    apply Matrix.le_iff.mpr
    dsimp [C]
    convert C003B.BlockGap.projection_posSemidef hW hW2 using 1
    abel
  have hDle : Dᴴ*C*D ≤ Dᴴ*D := by
    have hp := (Matrix.le_iff.mp hCle).conjTranspose_mul_mul_same D
    apply Matrix.le_iff.mpr
    convert hp using 1
    noncomm_ring
  have hDop : Dᴴ*D ≤ (‖D‖^2) • (1 : Matrix n n ℂ) := by
    simpa only [star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] using
      CStarAlgebra.star_mul_le_algebraMap_norm_sq D
  have hDk : Dᴴ*C*D ≤ k • (1 : Matrix n n ℂ) := by
    apply hDle.trans (hDop.trans ?_)
    apply Matrix.le_iff.mpr
    simpa only [← sub_smul] using
      (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hDnorm))
  have hdual : C*D*F*Zᴴ = C := by
    have hCP : C*D*P=0 := hWrange
    dsimp [F]
    calc
      C*D*(1-P)*Zᴴ = (C*D-C*D*P)*Zᴴ := by noncomm_ring
      _ = C*D*Zᴴ := by rw [hCP, sub_zero]
      _ = C := by rw [Matrix.mul_assoc, hDinv, Matrix.mul_one]
  have hFZ : (F*Zᴴ)ᴴ*(F*Zᴴ) = Z*F*Zᴴ := by
    simp only [conjTranspose_mul, hF.eq]
    rw [conjTranspose_conjTranspose, Matrix.mul_assoc Z F (F*Zᴴ),
      ← Matrix.mul_assoc F F Zᴴ, hF2, ← Matrix.mul_assoc]
  have hdualAdj : (F*Zᴴ)ᴴ*Dᴴ*C=C := by
    calc
      (F*Zᴴ)ᴴ*Dᴴ*C = (C*D*F*Zᴴ)ᴴ := by
        simp only [conjTranspose_mul, hC.eq, hF.eq]
        simp only [Matrix.mul_assoc]
      _ = C := by rw [hdual, hC.eq]
  have hdualquad : (F*Zᴴ)ᴴ*(Dᴴ*C*D)*(F*Zᴴ) = C := by
    calc
      (F*Zᴴ)ᴴ*(Dᴴ*C*D)*(F*Zᴴ) =
          ((F*Zᴴ)ᴴ*Dᴴ*C)*(C*D*F*Zᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc C C (D*(F*Zᴴ)), hC2]
      _ = C := by rw [hdualAdj, hdual, hC2]
  have hCf : C ≤ k • (Z*F*Zᴴ) := by
    have hp := (Matrix.le_iff.mp hDk).conjTranspose_mul_mul_same (F*Zᴴ)
    apply Matrix.le_iff.mpr
    convert hp using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one,
      hFZ, hdualquad]
  have hSZ : eps • (Z*F*Zᴴ) ≤ Z*S*Zᴴ := by
    have hp := (Matrix.le_iff.mp hS).mul_mul_conjTranspose_same Z
    apply Matrix.le_iff.mpr
    convert hp using 1
    dsimp [F]
    simp only [Matrix.mul_sub, Matrix.mul_smul]
    noncomm_ring
  have hdiv : (eps/k) • C ≤ eps • (Z*F*Zᴴ) := by
    -- Positive rescaling of the finite inverse-dual projection bound.
    have hh := smul_le_smul_of_nonneg_left hCf (div_nonneg heps.le hk.le)
    simpa only [smul_smul, div_mul_cancel₀ _ hk.ne'] using hh
  exact hdiv.trans hSZ

/-- The accepted finite spectral projector has the defining low-spectrum
quadratic upper bound, including eigenvalues equal to the cutoff. -/
theorem spectralProjection_upper
    {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (J : Finset n) (t : ℝ)
    (hJ : ∀ i ∈ J, hH.eigenvalues i ≤ t) :
    let Q := C003B.BlockGap.spectralProjection hH J
    Q*H*Q ≤ t • Q := by
  intro Q
  let U := hH.eigenvectorUnitary
  let d : Matrix n n ℂ := diagonal fun i => if i ∈ J then 1 else 0
  let e : Matrix n n ℂ := diagonal fun i => (hH.eigenvalues i : ℂ)
  have hdiag : (t • d - d*e*d).PosSemidef := by
    have heq : t • d - d*e*d = diagonal (fun i => (t : ℂ)*(if i ∈ J then 1 else 0) -
        (if i ∈ J then 1 else 0)*(hH.eigenvalues i : ℂ)*(if i ∈ J then 1 else 0)) := by
      ext i j
      by_cases hij : i = j <;>
        simp [d, e, hij, diagonal_mul_diagonal, Matrix.smul_apply]
    rw [heq]
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceIte, mul_one, one_mul]
      apply Complex.nonneg_iff.mpr
      constructor
      · simpa using sub_nonneg.mpr (hJ i hi)
      · simp
    · simp [hi]
  have hp := hdiag.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  apply Matrix.le_iff.mpr
  let φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  have hQφ : Q = φ d := rfl
  have hHφ : H = φ e := by
    simpa [φ, e, Function.comp_def] using hH.spectral_theorem
  have hcast (A : Matrix n n ℂ) : t • A = (t : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  have hφ : t • φ d - φ d * φ e * φ d = φ (t • d - d * e * d) := by
    rw [map_sub, hcast d, map_smul, ← hcast (φ d), map_mul, map_mul]
  rw [hQφ, hHφ, hφ]
  simpa only [φ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hp

/-- DRE24's finite output spectral distance bound in its inverse-dual matrix
form.  `Q` is the actual low-output spectral projector once the standard
spectral cutoff construction supplies `Q T Q ≤ t Q`. -/
theorem dual_spectral_gap
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S Z D P W Q : Matrix n n ℂ} {eps k t : ℝ}
    (hP : P.IsHermitian) (hP2 : P * P = P)
    (hW : W.IsHermitian) (hW2 : W * W = W)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (heps : 0 < eps) (hk : 0 < k) (ht : 0 ≤ t)
    (hS : eps • (1 - P) ≤ S)
    (hDinv : D * Zᴴ = 1)
    (hWrange : (1 - W) * D * P = 0)
    (hDnorm : ‖D‖ ^ 2 ≤ k)
    (hQupper : Q * (Z * S * Zᴴ) * Q ≤ t • Q) :
    ‖(1 - W) * Q‖ ^ 2 ≤ t / (eps / k) := by
  have hfloor := dual_output_floor hP hP2 hW hW2 heps hk hS hDinv hWrange hDnorm
  exact projection_gap_of_floor hW hW2 hQ hQ2 (div_pos heps hk) ht hfloor hQupper

/-- The actual low-output spectral projector, with the finite-dimensional
ambient output space fixed by the index type. -/
def lowSpectralProjection
    {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) : Matrix n n ℂ :=
  C003B.BlockGap.spectralProjection hH
    (Finset.univ.filter fun i => hH.eigenvalues i ≤ t)

/-- The actual positive input cutoff has the required spectral floor on its
complement.  This covers eigenvalues equal to `eps` without a strict-gap
assumption. -/
theorem lowSpectralProjection_floor
    {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.PosSemidef) (eps : ℝ) :
    eps • (1 - lowSpectralProjection hS.isHermitian eps) ≤ S := by
  let hH := hS.isHermitian
  let J : Finset n := Finset.univ.filter fun i => hH.eigenvalues i ≤ eps
  let U := hH.eigenvectorUnitary
  let d : Matrix n n ℂ := diagonal fun i => if i ∈ J then 1 else 0
  let e : Matrix n n ℂ := diagonal fun i => (hH.eigenvalues i : ℂ)
  have hdiag : (e - eps • (1 - d)).PosSemidef := by
    have heq : e - eps • (1 - d) = diagonal (fun i =>
        (hH.eigenvalues i : ℂ) - (eps : ℂ) * (1 - if i ∈ J then 1 else 0)) := by
      ext i j
      by_cases hij : i = j <;>
        simp [e, d, hij, Matrix.smul_apply]
    rw [heq]
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceIte, sub_self, mul_zero, sub_zero]
      exact Complex.nonneg_iff.mpr ⟨by simpa using hS.eigenvalues_nonneg i, by simp⟩
    · have hne : eps < hH.eigenvalues i := by
        have hh : ¬ hH.eigenvalues i ≤ eps := by
          simpa [J] using hi
        exact lt_of_not_ge hh
      simp only [hi, ↓reduceIte, sub_zero, mul_one]
      exact Complex.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr hne.le, by simp⟩
  let φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  have hPφ : lowSpectralProjection hH eps = φ d := rfl
  have hSφ : S = φ e := by
    simpa [φ, e, Function.comp_def] using hH.spectral_theorem
  have hcast (A : Matrix n n ℂ) : eps • A = (eps : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  have hφ : φ e - eps • (1 - φ d) = φ (e - eps • (1 - d)) := by
    rw [map_sub, hcast (1-d), map_smul, ← hcast (φ (1-d))]
    simp only [map_sub, map_one]
  apply Matrix.le_iff.mpr
  rw [hPφ, hSφ, hφ]
  simpa only [φ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

/-- Equation (4.1) for the actual finite output spectral cutoff.  The input
spectral-floor and inverse-dual Gram facts are still explicit hypotheses,
which avoids treating a generic projection as the source's cutoff. -/
theorem actual_output_spectral_gap
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S Z D P W : Matrix n n ℂ} {eps k t : ℝ}
    (hP : P.IsHermitian) (hP2 : P * P = P)
    (hW : W.IsHermitian) (hW2 : W * W = W)
    (heps : 0 < eps) (hk : 0 < k) (ht : 0 ≤ t)
    (hS : eps • (1 - P) ≤ S)
    (hDinv : D * Zᴴ = 1)
    (hWrange : (1 - W) * D * P = 0)
    (hDnorm : ‖D‖ ^ 2 ≤ k)
    (hT : (Z * S * Zᴴ).IsHermitian) :
    ‖(1 - W) * lowSpectralProjection hT t‖ ^ 2 ≤ t / (eps / k) := by
  let J : Finset n := Finset.univ.filter fun i => hT.eigenvalues i ≤ t
  have hJ : ∀ i ∈ J, hT.eigenvalues i ≤ t := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hQupper := spectralProjection_upper hT J t hJ
  exact dual_spectral_gap hP hP2 hW hW2
    (C003B.BlockGap.spectralProjection_hermitian hT J)
    (C003B.BlockGap.spectralProjection_idempotent hT J)
    heps hk ht hS hDinv hWrange hDnorm hQupper

/-- DRE24 equation (4.1) with both input and output cutoffs instantiated as
actual spectral projectors. `W` is an orthogonal projection containing the
inverse-dual low-input space; the containing-space condition is explicit. -/
theorem actual_input_output_spectral_gap
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S Z D W : Matrix n n ℂ} {eps k t : ℝ}
    (hS : S.PosSemidef)
    (hW : W.IsHermitian) (hW2 : W * W = W)
    (heps : 0 < eps) (hk : 0 < k) (ht : 0 ≤ t)
    (hDinv : D * Zᴴ = 1)
    (hWrange : (1 - W) * D * lowSpectralProjection hS.isHermitian eps = 0)
    (hDnorm : ‖D‖ ^ 2 ≤ k) :
    ‖(1 - W) * lowSpectralProjection
        (hS.mul_mul_conjTranspose_same Z).isHermitian t‖ ^ 2 ≤ t / (eps / k) := by
  exact actual_output_spectral_gap
    (C003B.BlockGap.spectralProjection_hermitian hS.isHermitian
      (Finset.univ.filter fun i => hS.isHermitian.eigenvalues i ≤ eps))
    (C003B.BlockGap.spectralProjection_idempotent hS.isHermitian
      (Finset.univ.filter fun i => hS.isHermitian.eigenvalues i ≤ eps))
    hW hW2 heps hk ht (lowSpectralProjection_floor hS eps)
    hDinv hWrange hDnorm (hS.mul_mul_conjTranspose_same Z).isHermitian

/-- The source's exact `1/(1-c)` inverse-Gram specialization of the finite
spectral distance inequality. -/
theorem actual_spectral_gap_c
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S Z D W : Matrix n n ℂ} {eps c t : ℝ}
    (hS : S.PosSemidef)
    (hW : W.IsHermitian) (hW2 : W * W = W)
    (heps : 0 < eps) (_hc0 : 0 ≤ c) (hc : c < 1) (ht : 0 ≤ t)
    (hDinv : D * Zᴴ = 1)
    (hWrange : (1 - W) * D * lowSpectralProjection hS.isHermitian eps = 0)
    (hDnorm : ‖D‖ ^ 2 ≤ (1 - c)⁻¹) :
    ‖(1 - W) * lowSpectralProjection
        (hS.mul_mul_conjTranspose_same Z).isHermitian t‖ ^ 2 ≤
      t / ((1-c)*eps) := by
  have hk : 0 < (1 - c)⁻¹ := inv_pos.mpr (sub_pos.mpr hc)
  have h := actual_input_output_spectral_gap hS hW hW2 heps hk ht
    hDinv hWrange hDnorm
  simpa only [div_inv_eq_mul, mul_comm eps] using h


end C149.SpectralGap
