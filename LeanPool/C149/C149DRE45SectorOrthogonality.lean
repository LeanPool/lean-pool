/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45GlobalG5

/-!
Cross-sector orthogonality and vanishing cross matrices for distinct normalized singular
pairs.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45SectorOrthogonality

variable {k : Type*} [Fintype k]

private theorem fromCols_cross_zero
    (u d u' d' : Matrix k Unit ℂ)
    (h11 : uᴴ * u' = 0) (h12 : uᴴ * d' = 0)
    (h21 : dᴴ * u' = 0) (h22 : dᴴ * d' = 0) :
    (fromCols u d)ᴴ * fromCols u' d' = 0 := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul_fromCols, h11, h12, h21, h22]
  ext (a | a) (b | b) <;> cases a <;> cases b <;> simp

/-- Distinct singular pairs with zero cross Gram have orthogonal source G5
orthonormal planes. This is the finite-mode cross-sector interface; the
physical packet must provide the four cross Gram equalities. -/
theorem distinct_pair_planes_orthogonal
    (u v u' v' : Matrix k Unit ℂ) (sigma sigma' : ℝ)
    (huu : uᴴ * u' = 0) (huv : uᴴ * v' = 0)
    (hvu : vᴴ * u' = 0) (hvv : vᴴ * v' = 0) :
    (C149.DRE45NormalizedPair.pairOrthoFrame u v sigma)ᴴ *
      C149.DRE45NormalizedPair.pairOrthoFrame u' v' sigma' = 0 := by
  let q : ℂ := ((((Real.sqrt (1-sigma^2))⁻¹ : ℝ) : ℂ))
  let q' : ℂ := ((((Real.sqrt (1-sigma'^2))⁻¹ : ℝ) : ℂ))
  let d : Matrix k Unit ℂ := q • (v-(sigma : ℂ) • u)
  let d' : Matrix k Unit ℂ := q' • (v'-(sigma' : ℂ) • u')
  have h12 : uᴴ*d'=0 := by
    simp [d', Matrix.mul_smul, Matrix.mul_sub, huv, huu]
  have h21 : dᴴ*u'=0 := by
    have hstar : dᴴ = (star q) • (vᴴ-(sigma : ℂ) • uᴴ) := by
      simp [d, conjTranspose_smul, conjTranspose_sub]
    rw [hstar]
    simp [Matrix.smul_mul, Matrix.sub_mul, hvu, huu]
  have h22 : dᴴ*d'=0 := by
    have hstar : dᴴ = (star q) • (vᴴ-(sigma : ℂ) • uᴴ) := by
      simp [d, conjTranspose_smul, conjTranspose_sub]
    rw [hstar]
    simp [d', Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub, hvv, hvu, huv, huu]
  change (fromCols u d)ᴴ * fromCols u' d' = 0
  exact fromCols_cross_zero u d u' d' huu h12 h21 h22

end C149.DRE45SectorOrthogonality

namespace C149.DRE45SectorOrthogonality
variable {k I : Type*} [Fintype k] [DecidableEq I]

private theorem distinct_columns_cross_zero
    (E V : Matrix k I ℂ) (i j : I) (f : I → ℂ)
    (hEV : Eᴴ * V = diagonal f) (hij : i ≠ j) :
    (C149.DRE45SamePacketC4.column E i)ᴴ *
      C149.DRE45SamePacketC4.column V j = 0 := by
  have hcol :
      (C149.DRE45SamePacketC4.column E i)ᴴ *
        C149.DRE45SamePacketC4.column V j =
      (Eᴴ*V).submatrix (fun _ : Unit => i) (fun _ : Unit => j) := by
    ext a b
    cases a; cases b
    rfl
  rw [hcol,hEV]
  ext a b
  cases a; cases b
  simp [hij]

/-- On one physical singular tuple, different positive pair planes are
Euclidean orthogonal, including repeated positive singular values. -/
theorem same_packet_distinct_pair_planes_orthogonal
    (E V : Matrix k I ℂ) (sigma : I → ℝ)
    (hEE : Eᴴ * E = 1)
    (hVV : Vᴴ * V = diagonal (fun i => if sigma i = 0 then (0 : ℂ) else 1))
    (hEV : Eᴴ * V = diagonal (fun i => (sigma i : ℂ)))
    (i j : I) (hij : i ≠ j) :
    let u := C149.DRE45SamePacketC4.column E i
    let v := C149.DRE45SamePacketC4.column V i
    let u' := C149.DRE45SamePacketC4.column E j
    let v' := C149.DRE45SamePacketC4.column V j
    (C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i))ᴴ *
      C149.DRE45NormalizedPair.pairOrthoFrame u' v' (sigma j) = 0 := by
  dsimp only
  have huu := distinct_columns_cross_zero E E i j (fun _ => (1 : ℂ))
    (by simpa only [diagonal_one] using hEE) hij
  have huv := distinct_columns_cross_zero E V i j (fun i => (sigma i : ℂ)) hEV hij
  have hvu0 := distinct_columns_cross_zero E V j i (fun i => (sigma i : ℂ)) hEV (Ne.symm hij)
  have hvu : (C149.DRE45SamePacketC4.column V i)ᴴ *
      C149.DRE45SamePacketC4.column E j = 0 := by
    have h := congrArg Matrix.conjTranspose hvu0
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using h
  have hvv := distinct_columns_cross_zero V V i j
    (fun i => if sigma i=0 then (0 : ℂ) else 1) hVV hij
  exact distinct_pair_planes_orthogonal _ _ _ _ (sigma i) (sigma j) huu huv hvu hvv

end C149.DRE45SectorOrthogonality

namespace C149.DRE45SectorOrthogonality
variable {k J : Type*} [Fintype k]

/-- Both columns of a normalized positive pair are orthogonal to a matrix
whenever the original two vectors are. -/
theorem pair_frame_cross_matrix_zero
    (u v : Matrix k Unit ℂ) (Q : Matrix k J ℂ) (sigma : ℝ)
    (hu : uᴴ * Q = 0) (hv : vᴴ * Q = 0) :
    (C149.DRE45NormalizedPair.pairOrthoFrame u v sigma)ᴴ*Q=0 := by
  let q : ℂ := ((((Real.sqrt (1-sigma^2))⁻¹ : ℝ) : ℂ))
  let d : Matrix k Unit ℂ := q • (v-(sigma : ℂ) • u)
  have hd : dᴴ*Q=0 := by
    have hstar : dᴴ=(star q) • (vᴴ-(sigma : ℂ) • uᴴ) := by
      simp [d,conjTranspose_smul,conjTranspose_sub]
    rw [hstar]
    simp [Matrix.smul_mul,Matrix.sub_mul,hu,hv]
  change (fromCols u d)ᴴ*Q=0
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul,hu,hd]
  ext (i|i) j <;> cases i <;> simp

end C149.DRE45SectorOrthogonality

namespace C149.DRE45SectorOrthogonality
variable {k I J : Type*} [Fintype k] [Fintype J]

omit [Fintype J] in
private theorem column_cross_matrix_zero
    (E : Matrix k I ℂ) (Q : Matrix k J ℂ) (i : I)
    (h : Eᴴ * Q = 0) :
    (C149.DRE45SamePacketC4.column E i)ᴴ*Q=0 := by
  ext a b
  cases a
  change (Eᴴ*Q) i b = 0
  simp only [h, Matrix.zero_apply]

/-- Every positive-mode pair plane is orthogonal to the actual opposite
kernel space on the same rectangular packet. -/
theorem same_packet_pair_right_kernel_zero
    (E V : Matrix k I ℂ) (W : Matrix k J ℂ) (K : Matrix J J ℂ)
    (sigma : I → ℝ) (i : I)
    (hEK : Eᴴ * (W * K) = 0) (hVK : Vᴴ * (W * K) = 0) :
    (C149.DRE45NormalizedPair.pairOrthoFrame
      (C149.DRE45SamePacketC4.column E i)
      (C149.DRE45SamePacketC4.column V i) (sigma i))ᴴ*(W*K)=0 := by
  exact pair_frame_cross_matrix_zero _ _ _ (sigma i)
    (column_cross_matrix_zero E (W*K) i hEK)
    (column_cross_matrix_zero V (W*K) i hVK)

end C149.DRE45SectorOrthogonality

namespace C149.DRE45SectorOrthogonality
variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J] [DecidableEq J]

/-- The actual X/sigma/Y packet gives right-kernel orthogonality without
choosing a basis of that kernel. -/
theorem actual_packet_pair_right_kernel_zero
    (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (X : Matrix I I ℂ) (Y : Matrix J I ℂ) (sigma : I → ℝ)
    (hW : Wᴴ * W = 1)
    (hRK : (Uᴴ * W) * (1 - Y * Yᴴ) = 0)
    (hYK : Yᴴ * (1 - Y * Yᴴ) = 0) (i : I) :
    (C149.DRE45NormalizedPair.pairOrthoFrame
      (C149.DRE45SamePacketC4.column (U*X) i)
      (C149.DRE45SamePacketC4.column (W*Y) i) (sigma i))ᴴ *
      (W*(1-Y*Yᴴ))=0 := by
  have hEK : (U*X)ᴴ*(W*(1-Y*Yᴴ))=0 := by
    calc
      (U*X)ᴴ*(W*(1-Y*Yᴴ)) = Xᴴ*((Uᴴ*W)*(1-Y*Yᴴ)) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hRK]; simp
  have hVK : (W*Y)ᴴ*(W*(1-Y*Yᴴ))=0 := by
    calc
      (W*Y)ᴴ*(W*(1-Y*Yᴴ)) = Yᴴ*((Wᴴ*W)*(1-Y*Yᴴ)) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hW,Matrix.one_mul,hYK]
  exact same_packet_pair_right_kernel_zero (U*X) (W*Y) W (1-Y*Yᴴ)
    sigma i hEK hVK

end C149.DRE45SectorOrthogonality

namespace C149.DRE45SectorOrthogonality
variable {k I : Type*} [Fintype k] [DecidableEq I]

/-- A positive pair plane is orthogonal to every different left spectral
column, in particular each unpaired zero-left line. -/
theorem same_packet_pair_other_left_zero
    (E V : Matrix k I ℂ) (sigma : I → ℝ)
    (hEE : Eᴴ * E = 1)
    (hEV : Eᴴ * V = diagonal (fun i => (sigma i : ℂ)))
    (i j : I) (hij : i ≠ j) :
    (C149.DRE45NormalizedPair.pairOrthoFrame
      (C149.DRE45SamePacketC4.column E i)
      (C149.DRE45SamePacketC4.column V i) (sigma i))ᴴ *
      C149.DRE45SamePacketC4.column E j = 0 := by
  have huu := distinct_columns_cross_zero E E i j (fun _ => (1 : ℂ))
    (by simpa only [diagonal_one] using hEE) hij
  have huvi := distinct_columns_cross_zero E V j i
    (fun i => (sigma i : ℂ)) hEV (Ne.symm hij)
  have hvu : (C149.DRE45SamePacketC4.column V i)ᴴ *
      C149.DRE45SamePacketC4.column E j = 0 := by
    have h := congrArg Matrix.conjTranspose huvi
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using h
  exact pair_frame_cross_matrix_zero _ _ _ (sigma i) huu hvu

end C149.DRE45SectorOrthogonality

namespace C149.DRE45SectorOrthogonality
variable {k I : Type*} [Fintype k]

/-- Finite sums of mutually orthogonal Hermitian projectors remain
Hermitian projectors. This is the algebraic G5 sector assembly. -/
theorem orthogonal_projector_sum
    (s : Finset I) (P : I → Matrix k k ℂ)
    (hH : ∀ i, (P i).IsHermitian)
    (hI : ∀ i, P i * P i = P i)
    (horth : ∀ i j, i ≠ j → P i * P j = 0) :
    (∑ i ∈ s, P i).IsHermitian ∧
      (∑ i ∈ s, P i)*(∑ i ∈ s, P i)=∑ i ∈ s, P i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      constructor
      · simp [Matrix.IsHermitian]
      · simp
  | @insert a s ha ih =>
      let S : Matrix k k ℂ := ∑ i ∈ s, P i
      have hAS : P a*S=0 := by
        dsimp [S]
        rw [Matrix.mul_sum]
        apply Finset.sum_eq_zero
        intro j hj
        exact horth a j (by intro he; subst j; exact ha hj)
      have hSA : S*P a=0 := by
        dsimp [S]
        rw [Matrix.sum_mul]
        apply Finset.sum_eq_zero
        intro j hj
        exact horth j a (by intro he; subst j; exact ha hj)
      have hSI : S*S=S := ih.2
      rw [Finset.sum_insert ha]
      constructor
      · exact (hH a).add ih.1
      · change (P a+S)*(P a+S)=P a+S
        noncomm_ring [hI a, hSI, hAS, hSA]

end C149.DRE45SectorOrthogonality

namespace C149.DRE45SectorOrthogonality
variable {k I J L : Type*} [Fintype k]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]

omit [Fintype I] [DecidableEq I] [Fintype J] in
private theorem orthogonal_projector_sums_zero
    (s : Finset I) (t : Finset J)
    (P : I → Matrix k k ℂ) (Q : J → Matrix k k ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ t, P i * Q j = 0) :
    (∑ i ∈ s, P i)*(∑ j ∈ t, Q j)=0 := by
  rw [Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro j hj
  exact h i hi j hj

private theorem frame_projectors_cross_zero
    (F : Matrix k J ℂ) (G : Matrix k L ℂ)
    (h : Fᴴ * G = 0) : (F*Fᴴ)*(G*Gᴴ)=0 := by
  calc
    (F*Fᴴ)*(G*Gᴴ)=F*(Fᴴ*G)*Gᴴ := by simp only [Matrix.mul_assoc]
    _=0 := by rw [h]; simp

/-- The sum of the actual positive-mode G5 planes is an orthogonal
projector. Zero modes contribute the zero matrix; ties need no special choice. -/
theorem same_packet_positive_sector_projector
    (E V : Matrix k I ℂ) (sigma : I → ℝ)
    (hEE : Eᴴ * E = 1)
    (hVV : Vᴴ * V = diagonal (fun i => if sigma i = 0 then (0 : ℂ) else 1))
    (hEV : Eᴴ * V = diagonal (fun i => (sigma i : ℂ)))
    (hFrame : ∀ i, 0 < sigma i →
      let F := C149.DRE45NormalizedPair.pairOrthoFrame
        (C149.DRE45SamePacketC4.column E i)
        (C149.DRE45SamePacketC4.column V i) (sigma i)
      Fᴴ * F = 1) :
    let F i := C149.DRE45NormalizedPair.pairOrthoFrame
      (C149.DRE45SamePacketC4.column E i)
      (C149.DRE45SamePacketC4.column V i) (sigma i)
    let Pplus := ∑ i, if 0 < sigma i then F i*(F i)ᴴ else 0
    Pplus.IsHermitian ∧ Pplus*Pplus=Pplus := by
  classical
  dsimp only
  let F i := C149.DRE45NormalizedPair.pairOrthoFrame
      (C149.DRE45SamePacketC4.column E i)
      (C149.DRE45SamePacketC4.column V i) (sigma i)
  let P i : Matrix k k ℂ := if 0 < sigma i then F i*(F i)ᴴ else 0
  change (∑ i, P i).IsHermitian ∧ (∑ i, P i)*(∑ i, P i)=∑ i, P i
  have hH (i : I) : (P i).IsHermitian := by
    by_cases hi : 0 < sigma i
    · simpa [P,hi] using (Matrix.posSemidef_self_mul_conjTranspose (F i)).isHermitian
    · simp [P,hi,Matrix.IsHermitian]
  have hI (i : I) : P i*P i=P i := by
    by_cases hi : 0 < sigma i
    · have hFi := hFrame i hi
      dsimp only at hFi
      simp only [P,hi,ite_true]
      calc
        (F i*(F i)ᴴ)*(F i*(F i)ᴴ)=F i*((F i)ᴴ*F i)*(F i)ᴴ := by
          simp only [Matrix.mul_assoc]
        _ = F i*(F i)ᴴ := by rw [hFi,Matrix.mul_one]
    · simp [P,hi]
  have horth (i j : I) (hij : i ≠ j) : P i*P j=0 := by
    by_cases hi : 0 < sigma i
    · by_cases hj : 0 < sigma j
      · simpa [P,hi,hj] using frame_projectors_cross_zero (F i) (F j)
          (same_packet_distinct_pair_planes_orthogonal E V sigma hEE hVV hEV i j hij)
      · simp [P,hi,hj]
    · simp [P,hi]
  exact orthogonal_projector_sum Finset.univ P hH hI horth

end C149.DRE45SectorOrthogonality

namespace C149.DRE45SectorOrthogonality
variable {k I : Type*} [Fintype k] [Fintype I] [DecidableEq I]

/-- The zero-left singular columns form an actual orthogonal projection. -/
theorem same_packet_zero_left_sector_projector
    (E : Matrix k I ℂ) (sigma : I → ℝ) (hEE : Eᴴ * E = 1) :
    let Pzero := ∑ i, if sigma i = 0 then
      (C149.DRE45SamePacketC4.column E i)*
        (C149.DRE45SamePacketC4.column E i)ᴴ else 0
    Pzero.IsHermitian ∧ Pzero*Pzero=Pzero := by
  classical
  dsimp only
  let u i := C149.DRE45SamePacketC4.column E i
  let P i : Matrix k k ℂ := if sigma i=0 then u i*(u i)ᴴ else 0
  change (∑ i, P i).IsHermitian ∧ (∑ i, P i)*(∑ i, P i)=∑ i, P i
  have hNorm (i : I) : (u i)ᴴ*u i=1 := by
    have hcol : (u i)ᴴ*u i = (Eᴴ*E).submatrix
        (fun _ : Unit => i) (fun _ : Unit => i) := by
      ext a b
      cases a; cases b
      rfl
    rw [hcol,hEE]
    ext a b
    cases a; cases b
    simp
  have hH (i : I) : (P i).IsHermitian := by
    by_cases hi : sigma i=0
    · simpa [P,hi] using (Matrix.posSemidef_self_mul_conjTranspose (u i)).isHermitian
    · simp [P,hi,Matrix.IsHermitian]
  have hI (i : I) : P i*P i=P i := by
    by_cases hi : sigma i=0
    · simp only [P,hi,ite_true]
      calc
        (u i*(u i)ᴴ)*(u i*(u i)ᴴ)=u i*((u i)ᴴ*u i)*(u i)ᴴ := by
          simp only [Matrix.mul_assoc]
        _ = u i*(u i)ᴴ := by rw [hNorm,Matrix.mul_one]
    · simp [P,hi]
  have horth (i j : I) (hij : i ≠ j) : P i*P j=0 := by
    by_cases hi : sigma i=0
    · by_cases hj : sigma j=0
      · simpa [P,hi,hj] using frame_projectors_cross_zero (u i) (u j)
          (distinct_columns_cross_zero E E i j (fun _ => (1 : ℂ))
            (by simpa only [diagonal_one] using hEE) hij)
      · simp [P,hi,hj]
    · simp [P,hi]
  exact orthogonal_projector_sum Finset.univ P hH hI horth

end C149.DRE45SectorOrthogonality
