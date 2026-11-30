/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45SectorOrthogonality

/-! Same-packet three-sector geometry for the physical G5 accounting. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45ThreeSectorG5
open C003B.BlockGap

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The selected column of the matrix, represented with a singleton column index. -/
def col (E : Matrix k I ℂ) (i : I) : Matrix k Unit ℂ :=
  C149.DRE45SamePacketC4.column E i

/-- The two-column frame formed by retaining the selected column of `E` and normalizing the
orthogonal component of its partner from `V`. -/
def frame (E V : Matrix k I ℂ) (sigma : I → ℝ) (i : I) :
    Matrix k (Unit ⊕ Unit) ℂ :=
  C149.DRE45NormalizedPair.pairOrthoFrame (col E i) (col V i) (sigma i)

/-- The positive-overlap sector matrix, formed by summing the frame products with their conjugate
transposes at indices with positive overlap. -/
def Pplus (E V : Matrix k I ℂ) (sigma : I → ℝ) : Matrix k k ℂ :=
  ∑ i, if 0 < sigma i then frame E V sigma i * (frame E V sigma i)ᴴ else 0

/-- The zero-overlap left sector matrix, formed by summing the selected left-column outer products
at indices with zero overlap. -/
def Pzero (E : Matrix k I ℂ) (sigma : I → ℝ) : Matrix k k ℂ :=
  ∑ i, if sigma i = 0 then col E i * (col E i)ᴴ else 0

/-- The right sector matrix obtained by conjugating the right-coordinate kernel matrix by the
ambient right frame. -/
def Pright (W : Matrix k J ℂ) (K : Matrix J J ℂ) : Matrix k k ℂ :=
  W*K*Wᴴ

omit [DecidableEq k] in
/-- The actual right-kernel sector is a Hermitian idempotent when the
right-label kernel and the physical right frame are orthogonal projections. -/
theorem right_sector_projector
    (W : Matrix k J ℂ) (K : Matrix J J ℂ)
    (hW : Wᴴ * W = 1) (hKH : K.IsHermitian) (hKI : K * K = K) :
    (Pright W K).IsHermitian ∧ (Pright W K)*(Pright W K)=Pright W K := by
  constructor
  · change (W*K*Wᴴ).IsHermitian
    simp only [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hKH.eq]
    simp only [Matrix.mul_assoc]
  · change (W*K*Wᴴ)*(W*K*Wᴴ)=W*K*Wᴴ
    calc
      (W*K*Wᴴ)*(W*K*Wᴴ)=W*K*(Wᴴ*W)*K*Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W*K*K*Wᴴ := by rw [hW]; simp only [Matrix.mul_one]
      _ = W*K*Wᴴ := by
        calc
          W*K*K*Wᴴ = W*(K*K)*Wᴴ := by simp only [Matrix.mul_assoc]
          _ = W*K*Wᴴ := by rw [hKI]

omit [DecidableEq k] in
/-- The positive-pair and zero-left projectors are orthogonal on the same
spectral tuple; no choice of a basis of a degenerate singular space is made. -/
theorem positive_zero_cross
    (E V : Matrix k I ℂ) (sigma : I → ℝ)
    (hEE : Eᴴ * E = 1)
    (hEV : Eᴴ * V = diagonal (fun i => (sigma i : ℂ))) :
    Pplus E V sigma * Pzero E sigma = 0 := by
  classical
  dsimp [Pplus, Pzero]
  rw [Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : 0 < sigma i
  · simp only [hi, ite_true]
    rw [Matrix.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : sigma j = 0
    · simp only [hj, ite_true]
      have hij : i ≠ j := by
        intro he
        subst j
        exact (ne_of_gt hi) hj
      have hc := C149.DRE45SectorOrthogonality.same_packet_pair_other_left_zero
        E V sigma hEE hEV i j hij
      change (frame E V sigma i)ᴴ * col E j = 0 at hc
      change (frame E V sigma i * (frame E V sigma i)ᴴ) *
          (col E j * (col E j)ᴴ)=0
      calc
        (frame E V sigma i * (frame E V sigma i)ᴴ) *
            (col E j * (col E j)ᴴ) =
          frame E V sigma i * ((frame E V sigma i)ᴴ * col E j) *
            (col E j)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hc]; simp
    · simp [hj]
  · simp [hi]

omit [DecidableEq k] [DecidableEq I] [DecidableEq J] in
/-- Positive pair planes are orthogonal to the actual right kernel, with
the same E,V,W,K tuple used for all sectors. -/
theorem positive_right_cross
    (E V : Matrix k I ℂ) (W : Matrix k J ℂ)
    (K : Matrix J J ℂ) (sigma : I → ℝ)
    (hEK : Eᴴ * (W * K) = 0) (hVK : Vᴴ * (W * K) = 0) :
    Pplus E V sigma * Pright W K = 0 := by
  classical
  dsimp [Pplus,Pright]
  rw [Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : 0 < sigma i
  · simp only [hi,ite_true]
    have hc := C149.DRE45SectorOrthogonality.same_packet_pair_right_kernel_zero
      E V W K sigma i hEK hVK
    change (frame E V sigma i)ᴴ * (W*K)=0 at hc
    change (frame E V sigma i * (frame E V sigma i)ᴴ) *
      (W*K*Wᴴ)=0
    calc
      (frame E V sigma i * (frame E V sigma i)ᴴ) * (W*K*Wᴴ)=
        frame E V sigma i * ((frame E V sigma i)ᴴ * (W*K)) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _=0 := by rw [hc]; simp
  · simp [hi]

omit [DecidableEq k] [DecidableEq I] [DecidableEq J] in
/-- The zero-left columns are orthogonal to the same right kernel. -/
theorem zero_right_cross
    (E : Matrix k I ℂ) (W : Matrix k J ℂ)
    (K : Matrix J J ℂ) (sigma : I → ℝ)
    (hEK : Eᴴ * (W * K) = 0) :
    Pzero E sigma * Pright W K = 0 := by
  classical
  dsimp [Pzero,Pright]
  rw [Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : sigma i=0
  · simp only [hi,ite_true]
    have hc : (col E i)ᴴ*(W*K)=0 := by
      ext a b
      cases a
      change (Eᴴ*(W*K)) i b = 0
      simp only [hEK, Matrix.zero_apply]
    calc
      (col E i * (col E i)ᴴ)*(W*K*Wᴴ)=
        col E i * ((col E i)ᴴ*(W*K))*Wᴴ := by simp only [Matrix.mul_assoc]
      _=0 := by rw [hc]; simp
  · simp [hi]

/-- The three source G5 sectors on one common spectral packet give a
positive orthogonal complement and exact total-state trace accounting.
The Gram and kernel premises are then discharged by the actual physical
rectangular packet below. -/
theorem same_packet_three_sector_projection_and_mass
    (tau : Matrix k k ℂ) (E V : Matrix k I ℂ)
    (W : Matrix k J ℂ) (K : Matrix J J ℂ) (sigma : I → ℝ)
    (hEE : Eᴴ * E = 1)
    (hVV : Vᴴ * V = diagonal (fun i => if sigma i = 0 then (0 : ℂ) else 1))
    (hEV : Eᴴ * V = diagonal (fun i => (sigma i : ℂ)))
    (hFrame : ∀ i, 0 < sigma i →
      (frame E V sigma i)ᴴ * frame E V sigma i = 1)
    (hW : Wᴴ * W = 1) (hKH : K.IsHermitian) (hKI : K * K = K)
    (hEK : Eᴴ * (W * K) = 0) (hVK : Vᴴ * (W * K) = 0) :
    let Ppair := Pplus E V sigma
    let Pleft := Pzero E sigma
    let Pr := Pright W K
    let Pperp := 1-Ppair-Pleft-Pr
    Pperp.IsHermitian ∧ Pperp*Pperp=Pperp ∧ Pperp.PosSemidef ∧
      rTr tau = rTr (tau*Ppair) + rTr (tau*Pleft) +
        rTr (tau*Pr) + rTr (tau*Pperp) := by
  dsimp only
  have hp := C149.DRE45SectorOrthogonality.same_packet_positive_sector_projector
    E V sigma hEE hVV hEV hFrame
  have hl := C149.DRE45SectorOrthogonality.same_packet_zero_left_sector_projector
    E sigma hEE
  have hr := right_sector_projector W K hW hKH hKI
  have hpl := positive_zero_cross E V sigma hEE hEV
  have hpr := positive_right_cross E V W K sigma hEK hVK
  have hlr := zero_right_cross E W K sigma hEK
  exact C149.DRE45GlobalG5.orthogonal_sector_projection_and_mass
    tau (Pplus E V sigma) (Pzero E sigma) (Pright W K)
    hp.1 hl.1 hr.1 hp.2 hl.2 hr.2 hpl hpr hlr

omit [DecidableEq k] [DecidableEq I] in
/-- The positive-sector trace is the finite sum of source omega weights
whenever the same-packet pairwise mass identity has been established. -/
theorem same_packet_positive_mass_sum
    (tau : Matrix k k ℂ) (E V : Matrix k I ℂ)
    (sigma : I → ℝ) (omega : I → ℝ)
    (hMass : ∀ i, 0 < sigma i →
      rTr (tau * (frame E V sigma i * (frame E V sigma i)ᴴ)) = omega i) :
    rTr (tau * Pplus E V sigma)=
      ∑ i, if 0 < sigma i then omega i else 0 := by
  classical
  let P i : Matrix k k ℂ :=
    if 0 < sigma i then frame E V sigma i*(frame E V sigma i)ᴴ else 0
  change rTr (tau * ∑ i, P i)=∑ i, if 0 < sigma i then omega i else 0
  have hsum (s : Finset I) :
      rTr (tau * ∑ i ∈ s, P i)=
        ∑ i ∈ s, if 0 < sigma i then omega i else 0 := by
    induction s using Finset.induction_on with
    | empty => simp [rTr]
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha,Matrix.mul_add,rTr_add,ih]
        by_cases hp : 0 < sigma a
        · simp [P,hp,hMass a hp]
        · simp [P,hp,rTr]
  exact hsum Finset.univ

/-- The three-sector orthogonal complement and state-mass accounting are
realized by one source-faithful physical rectangular singular packet. The
same witness also carries the source's nonnegative sigma and kernel data;
there is no assumption that a comparison matrix is block diagonal. -/
theorem actual_physical_three_sector_G5
    (tau : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (m : ℝ) (hTau : tau.IsHermitian)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hUW : Uᴴ * tau * W = 0)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (4 * m) • (1 : Matrix k k ℂ)) :
    ∃ X : Matrix.unitaryGroup I ℂ, ∃ sigma : I → ℝ, ∃ Y : Matrix J I ℂ,
      (∀ i, 0 ≤ sigma i) ∧
      (Uᴴ*W)*Y = (X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)) ∧
      Yᴴ*Y=diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) ∧
      (Uᴴ*W)*(1-Y*Yᴴ)=0 ∧
      let E := U*(X : Matrix I I ℂ)
      let V := W*Y
      let K := 1-Y*Yᴴ
      let Ppair := Pplus E V sigma
      let Pleft := Pzero E sigma
      let Pr := Pright W K
      let Pperp := 1-Ppair-Pleft-Pr
      let omega := fun i : I =>
        ((((col E i)ᴴ*tau*col E i) () ()).re +
          (((col V i)ᴴ*tau*col V i) () ()).re)/(1-(sigma i)^2)
      (Pperp.IsHermitian ∧ Pperp*Pperp=Pperp ∧ Pperp.PosSemidef ∧
        rTr tau = rTr (tau*Ppair) + rTr (tau*Pleft) +
          rTr (tau*Pr) + rTr (tau*Pperp)) ∧
        rTr (tau*Ppair)=∑ i, if 0 < sigma i then omega i else 0 := by
  obtain ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK,hC4⟩ :=
    C149.DRE45SamePacketC4.actual_physical_same_packet_C4
      tau U W m hTau hU hW hUW hm hlo hhi
  refine ⟨X,sigma,Y,hs,hRY,hYY,hRK,?_⟩
  dsimp only
  have hX : (X : Matrix I I ℂ)ᴴ*X=1 := Unitary.coe_star_mul_self X
  have hEE : (U*(X : Matrix I I ℂ))ᴴ * (U*(X : Matrix I I ℂ))=1 := by
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,
      hU, Matrix.one_mul, hX]
  have hVV : (W*Y)ᴴ*(W*Y)=diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W,
      hW, Matrix.one_mul] using hYY
  have hEV : (U*(X : Matrix I I ℂ))ᴴ*(W*Y)=diagonal (fun i => (sigma i : ℂ)) := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hXY
  have hFrame : ∀ i, 0 < sigma i →
      (frame (U*(X : Matrix I I ℂ)) (W*Y) sigma i)ᴴ *
        frame (U*(X : Matrix I I ℂ)) (W*Y) sigma i=1 := by
    intro i hi
    rcases hC4 i hi with
      ⟨_,_,_,_,_,_,_,_,_,_,hFi,_,_,_,_,_,_,_⟩
    exact hFi
  have hEK : (U*(X : Matrix I I ℂ))ᴴ*(W*(1-Y*Yᴴ))=0 := by
    calc
      (U*(X : Matrix I I ℂ))ᴴ*(W*(1-Y*Yᴴ)) =
          (X : Matrix I I ℂ)ᴴ*((Uᴴ*W)*(1-Y*Yᴴ)) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hRK]; simp
  have hVK : (W*Y)ᴴ*(W*(1-Y*Yᴴ))=0 := by
    calc
      (W*Y)ᴴ*(W*(1-Y*Yᴴ)) = Yᴴ*((Wᴴ*W)*(1-Y*Yᴴ)) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hW,Matrix.one_mul,hYK]
  constructor
  · exact same_packet_three_sector_projection_and_mass tau
      (U*(X : Matrix I I ℂ)) (W*Y) W (1-Y*Yᴴ) sigma
      hEE hVV hEV hFrame hW hKH hKI hEK hVK
  · apply same_packet_positive_mass_sum tau
      (U*(X : Matrix I I ℂ)) (W*Y) sigma
      (fun i =>
        ((((col (U*(X : Matrix I I ℂ)) i)ᴴ*tau*col (U*(X : Matrix I I ℂ)) i) () ()).re +
          (((col (W*Y) i)ᴴ*tau*col (W*Y) i) () ()).re)/(1-(sigma i)^2))
    intro i hi
    let u := col (U*(X : Matrix I I ℂ)) i
    let v := col (W*Y) i
    rcases hC4 i hi with
      ⟨hu,hv,huv,hwt,hs1,ht0,ht1,_,_,_,_,_,_,_,_,_,_,_⟩
    have hp := C149.DRE45GlobalG5.physical_pair_projection_mass tau u v
      (sigma i) ((uᴴ*tau*u) () ()).re ((vᴴ*tau*v) () ()).re
      hTau hu hv huv hwt ht0 ht1 (hs i) hs1
    exact hp.2.2.2

end C149.DRE45ThreeSectorG5
