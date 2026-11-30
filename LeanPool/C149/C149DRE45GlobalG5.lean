/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45SameTupleG6

/-! Source DRE45 G5: orthogonal plane and line accounting. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45GlobalG5
open C003B.BlockGap

variable {k A B D : Type*} [Fintype k] [DecidableEq k]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype D]

/-- Once the actual positive-pair planes and the two unpaired sectors have
been identified as orthogonal projections, their union and unused complement
are orthogonal projections, and all state mass is accounted for. This is the
global algebraic part of G5; the hypotheses must be discharged by the one
physical spectral packet. -/
theorem orthogonal_sector_projection_and_mass
    (tau Ppair Pleft Pright : Matrix k k ℂ)
    (hpH : Ppair.IsHermitian) (hlH : Pleft.IsHermitian)
    (hrH : Pright.IsHermitian)
    (hpI : Ppair * Ppair = Ppair) (hlI : Pleft * Pleft = Pleft)
    (hrI : Pright * Pright = Pright)
    (hpl : Ppair * Pleft = 0) (hpr : Ppair * Pright = 0)
    (hlr : Pleft * Pright = 0) :
    let Pperp := 1-Ppair-Pleft-Pright
    Pperp.IsHermitian ∧ Pperp*Pperp=Pperp ∧ Pperp.PosSemidef ∧
      rTr tau = rTr (tau*Ppair) + rTr (tau*Pleft) +
        rTr (tau*Pright) + rTr (tau*Pperp) := by
  dsimp
  have hlp : Pleft*Ppair=0 := by
    have h := congrArg Matrix.conjTranspose hpl
    simpa only [conjTranspose_mul,conjTranspose_zero,hpH.eq,hlH.eq] using h
  have hrp : Pright*Ppair=0 := by
    have h := congrArg Matrix.conjTranspose hpr
    simpa only [conjTranspose_mul,conjTranspose_zero,hpH.eq,hrH.eq] using h
  have hrl : Pright*Pleft=0 := by
    have h := congrArg Matrix.conjTranspose hlr
    simpa only [conjTranspose_mul,conjTranspose_zero,hlH.eq,hrH.eq] using h
  have hQH : (Ppair+Pleft+Pright).IsHermitian := by
    simp only [Matrix.IsHermitian,conjTranspose_add,hpH.eq,hlH.eq,hrH.eq]
  have hQI : (Ppair+Pleft+Pright)*(Ppair+Pleft+Pright)=
      Ppair+Pleft+Pright := by
    noncomm_ring [hpI,hlI,hrI,hpl,hpr,hlr,hlp,hrp,hrl]
  have hPH : (1-(Ppair+Pleft+Pright)).IsHermitian :=
    Matrix.isHermitian_one.sub hQH
  have hPI : (1-(Ppair+Pleft+Pright))*(1-(Ppair+Pleft+Pright))=
      1-(Ppair+Pleft+Pright) := by
    calc
      (1-(Ppair+Pleft+Pright))*(1-(Ppair+Pleft+Pright)) =
          1-(Ppair+Pleft+Pright)-(Ppair+Pleft+Pright)+
            (Ppair+Pleft+Pright)*(Ppair+Pleft+Pright) := by noncomm_ring
      _ = 1-(Ppair+Pleft+Pright) := by rw [hQI]; abel
  have hPP := C003B.BlockGap.complement_projection_posSemidef hQH hQI
  have he : 1-Ppair-Pleft-Pright=1-(Ppair+Pleft+Pright) := by abel
  rw [he]
  refine ⟨hPH,hPI,hPP,?_⟩
  have hId : tau = tau*Ppair + tau*Pleft + tau*Pright +
      tau*(1-(Ppair+Pleft+Pright)) := by
    noncomm_ring
  conv_lhs => rw [hId]
  simp only [rTr_add]

omit [DecidableEq k] in
/-- The positive-mode plane in G5 is an actual rank-two orthogonal
projection. Its physical mass is exactly the source's omega, with no
invariance premise on tau. -/
theorem physical_pair_projection_mass
    (tau : Matrix k k ℂ) (u v : Matrix k Unit ℂ)
    (sigma t0 t1 : ℝ) (hTau : tau.IsHermitian)
    (hu : uᴴ * u = 1) (hv : vᴴ * v = 1)
    (huv : uᴴ * v = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hwt : uᴴ * tau * v = 0)
    (ht0 : uᴴ * tau * u = (t0 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (ht1 : vᴴ * tau * v = (t1 : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hs0 : 0 ≤ sigma) (hs1 : sigma < 1) :
    let F := C149.DRE45NormalizedPair.pairOrthoFrame u v sigma
    let P := F*Fᴴ
    P.IsHermitian ∧ P*P=P ∧ P.PosSemidef ∧
      rTr (tau*P) = (t0+t1)/(1-sigma^2) := by
  dsimp
  let F := C149.DRE45NormalizedPair.pairOrthoFrame u v sigma
  have hC1 := C149.DRE45NormalizedPair.weighted_pair_C1 tau u v sigma t0 t1
    hTau hu hv huv hwt ht0 ht1 hs0 hs1
  have hPH : (F*Fᴴ).IsHermitian :=
    (Matrix.posSemidef_self_mul_conjTranspose F).isHermitian
  have hPI : (F*Fᴴ)*(F*Fᴴ)=F*Fᴴ := by
    calc
      (F*Fᴴ)*(F*Fᴴ)=F*(Fᴴ*F)*Fᴴ := by simp only [Matrix.mul_assoc]
      _ = F*Fᴴ := by rw [hC1.1,Matrix.mul_one]
  have hPP : (F*Fᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose F
  refine ⟨hPH,hPI,hPP,?_⟩
  rw [show rTr (tau*(F*Fᴴ)) = rTr (Fᴴ*tau*F) by
    calc
      rTr (tau*(F*Fᴴ)) = rTr ((tau*F)*Fᴴ) := by rw [Matrix.mul_assoc]
      _ = rTr (Fᴴ*(tau*F)) := rTr_mul_comm _ _
      _ = rTr (Fᴴ*tau*F) := by rw [Matrix.mul_assoc]]
  rw [hC1.2, C003B.BlockGap.rTr_fromBlocks]
  simp only [rTr, Matrix.trace_smul]
  simp only [Matrix.trace_one, Fintype.card_unit, Nat.cast_one, smul_eq_mul,
    mul_one, Complex.ofReal_re]
  let qv : ℂ := (((Real.sqrt (1-sigma^2))⁻¹ : ℝ) : ℂ)
  change t0 + ((((t1+sigma^2*t0 : ℝ) : ℂ)*qv^2).re) =
    (t0+t1)/(1-sigma^2)
  dsimp [qv]
  push_cast
  norm_cast
  have hz : 0 < 1-sigma^2 := by nlinarith
  rw [inv_pow, Real.sq_sqrt (le_of_lt hz)]
  field_simp
  ring

omit [Fintype k] [DecidableEq k] in
/-- The orthonormal pair projector has exactly the source's four-term G5
formula; no diagonalization of tau or comparison matrices is involved. -/
theorem physical_pair_projection_G5
    (u v : Matrix k Unit ℂ) (sigma : ℝ)
    (hs0 : 0 ≤ sigma) (hs1 : sigma < 1) :
    let F := C149.DRE45NormalizedPair.pairOrthoFrame u v sigma
    F*Fᴴ = ((1-sigma^2)⁻¹ : ℝ) •
      (u*uᴴ+v*vᴴ-(sigma : ℂ) • (u*vᴴ)-(sigma : ℂ) • (v*uᴴ)) := by
  dsimp
  let qv : ℂ := (((Real.sqrt (1-sigma^2))⁻¹ : ℝ) : ℂ)
  have hq : qv^2 = (((1-sigma^2)⁻¹ : ℝ) : ℂ) := by
    dsimp [qv]
    push_cast
    norm_cast
    have hz : 0 ≤ 1-sigma^2 := by nlinarith
    rw [inv_pow,Real.sq_sqrt hz]
  change (fromCols u (qv • (v-(sigma : ℂ) • u))) *
      (fromCols u (qv • (v-(sigma : ℂ) • u)))ᴴ = _
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows]
  simp only [conjTranspose_smul, conjTranspose_sub,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul]
  have hqs : star qv = qv := by simp [qv]
  rw [hqs]
  have hss : star (sigma : ℂ) = (sigma : ℂ) := by simp
  rw [hss]
  change u*uᴴ + qv • (qv • (v*vᴴ-(sigma : ℂ) • (u*vᴴ)) -
      ((sigma : ℂ)*qv) • (v*uᴴ-(sigma : ℂ) • (u*uᴴ))) =
    (((1-sigma^2)⁻¹ : ℝ) : ℂ) •
      (u*uᴴ+v*vᴴ-(sigma : ℂ) • (u*vᴴ)-(sigma : ℂ) • (v*uᴴ))
  rw [← hq]
  have hz : (1-sigma^2) ≠ 0 := by nlinarith
  have hc : 1+qv^2*(sigma : ℂ)^2=qv^2 := by
    rw [hq]
    norm_cast
    field_simp
    ring
  let A : Matrix k k ℂ := u*uᴴ
  let B : Matrix k k ℂ := v*vᴴ
  let C : Matrix k k ℂ := u*vᴴ
  let D : Matrix k k ℂ := v*uᴴ
  change A+qv • (qv • (B-(sigma : ℂ) • C) -
      ((sigma : ℂ)*qv) • (D-(sigma : ℂ) • A)) =
    qv^2 • (A+B-(sigma : ℂ) • C-(sigma : ℂ) • D)
  calc
    A+qv • (qv • (B-(sigma : ℂ) • C) -
        ((sigma : ℂ)*qv) • (D-(sigma : ℂ) • A)) =
      (1+qv^2*(sigma : ℂ)^2) • A + qv^2 • B -
        (qv^2*(sigma : ℂ)) • C - (qv^2*(sigma : ℂ)) • D := by module
    _ = qv^2 • A + qv^2 • B -
        (qv^2*(sigma : ℂ)) • C - (qv^2*(sigma : ℂ)) • D := by rw [hc]
    _ = qv^2 • (A+B-(sigma : ℂ) • C-(sigma : ℂ) • D) := by module

/-- G5's positive-plane projection and omega accounting on one actual
rectangular physical spectral packet. The same X, sigma and Y also carry
the C3/C4 premises and the opposite kernel; this theorem deliberately does
not claim the global complement identity. -/
theorem actual_packet_positive_G5
    (tau : Matrix k k ℂ) (U : Matrix k A ℂ) (W : Matrix k B ℂ)
    (m : ℝ) (hTau : tau.IsHermitian)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hUW : Uᴴ * tau * W = 0)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (4 * m) • (1 : Matrix k k ℂ)) :
    ∃ X : Matrix.unitaryGroup A ℂ, ∃ sigma : A → ℝ, ∃ Y : Matrix B A ℂ,
      ((Uᴴ*W)*(Uᴴ*W)ᴴ)*(X : Matrix A A ℂ)=
        (X : Matrix A A ℂ)*diagonal (fun i => (sigma i : ℂ)^2) ∧
      (Uᴴ*W)*Y=(X : Matrix A A ℂ)*diagonal (fun i => (sigma i : ℂ)) ∧
      Yᴴ*Y=diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) ∧
      (Uᴴ*W)*(1-Y*Yᴴ)=0 ∧
      ∀ i, 0 < sigma i →
        let u := C149.DRE45SamePacketC4.column (U*(X : Matrix A A ℂ)) i
        let v := C149.DRE45SamePacketC4.column (W*Y) i
        let F := C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i)
        let P := F*Fᴴ
        P.IsHermitian ∧ P*P=P ∧ P.PosSemidef ∧
        P = ((1-(sigma i)^2)⁻¹ : ℝ) •
          (u*uᴴ+v*vᴴ-(sigma i : ℂ) • (u*vᴴ)-
            (sigma i : ℂ) • (v*uᴴ)) ∧
        rTr (tau*P) =
          ((((uᴴ*tau*u) () ()).re+((vᴴ*tau*v) () ()).re)/
            (1-(sigma i)^2)) := by
  obtain ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK,hC4⟩ :=
    C149.DRE45SamePacketC4.actual_physical_same_packet_C4
      tau U W m hTau hU hW hUW hm hlo hhi
  refine ⟨X,sigma,Y,hEig,hRY,hYY,hRK,?_⟩
  intro i hi
  dsimp only
  let u := C149.DRE45SamePacketC4.column (U*(X : Matrix A A ℂ)) i
  let v := C149.DRE45SamePacketC4.column (W*Y) i
  rcases hC4 i hi with
    ⟨hu,hv,huv,hwt,hs1,ht0,ht1,_,_,_,_,_,_,_,_,_,_,_⟩
  have hpm := physical_pair_projection_mass tau
    (C149.DRE45SamePacketC4.column (U*(X : Matrix A A ℂ)) i)
    (C149.DRE45SamePacketC4.column (W*Y) i)
    (sigma i) ((uᴴ*tau*u) () ()).re ((vᴴ*tau*v) () ()).re
    hTau hu hv huv hwt ht0 ht1 (hs i) hs1
  exact ⟨hpm.1,hpm.2.1,hpm.2.2.1,
    physical_pair_projection_G5 _ _ (sigma i) (hs i) hs1,
    hpm.2.2.2⟩

end C149.DRE45GlobalG5
