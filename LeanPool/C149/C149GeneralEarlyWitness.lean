/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralEarlyPacket
public import LeanPool.C149.C149GeneralEarlyFinite
public import LeanPool.C149.C149.ScalarSupportMax
public import LeanPool.C149.C149DRE45SameWitnessRightDeficit
public import LeanPool.C149.C149DRE45SameWitnessC4Retained
public import LeanPool.C149.C149DRE45PhysicalInputMasses
public import LeanPool.C149.C149DRE45PositiveRightMass
public import LeanPool.C149.C149DRE45ZeroLeftTrace

/-! General same-witness support: select actual_physical_same_packet once,
then use identities for that particular physical packet. The positive
spectral parameters p,q and all preparation controls remain arbitrary.
The auxiliary overlap bound r=1 is the ordinary frame contraction. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.GeneralEarlyWitness
open C003B.BlockGap C149.DRE43Completion C149.DRE43ThresholdSupport
open C149.DRE45ThreeSectorG5 C149.ScalarSupportMax

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A finite restriction, with no enumeration or ordering of singular modes. -/
theorem sum_indicator_subtype {A : Type*} [Fintype A]
    (p : A → Prop) [DecidablePred p] (f : A → ℝ) :
    (∑ i : A, if p i then f i else 0) = ∑ i : {i // p i}, f i.1 := by
  classical
  calc
    (∑ i : A, if p i then f i else 0) = ∑ i ∈ Finset.univ.filter p, f i := by
      rw [Finset.sum_filter]
    _ = ∑ i : {i // p i}, f i.1 :=
      Finset.sum_subtype _ (by intro i; simp) f

omit [DecidableEq I] in
theorem sum_positive_zero (sigma f : I → ℝ) (hs : ∀ i, 0 ≤ sigma i) :
    (∑ i, f i) = (∑ i : {i // 0 < sigma i}, f i.1) +
      (∑ i : {i // sigma i=0}, f i.1) := by
  classical
  calc
    (∑ i, f i) = ∑ i, ((if 0 < sigma i then f i else 0) +
        (if sigma i=0 then f i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 < sigma i
      · simp [hi,ne_of_gt hi]
      · have hi0 : sigma i=0 := le_antisymm (le_of_not_gt hi) (hs i)
        simp [hi0]
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_indicator_subtype, sum_indicator_subtype]

omit [DecidableEq k] [Fintype I] [DecidableEq I] in
/-- Column masses agree definitionally with the same whole-frame diagonal. -/
theorem column_diagonal (A : Matrix k k ℂ) (E : Matrix k I ℂ) (i : I) :
    (((C149.DRE45ThreeSectorG5.col E i)ᴴ*A*C149.DRE45ThreeSectorG5.col E i) () ()).re =
      ((Eᴴ*A*E) i i).re := by
  rfl

omit [DecidableEq I] in
private theorem weighted_sum_positive_zero (sigma f coef : I → ℝ)
    (hs : ∀ i, 0 ≤ sigma i) (B : {i // 0 < sigma i} → ℝ) (a : ℝ)
    (hPos : ∀ i : {i // 0 < sigma i}, coef i.1 = B i)
    (hZero : ∀ i : {i // sigma i = 0}, coef i.1 = a) :
    (∑ i, f i * coef i) = (∑ i : {i // 0 < sigma i}, B i * f i.1) +
      a * (∑ i : {i // sigma i = 0}, f i.1) := by
  rw [sum_positive_zero sigma (fun i => f i * coef i) hs, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [hPos i]
    exact mul_comm _ _
  · apply Finset.sum_congr rfl
    intro i _
    rw [hZero i]
    exact mul_comm _ _

/-- Physical pointwise support from scalar angle bounds on one actual packet.
The scalar premise involves only an explicit one-variable function. No physical
pointwise cap, second packet, completed frame or comparison pinching is assumed. -/
theorem actual_same_witness_pointwise
    (tau C0 C1 : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (p q scale c alpha eta lam bound : ℝ)
    (hTau : tau.IsHermitian) (hNorm : rTr tau = 1)
    (hp : 0 < p) (hq : 0 < q) (hscale : 0 < scale) (hsum : p + q = 1)
    (hlo : (q * scale) • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (p * scale) • (1 : Matrix k k ℂ))
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha) (heta : 0 ≤ eta) (hbound : 0 ≤ bound)
    (hSupport : ∀ z ∈ Set.Icc (4 * p * q) 1,
      alpha * max 0 (bValue c z - lam) * z + eta * C149.OnePlaneScalar.mPlus p q z ≤ bound)
    (hUnpairedL : max 0 (alpha * (aValue c - lam) + eta) ≤ bound)
    (hUnpairedR : max 0 (alpha * (aValue c - lam)) ≤ bound)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hUW : Uᴴ * tau * W = 0)
    (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef) (hSplit : C0 + C1 = tau) :
    alpha*(comparisonMass C0 C1 c U W-lam*(mass C0 U+mass C1 W))
      +eta*mass C0 U≤bound := by
  classical
  -- This is the ONLY actual-packet existential eliminated in this proof.
  obtain ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK,hC4⟩ :=
    C149.GeneralEarlyPacket.actual_physical_same_packet
      tau U W p q scale hTau hU hW hUW hp hq hscale hsum hlo hhi
  let E := U*(X : Matrix I I ℂ)
  let V := W*Y
  let K : Matrix J J ℂ := 1-Y*Yᴴ
  let Pr := Pright W K
  let Pperp := 1-Pplus E V sigma-Pzero E sigma-Pr
  let Ip := {i : I // 0 < sigma i}
  let Iz := {i : I // sigma i=0}
  let t0a := fun i : I => (((C149.DRE45ThreeSectorG5.col E i)ᴴ*tau*C149.DRE45ThreeSectorG5.col
    E i) () ()).re
  let t1a := fun i : I => (((C149.DRE45ThreeSectorG5.col V i)ᴴ*tau*C149.DRE45ThreeSectorG5.col
    V i) () ()).re
  let k0a := fun i : I => (((C149.DRE45ThreeSectorG5.col E i)ᴴ*C0*C149.DRE45ThreeSectorG5.col
    E i) () ()).re
  let l1a := fun i : I => (((C149.DRE45ThreeSectorG5.col V i)ᴴ*C1*C149.DRE45ThreeSectorG5.col
    V i) () ()).re
  let za := fun i : I => 1-(sigma i)^2
  let wa := fun i : I => (t0a i+t1a i)/za i
  let z := fun i : Ip => za i.1
  let omega := fun i : Ip => wa i.1
  let x := fun i : Ip => t0a i.1/omega i
  let cap := fun i : Ip => C149.OnePlaneScalar.mPlus p q (z i)
  let Bs := fun i : Ip => bValue c (z i)
  let t0 := fun i : Ip => t0a i.1
  let t1 := fun i : Ip => t1a i.1
  let k0 := fun i : Ip => k0a i.1
  let l1 := fun i : Ip => l1a i.1
  let tL := fun i : Iz => t0a i.1
  let kL := fun i : Iz => k0a i.1
  let tR := fun _ : Unit => rTr (tau*Pr)
  let lR := fun _ : Unit => rTr (C1*Pr)
  have hzero : ∀ i, sigma i=0 → C149.DRE45SamePacketC4.column Y i=0 :=
    fun i hi => C149.DRE45SameWitnessPartialIso.zero_partner_column_of_partial_isometry
      Y sigma hYY i hi
  have hX : (X : Matrix I I ℂ)ᴴ*X=1 := Unitary.coe_star_mul_self X
  have hEE : Eᴴ*E=1 := by
    dsimp [E]
    simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,
      hU,Matrix.one_mul,hX]
  have hVV : Vᴴ*V=diagonal (fun i => if sigma i=0 then (0:ℂ) else 1) := by
    simpa only [V,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ W,
      hW,Matrix.one_mul] using hYY
  have hEV : Eᴴ*V=diagonal (fun i => (sigma i : ℂ)) := by
    simpa only [E,V,conjTranspose_mul,Matrix.mul_assoc] using hXY
  have hFrame : ∀ i, 0 < sigma i → (frame E V sigma i)ᴴ*frame E V sigma i=1 := by
    intro i hi
    rcases hC4 i hi with ⟨_,_,_,_,_,_,_,_,_,_,hFi,_,_,_,_,_,_,_⟩
    exact hFi
  have hEK : Eᴴ*(W*K)=0 := by
    calc
      Eᴴ*(W*K)=(X : Matrix I I ℂ)ᴴ*((Uᴴ*W)*(1-Y*Yᴴ)) := by
        simp only [E,K,conjTranspose_mul,Matrix.mul_assoc]
      _=0 := by rw [hRK]; simp
  have hVK : Vᴴ*(W*K)=0 := by
    calc
      Vᴴ*(W*K)=Yᴴ*((Wᴴ*W)*(1-Y*Yᴴ)) := by
        simp only [V,K,conjTranspose_mul,Matrix.mul_assoc]
      _=0 := by rw [hW,Matrix.one_mul,hYK]
  have hG5 := same_packet_three_sector_projection_and_mass tau E V W K sigma
    hEE hVV hEV hFrame hW hKH hKI hEK hVK
  dsimp only at hG5
  rcases hG5 with ⟨hPerpH,hPerpI,hPerp,hTotal⟩
  have hOmegaSum : rTr (tau*Pplus E V sigma)=
      ∑ i, if 0 < sigma i then wa i else 0 := by
    apply same_packet_positive_mass_sum tau E V sigma wa
    intro i hi
    rcases hC4 i hi with ⟨hu,hv,huv,hwt,hs1,ht0,ht1,_,_,_,_,_,_,_,_,_,_,_⟩
    have hp := C149.DRE45GlobalG5.physical_pair_projection_mass tau
      (C149.DRE45ThreeSectorG5.col E i) (C149.DRE45ThreeSectorG5.col V i)
      (sigma i) (t0a i) (t1a i) hTau hu hv huv hwt ht0 ht1 (hs i) hs1
    exact hp.2.2.2
  have hLeft := C149.DRE45ZeroLeftTrace.zero_left_trace_sum tau E sigma
  have hMass : (1:ℝ)=(∑ i,omega i)+(∑ i,tL i)+(∑ i,tR i)+rTr (tau*Pperp) := by
    calc
      (1:ℝ)=rTr tau := hNorm.symm
      _=rTr (tau*Pplus E V sigma)+rTr (tau*Pzero E sigma)+
          rTr (tau*Pr)+rTr (tau*Pperp) := hTotal
      _=_ := by
        rw [hOmegaSum,hLeft,sum_indicator_subtype,sum_indicator_subtype]
        simp only [omega,tL,tR,wa,t0a,Fintype.sum_unique,Ip,Iz]
  have hBounds : ∀ i : Ip, 0 < omega i ∧ 4*p*q ≤ z i ∧ z i ≤ 1 ∧ x i ≤ cap i := by
    intro i
    rcases hC4 i.1 i.2 with
      ⟨_,_,_,_,_,_,_,_,_,hw,_,_,_,_,hzd,hz1,hxc,_⟩
    refine ⟨hw,hzd,hz1,?_⟩
    exact hxc
  have hz : ∀ i : Ip, omega i*z i=t0 i+t1 i := by
    intro i
    have hzn : z i ≠ 0 := by have := (hBounds i).2.1; have hpq := mul_pos hp hq; nlinarith
    change ((t0 i+t1 i)/z i)*z i=t0 i+t1 i
    field_simp [hzn]
  have hx : ∀ i : Ip, omega i*x i=t0 i := by
    intro i
    have hwn : omega i ≠ 0 := ne_of_gt (hBounds i).1
    change omega i*(t0 i/omega i)=t0 i
    field_simp [hwn]
  -- Ordinary contraction is a derived auxiliary bound, not a new frame premise.
  obtain ⟨hcap0,hcap1⟩ := overlap_contractions U W hU hW
  have hG6 := C149.DRE45SameTupleG6.physical_trace_for_given_packet
    C0 C1 U W c 1 hc hc1 (by nlinarith)
    hU hW (by simpa using hcap0) (by simpa using hcap1)
    X sigma Y hEig hRY hRev hRK
  rw [physical_mass_eq C0 C1 c hc hc1 U W hU hW] at hG6
  let coef := fun i : I => (1-c^2)/(1-c^2*(sigma i)^2)
  have hcoef (i : Ip) : coef i.1=Bs i := by
    dsimp only [coef,Bs,bValue,aValue,z,za]
    congr 1
    ring
  have hcoef0 (i : Iz) : coef i.1=aValue c := by
    simp [coef,i.2,aValue]
  have hlzero (i : Iz) : l1a i.1=0 := by
    have hz0 := C149.DRE45PositiveRightMass.right_diagonal_zero_of_zero_partner
      C1 W Y i.1 (hzero i.1 i.2)
    simpa only [l1a,V,column_diagonal] using hz0
  have hleftSum := weighted_sum_positive_zero sigma k0a coef hs Bs (aValue c) hcoef hcoef0
  have hrightSum : (∑ i : I, l1a i * coef i) = ∑ i : Ip, Bs i * l1 i := by
    simpa only [hlzero, Finset.sum_const_zero, mul_zero, add_zero, l1] using
      weighted_sum_positive_zero sigma l1a coef hs Bs (aValue c) hcoef hcoef0
  have hG : comparisonMass C0 C1 c U W=
      (∑ i : Ip,Bs i*(k0 i+l1 i))+(aValue c)*(∑ i : Iz,kL i)+(aValue c)*(∑ i : Unit,lR i) := by
    have hg' : comparisonMass C0 C1 c U W=
        (∑ i,k0a i*coef i)+(∑ i,l1a i*coef i)+(aValue c)*rTr (C1*Pr) := by
      simpa only [k0a,l1a,E,V,coef,column_diagonal,Pr,Pright,K,aValue] using hG6
    rw [hg',hleftSum,hrightSum]
    simp only [lR,Fintype.sum_unique,mul_add,Finset.sum_add_distrib]
    ring
  have hInput0 : mass C0 U=(∑ i : Ip,k0 i)+(∑ i : Iz,kL i) := by
    have hh := C149.DRE45PhysicalInputMasses.left_mass_same_X C0 U X
    change mass C0 U=(∑ i : Ip,k0a i.1)+(∑ i : Iz,k0a i.1)
    rw [← sum_positive_zero sigma k0a hs]
    simpa only [k0a,E,column_diagonal] using hh
  have hInput1 : mass C1 W=(∑ i : Ip,l1 i)+(∑ i : Unit,lR i) := by
    have hh := C149.DRE45PositiveRightMass.right_mass_positive_modes C1 W Y sigma hs hzero
    rw [sum_indicator_subtype] at hh
    simpa only [l1,l1a,V,column_diagonal,lR,Pr,Pright,K,Fintype.sum_unique,Ip] using hh
  have hTauPSD := C149.DRE45FiniteScalarCert.physical_tau_psd tau (q*scale) (mul_pos hq hscale) hlo
  have hPrPSD : Pr.PosSemidef := by
    simpa only [Pr,Pright,K,conjTranspose_conjTranspose,Matrix.mul_assoc] using
      hKP.conjTranspose_mul_mul_same Wᴴ
  have hRightDef := C149.DRE45SameWitnessRightDeficit.right_sector_comparison_deficit
    tau C0 C1 W Y hSplit hC0 hKP
  have hPairDef : ∀ i : Ip, 0 ≤ t0 i-k0 i ∧ 0 ≤ t1 i-l1 i := by
    intro i
    exact C149.DRE45FiniteCertSigns.physical_C5_vector_deficits tau C0 C1
      (C149.DRE45ThreeSectorG5.col E i.1) (C149.DRE45ThreeSectorG5.col V i.1) hSplit hC0 hC1
  have hLeftDef : ∀ i : Iz, 0 ≤ tL i-kL i := by
    intro i
    exact (C149.DRE45FiniteCertSigns.physical_C5_vector_deficits tau C0 C1
      (C149.DRE45ThreeSectorG5.col E i.1) (C149.DRE45ThreeSectorG5.col E i.1) hSplit hC0 hC1).1
  have hLeftMass : ∀ i : Iz, 0 ≤ tL i := by
    intro i
    exact (Complex.nonneg_iff.mp
      ((hTauPSD.conjTranspose_mul_mul_same (C149.DRE45ThreeSectorG5.col E i.1)).diag_nonneg
        (i := ()))).1
  have hRightMass : ∀ i : Unit, 0 ≤ tR i := by
    intro i
    exact rTr_mul_nonneg hTauPSD hPrPSD
  have hRD : ∀ i : Unit, 0 ≤ tR i-lR i := by
    intro i
    exact hRightDef.2
  have hPairPos : ∀ i : Ip, 0≤k0 i ∧ 0≤l1 i := by
    intro i
    exact ⟨(Complex.nonneg_iff.mp ((hC0.conjTranspose_mul_mul_same
      (C149.DRE45ThreeSectorG5.col E i.1)).diag_nonneg (i:=()))).1,
      (Complex.nonneg_iff.mp ((hC1.conjTranspose_mul_mul_same
      (C149.DRE45ThreeSectorG5.col V i.1)).diag_nonneg (i:=()))).1⟩
  have hLeftPos : ∀ i : Iz, 0≤kL i := by
    intro i
    exact (Complex.nonneg_iff.mp ((hC0.conjTranspose_mul_mul_same
      (C149.DRE45ThreeSectorG5.col E i.1)).diag_nonneg (i:=()))).1
  have hRightPos : ∀ i : Unit, 0≤lR i := by
    intro i
    exact rTr_mul_nonneg hC1 hPrPSD
  exact C149.GeneralEarlyFinite.finite_pointwise_upper tau Pperp
    bound (aValue c) lam alpha eta (comparisonMass C0 C1 c U W) (mass C0 U) (mass C1 W)
    Bs omega z x cap t0 t1 k0 l1 tL kL tR lR hTauPSD hPerp hbound halpha heta
    hMass hG hInput0 hInput1 hz hx
    (fun i => ⟨by linarith [(hPairDef i).1],by linarith [(hPairDef i).2]⟩)
    hPairPos (fun i => (hBounds i).1.le) (fun i => (hBounds i).2.2.2)
    (fun i => hSupport (z i) ⟨(hBounds i).2.1,(hBounds i).2.2.1⟩)
    (fun i => by linarith [hLeftDef i]) hLeftPos
    (fun i => by linarith [hRD i]) hRightPos hLeftMass hRightMass
    hUnpairedL hUnpairedR

end C149.GeneralEarlyWitness
