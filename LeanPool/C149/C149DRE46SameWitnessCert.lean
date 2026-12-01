/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46ScalarSupport
public import LeanPool.C149.C149DRE45SameWitnessRightDeficit
public import LeanPool.C149.C149DRE45SameWitnessC4Retained
public import LeanPool.C149.C149DRE45PhysicalInputMasses
public import LeanPool.C149.C149DRE45PositiveRightMass
public import LeanPool.C149.C149DRE45ZeroLeftTrace

/-! The DRE46 certificate selects one physical C4 packet and applies the identities for that
same packet. The auxiliary overlap bound r=1 is ordinary frame contraction. The source helper
imbalance is r=3/5. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE46SameWitness
open C003B.BlockGap C149.DRE43Completion C149.DRE43ThresholdSupport
open C149.DRE45ThreeSectorG5 C149.DRE46Scalar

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

/-- The direct physical pointwise theorem. It has no desired-support premise,
no second spectral packet, no completed-frame hypothesis and no hidden
comparison pinching. The one constructor below precedes every use of G5/G6. -/
theorem actual_same_witness_pointwise
    (tau C0 C1 : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (m : ℝ) (hTau : tau.IsHermitian) (hNorm : rTr tau = 1)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (4 * m) • (1 : Matrix k k ℂ))
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hUW : Uᴴ * tau * W = 0)
    (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef) (hSplit : C0 + C1 = tau) :
    ∀ lam : ℝ, lam < a →
    comparisonMass C0 C1 (1/2) U W-lam*(mass C0 U+mass C1 W)
      +(a-lam)*mass C0 U ≤ Phi lam := by
  classical
  -- This is the ONLY actual-packet existential eliminated in this proof.
  obtain ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK,hC4⟩ :=
    C149.DRE45SamePacketC4.actual_physical_same_packet_C4
      tau U W m hTau hU hW hUW hm hlo hhi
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
  let cap := fun i : Ip => mcap (z i)
  let Bs := fun i : Ip => B (z i)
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
  have hBounds : ∀ i : Ip, 0 < omega i ∧ d ≤ z i ∧ z i ≤ 1 ∧ x i ≤ cap i := by
    intro i
    rcases hC4 i.1 i.2 with
      ⟨_,_,_,_,_,_,_,_,_,hw,_,_,_,_,hzd,hz1,hxc,_⟩
    exact ⟨hw,hzd,hz1,hxc⟩
  have hz : ∀ i : Ip, omega i*z i=t0 i+t1 i := by
    intro i
    have hzn : z i ≠ 0 := by have := (hBounds i).2.1; dsimp [d] at *; linarith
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
    C0 C1 U W (1/2) 1 (by norm_num) (by norm_num) (by norm_num)
    hU hW (by simpa using hcap0) (by simpa using hcap1)
    X sigma Y hEig hRY hRev hRK
  rw [physical_mass_eq C0 C1 (1/2) (by norm_num) (by norm_num) U W hU hW] at hG6
  let coef := fun i : I => (1-(1/2:ℝ)^2)/(1-(1/2:ℝ)^2*(sigma i)^2)
  have hcoef (i : Ip) : coef i.1=Bs i := by
    have hsiglt : (sigma i.1)^2 < 1 := by
      rcases hC4 i.1 i.2 with ⟨_,_,_,_,hlt,rest⟩
      have hp : 0<(1-sigma i.1)*(1+sigma i.1) :=
        mul_pos (by linarith) (by linarith [hs i.1])
      nlinarith
    exact C149.DRE45PhysicalInputMasses.source_B_coefficient (sigma i.1) hsiglt
  have hcoef0 (i : Iz) : coef i.1=a := by
    norm_num [coef,i.2,a]
  have hlzero (i : Iz) : l1a i.1=0 := by
    have hz0 := C149.DRE45PositiveRightMass.right_diagonal_zero_of_zero_partner
      C1 W Y i.1 (hzero i.1 i.2)
    simpa only [l1a,V,column_diagonal] using hz0
  have hleftSum : (∑ i : I, k0a i*coef i)=
      (∑ i : Ip, Bs i*k0 i)+a*(∑ i : Iz,kL i) := by
    rw [sum_positive_zero sigma (fun i => k0a i*coef i) hs]
    rw [Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [hcoef i]
      exact mul_comm _ _
    · apply Finset.sum_congr rfl
      intro i _
      rw [hcoef0 i]
      exact mul_comm _ _
  have hrightSum : (∑ i : I, l1a i*coef i)=∑ i : Ip,Bs i*l1 i := by
    rw [sum_positive_zero sigma (fun i => l1a i*coef i) hs]
    have hzsum : (∑ i : Iz,l1a i.1*coef i.1)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hlzero i,zero_mul]
    rw [hzsum,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoef i]
    exact mul_comm _ _
  have hG : comparisonMass C0 C1 (1/2) U W=
      (∑ i : Ip,Bs i*(k0 i+l1 i))+a*(∑ i : Iz,kL i)+a*(∑ i : Unit,lR i) := by
    have hg' : comparisonMass C0 C1 (1/2) U W=
        (∑ i,k0a i*coef i)+(∑ i,l1a i*coef i)+a*rTr (C1*Pr) := by
      simpa only [k0a,l1a,E,V,coef,column_diagonal,Pr,Pright,K,
        C149.DRE45PhysicalInputMasses.source_a_coefficient] using hG6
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
  have hTauPSD := C149.DRE45FiniteScalarCert.physical_tau_psd tau m hm hlo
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
  -- Every packet construction and sector identity PRECEDES the slope binder.
  intro lam hlam
  -- The accepted finite identity is instantiated on these actual functions.
  have hCERT := C149.DRE45FiniteScalarCert.finite_CERT tau Pperp
    (Phi lam) a lam (comparisonMass C0 C1 (1/2) U W) (mass C0 U) (mass C1 W)
    Bs omega z x cap t0 t1 k0 l1 tL kL tR lR hMass hG hInput0 hInput1 hz hx
  -- Its final sign theorem has no remaining physical scalar assumptions:
  -- all paired supports come from the literal compact maximum Phi.
  exact C149.DRE45FiniteCertSigns.finite_CERT_pointwise_upper tau Pperp
    (Phi lam) a lam (comparisonMass C0 C1 (1/2) U W) (mass C0 U) (mass C1 W)
    Bs omega z x cap t0 t1 k0 l1 tL kL tR lR hTauPSD hPerp
    hMass hG hInput0 hInput1 hz hx hlam.le
    (fun i => a_le_B (z i) ⟨(hBounds i).2.1,(hBounds i).2.2.1⟩)
    hPairDef (fun i => (hBounds i).1.le) (fun i => (hBounds i).2.2.2)
    (fun i => S_le_Phi lam (z i) ⟨(hBounds i).2.1,(hBounds i).2.2.1⟩)
    hLeftDef hRD hLeftMass hRightMass (two_h_le_Phi lam)

end C149.DRE46SameWitness
