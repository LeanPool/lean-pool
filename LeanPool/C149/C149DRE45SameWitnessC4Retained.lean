/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45SameWitnessPartialIso

/-! The same physical packet retains the positive-mode C4 facts together with the G5 and G6
identities. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45SameWitnessC4Retained
open C003B.BlockGap
open C149.DRE45ThreeSectorG5
open C149.DRE45SameWitnessPartialIso

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- One actual rectangular packet retains partial isometry, source G5 and G6 together.
The comparison matrices need not be diagonal in the packet basis. -/
theorem actual_physical_G5_G6_same_packet_with_C4
    (tau C₀ C₁ : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (m c r : ℝ) (hTau : tau.IsHermitian)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hUW : Uᴴ * tau * W = 0)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (4 * m) • (1 : Matrix k k ℂ))
    (hc : 0 ≤ c) (hc1 : c < 1) (hd : 0 < 1 - c ^ 2 * r ^ 2)
    (hcap₀ : (Uᴴ * W) * (Uᴴ * W)ᴴ ≤ r ^ 2 • (1 : Matrix I I ℂ))
    (hcap₁ : (Uᴴ * W)ᴴ * (Uᴴ * W) ≤ r ^ 2 • (1 : Matrix J J ℂ)) :
    ∃ X : Matrix.unitaryGroup I ℂ, ∃ sigma : I → ℝ, ∃ Y : Matrix J I ℂ,
      (∀ i, 0 ≤ sigma i) ∧
      ((Uᴴ*W)*(Uᴴ*W)ᴴ)*(X : Matrix I I ℂ)=
        (X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)^2) ∧
      (Uᴴ*W)*Y=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)) ∧
      (Uᴴ*W)ᴴ*(X : Matrix I I ℂ)=Y*diagonal (fun i => (sigma i : ℂ)) ∧
      Uᴴ*W=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ))*Yᴴ ∧
      Yᴴ*Y=diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) ∧
      (∀ i, sigma i=0 → C149.DRE45SamePacketC4.column Y i=0) ∧
      (∀ i, 0 < sigma i →
        let u := C149.DRE45SamePacketC4.column (U*(X : Matrix I I ℂ)) i
        let v := C149.DRE45SamePacketC4.column (W*Y) i
        let t0 := ((uᴴ*tau*u) () ()).re
        let t1 := ((vᴴ*tau*v) () ()).re
        let z := 1-(sigma i)^2
        let omega := (t0+t1)/z
        let x := t0/omega
        let y := t1/omega
        uᴴ*u=1 ∧ vᴴ*v=1 ∧
        uᴴ*v = (sigma i : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
        uᴴ*tau*v=0 ∧ sigma i < 1 ∧
        uᴴ*tau*u = (t0 : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
        vᴴ*tau*v = (t1 : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
        0<t0 ∧ 0<t1 ∧ 0<omega ∧
        (C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i))ᴴ *
          C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i) = 1 ∧
        x+y=z ∧ 4/25 ≤ x*y/z ∧ 4*z/25 ≤ x*y ∧
        16/25 ≤ z ∧ z ≤ 1 ∧
        x ≤ (z+Real.sqrt (z*(z-16/25)))/2 ∧
        y ≤ (z+Real.sqrt (z*(z-16/25)))/2) ∧
      (Uᴴ*W)*(1-Y*Yᴴ)=0 ∧
      let E := U*(X : Matrix I I ℂ)
      let V := W*Y
      let K := 1-Y*Yᴴ
      let Ppair := Pplus E V sigma
      let Pleft := Pzero E sigma
      let Pr := Pright W K
      let Pperp := 1-Ppair-Pleft-Pr
      let omega := fun i : I =>
        ((((C149.DRE45ThreeSectorG5.col E i)ᴴ*tau*C149.DRE45ThreeSectorG5.col E i) () ()).re +
          (((C149.DRE45ThreeSectorG5.col V i)ᴴ * tau *
            C149.DRE45ThreeSectorG5.col V i) () ()).re)/(1-(sigma i)^2)
      (Pperp.PosSemidef ∧
      (rTr tau = rTr (tau*Ppair) + rTr (tau*Pleft) +
        rTr (tau*Pr) + rTr (tau*Pperp)) ∧
      (rTr (tau*Ppair)=∑ i, if 0 < sigma i then omega i else 0) ∧
      (rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
          (C149.PhysicalHS.cqVectors c)ᴴ)*
        C149.ThresholdMass.rangeProjection
          (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U W)) =
        (∑ i, (((U*(X : Matrix I I ℂ))ᴴ*C₀*(U*(X : Matrix I I ℂ))) i i).re *
          ((1-c^2)/(1-c^2*(sigma i)^2))) +
        (∑ i, (((W*Y)ᴴ*C₁*(W*Y)) i i).re *
          ((1-c^2)/(1-c^2*(sigma i)^2))) +
        (1-c^2)*rTr (C₁*(W*(1-Y*Yᴴ)*Wᴴ)))) := by
  obtain ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK,hC4⟩ :=
    C149.DRE45SamePacketC4.actual_physical_same_packet_C4
      tau U W m hTau hU hW hUW hm hlo hhi
  refine ⟨X,sigma,Y,hs,hEig,hRY,hRev,hR,hYY,
    (fun i hi => zero_partner_column_of_partial_isometry Y sigma hYY i hi),
    hC4,hRK,?_⟩
  dsimp only
  have hX : (X : Matrix I I ℂ)ᴴ*X=1 := Unitary.coe_star_mul_self X
  have hEE : (U*(X : Matrix I I ℂ))ᴴ*(U*(X : Matrix I I ℂ))=1 := by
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
    rcases hC4 i hi with ⟨_,_,_,_,_,_,_,_,_,_,hFi,_,_,_,_,_,_,_⟩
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
  have hG5 := same_packet_three_sector_projection_and_mass tau
    (U*(X : Matrix I I ℂ)) (W*Y) W (1-Y*Yᴴ) sigma
    hEE hVV hEV hFrame hW hKH hKI hEK hVK
  rcases hG5 with ⟨_,_,hPSD,hTotal⟩
  have hMass := same_packet_positive_mass_sum tau
    (U*(X : Matrix I I ℂ)) (W*Y) sigma
    (fun i =>
      ((((C149.DRE45ThreeSectorG5.col (U*(X : Matrix I I ℂ)) i)ᴴ * tau *
        C149.DRE45ThreeSectorG5.col (U*(X : Matrix I I ℂ)) i) () ()).re +
        (((C149.DRE45ThreeSectorG5.col (W*Y) i)ᴴ * tau *
          C149.DRE45ThreeSectorG5.col (W*Y) i) () ()).re)/(1-(sigma i)^2))
    (by
      intro i hi
      let u := C149.DRE45ThreeSectorG5.col (U*(X : Matrix I I ℂ)) i
      let v := C149.DRE45ThreeSectorG5.col (W*Y) i
      rcases hC4 i hi with ⟨hu,hv,huv,hwt,hs1,ht0,ht1,_,_,_,_,_,_,_,_,_,_,_⟩
      have hp := C149.DRE45GlobalG5.physical_pair_projection_mass tau u v
        (sigma i) ((uᴴ*tau*u) () ()).re ((vᴴ*tau*v) () ()).re
        hTau hu hv huv hwt ht0 ht1 (hs i) hs1
      exact hp.2.2.2)
  have hG6 := C149.DRE45SameTupleG6.physical_trace_for_given_packet
    C₀ C₁ U W c r hc hc1 hd hU hW hcap₀ hcap₁
    X sigma Y hEig hRY hRev hRK
  exact ⟨hPSD,hTotal,hMass,hG6⟩

end C149.DRE45SameWitnessC4Retained
