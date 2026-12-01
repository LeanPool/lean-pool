/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45PhysicalCertMass

/-! Keep G5, G6, and source CERT mass substitutions on one actual
rectangular physical spectral witness. This is a data interface, not the
scalar support inequality or the curved physical profile. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45SameWitnessCertData
open C003B.BlockGap
open C149.DRE45ThreeSectorG5

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The actual single X/sigma/Y packet retains spectral equations and
arbitrary-comparison G6 trace together with normalized G5 sector mass and
C0+C1=tau on each E column. -/
theorem actual_same_witness_cert_data
    (tau C₀ C₁ : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (m c r : ℝ) (hTau : tau.IsHermitian)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hUW : Uᴴ * tau * W = 0)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (4 * m) • (1 : Matrix k k ℂ))
    (hNorm : rTr tau = 1) (hSplit : C₀ + C₁ = tau)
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
            C149.DRE45ThreeSectorG5.col V i) () ()).re) / (1 - (sigma i) ^ 2)
      Pperp.PosSemidef ∧ 0 ≤ rTr (tau*Pperp) ∧
      (1 = (∑ i, if 0 < sigma i then omega i else 0) +
        rTr (tau*Pleft) + rTr (tau*Pr) + rTr (tau*Pperp)) ∧
      (∀ i : I, (((C149.DRE45ThreeSectorG5.col E i)ᴴ * tau *
          C149.DRE45ThreeSectorG5.col E i) () ()).re =
        (((C149.DRE45ThreeSectorG5.col E i)ᴴ*C₀*C149.DRE45ThreeSectorG5.col E i) () ()).re +
        (((C149.DRE45ThreeSectorG5.col E i)ᴴ*C₁*C149.DRE45ThreeSectorG5.col E i) () ()).re) ∧
      (rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
          (C149.PhysicalHS.cqVectors c)ᴴ)*
        C149.ThresholdMass.rangeProjection
          (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U W)) =
        (∑ i, ((Eᴴ*C₀*E) i i).re *
          ((1-c^2)/(1-c^2*(sigma i)^2))) +
        (∑ i, ((Vᴴ*C₁*V) i i).re *
          ((1-c^2)/(1-c^2*(sigma i)^2))) +
        (1-c^2)*rTr (C₁*(W*K*Wᴴ))) := by
  obtain ⟨X,sigma,Y,hs,hEig,hRY,hRev,hR,hRK,hPacket⟩ :=
    C149.DRE45G5G6SamePacket.actual_physical_G5_G6_same_packet
      tau C₀ C₁ U W m c r hTau hU hW hUW hm hlo hhi hc hc1 hd hcap₀ hcap₁
  refine ⟨X,sigma,Y,hs,hEig,hRY,hRev,hR,hRK,?_⟩
  dsimp only at hPacket ⊢
  rcases hPacket with ⟨hPSD,hMass,hOmega,hG6⟩
  refine ⟨hPSD,
    C149.DRE45FiniteScalarCert.physical_complement_trace_nonneg
      tau _ m hm hlo hPSD, ?_, ?_, hG6⟩
  · calc
      (1:ℝ) = rTr tau := hNorm.symm
      _ = _ := hMass
      _ = _ := by rw [hOmega]
  · intro i
    exact C149.DRE45FiniteScalarCert.same_vector_mass_split tau C₀ C₁
      (C149.DRE45ThreeSectorG5.col (U*(X : Matrix I I ℂ)) i) hSplit

end DRE45SameWitnessCertData

end C149
