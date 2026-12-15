/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45SamePacketC4

/-! Source DRE45 G6 on the SAME physical singular tuple that carries C3/C4. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45SameTupleG6
open C003B.BlockGap

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq k] [DecidableEq I] in
private theorem compressed_trace_cycle (C : Matrix k k ℂ) (U : Matrix k I ℂ)
    (B : Matrix I I ℂ) : rTr ((Uᴴ*C*U)*B)=rTr (C*(U*B*Uᴴ)) := by
  calc
    rTr ((Uᴴ*C*U)*B)=rTr (Uᴴ*(C*(U*B))) := by simp only [Matrix.mul_assoc]
    _ = rTr ((C*(U*B))*Uᴴ) := rTr_mul_comm _ _
    _ = rTr (C*(U*B*Uᴴ)) := by simp only [Matrix.mul_assoc]

omit [DecidableEq k] [DecidableEq J] in
private theorem compressed_trace_cycle_J (C : Matrix k k ℂ) (W : Matrix k J ℂ)
    (B : Matrix J J ℂ) : rTr ((Wᴴ*C*W)*B)=rTr (C*(W*B*Wᴴ)) := by
  calc
    rTr ((Wᴴ*C*W)*B)=rTr (Wᴴ*(C*(W*B))) := by simp only [Matrix.mul_assoc]
    _ = rTr ((C*(W*B))*Wᴴ) := rTr_mul_comm _ _
    _ = rTr (C*(W*B*Wᴴ)) := by simp only [Matrix.mul_assoc]

/-- G6 for a supplied actual spectral tuple, so downstream physical C4
and the trace formula can refer to exactly the same X, sigma and Y. -/
theorem physical_trace_for_given_packet
    (C₀ C₁ : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (c r : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hd : 0 < 1 - c ^ 2 * r ^ 2)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (hcap₀ : (Uᴴ * W) * (Uᴴ * W)ᴴ ≤ r ^ 2 • (1 : Matrix I I ℂ))
    (hcap₁ : (Uᴴ * W)ᴴ * (Uᴴ * W) ≤ r ^ 2 • (1 : Matrix J J ℂ))
    (X : Matrix.unitaryGroup I ℂ) (sigma : I → ℝ) (Y : Matrix J I ℂ)
    (hEig : ((Uᴴ * W) * (Uᴴ * W)ᴴ) * (X : Matrix I I ℂ) =
      (X : Matrix I I ℂ) * diagonal (fun i => (sigma i : ℂ) ^ 2))
    (hRY : (Uᴴ * W) * Y = (X : Matrix I I ℂ) * diagonal (fun i => (sigma i : ℂ)))
    (hRev : (Uᴴ * W)ᴴ * (X : Matrix I I ℂ) = Y * diagonal (fun i => (sigma i : ℂ)))
    (hRK : (Uᴴ * W) * (1 - Y * Yᴴ) = 0) :
    rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
        (C149.PhysicalHS.cqVectors c)ᴴ)*
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U W)) =
      (∑ i, (((U*(X : Matrix I I ℂ))ᴴ*C₀*(U*(X : Matrix I I ℂ))) i i).re *
        ((1-c^2)/(1-c^2*(sigma i)^2))) +
      (∑ i, (((W*Y)ᴴ*C₁*(W*Y)) i i).re *
        ((1-c^2)/(1-c^2*(sigma i)^2))) +
      (1-c^2)*rTr (C₁*(W*(1-Y*Yᴴ)*Wᴴ)) := by
  have hsig := C149.DRE45TracePacket.singular_square_le_cap
    (Uᴴ*W) X sigma r hEig hcap₀
  have hden (i : I) : 1-c^2*(sigma i)^2 ≠ 0 := by
    have hh := mul_le_mul_of_nonneg_left (hsig i) (sq_nonneg c)
    linarith
  obtain ⟨hInv₀,hInv₁⟩ := C149.DRE45TracePacket.rectangular_resolvent_expansions
    (Uᴴ*W) X sigma Y c hEig hRY hRev hRK hden
  rw [C149.DRE45DiagonalTrace.physical_inverse_dual_diagonal_trace
      C₀ C₁ c r hc hc1 hd U W hU hW hcap₀ hcap₁, hInv₀,hInv₁]
  simp only [smul_add,Matrix.mul_add,rTr_add,Matrix.mul_smul,rTr_smul]
  have ht₀ := C149.DRE45TracePacket.rectangular_diagonal_trace C₀
    (U*(X : Matrix I I ℂ)) (fun i => (1-c^2*(sigma i)^2)⁻¹)
  have ht₁ := C149.DRE45TracePacket.rectangular_diagonal_trace C₁
    (W*Y) (fun i => (1-c^2*(sigma i)^2)⁻¹)
  have hc₀ : rTr ((Uᴴ*C₀*U)*((X : Matrix I I ℂ)*
      diagonal (fun i => ((1-c^2*(sigma i)^2)⁻¹ : ℂ))*Xᴴ)) =
      ∑ i, (((U*(X : Matrix I I ℂ))ᴴ*C₀*(U*(X : Matrix I I ℂ))) i i).re*
        (1-c^2*(sigma i)^2)⁻¹ := by
    rw [compressed_trace_cycle]
    convert ht₀ using 1; simp only [conjTranspose_mul,Matrix.mul_assoc,
      Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_one]
  have hc₁ : rTr ((Wᴴ*C₁*W)*(Y*
      diagonal (fun i => ((1-c^2*(sigma i)^2)⁻¹ : ℂ))*Yᴴ)) =
      ∑ i, (((W*Y)ᴴ*C₁*(W*Y)) i i).re*
        (1-c^2*(sigma i)^2)⁻¹ := by
    rw [compressed_trace_cycle_J]
    convert ht₁ using 1; simp only [conjTranspose_mul,Matrix.mul_assoc,
      Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_one]
  have hcK : rTr ((Wᴴ*C₁*W)*(1-Y*Yᴴ))=
      rTr (C₁*(W*(1-Y*Yᴴ)*Wᴴ)) := compressed_trace_cycle_J C₁ W (1-Y*Yᴴ)
  rw [hc₀,hc₁,hcK]
  simp only [Finset.mul_sum,div_eq_mul_inv]
  have he₀ : (∑ i, (1-c^2)*((((U*(X : Matrix I I ℂ))ᴴ*C₀*
      (U*(X : Matrix I I ℂ))) i i).re * (1-c^2*(sigma i)^2)⁻¹)) =
      ∑ i, (((U*(X : Matrix I I ℂ))ᴴ*C₀*(U*(X : Matrix I I ℂ))) i i).re *
        ((1-c^2)*(1-c^2*(sigma i)^2)⁻¹) := by
    apply Finset.sum_congr rfl; intro i _; ring
  have he₁ : (∑ i, (1-c^2)*((((W*Y)ᴴ*C₁*(W*Y)) i i).re *
      (1-c^2*(sigma i)^2)⁻¹)) =
      ∑ i, (((W*Y)ᴴ*C₁*(W*Y)) i i).re *
        ((1-c^2)*(1-c^2*(sigma i)^2)⁻¹) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [he₀,he₁]
  ring

/-- The physical C3/C4 cap and G6 equality use one and the same actual
rectangular spectral tuple. The two comparison matrices remain arbitrary,
including noncommuting PSD comparisons. The cap statements are for every
positive singular mode; zero modes stay in the opposite kernel term. -/
theorem actual_physical_same_packet_C4_G6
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
      ((Uᴴ*W)*(Uᴴ*W)ᴴ)*(X : Matrix I I ℂ) =
        (X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)^2) ∧
      (Uᴴ*W)*Y=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)) ∧
      Yᴴ*Y=diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) ∧
      (Uᴴ*W)ᴴ*(X : Matrix I I ℂ)=Y*diagonal (fun i => (sigma i : ℂ)) ∧
      Uᴴ*W=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ))*Yᴴ ∧
      (1-Y*Yᴴ : Matrix J J ℂ).IsHermitian ∧
      (1-Y*Yᴴ)*(1-Y*Yᴴ)=1-Y*Yᴴ ∧
      (1-Y*Yᴴ : Matrix J J ℂ).PosSemidef ∧
      (Uᴴ*W)*(1-Y*Yᴴ)=0 ∧ Yᴴ*(1-Y*Yᴴ)=0 ∧
      (∀ i, 0 < sigma i →
        let u := C149.DRE45SamePacketC4.column (U*(X : Matrix I I ℂ)) i
        let v := C149.DRE45SamePacketC4.column (W*Y) i
        let t0 := ((uᴴ*tau*u) () ()).re
        let t1 := ((vᴴ*tau*v) () ()).re
        let z := 1-(sigma i)^2
        let omega := (t0+t1)/z
        let x := t0/omega
        let y := t1/omega
        0 < omega ∧ x+y=z ∧ 4*z/25 ≤ x*y ∧
        16/25 ≤ z ∧ z ≤ 1 ∧
        x ≤ (z+Real.sqrt (z*(z-16/25)))/2 ∧
        y ≤ (z+Real.sqrt (z*(z-16/25)))/2) ∧
      rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
          (C149.PhysicalHS.cqVectors c)ᴴ)*
        C149.ThresholdMass.rangeProjection
          (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U W)) =
        (∑ i, (((U*(X : Matrix I I ℂ))ᴴ*C₀*(U*(X : Matrix I I ℂ))) i i).re *
          ((1-c^2)/(1-c^2*(sigma i)^2))) +
        (∑ i, (((W*Y)ᴴ*C₁*(W*Y)) i i).re *
          ((1-c^2)/(1-c^2*(sigma i)^2))) +
        (1-c^2)*rTr (C₁*(W*(1-Y*Yᴴ)*Wᴴ)) := by
  obtain ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK,hC4⟩ :=
    C149.DRE45SamePacketC4.actual_physical_same_packet_C4
      tau U W m hTau hU hW hUW hm hlo hhi
  refine ⟨X,sigma,Y,hs,hEig,hRY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK,?_,?_⟩
  · intro i hi
    rcases hC4 i hi with
      ⟨hu,hv,huv,hw,hlt,ha,hb,ht0,ht1,homega,horth,hxy,hdet,hprod,hzlo,hzhi,hx,hy⟩
    exact ⟨homega,hxy,hprod,hzlo,hzhi,hx,hy⟩
  · exact physical_trace_for_given_packet C₀ C₁ U W c r hc hc1 hd
      hU hW hcap₀ hcap₁ X sigma Y hEig hRY hRev hRK

end C149.DRE45SameTupleG6
