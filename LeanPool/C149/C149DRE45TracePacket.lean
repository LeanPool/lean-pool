/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45KernelPacket

/-! DRE45 G6 in exact opposite-kernel projection coordinates. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45TracePacket
open C003B.BlockGap
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem rectangular_resolvent_expansions
    (R : Matrix I J ℂ) (X : Matrix.unitaryGroup I ℂ) (sigma : I → ℝ)
    (Y : Matrix J I ℂ) (c : ℝ)
    (hEig : (R * Rᴴ) * (X : Matrix I I ℂ) =
      (X : Matrix I I ℂ) * diagonal (fun i => (sigma i : ℂ) ^ 2))
    (hRY : R * Y = (X : Matrix I I ℂ) * diagonal (fun i => (sigma i : ℂ)))
    (hRev : Rᴴ * (X : Matrix I I ℂ) = Y * diagonal (fun i => (sigma i : ℂ)))
    (hK : R * (1 - Y * Yᴴ) = 0)
    (hden : ∀ i, 1 - c ^ 2 * (sigma i) ^ 2 ≠ 0) :
    (1-c^2 • (R*Rᴴ))⁻¹ =
      (X : Matrix I I ℂ)*diagonal (fun i => ((1-c^2*(sigma i)^2)⁻¹ : ℂ))*Xᴴ ∧
    (1-c^2 • (Rᴴ*R))⁻¹ =
      Y*diagonal (fun i => ((1-c^2*(sigma i)^2)⁻¹ : ℂ))*Yᴴ+(1-Y*Yᴴ) := by
  let D : Matrix I I ℂ := diagonal (fun i => ((1-c^2*(sigma i)^2 : ℝ) : ℂ))
  let E : Matrix I I ℂ := diagonal (fun i => ((1-c^2*(sigma i)^2)⁻¹ : ℂ))
  have hDE : D*E=1 := by
    simp only [D,E,diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1; funext i
    norm_cast
    exact mul_inv_cancel₀ (hden i)
  have hD : (1 : Matrix I I ℂ)-c^2 • diagonal (fun i => (sigma i : ℂ)^2)=D := by
    ext i j
    by_cases hij:i=j
    · subst j; simp [D,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.real_smul]
    · simp [D,hij]
  have hAY : ((1 : Matrix J J ℂ)-c^2 • (Rᴴ*R))*Y=Y*D := by
    have hRR : (Rᴴ*R)*Y=Y*diagonal (fun i => (sigma i : ℂ)^2) := by
      rw [Matrix.mul_assoc,hRY,← Matrix.mul_assoc,hRev,Matrix.mul_assoc,diagonal_mul_diagonal]
      simp [pow_two]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,hRR]
    rw [← hD]
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]
  have hAX : ((1 : Matrix I I ℂ)-c^2 • (R*Rᴴ))*(X : Matrix I I ℂ)=(X : Matrix I I ℂ)*D := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,hEig]
    rw [← hD]
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]
  have hAK : ((1 : Matrix J J ℂ)-c^2 • (Rᴴ*R))*(1-Y*Yᴴ)=1-Y*Yᴴ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hK,
      Matrix.mul_zero, smul_zero, sub_zero]
  constructor
  · apply Matrix.inv_eq_right_inv
    change ((1 : Matrix I I ℂ)-c^2 • (R*Rᴴ))*((X : Matrix I I ℂ)*E*Xᴴ)=1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAX,
      Matrix.mul_assoc (X : Matrix I I ℂ) D E, hDE, Matrix.mul_one]
    exact Unitary.coe_mul_star_self X
  · apply Matrix.inv_eq_right_inv
    change ((1 : Matrix J J ℂ)-c^2 • (Rᴴ*R))*(Y*E*Yᴴ+(1-Y*Yᴴ))=1
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hAY,
      Matrix.mul_assoc Y D E,hDE,Matrix.mul_one,hAK]
    abel

variable {k L : Type*} [Fintype k] [DecidableEq k] [Fintype L] [DecidableEq L]

omit [DecidableEq k] in
/-- Rectangular trace coefficients are exact for arbitrary coherent C. -/
theorem rectangular_diagonal_trace (C : Matrix k k ℂ) (B : Matrix k L ℂ) (d : L → ℝ) :
    rTr (C*(B*diagonal (fun i => (d i : ℂ))*Bᴴ)) =
      ∑ i, ((Bᴴ*C*B) i i).re*d i := by
  unfold rTr
  have ht : trace (C*(B*diagonal (fun i => (d i : ℂ))*Bᴴ)) =
      trace ((Bᴴ*C*B)*diagonal (fun i => (d i : ℂ))) := by
    rw [trace_mul_cycle' C (B*diagonal (fun i => (d i : ℂ))) Bᴴ]
    simp only [Matrix.mul_assoc]
  rw [ht]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_diagonal,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

omit [DecidableEq k] [DecidableEq L] in
private theorem compressed_trace_cycle (C : Matrix k k ℂ) (U : Matrix k L ℂ)
    (B : Matrix L L ℂ) : rTr ((Uᴴ*C*U)*B)=rTr (C*(U*B*Uᴴ)) := by
  calc
    rTr ((Uᴴ*C*U)*B)=rTr (Uᴴ*(C*(U*B))) := by simp only [Matrix.mul_assoc]
    _ = rTr ((C*(U*B))*Uᴴ) := rTr_mul_comm _ _
    _ = rTr (C*(U*B*Uᴴ)) := by simp only [Matrix.mul_assoc]

omit [DecidableEq J] in
/-- The actual cross-Gram spectral values inherit the physical overlap cap. -/
theorem singular_square_le_cap
    (R : Matrix I J ℂ) (X : Matrix.unitaryGroup I ℂ) (sigma : I → ℝ) (r : ℝ)
    (hEig : (R * Rᴴ) * (X : Matrix I I ℂ) =
      (X : Matrix I I ℂ) * diagonal (fun i => (sigma i : ℂ) ^ 2))
    (hcap : R * Rᴴ ≤ r ^ 2 • (1 : Matrix I I ℂ)) : ∀ i, (sigma i)^2 ≤ r^2 := by
  have hX : (X : Matrix I I ℂ)ᴴ*X=1 := Unitary.coe_star_mul_self X
  have hRR : (X : Matrix I I ℂ)ᴴ*(R*Rᴴ)*(X : Matrix I I ℂ)=diagonal (fun i => (sigma i : ℂ)^2) := by
    rw [Matrix.mul_assoc,hEig,← Matrix.mul_assoc,hX,Matrix.one_mul]
  have hp := (Matrix.le_iff.mp hcap).conjTranspose_mul_mul_same (X : Matrix I I ℂ)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hX,hRR] at hp
  intro i
  have he := hp.diag_nonneg (i:=i)
  have hreal : (0 : ℂ) ≤ ((r^2-(sigma i)^2 : ℝ) : ℂ) := by
    simpa [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,
      Complex.ofReal_sub,Complex.ofReal_pow,Complex.real_smul] using he
  have hr : 0 ≤ r^2-(sigma i)^2 := by exact_mod_cast hreal
  linarith

/-- G6 with the low-side unpaired lines represented by their exact kernel
projection. Comparisons C0,C1 are arbitrary matrices: no off-plane or
within-label coherences are deleted. The full spectral tuple is retained. -/
theorem actual_physical_trace_kernel_decomposition
    (C₀ C₁ : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (c r : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hd : 0 < 1 - c ^ 2 * r ^ 2)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (hcap₀ : (Uᴴ * W) * (Uᴴ * W)ᴴ ≤ r ^ 2 • (1 : Matrix I I ℂ))
    (hcap₁ : (Uᴴ * W)ᴴ * (Uᴴ * W) ≤ r ^ 2 • (1 : Matrix J J ℂ)) :
    ∃ X : Matrix.unitaryGroup I ℂ, ∃ sigma : I → ℝ, ∃ Y : Matrix J I ℂ,
      (∀ i, 0 ≤ sigma i) ∧
      (∀ i, (sigma i)^2 ≤ r^2) ∧
      (Uᴴ*W)*Y=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)) ∧
      Yᴴ*Y=diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) ∧
      (1-Y*Yᴴ : Matrix J J ℂ).IsHermitian ∧
      (1-Y*Yᴴ)*(1-Y*Yᴴ)=1-Y*Yᴴ ∧
      (1-Y*Yᴴ : Matrix J J ℂ).PosSemidef ∧
      (Uᴴ*W)*(1-Y*Yᴴ)=0 ∧ Yᴴ*(1-Y*Yᴴ)=0 ∧
      rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
          (C149.PhysicalHS.cqVectors c)ᴴ)*
        C149.ThresholdMass.rangeProjection
          (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U W)) =
        (∑ i, (((U*(X : Matrix I I ℂ))ᴴ*C₀*(U*(X : Matrix I I ℂ))) i i).re *
          ((1-c^2)/(1-c^2*(sigma i)^2))) +
        (∑ i, (((W*Y)ᴴ*C₁*(W*Y)) i i).re *
          ((1-c^2)/(1-c^2*(sigma i)^2))) +
        (1-c^2)*rTr (C₁*(W*(1-Y*Yᴴ)*Wᴴ)) := by
  obtain ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK⟩ :=
    C149.DRE45KernelPacket.actual_rectangular_kernel_packet (Uᴴ*W)
  have hsig := singular_square_le_cap (Uᴴ*W) X sigma r hEig hcap₀
  have hden (i : I) : 1-c^2*(sigma i)^2 ≠ 0 := by
    have hh := mul_le_mul_of_nonneg_left (hsig i) (sq_nonneg c)
    linarith
  obtain ⟨hInv₀,hInv₁⟩ := rectangular_resolvent_expansions (Uᴴ*W) X sigma Y c
    hEig hRY hRev hRK hden
  refine ⟨X,sigma,Y,hs,hsig,hRY,hYY,hKH,hKI,hKP,hRK,hYK,?_⟩
  rw [C149.DRE45DiagonalTrace.physical_inverse_dual_diagonal_trace
    C₀ C₁ c r hc hc1 hd U W hU hW hcap₀ hcap₁, hInv₀, hInv₁]
  simp only [smul_add,Matrix.mul_add,rTr_add,Matrix.mul_smul,rTr_smul]
  have ht₀ := rectangular_diagonal_trace C₀ (U*(X : Matrix I I ℂ))
    (fun i => (1-c^2*(sigma i)^2)⁻¹)
  have ht₁ := rectangular_diagonal_trace C₁ (W*Y)
    (fun i => (1-c^2*(sigma i)^2)⁻¹)
  have hc₀ : rTr ((Uᴴ * C₀ * U) * ((X : Matrix I I ℂ) *
      diagonal (fun i => ((1 - c ^ 2 * (sigma i) ^ 2)⁻¹ : ℂ)) * Xᴴ)) =
      ∑ i, (((U * (X : Matrix I I ℂ))ᴴ * C₀ * (U * (X : Matrix I I ℂ))) i i).re *
        (1 - c ^ 2 * (sigma i) ^ 2)⁻¹ := by
    rw [compressed_trace_cycle]
    convert ht₀ using 1; simp only [conjTranspose_mul,Matrix.mul_assoc,
      Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_one]
  have hc₁ : rTr ((Wᴴ*C₁*W)*(Y*diagonal (fun i => ((1-c^2*(sigma i)^2)⁻¹ : ℂ))*Yᴴ)) =
      ∑ i, (((W*Y)ᴴ*C₁*(W*Y)) i i).re*(1-c^2*(sigma i)^2)⁻¹ := by
    rw [compressed_trace_cycle]
    convert ht₁ using 1; simp only [conjTranspose_mul,Matrix.mul_assoc,
      Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_one]
  have hcK : rTr ((Wᴴ * C₁ * W) * (1 - Y * Yᴴ)) = rTr (C₁ * (W * (1 - Y * Yᴴ) * Wᴴ)) :=
    compressed_trace_cycle C₁ W (1 - Y * Yᴴ)
  rw [hc₀,hc₁,hcK]
  simp only [Finset.mul_sum,div_eq_mul_inv]
  have he₀ : (∑ i, (1-c^2)*((((U*(X : Matrix I I ℂ))ᴴ*C₀*(U*(X : Matrix I I ℂ))) i i).re *
      (1-c^2*(sigma i)^2)⁻¹)) = ∑ i, (((U*(X : Matrix I I ℂ))ᴴ*C₀*(U*(X : Matrix I I ℂ))) i i).re *
      ((1-c^2)*(1-c^2*(sigma i)^2)⁻¹) := by
    apply Finset.sum_congr rfl; intro i _; ring
  have he₁ : (∑ i, (1-c^2)*((((W*Y)ᴴ*C₁*(W*Y)) i i).re *
      (1-c^2*(sigma i)^2)⁻¹)) = ∑ i, (((W*Y)ᴴ*C₁*(W*Y)) i i).re *
      ((1-c^2)*(1-c^2*(sigma i)^2)⁻¹) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [he₀,he₁]
  ring

end C149.DRE45TracePacket
