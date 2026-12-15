/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45SameWitnessCertData

/-! Exact source input-mass substitutions on the actual rectangular witness.
No comparison matrix is assumed diagonal or commuting. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45PhysicalInputMasses
open C003B.BlockGap C149.DRE43Completion

variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]

/-- At the source physical overlap c=1/2, G6's matched-plane factor is
exactly the scalar CERT coefficient B(z), z=1-sigma². -/
theorem source_B_coefficient (sigma : ℝ) (hs : sigma ^ 2 < 1) :
    (1-(1/2 : ℝ)^2)/(1-(1/2 : ℝ)^2*sigma^2) =
      3/(3+(1-sigma^2)) := by
  have hd : 3+(1-sigma^2) ≠ 0 := by
    intro he
    have : 0 < 3+(1-sigma^2) := by linarith
    linarith
  have hd' : 1-(1/2 : ℝ)^2*sigma^2 ≠ 0 := by
    intro he
    have : 0 < 1-(1/2 : ℝ)^2*sigma^2 := by nlinarith
    linarith
  apply (div_eq_div_iff hd' hd).2
  ring

theorem source_a_coefficient : 1-(1/2 : ℝ)^2 = 3/4 := by norm_num

omit [DecidableEq k] in
/-- A unitary rotation of the actual left threshold frame preserves input mass
and gives the source finite diagonal sum without diagonalizing C0. -/
theorem left_mass_same_X (C₀ : Matrix k k ℂ) (U : Matrix k I ℂ)
    (X : Matrix.unitaryGroup I ℂ) :
    mass C₀ U =
      ∑ i : I, (((U*(X : Matrix I I ℂ))ᴴ*C₀*(U*(X : Matrix I I ℂ))) i i).re := by
  have hXX : (X : Matrix I I ℂ)*(X : Matrix I I ℂ)ᴴ=1 :=
    Unitary.coe_mul_star_self X
  have hproj : (U*(X : Matrix I I ℂ))*(U*(X : Matrix I I ℂ))ᴴ=U*Uᴴ := by
    calc
      _ = U*((X : Matrix I I ℂ)*(X : Matrix I I ℂ)ᴴ)*Uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U*Uᴴ := by rw [hXX]; simp
  have hm : mass C₀ U = mass C₀ (U*(X : Matrix I I ℂ)) := by
    simp only [mass,hproj]
  rw [hm,mass_eq_compressed_trace]
  simp only [rTr, Matrix.trace, Matrix.diag, Complex.re_sum]

omit [DecidableEq k] [DecidableEq I] in
/-- The unused right kernel remains as its exact trace term. This identity is
valid even when Y is rectangular and either threshold frame is empty. -/
theorem right_mass_same_Y (C₁ : Matrix k k ℂ) (W : Matrix k J ℂ)
    (Y : Matrix J I ℂ) :
    mass C₁ W =
      (∑ i : I, (((W*Y)ᴴ*C₁*(W*Y)) i i).re) +
        rTr (C₁*(W*(1-Y*Yᴴ)*Wᴴ)) := by
  have hK : Y*Yᴴ+(1-Y*Yᴴ)=1 := by abel
  have hproj : W*Wᴴ=(W*Y)*(W*Y)ᴴ+W*(1-Y*Yᴴ)*Wᴴ := by
    calc
      W*Wᴴ = W*(1 : Matrix J J ℂ)*Wᴴ := by simp
      _ = W*(Y*Yᴴ+(1-Y*Yᴴ))*Wᴴ := by rw [hK]
      _ = (W*Y)*(W*Y)ᴴ+W*(1-Y*Yᴴ)*Wᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul,
          Matrix.mul_assoc]
  have hV : rTr (C₁*((W*Y)*(W*Y)ᴴ)) =
      ∑ i : I, (((W*Y)ᴴ*C₁*(W*Y)) i i).re := by
    change mass C₁ (W*Y) = _
    rw [mass_eq_compressed_trace]
    simp only [rTr, Matrix.trace, Matrix.diag, Complex.re_sum]
  change rTr (C₁*(W*Wᴴ)) = _
  rw [hproj,Matrix.mul_add,rTr_add,hV]

end DRE45PhysicalInputMasses

end C149
