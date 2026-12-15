/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45ZeroLeftTrace

/-! The source DRE45 finite CERT has a nonnegative right-hand side when its
literal paired, unpaired, cap and scalar-support signs hold. This is a
conditional scalar bridge, not yet the actual same-witness specialization. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45FiniteCertSigns
open C003B.BlockGap

variable {k I J L : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [Fintype J] [Fintype L]

omit [DecidableEq k] in
/-- Source C5 holds on the same physical vector for arbitrary noncommuting
positive comparison matrices. It applies equally to a paired column, a
zero-left column, or a vector in the unused right sector. -/
theorem physical_C5_vector_deficits
    (tau C₀ C₁ : Matrix k k ℂ) (u v : Matrix k Unit ℂ)
    (hSplit : C₀ + C₁ = tau)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef) :
    0 ≤ ((uᴴ*tau*u) () ()).re - ((uᴴ*C₀*u) () ()).re ∧
    0 ≤ ((vᴴ*tau*v) () ()).re - ((vᴴ*C₁*v) () ()).re := by
  have hu : 0 ≤ ((uᴴ*C₁*u) () ()).re :=
    (Complex.nonneg_iff.mp ((hC₁.conjTranspose_mul_mul_same u).diag_nonneg (i := ()))).1
  have hv : 0 ≤ ((vᴴ*C₀*v) () ()).re :=
    (Complex.nonneg_iff.mp ((hC₀.conjTranspose_mul_mul_same v).diag_nonneg (i := ()))).1
  rw [← hSplit]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re]
  constructor <;> linarith

omit [DecidableEq k] in
/-- The literal paired C5 deficits hold for every column of the one chosen
rectangular X/Y packet. No comparison diagonalization or phase choice occurs. -/
theorem physical_C5_same_packet
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (tau C₀ C₁ : Matrix k k ℂ) (U : Matrix k I ℂ)
    (W : Matrix k J ℂ) (X : Matrix.unitaryGroup I ℂ)
    (Y : Matrix J I ℂ)
    (hSplit : C₀ + C₁ = tau)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef) :
    ∀ i : I,
      0 ≤ (((C149.DRE45ThreeSectorG5.col (U*(X : Matrix I I ℂ)) i)ᴴ * tau *
        C149.DRE45ThreeSectorG5.col (U*(X : Matrix I I ℂ)) i) () ()).re -
        (((C149.DRE45ThreeSectorG5.col (U*(X : Matrix I I ℂ)) i)ᴴ * C₀ *
        C149.DRE45ThreeSectorG5.col (U*(X : Matrix I I ℂ)) i) () ()).re ∧
      0 ≤ (((C149.DRE45ThreeSectorG5.col (W*Y) i)ᴴ * tau *
        C149.DRE45ThreeSectorG5.col (W*Y) i) () ()).re -
        (((C149.DRE45ThreeSectorG5.col (W*Y) i)ᴴ * C₁ *
        C149.DRE45ThreeSectorG5.col (W*Y) i) () ()).re := by
  intro i
  exact physical_C5_vector_deficits tau C₀ C₁
    (C149.DRE45ThreeSectorG5.col (U*(X : Matrix I I ℂ)) i)
    (C149.DRE45ThreeSectorG5.col (W*Y) i) hSplit hC₀ hC₁

omit [DecidableEq k] in
/-- Exact finite CERT plus source C5/C6 and scalar support signs gives its
pointwise inequality. All signs are exposed for later physical instantiation;
there is no hidden optimizer or positivity assumption on a noncommuting product. -/
theorem finite_CERT_pointwise_upper
    (tau Pperp : Matrix k k ℂ)
    (P a lambda g input0 input1 : ℝ)
    (B omega z x cap t0 t1 k0 l1 : I → ℝ)
    (tL kL : J → ℝ) (tR lR : L → ℝ)
    (hTau : tau.PosSemidef) (hPerp : Pperp.PosSemidef)
    (hMass : (1 : ℝ) = (∑ i, omega i) + (∑ j, tL j) +
      (∑ u, tR u) + rTr (tau * Pperp))
    (hG : g = (∑ i, B i * (k0 i + l1 i)) +
      a * (∑ j, kL j) + a * (∑ u, lR u))
    (hInput0 : input0 = (∑ i, k0 i) + (∑ j, kL j))
    (hInput1 : input1 = (∑ i, l1 i) + (∑ u, lR u))
    (hz : ∀ i, omega i * z i = t0 i + t1 i)
    (hx : ∀ i, omega i * x i = t0 i)
    (hSlope : lambda ≤ a) (hB : ∀ i, a ≤ B i)
    (hPairDef : ∀ i, 0 ≤ t0 i - k0 i ∧ 0 ≤ t1 i - l1 i)
    (hOmega : ∀ i, 0 ≤ omega i)
    (hCap : ∀ i, x i ≤ cap i)
    (hSupport : ∀ i, (B i - lambda) * z i + (a - lambda) * cap i ≤ P)
    (hLeftDef : ∀ j, 0 ≤ tL j - kL j)
    (hRightDef : ∀ u, 0 ≤ tR u - lR u)
    (hLeftMass : ∀ j, 0 ≤ tL j)
    (hRightMass : ∀ u, 0 ≤ tR u)
    (hUnpaired : 2 * (a - lambda) ≤ P) :
    g-lambda*(input0+input1)+(a-lambda)*input0 ≤ P := by
  have hComp : 0 ≤ P*rTr (tau*Pperp) := by
    apply mul_nonneg
    · linarith
    · exact C149.DRE45FiniteScalarCert.complement_trace_nonneg tau Pperp hTau hPerp
  have hPairs : 0 ≤ ∑ i, ((B i+a-2*lambda)*(t0 i-k0 i)
      + (B i-lambda)*(t1 i-l1 i)
      + (a-lambda)*omega i*(cap i-x i)
      + omega i*(P-((B i-lambda)*z i+(a-lambda)*cap i))) := by
    apply Finset.sum_nonneg
    intro i _
    have hA : 0 ≤ B i+a-2*lambda := by linarith [hB i]
    have hD : 0 ≤ B i-lambda := by linarith [hB i]
    have hh : 0 ≤ a-lambda := by linarith
    have h1 := mul_nonneg hA (hPairDef i).1
    have h2 := mul_nonneg hD (hPairDef i).2
    have h3 := mul_nonneg (mul_nonneg hh (hOmega i)) (sub_nonneg.mpr (hCap i))
    have h4 := mul_nonneg (hOmega i) (sub_nonneg.mpr (hSupport i))
    nlinarith
  have hLeft : 0 ≤ ∑ j, (2*(a-lambda)*(tL j-kL j)
      +(P-2*(a-lambda))*tL j) := by
    apply Finset.sum_nonneg
    intro j _
    have hh : 0 ≤ 2*(a-lambda) := by linarith
    have hp : 0 ≤ P-2*(a-lambda) := by linarith
    have h1 := mul_nonneg hh (hLeftDef j)
    have h2 := mul_nonneg hp (hLeftMass j)
    nlinarith
  have hRight : 0 ≤ ∑ u, ((a-lambda)*(tR u-lR u)
      +(P-(a-lambda))*tR u) := by
    apply Finset.sum_nonneg
    intro u _
    have hh : 0 ≤ a-lambda := by linarith
    have hp : 0 ≤ P-(a-lambda) := by linarith
    have h1 := mul_nonneg hh (hRightDef u)
    have h2 := mul_nonneg hp (hRightMass u)
    nlinarith
  have hCert := C149.DRE45FiniteScalarCert.finite_CERT tau Pperp P a lambda
    g input0 input1 B omega z x cap t0 t1 k0 l1 tL kL tR lR
    hMass hG hInput0 hInput1 hz hx
  linarith

end C149.DRE45FiniteCertSigns
