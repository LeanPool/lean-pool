/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE26AffineSubtraction
public import LeanPool.C149.C149.DRE26EntropyCancellation

/-! The DRE26 physical affine bound on the finite pinched faithful-reference
domain. This joins the actual source (12) and (13). Coherent label inputs and
supported singular references require separate transport/limit arguments. -/

@[expose] public section


noncomputable section
open Matrix C003B.QuantumEntropy C003B.PositiveTrace
open scoped MatrixOrder ComplexOrder

namespace C149.DRE26PhysicalAffine
open C149.PhysicalHS C149.ProfileIntegral C149.ProfileRelativeEntropy
variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

/-- Source (2) on the finite pinched physical domain with faithful reference
blocks and possibly singular positive-semidefinite comparison blocks. The
helper bounds `m` and `M` may be its spectral extrema but need only be valid
positive lower/upper bounds. -/
theorem physical_pinched_affine_converse
    (A B C₀ C₁ τ : Matrix k k ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hAB : A + B = τ) (hC : C₀ + C₁ = τ) (hτTr : rTr τ = 1)
    (c m M : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ)
    (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    let K := M/m
    let r := (K-1)/(K+1)
    let b := (1-c^2)/(1-c^2*r^2)
    let J := b * (-(1/2 : ℝ)*Real.log b +
      c*r*(Real.artanh c - Real.artanh (c*r)))
    let Z := cqVectors (k := k) c
    let C := reference C₀ C₁
    let S := reference A B
    let R := Z*C*Zᴴ
    let T := Z*S*Zᴴ
    quantumRelEntropy R T ≤ b*quantumRelEntropy C S +
      Real.log (2/(1-c)) + J + (1-b)*Real.log K := by
  intro K r b J Z C S R T
  have hCE := C149.DRE26AffineSubtraction.physical_crossEntropy_subtraction
    A B C₀ C₁ τ hA hB hC₀ hC₁ hAB hC hτTr c m M hc hc1 hm hmM hlo hhi
  change matrixCrossEntropy T R - b*matrixCrossEntropy S C ≤
    -(1-b)*Real.log M + Real.log (1/(1-c)) + J +
      (1-b)*Real.log (2*K) at hCE
  have hEnt := C149.DRE26EntropyCancellation.physical_entropy_cancellation
    A B C₀ C₁ τ hA hB hC₀ hC₁ hAB hC hτTr c m M hc hc1 hm hmM hhi
  change b*matrixEntropy C - matrixEntropy R - (1-b)*Real.log M ≤
    b*Real.log 2 at hEnt
  have hM : 0 < M := hm.trans_le hmM
  have hK : 0 < K := by dsimp [K]; exact div_pos hM hm
  have h1c : 0 < 1-c := by linarith
  have hlog2K : Real.log (2*K) = Real.log 2 + Real.log K := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hK.ne']
  have hlogratio : Real.log (2/(1-c)) =
      Real.log 2 + Real.log (1/(1-c)) := by
    rw [show (2:ℝ)/(1-c)=2*(1/(1-c)) by ring,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
        (ne_of_gt (one_div_pos.mpr h1c))]
  rw [relativeEntropy_eq_cross_sub_entropy R T,
    relativeEntropy_eq_cross_sub_entropy C S]
  calc
    matrixCrossEntropy T R - matrixEntropy R ≤
        b*(matrixCrossEntropy S C - matrixEntropy C) +
          Real.log (1/(1-c)) + J + (1-b)*Real.log (2*K) +
          b*Real.log 2 := by nlinarith [hCE, hEnt]
    _ = b*(matrixCrossEntropy S C - matrixEntropy C) +
          Real.log (2/(1-c)) + J + (1-b)*Real.log K := by
      rw [hlog2K, hlogratio]
      ring

end C149.DRE26PhysicalAffine
