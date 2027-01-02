/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Hyper analytic functions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-- The hyperreal exponential, the internal extension of `Real.exp`. -/
@[internal] def hexp (x : ℝˢ) : ℝˢ := ★(Real.exp x)
/-- The hyperreal logarithm, the internal extension of `Real.log`. -/
@[internal] def hlog (x : ℝˢ) : ℝˢ := ★(Real.log x)

/-- `ℂˢ` is notation for `fixed Complex`, the internal type of hypercomplex numbers. -/
scoped notation "ℂˢ" => fixed Complex

/-- The embedding of a hyperreal number into the hypercomplex numbers. -/
@[coe, internal] def hcOfReal (x : ℝˢ) : ℂˢ := ★(↑x)
instance : CoeHTCT ℝˢ ℂˢ := ⟨hcOfReal⟩

/-- The ring homomorphism from hyperreals to hypercomplex numbers given by `hcOfReal`. -/
abbrev hcOfRealHom : ℝˢ →+* ℂˢ where
  toFun := hcOfReal
  map_zero' := by standardize; simp
  map_one' := by standardize; simp
  map_add' := by standardize; simp
  map_mul' := by standardize; simp

/-- The real part of a hypercomplex number. -/
@[internal] def hre (x : ℂˢ) : ℝˢ := ★(x.re)
/-- The imaginary part of a hypercomplex number. -/
@[internal] def him (x : ℂˢ) : ℝˢ := ★(x.im)
/-- The imaginary unit as a standard hypercomplex number. -/
@[internal] def hiComplex : ℂˢ := std Complex.I
/-- The complex conjugate of a hypercomplex number. -/
@[internal] def hconj (x : ℂˢ) : ℂˢ := ★(starRingEnd ℂ x)

/-- The norm of a hyper element as a hyperreal number. -/
@[internal] def hnorm {α : Type u} [Norm α] (x : Hy α) : ℝˢ := ★(‖x‖)

/-- The hypercomplex exponential. -/
@[internal] def hcexp (x : ℂˢ) : ℂˢ := ★(Complex.exp x)
/-- The hypercomplex logarithm. -/
@[internal] def hclog (x : ℂˢ) : ℂˢ := ★(Complex.log x)

instance : SMul ℝˢ ℂˢ := ⟨fun x y => ★(x • y)⟩

instance : Algebra ℝˢ ℂˢ where
  algebraMap := hcOfRealHom
  commutes' _ _ := mul_comm _ _
  smul_def' := by standardize; intro x y; exact Algebra.smul_def x y

@[simp] theorem halgebraMap_complex (x : ℝˢ) : algebraMap ℝˢ ℂˢ x = ↑x := rfl

@[simp, norm_cast] theorem hcOfReal_inj {x y : ℝˢ} : (x : ℂˢ) = ↑y ↔ x=y := by
  standardize
  simp

@[simp, norm_cast] theorem hcOfReal_zero :
    hcOfReal 0 = 0 := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_one :
    hcOfReal 1 = 1 := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    hcOfReal (ofNat(n)) = ofNat(n) := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_natCast (n : ℕ) :
    hcOfReal ↑n = ↑n := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_hnatCast (n : ℕˢ) :
    hcOfReal ↑n = ↑n := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_intCast (n : ℤ) :
    hcOfReal ↑n = ↑n := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_hintCast (n : ℤˢ) :
    hcOfReal ↑n = ↑n := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_ratCast (n : ℚ) :
    hcOfReal ↑n = ↑n := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_hratCast (n : ℚˢ) :
    hcOfReal ↑n = ↑n := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_add (x y : ℝˢ) :
    hcOfReal (x + y) = (x : ℂˢ) + ↑y := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_mul (x y : ℝˢ) :
    hcOfReal (x * y) = (x : ℂˢ) * ↑y := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_sub (x y : ℝˢ) :
    hcOfReal (x - y) = (x : ℂˢ) - ↑y := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_div (x y : ℝˢ) :
    hcOfReal (x / y) = (x : ℂˢ) / ↑y := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_neg (x : ℝˢ) :
    hcOfReal (-x) = -(x : ℂˢ) := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_pow (x : ℝˢ) (n : ℕ) :
    hcOfReal (x^n) = (x : ℂˢ)^n := by standardize; simp

end OAI.NumberTheory.RankCircuits.NSA
