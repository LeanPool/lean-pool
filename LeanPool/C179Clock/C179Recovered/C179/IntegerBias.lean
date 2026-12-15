/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.PrivateChanges

/-! # Integer Bias

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
variable {K : Type*} [Field K]
/-- If the double-column sign chart specializes to the physical coshes/sinhes,
any shifted integer branch satisfying the actual four quartets must have zero
shift. Works at base rank one and two. The arbitrary physical h and τ are
only introduced after specialization to C. -/
theorem zero_bias (j : ℕ) (hj : 0 < j) (a : Cell → ℝ) (ha : StrictMono a)
    (nonneg : ∀ i, 0 ≤ a i) (S : Subfield K) (C : Cell → S) (J : Cell → K)
    (O : ∀ r, MoveAt S J (outerPiv r)) (M : ∀ r, MoveAt S J (middlePiv r))
    (ι : K →+* ℂ) (evalC : ∀ i, ι (C i) = ((Real.cosh (j * a i) : ℝ) : ℂ))
    (evalJ : ∀ i, ι (J i) = ((Real.sinh (j * a i) : ℝ) : ℂ))
    (h τ : ℝ) (fit : fourRowTrace (fun i => Real.cosh (j * a i + h)) τ) : h=0 := by
  have hp : (0:ℝ)<j := by exact_mod_cast hj
  have base : outer C 0 ≠ 0 := by
    intro hz
    have eq : C 3 = C 0 := sub_eq_zero.mp hz
    have eqv := congrArg (fun x : S => ι (x:K)) eq
    simp only [evalC,Complex.ofReal_inj] at eqv
    have l := ha (show (0:Cell)<3 by decide)
    have t : Real.cosh ((j:ℝ)*a 0) < Real.cosh ((j:ℝ)*a 3) := Real.cosh_lt_cosh.mpr (by
      rw [abs_of_nonneg (mul_nonneg hp.le (nonneg 0)),abs_of_nonneg (mul_nonneg hp.le (nonneg 3))]
      exact mul_lt_mul_of_pos_left l hp)
    exact t.ne eqv.symm
  have rel (r : Rows) :
      (Real.cosh h : ℂ)*ι ((outer C r : S) : K)+(-τ*Real.cosh h : ℝ)*ι ((middle C r : S) : K)+
      (Real.sinh h : ℂ)*ι (outer J r)+(-τ*Real.sinh h : ℝ)*ι (middle J r)=0 := by
    simp only [outer,middle,Subfield.coe_sub,map_sub,evalC,evalJ,←Complex.ofReal_sub,
      ←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_zero,Complex.ofReal_inj]
    have e := fit r
    simp only [Real.cosh_add] at e
    linear_combination e
  have H := (signed_columns_quotient S (outer C) (middle C) (outer J) (middle J) (private_changes S
    J O M)
    base ι _ _ _ _ rel).1
  exact Real.sinh_eq_zero.mp (Complex.ofReal_eq_zero.mp H)
end C179
