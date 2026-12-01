/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149EffectPayoffs

/-! The literal fixed-generator value function, with attained values,
concavity, monotonicity and the exact zero endpoint. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The supremum of output values over effects that satisfy the input budget for the fixed matrix
data. -/
def fixedValue (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi : ℝ) : ℝ :=
  sSup ((Y tau B0 B1) '' feasibleEffects tau G0 G1 xi)

theorem fixedValue_eq_of_max (tau G0 G1 B0 B1 E : Matrix H H ℂ) (xi : ℝ)
    (hE : Effect E) (hXE : X tau G0 G1 E ≤ xi)
    (hm : ∀ F : Matrix H H ℂ, Effect F → X tau G0 G1 F≤xi → Y tau B0 B1 F≤Y tau B0 B1 E) :
    fixedValue tau G0 G1 B0 B1 xi=Y tau B0 B1 E := by
  have hg : IsGreatest ((Y tau B0 B1) '' feasibleEffects tau G0 G1 xi) (Y tau B0 B1 E) := by
    refine ⟨⟨E,⟨hE,hXE⟩,rfl⟩,?_⟩
    rintro y ⟨F,hF,rfl⟩
    exact hm F hF.1 hF.2
  exact hg.isLUB.csSup_eq ⟨Y tau B0 B1 E,hg.1⟩

theorem exists_fixedValue_maximizer (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi : ℝ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0) (hxi : 0 ≤ xi) :
    ∃ E : Matrix H H ℂ, Effect E ∧ X tau G0 G1 E≤xi ∧
      fixedValue tau G0 G1 B0 B1 xi=Y tau B0 B1 E ∧
      ∀F : Matrix H H ℂ, Effect F → X tau G0 G1 F≤xi → Y tau B0 B1 F≤Y tau B0 B1 E := by
  obtain ⟨E,hE,hXE,hm⟩ := exists_effect_maximizer tau G0 G1 B0 B1 xi htau hG0 hG1 hcomp hxi
  exact ⟨E,hE,hXE,fixedValue_eq_of_max tau G0 G1 B0 B1 E xi hE hXE hm,hm⟩

theorem le_fixedValue (tau G0 G1 B0 B1 E : Matrix H H ℂ) (xi : ℝ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0) (hxi : 0 ≤ xi)
    (hE : Effect E) (hXE : X tau G0 G1 E ≤ xi) :
    Y tau B0 B1 E≤fixedValue tau G0 G1 B0 B1 xi := by
  obtain ⟨F,hF,hXF,heq,hm⟩ := exists_fixedValue_maximizer tau G0 G1 B0 B1 xi htau hG0 hG1 hcomp hxi
  rw [heq]
  exact hm E hE hXE

theorem fixedValue_bounds (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi : ℝ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0) (hxi : 0 ≤ xi)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hBG0 : B0 ≤ G0) (hBG1 : B1 ≤ G1) :
    0≤fixedValue tau G0 G1 B0 B1 xi ∧ fixedValue tau G0 G1 B0 B1 xi≤xi := by
  obtain ⟨E,hE,hXE,heq,_⟩ := exists_fixedValue_maximizer tau G0 G1 B0 B1 xi htau hG0 hG1 hcomp hxi
  rw [heq]
  have hb := objective_bounds tau G0 G1 B0 B1 E htau hE hB0 hB1 hBG0 hBG1
  exact ⟨hb.1,hb.2.trans hXE⟩

theorem fixedValue_zero (tau G0 G1 B0 B1 : Matrix H H ℂ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hBG0 : B0 ≤ G0) (hBG1 : B1 ≤ G1) :
    fixedValue tau G0 G1 B0 B1 0=0 := by
  have h := fixedValue_bounds tau G0 G1 B0 B1 0 htau hG0 hG1 hcomp le_rfl hB0 hB1 hBG0 hBG1
  exact le_antisymm h.2 h.1

theorem fixedValue_monotone (tau G0 G1 B0 B1 : Matrix H H ℂ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0) :
    MonotoneOn (fixedValue tau G0 G1 B0 B1) (Ici 0) := by
  intro xi hxi eta heta hle
  obtain ⟨E,hE,hXE,heq,_⟩ := exists_fixedValue_maximizer tau G0 G1 B0 B1 xi htau hG0 hG1 hcomp hxi
  rw [heq]
  exact le_fixedValue tau G0 G1 B0 B1 E eta htau hG0 hG1 hcomp heta hE (hXE.trans hle)

theorem fixedValue_concave (tau G0 G1 B0 B1 : Matrix H H ℂ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0) :
    ConcaveOn ℝ (Ici 0) (fixedValue tau G0 G1 B0 B1) := by
  refine ⟨convex_Ici 0,?_⟩
  intro xi hxi eta heta a b ha hb hab
  obtain ⟨E,hE,hXE,heq,_⟩ := exists_fixedValue_maximizer tau G0 G1 B0 B1 xi htau hG0 hG1 hcomp hxi
  obtain ⟨F,hF,hXF,hfeq,_⟩ := exists_fixedValue_maximizer tau G0 G1 B0 B1 eta htau hG0 hG1
    hcomp heta
  have hm := effect_mix E F a b hE hF ha hb hab
  have hcost : X tau G0 G1 (a • E+b • F)≤a*xi+b*eta := by
    rw [X_mix tau G0 G1 E F a b hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hXE ha) (mul_le_mul_of_nonneg_left hXF hb)
  have hx : 0≤a*xi+b*eta := add_nonneg (mul_nonneg ha hxi) (mul_nonneg hb heta)
  have hv := le_fixedValue tau G0 G1 B0 B1 (a • E+b • F) (a*xi+b*eta)
    htau hG0 hG1 hcomp hx hm hcost
  simpa only [smul_eq_mul,heq,hfeq,Y_mix tau B0 B1 E F a b hab] using hv

end C149.ComparisonEffects
