/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149EffectAttainment

/-! The compact convex planar payoff set of the literal fixed-generator
comparison problem, with its physical zero point and input domination. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap
variable {H : Type*} [Fintype H] [DecidableEq H]

omit [Fintype H] in
theorem effect_mix (E F : Matrix H H ℂ) (a b : ℝ)
    (hE : Effect E) (hF : Effect F) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Effect (a • E+b • F) := by
  refine ⟨((hE.1.posSemidef.smul ha).add (hF.1.posSemidef.smul hb)).nonneg,
    Matrix.le_iff.mpr ?_⟩
  have h := ((Matrix.le_iff.mp hE.2).smul ha).add ((Matrix.le_iff.mp hF.2).smul hb)
  have hbalance : 1 - (a • E + b • F) = a • (1 - E) + b • (1 - F) := by
    calc
      _ = (a + b) • (1 : Matrix H H ℂ) - (a • E + b • F) := by rw [hab, one_smul]
      _ = _ := by
        simp only [add_smul, smul_sub]
        abel
  rw [hbalance]
  exact h

theorem X_mix (tau G0 G1 E F : Matrix H H ℂ) (a b : ℝ) (hab : a + b = 1) :
    X tau G0 G1 (a • E+b • F)=a*X tau G0 G1 E+b*X tau G0 G1 F := by
  simp only [X_coordinates,Matrix.add_mul,Matrix.smul_mul,rTr_add,rTr_smul]
  nlinarith [congrArg (fun t : ℝ => t*rTr (tau*G1)) hab]

theorem Y_mix (tau B0 B1 E F : Matrix H H ℂ) (a b : ℝ) (hab : a + b = 1) :
    Y tau B0 B1 (a • E+b • F)=a*Y tau B0 B1 E+b*Y tau B0 B1 F :=
  X_mix tau B0 B1 E F a b hab

/-- The pairs of `X` and `Y` values attained as the effect ranges over `0 ≤ E ≤ 1`. -/
def payoffs (tau G0 G1 B0 B1 : Matrix H H ℂ) : Set (ℝ×ℝ) :=
  (fun E => (X tau G0 G1 E,Y tau B0 B1 E)) '' {E | Effect E}

theorem payoffs_isCompact (tau G0 G1 B0 B1 : Matrix H H ℂ) :
    IsCompact (payoffs tau G0 G1 B0 B1) :=
  effect_isCompact.image ((continuous_X tau G0 G1).prodMk (continuous_Y tau B0 B1))

theorem payoffs_convex (tau G0 G1 B0 B1 : Matrix H H ℂ) :
    Convex ℝ (payoffs tau G0 G1 B0 B1) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨E,hE,rfl⟩ := hp
  obtain ⟨F,hF,rfl⟩ := hq
  refine ⟨a • E+b • F,effect_mix E F a b hE hF ha hb hab,?_⟩
  exact Prod.ext (X_mix tau G0 G1 E F a b hab) (Y_mix tau B0 B1 E F a b hab)

theorem zero_mem_payoffs (tau G0 G1 B0 B1 : Matrix H H ℂ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hBG0 : B0 ≤ G0) (hBG1 : B1 ≤ G1) :
    (0,0) ∈ payoffs tau G0 G1 B0 B1 := by
  obtain ⟨E,hE,hX,hY⟩ := exists_zeroCost_zeroValue_effect tau G0 G1 B0 B1
    htau hG0 hG1 hcomp hB0 hB1 hBG0 hBG1
  exact ⟨E,hE,Prod.ext hX hY⟩

theorem payoffs_bounds (tau G0 G1 B0 B1 : Matrix H H ℂ)
    (htau : 0 ≤ tau) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hBG0 : B0 ≤ G0) (hBG1 : B1 ≤ G1) :
    ∀ p ∈ payoffs tau G0 G1 B0 B1, 0≤p.2 ∧ p.2≤p.1 := by
  rintro p ⟨E,hE,rfl⟩
  exact objective_bounds tau G0 G1 B0 B1 E htau hE hB0 hB1 hBG0 hBG1

end C149.ComparisonEffects
