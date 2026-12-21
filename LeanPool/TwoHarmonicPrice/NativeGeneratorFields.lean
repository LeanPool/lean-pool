/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import LeanPool.TwoHarmonicPrice.NativeLiftDynkin

/-! Coefficient readback of the signed divergence-form operator. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

variable {d : ℕ} {p : State d}

namespace Fields
variable (D : Fields p)
/-- Adds the signed current to the density–mobility divergence drift. -/
def drift (s : NativeCurrentSign) :=
  nativeLiftSignedDrift s (beta D.ρ D.M) D.v

theorem beta_smooth (j : Fin d) : ContDiff ℝ 1 (fun x => beta D.ρ D.M x j) := by
  apply
    ContDiff.mul
      ((D.rc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).inv (fun x => (D.rp x).ne'))
  exact
    ContDiff.sum
      (fun i _ =>
        ((D.rc.mul (D.mc i j)).fderiv_right
              (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
          contDiff_const)

theorem beta_per (x : State d) (z : Fin d → ℤ) :
    beta D.ρ D.M (x + nativeRectPeriod p z) = beta D.ρ D.M x := by
  funext j
  unfold beta
  rw [D.rper]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold partialAt
  rw [← fderiv_comp_add_right]
  simp only [D.rper, D.mper]

theorem drift_smooth (s : NativeCurrentSign) (i : Fin d) :
    ContDiff ℝ 1 fun x => D.drift s x i :=
  (D.beta_smooth i).add (contDiff_const.mul (D.vc i))

theorem bounded (s : NativeCurrentSign) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x i, ‖D.drift s x i‖ ≤ K) ∧ (∀ x i j, ‖D.M x i j‖ ≤ K) := by
  have dp (x : State d) (z : Fin d → ℤ) :
    D.drift s (x + nativeRectPeriod p z) = D.drift s x := by
    funext i
    rw [drift, nativeLiftSignedDrift, D.beta_per, D.vper]
    rfl
  obtain ⟨K, _, _, hk, b, c, _⟩ :=
    native_periodic_lift_euler_coefficients p D.pp (D.drift s) (fun x => D.M x)
      (D.drift_smooth s) (fun i j => (D.mc i j).of_le (by norm_num)) dp D.mper
  exact ⟨K, hk, b, c⟩

/-- A smooth periodic mobility factorization with bounded smooth matrix inverse. -/
structure Factor (D : Fields p) where
  /-- The matrix field whose product with its transpose is the mobility. -/
  S : State d → Mat d
  sc : ∀ i j, ContDiff ℝ 1 (fun x => S x i j)
  sp : ∀ x z, S (x + nativeRectPeriod p z) = S x
  eq : ∀ x, S x * (S x).transpose = D.M x
  dc : ∀ i j, ContDiff ℝ 1 fun x => (S x)⁻¹ i j
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i j, ‖(S x)⁻¹ i j‖ ≤ C
  inv : ∀ x, (S x)⁻¹ * S x = 1

theorem factor_exists : Nonempty (Factor D) := by
  obtain ⟨S, sc, sp, eq, dc, _, bd, inv, _⟩ :=
    native_periodic_mobility_whitener p D.pp D.M D.mp
      (fun i j => (D.mc i j).of_le (by norm_num)) D.mper
  exact ⟨S, sc, sp, eq, dc, bd, fun x => (inv x).1⟩

/-- Assembles the weak torus coefficients from density, current and a mobility factor. -/
def weak (L : Factor D) : NativeWeakTorusCoefficients p (Fin d)
    where
  positivePeriod := D.pp
  beta := beta D.ρ D.M
  current := D.v
  volatility := L.S
  betaSmooth := D.beta_smooth
  currentSmooth := D.vc
  volatilitySmooth := L.sc
  betaPeriodic := D.beta_per
  currentPeriodic := D.vper
  volatilityPeriodic := L.sp
  positiveMobility x := by rw [L.eq]; exact D.mp x

end Fields
end Bridge
end C201.AppendixB.Path
