/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Deterministic comparisons for the layered passage time. -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Layered cost is finite: the prescribed strip connections can use an interior column
in each layer. -/
theorem layeredTime_lt_top {L : ℕ} (hL : 2 ≤ L) {i j : ℤ} (hij : i < j) (ω : Config 1)
    (y w : ℤ) : layeredTime L i j ω y w < ⊤ := by
  have hL₁ : 1 ≤ L := by omega
  have hstep (c z z' : ℤ) : layeredTime L c (c + 1) ω z z' < ⊤ := by
    have hc : (c + 1) * (L : ℤ) = c * L + L := by rw [add_mul, one_mul]
    have hwidth : c * (L : ℤ) + 2 ≤ (c + 1) * L := by omega
    rw [layeredTime_succ hL₁]
    exact stripTime_lt_top hwidth ω ⟨le_rfl, by change c * (L : ℤ) ≤ (c + 1) * L; omega⟩
      ⟨by change c * (L : ℤ) ≤ (c + 1) * L; omega, le_rfl⟩
  have haux (n : ℕ) (hn : 0 < n) :
      ∀ z : ℤ, layeredTime L i (i + n) ω y z < ⊤ := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro z
      by_cases hn' : 0 < n
      · rw [Nat.cast_succ, ← add_assoc,
          layeredTime_eq_iInf_add hL₁ (show i < i + (n : ℤ) by omega) (lt_add_one _)]
        exact (iInf_le _ z).trans_lt (ENNReal.add_lt_top.mpr ⟨ih hn' z, hstep _ _ _⟩)
      · have : n = 0 := by omega
        subst n
        simpa only [Nat.zero_add, Nat.cast_one] using hstep i y z
  have hcast : i + ((j - i).toNat : ℤ) = j := by omega
  rw [← hcast]
  exact haux _ (by omega) w

/-- Every layered walk is available to the unrestricted passage time. -/
theorem layeredTime_ge_passageTime {L : ℕ} {i j : ℤ} (ω : Config 1) (y w : ℤ) :
    (passageTime ω (cutSite L i y) (cutSite L j w) : ℝ≥0∞) ≤ layeredTime L i j ω y w :=
  le_iInf₂ fun p _ => ENNReal.coe_le_coe.mpr (Infra.FPP.passageTime_le_walkCost ω p)

end FPPCurvature
