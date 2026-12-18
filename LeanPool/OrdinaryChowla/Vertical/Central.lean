/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Vertical.Mean
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization
public import LeanPool.OrdinaryChowla.Progressions.Estimates.LowerStepSquare
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isometric circle translation by an arbitrary rational central direction

The central vector may lie outside the top layer. Clearing the denominators
in its coordinates and multiplying by the lattice grid gives a usable
period, whether or not that period is primitive.
-/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

namespace Central
open Module NilpotentLieBCHGroup Real
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (v : L)

/-- Period obtained by clearing the coordinates of the central vector against the lattice grid. -/
def period := D.grid * arrayDenominator (D.basis.equivFun v)

theorem period_pos : 0 < period D v :=
  Nat.mul_pos D.grid_pos (arrayDenominator_pos _)

/-- Real central direction rescaled to have a lattice period. -/
def direction : ℝ ⊗[ℚ] L :=
  rationalLieInclusion ((period D v : ℚ) • v)

theorem direction_eq :
    direction D v = (period D v : ℝ) • rationalLieInclusion v := by
  simp only [direction, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem direction_ne (hv : v ≠ 0) : direction D v ≠ 0 := by
  rw [direction_eq]
  refine smul_ne_zero (Nat.cast_ne_zero.mpr (period_pos D v).ne') ?_
  intro h
  exact hv (rationalLieInclusion_injective D.basis (h.trans (map_zero _).symm))

theorem direction_lattice : (⟨direction D v⟩ : D.RealGroup) ∈ D.realLattice := by
  refine Subgroup.mem_map.mpr ⟨⟨(period D v : ℚ) • v⟩, ?_, rfl⟩
  have he : D.basis.equivFun ((period D v : ℚ) • v) ∈ scaledIntegerGrid D.grid := by
    refine ⟨clearedArray (D.basis.equivFun v), ?_⟩
    rw [map_smul]
    ext i
    change (period D v : ℚ) * D.basis.equivFun v i =
      (D.grid : ℚ) * (clearedArray (D.basis.equivFun v) i : ℚ)
    rw [clearedArray_cast, period, Nat.cast_mul, mul_assoc]
  have h := D.inner_grid he
  change (⟨D.basis.equivFun.symm (D.basis.equivFun
    ((period D v : ℚ) • v))⟩ : D.filtration.Group) ∈ D.lattice at h
  rwa [LinearEquiv.symm_apply_apply] at h

theorem direction_central (hz : ∀ w : L, ⁅v, w⁆ = 0) (x : ℝ ⊗[ℚ] L) :
    ⁅direction D v, x⁆ = 0 := by
  rw [direction_eq, smul_lie, rationalLieInclusion_central v hz, smul_zero]

theorem period_bound {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    (period D v : ℝ) ≤ exp (p + d * p) := by
  rw [period, Nat.cast_mul, exp_add, Real.exp_nat_mul, arrayDenominator, Nat.cast_prod]
  refine mul_le_mul hD.2.1 ?_ (prod_nonneg fun _ _ => Nat.cast_nonneg _) (exp_nonneg _)
  calc
    _ ≤ ∏ _i : Fin d, exp p := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
      ((rationalLogHeight_le_iff _ _).mp (hv i)).2
    _ = _ := by simp

theorem norm_bound {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    coordinateL2Norm ((D.basis.baseChange ℝ).equivFun (direction D v)) ≤ exp (p ^ 2 + 3 * p) := by
  have hp := (Nat.cast_nonneg _).trans hD.1
  have ha (q : ℚ) (hq : rationalLogHeight q ≤ p) : |(q : ℝ)| ≤ exp p := by
    have hden : 1 ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
    have hnum : |(q.num : ℝ)| ≤ exp p := by
      simpa using ((rationalLogHeight_le_iff _ _).mp hq).1
    rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℝ) ≤ q.den)]
    exact (div_le_self (abs_nonneg _) hden).trans hnum
  refine (coordinateL2Norm_le_card_bound _
    (mul_nonneg (Nat.cast_nonneg (period D v)) (exp_nonneg p)) ?_).trans ?_
  · intro i
    change |(D.basis.baseChange ℝ).repr (direction D v) i| ≤ _
    rw [direction_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), rationalLieInclusion_coordinates]
    exact mul_le_mul_of_nonneg_left (ha _ (hv i)) (Nat.cast_nonneg _)
  · rw [Fintype.card_fin]
    have h₁ : (d : ℝ) + 1 ≤ exp p := (add_le_add hD.1 le_rfl).trans (Real.add_one_le_exp _)
    refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right (period_bound D v hD hv)
      (exp_nonneg _)) (by positivity) (exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hD.1 hp]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (hz : ∀ w : L, ⁅v, w⁆ = 0)

/-- Circle action induced by the periodic central direction. -/
def action : let := D.metricSpace
    IsometricCircleAction D.Space := by
  let := D.metricSpace
  exact centralBCHCircleAction (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v)

theorem action_coe (r : ℝ) (x : D.Space) :
    let := D.metricSpace
    (action D v hz).act (r : Angle) x =
      realBCHLine (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (direction D v) r • x := by
  let := D.metricSpace
  exact centralBCHCircleAction_act_coe (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v) r x

theorem displacement {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) (t : Angle) (x : D.Space) :
    let := D.metricSpace
    dist ((action D v hz).act t x) x ≤ exp (p ^ 2 + 3 * p) * ‖t‖ := by
  let := D.metricSpace
  exact (centralBCHCircleAction_displacement (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v) t x).trans
    (mul_le_mul_of_nonneg_right (norm_bound D v hD hv) (norm_nonneg _))

theorem commutes (w : L) (hw : ∀ y : L, ⁅w, y⁆ = 0) :
    let := D.metricSpace
    (action D v hz).Commutes (action D w hw) := by
  let := D.metricSpace
  exact centralBCHCircleAction_commutes (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v) (direction D w)
    (direction_central D v hz) (direction_central D w hw)
    (direction_lattice D v) (direction_lattice D w)

end Central
end Chowla.Vertical
