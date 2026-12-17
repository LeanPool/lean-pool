/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Grid
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.UniformPolynomialPeriodBudget
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-! # A common period for rational right factors -/

@[expose] public section
noncomputable section
open OAI.Erdos3

namespace Chowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d q : ℕ}
  (D : RationalFilteredNilmanifold L s d)

/-- Common BCH period for polynomial translates of denominator `q`. -/
def period (q : ℕ) := uniformPolynomialBCHPeriod (σ := Unit) D.basis s s D.grid q

lemma periodic {g : Poly D} (hq : 0 < q)
    (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (x y : ℕ) (hxy : x % period D q = y % period D q) :
    (QuotientGroup.mk (valAt D x g) : D.Space) = QuotientGroup.mk (valAt D y g) := by
  classical
  choose P hdeg hden hcast using coord_rational hq hg
  have he (n : ℕ) : realPolynomialBCHMap
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ) P (fun _ => (((n : ℤ) : ℝ))) = valAt D n g := by
    apply NilpotentLieBCHGroup.ext
    apply (D.basis.baseChange ℝ).equivFun.injective
    rw [realPolynomialBCHMap_coordinates]
    funext k
    rw [Int.cast_natCast]
    change MvPolynomial.aeval (fun _ => (n : ℝ)) (P k) =
      (D.basis.baseChange ℝ).repr (valAt D n g).coord k
    rw [coord_value, ← hcast k, MvPolynomial.eval_map]
    rfl
  rw [← he x, ← he y]
  exact (realPolynomialBCHMap_uniform_cosets D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice s D.grid q P hdeg hden D.inner_grid (fun _ => (x : ℤ)) (fun _ => (y : ℤ))
      (fun _ => Nat.modEq_iff_dvd.mp (show y ≡ x [MOD period D q] from hxy.symm))).1

theorem exists_period (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ), 1 ≤ p → D.GeometryComplexityLE p →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
        ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ ∀ g : Poly D,
          D.filtration.PolynomialRationalGrid D.basis wt q g → ∀ x y : ℕ, x % t = y % t →
          (QuotientGroup.mk (valAt D x g) : D.Space) = QuotientGroup.mk (valAt D y g) := by
  obtain ⟨a, _, hper⟩ := exists_uniformPolynomialBCHPeriod_exp_bound s s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + 1 + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD q hq hqp
  refine ⟨period D q, uniformPolynomialBCHPeriod_pos D.basis s s D.grid q D.grid_pos hq,
    ?_, fun _ hg => periodic D hq hg⟩
  have hp0 := zero_le_one.trans hp
  have hp1 : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  have h1 := Real.exp_le_exp.mpr hp1
  refine (hper (σ := Unit) D.basis D.grid ⌈Real.exp p⌉₊ q (p + 1) (hp0.trans hp1)
    (by simpa only [Fintype.card_fin] using hD.1.trans hp1)
    (by simpa only [Fintype.card_unit, Nat.cast_one] using hp.trans hp1)
    (ceil_exp_le_exp_add_one hp0) (hD.2.1.trans h1) (hqp.trans h1)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))).trans (Real.exp_le_exp.mpr ?_)
  simpa [Polynomial.eval₂_pow] using hbudget p hp0

end Chowla.Freeze
