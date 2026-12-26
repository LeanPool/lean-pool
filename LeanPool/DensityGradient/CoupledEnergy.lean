/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.DensityGradient.Stability
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled variational results for the declared lattice models

Positive nearest-neighbor coupling on a finite chain forces a Landau minimizer
to be constant at an on-site minimizer, provided the on-site bound is attained.
For the compensated C19 potential at fixed mean density, the curvature and the
coupling together decide whether the uniform two-site configuration minimizes
the energy. These results concern the rational coupled models defined here.
-/

namespace LeanPool.DensityGradient

open scoped BigOperators

public section

/-- Landau site energy plus adjacent squared differences on a chain of `n + 1` sites. -/
@[expose] def chainLandauEnergy (n : Nat) (rc rho coupling : Rat)
    (field : Fin (n + 1) → Rat) : Rat :=
  (∑ i, landauE rc rho (field i)) +
    ∑ i : Fin n, coupling * (field i.succ - field i.castSucc)^2

/-- Sum of the Landau site lower bounds for a chain of `n + 1` sites. -/
@[expose] def chainLandauFloor (n : Nat) (rc rho : Rat) : Rat :=
  ∑ _ : Fin (n + 1), -((rho - rc) * (rho - rc) / 4)

theorem chain_landau_lower_bound (n : Nat) (rc rho coupling : Rat)
    (field : Fin (n + 1) → Rat) (nonnegative : 0 ≤ coupling) :
    chainLandauFloor n rc rho ≤ chainLandauEnergy n rc rho coupling field := by
  unfold chainLandauFloor chainLandauEnergy
  have sites := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => landau_lower_bound rc rho (field i))
  have bonds : 0 ≤ ∑ i : Fin n, coupling * (field i.succ - field i.castSucc)^2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg nonnegative (sq_nonneg _)
  exact sites.trans (le_add_of_nonneg_right bonds)

/-- At positive coupling, attaining the summed site bound is equivalent to
having a constant profile at a root of the site equality condition. -/
theorem chain_landau_eq_floor_iff (n : Nat) (rc rho coupling : Rat)
    (field : Fin (n + 1) → Rat) (positive : 0 < coupling) :
    chainLandauEnergy n rc rho coupling field = chainLandauFloor n rc rho ↔
      ∃ a : Rat, a * a = rho - rc ∧ ∀ i, field i = a := by
  constructor
  · intro equality
    let siteFloor : Rat := -((rho - rc) * (rho - rc) / 4)
    let siteGap (i : Fin (n + 1)) : Rat := landauE rc rho (field i) - siteFloor
    let bond (i : Fin n) : Rat := coupling * (field i.succ - field i.castSucc)^2
    have siteNonneg (i : Fin (n + 1)) : 0 ≤ siteGap i :=
      sub_nonneg.mpr (landau_lower_bound rc rho (field i))
    have bondNonneg (i : Fin n) : 0 ≤ bond i :=
      mul_nonneg positive.le (sq_nonneg _)
    have gapZero : (∑ i, siteGap i) + (∑ i, bond i) = 0 := by
      unfold siteGap bond siteFloor
      rw [Finset.sum_sub_distrib]
      unfold chainLandauEnergy chainLandauFloor at equality
      linarith only [equality]
    have sites : (∑ i, siteGap i) = 0 := by
      have := Finset.sum_nonneg (s := Finset.univ) fun i _ => bondNonneg i
      have := Finset.sum_nonneg (s := Finset.univ) fun i _ => siteNonneg i
      linarith only [gapZero, ‹0 ≤ ∑ i, bond i›, ‹0 ≤ ∑ i, siteGap i›]
    have bonds : (∑ i, bond i) = 0 := by linarith only [gapZero, sites]
    have initial := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => siteNonneg i).mp
      sites 0 (Finset.mem_univ _)
    have adjacent (i : Fin n) : field i.succ = field i.castSucc := by
      have zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => bondNonneg j).mp
        bonds i (Finset.mem_univ _)
      have squared := (mul_eq_zero.mp zero).resolve_left positive.ne'
      rw [pow_two, mul_eq_zero] at squared
      exact sub_eq_zero.mp (squared.elim id id)
    refine ⟨field 0, landau_minimizer_iff.mp (sub_eq_zero.mp initial), ?_⟩
    intro i
    exact Fin.induction rfl (fun j previous => (adjacent j).trans previous) i
  · rintro ⟨a, root, constant⟩
    unfold chainLandauEnergy chainLandauFloor
    simp [constant, landau_minimizer_iff.mpr root]

/-- If the rational on-site bound is attainable, the chain's global minimizers
at fixed control are precisely the constant on-site minimizers. -/
theorem chain_landau_minimizers (n : Nat) (rc rho coupling : Rat)
    (field : Fin (n + 1) → Rat) (positive : 0 < coupling)
    (root : ∃ a : Rat, a * a = rho - rc) :
    (∀ other : Fin (n + 1) → Rat,
      chainLandauEnergy n rc rho coupling field ≤ chainLandauEnergy n rc rho coupling other) ↔
      ∃ a : Rat, a * a = rho - rc ∧ ∀ i, field i = a := by
  rw [← chain_landau_eq_floor_iff n rc rho coupling field positive]
  constructor
  · intro minimal
    obtain ⟨a, ha⟩ := root
    have attained := (chain_landau_eq_floor_iff n rc rho coupling (fun _ => a) positive).mpr
      ⟨a, ha, fun _ => rfl⟩
    apply le_antisymm ((minimal (fun _ => a)).trans_eq attained)
    exact chain_landau_lower_bound n rc rho coupling field positive.le
  · intro equality other
    rw [equality]
    exact chain_landau_lower_bound n rc rho coupling other positive.le

/-- The compensated energy of two sites with fixed mean `y`, including a density spring. -/
@[expose] def coupledSplitEnergy (S0 y coupling d : Rat) : Rat :=
  compF S0 (y + d) + compF S0 (y - d) + coupling * ((y + d) - (y - d))^2

private theorem coupled_split_difference (S0 y coupling d : Rat) :
    coupledSplitEnergy S0 y coupling d - coupledSplitEnergy S0 y coupling 0 =
      (compFpp y + 4 * coupling) * (d * d) + splittingRemainder y d := by
  have identity := splitting_identity S0 y d
  unfold coupledSplitEnergy
  simp only [add_zero, sub_zero, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  nlinarith only [identity]

/-- At nonnegative effective curvature, every nonzero split strictly increases
the coupled energy, including at zero effective curvature. -/
theorem coupled_split_strictly_stable {S0 y coupling d : Rat}
    (stable : 0 ≤ compFpp y + 4 * coupling) (split : d ≠ 0) :
    coupledSplitEnergy S0 y coupling 0 < coupledSplitEnergy S0 y coupling d := by
  have quadratic := mul_nonneg stable (sq_nonneg' d)
  have remainderPositive : 0 < splittingRemainder y d := by
    unfold splittingRemainder
    apply div_pos _ (by positivity)
    have quartic : 0 ≤ 15 * (y - 361)^2 * (d * d)^2 := by positivity
    have sixth := pow_pos (sq_pos' split) 3
    exact add_pos_of_nonneg_of_pos quartic sixth
  rw [← sub_pos, coupled_split_difference]
  exact add_pos_of_nonneg_of_pos quadratic remainderPositive

private theorem splitting_remainder_le_cube (y d : Rat) (nonneg : 0 ≤ d) (small : d ≤ 1) :
    splittingRemainder y d ≤ ((15 * (y - 361)^2 + 1) / (2 * 19^8)) * d^3 := by
  have fourth : d^4 ≤ d^3 := by
    calc
      d^4 = d^3 * d := by ring
      _ ≤ d^3 * 1 := mul_le_mul_of_nonneg_left small (by positivity)
      _ = d^3 := mul_one _
  have sixth : d^6 ≤ d^3 := by
    have cube : d^3 ≤ 1 := pow_le_one₀ nonneg small
    calc
      d^6 = d^3 * d^3 := by ring
      _ ≤ d^3 * 1 := mul_le_mul_of_nonneg_left cube (by positivity)
      _ = d^3 := mul_one _
  have quartic := mul_le_mul_of_nonneg_left fourth
    (show (0 : Rat) ≤ 15 * (y - 361)^2 by positivity)
  have numerator :
      15 * (y - 361)^2 * (d * d)^2 + (d * d)^3 ≤ (15 * (y - 361)^2 + 1) * d^3 := by
    nlinarith only [quartic, sixth]
  unfold splittingRemainder
  calc
    _ ≤ ((15 * (y - 361)^2 + 1) * d^3) / (2 * 19^8) :=
      div_le_div_of_nonneg_right numerator (by positivity)
    _ = _ := by ring

/-- Negative effective curvature gives a rational improving split whose two
densities both obey the compensation constraint. -/
theorem coupled_split_exists_lower {S0 y coupling : Rat}
    (interior : 0 < y) (room : y < S0) (unstable : compFpp y + 4 * coupling < 0) :
    ∃ d : Rat, 0 < d ∧ 0 ≤ y + d ∧ y + d ≤ S0 ∧ 0 ≤ y - d ∧ y - d ≤ S0 ∧
      coupledSplitEnergy S0 y coupling d < coupledSplitEnergy S0 y coupling 0 := by
  let coefficient : Rat := (15 * (y - 361)^2 + 1) / (2 * 19^8)
  let effective : Rat := compFpp y + 4 * coupling
  have coefficientNonneg : 0 ≤ coefficient := by dsimp [coefficient]; positivity
  have gap : 0 < -effective := neg_pos.mpr unstable
  let epsilon : Rat := -effective / (2 * (coefficient + 1))
  have epsilonPos : 0 < epsilon := div_pos gap (by positivity)
  let d := min (min (1 : Rat) y) (min (S0 - y) epsilon)
  have dPos : 0 < d :=
    lt_min (lt_min (by norm_num) interior) (lt_min (sub_pos.mpr room) epsilonPos)
  have dSmall : d ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have dLeft : d ≤ y := (min_le_left _ _).trans (min_le_right _ _)
  have dRight : d ≤ S0 - y := (min_le_right _ _).trans (min_le_left _ _)
  have dEpsilon : d ≤ epsilon := (min_le_right _ _).trans (min_le_right _ _)
  have product := (le_div_iff₀ (show 0 < 2 * (coefficient + 1) by positivity)).mp dEpsilon
  have smallProduct : coefficient * d < -effective := by
    nlinarith only [product, dPos, mul_nonneg coefficientNonneg dPos.le]
  refine ⟨d, dPos, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have remainderSmall : splittingRemainder y d < -effective * (d * d) := by
    calc
      _ ≤ coefficient * d^3 := splitting_remainder_le_cube y d dPos.le dSmall
      _ = (coefficient * d) * (d * d) := by ring
      _ < _ := mul_lt_mul_of_pos_right smallProduct (by positivity)
  have comparison := coupled_split_difference S0 y coupling d
  change coupledSplitEnergy S0 y coupling d - coupledSplitEnergy S0 y coupling 0 =
    effective * (d * d) + splittingRemainder y d at comparison
  nlinarith only [comparison, remainderSmall]

/-- At fixed interior mean density, the uniform configuration minimizes the
compensated two-site energy exactly at nonnegative effective curvature. -/
theorem coupled_split_uniform_minimizer_iff (S0 y coupling : Rat)
    (interior : 0 < y) (room : y < S0) :
    (∀ d : Rat, 0 ≤ y + d → y + d ≤ S0 → 0 ≤ y - d → y - d ≤ S0 →
      coupledSplitEnergy S0 y coupling 0 ≤ coupledSplitEnergy S0 y coupling d) ↔
      0 ≤ compFpp y + 4 * coupling := by
  constructor
  · intro minimal
    by_contra! unstable
    obtain ⟨d, _, loPlus, hiPlus, loMinus, hiMinus, lower⟩ :=
      coupled_split_exists_lower interior room unstable
    exact lower.not_ge (minimal d loPlus hiPlus loMinus hiMinus)
  · intro stable d _ _ _ _
    by_cases uniform : d = 0
    · subst d
      exact le_rfl
    · exact (coupled_split_strictly_stable stable uniform).le

end

end LeanPool.DensityGradient
