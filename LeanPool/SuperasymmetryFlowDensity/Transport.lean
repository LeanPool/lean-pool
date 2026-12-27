/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SuperasymmetryFlowDensity.Evolution
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flux transport on a finite network

An edge transfers density according to the flux difference between its endpoints.
Symmetric conductances conserve total density. The local outgoing coefficient
gives a sharp condition for preserving the nonnegative cone on a loopless network.
-/

open scoped BigOperators

namespace LeanPool.SuperasymmetryFlowDensity

public section

variable {Sector : Type*} [Fintype Sector]

/-- A synchronous transport step with the stated gain, rates, and edge conductances. -/
@[expose] def fluxTransportStep (gain : Rat) (rate : Sector → Rat)
    (conductance : Sector → Sector → Rat) (density : Sector → Rat) (i : Sector) : Rat :=
  density i + gain * ∑ j, conductance i j * (rate j * density j - rate i * density i)

/-- Density retained locally plus incoming density from the network. -/
theorem flux_transport_decomposition (gain : Rat) (rate : Sector → Rat)
    (conductance : Sector → Sector → Rat) (density : Sector → Rat) (i : Sector) :
    fluxTransportStep gain rate conductance density i =
      (1 - gain * rate i * ∑ j, conductance i j) * density i +
        gain * ∑ j, conductance i j * (rate j * density j) := by
  simp only [fluxTransportStep, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Symmetric conductances conserve total density, with no sign restrictions. -/
theorem flux_transport_conserves_total (gain : Rat) (rate : Sector → Rat)
    (conductance : Sector → Sector → Rat) (density : Sector → Rat)
    (symmetric : ∀ i j, conductance i j = conductance j i) :
    (∑ i, fluxTransportStep gain rate conductance density i) = ∑ i, density i := by
  have transpose :
      (∑ i, ∑ j, conductance i j * (rate j * density j)) =
        ∑ i, ∑ j, conductance i j * (rate i * density i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [symmetric j i]
  have net : (∑ i, ∑ j, conductance i j * (rate j * density j - rate i * density i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, transpose, sub_self]
  simp only [fluxTransportStep, Finset.sum_add_distrib, ← Finset.mul_sum, net, mul_zero, add_zero]

/-- Flux arriving from another sector is nonnegative for nonnegative inputs. -/
private theorem incoming_nonnegative {Index : Type*} {rate : Index → Rat}
    {conductance : Index → Index → Rat} {density : Index → Rat}
    (rate_nonneg : ∀ i, 0 ≤ rate i) (conductance_nonneg : ∀ i j, 0 ≤ conductance i j)
    (density_nonneg : ∀ i, 0 ≤ density i) (i j : Index) :
    0 ≤ conductance i j * (rate j * density j) :=
  mul_nonneg (conductance_nonneg i j) (mul_nonneg (rate_nonneg j) (density_nonneg j))

/-- On a loopless network with nonnegative rates and conductances, the step
preserves every nonnegative density exactly when each outgoing coefficient is
at most one. A unit density at a single sector witnesses necessity. -/
theorem flux_transport_nonnegative_iff {gain : Rat} {rate : Sector → Rat}
    {conductance : Sector → Sector → Rat} (gain_nonneg : 0 ≤ gain)
    (rate_nonneg : ∀ i, 0 ≤ rate i) (conductance_nonneg : ∀ i j, 0 ≤ conductance i j)
    (loopless : ∀ i, conductance i i = 0) :
    (∀ density : Sector → Rat, (∀ i, 0 ≤ density i) →
      ∀ i, 0 ≤ fluxTransportStep gain rate conductance density i) ↔
      ∀ i, gain * rate i * (∑ j, conductance i j) ≤ 1 := by
  constructor
  · intro preserves i
    classical
    let pulse (j : Sector) : Rat := if j = i then 1 else 0
    have pulse_nonneg (j : Sector) : 0 ≤ pulse j := by
      dsimp [pulse]
      split <;> norm_num
    have no_incoming : (∑ j, conductance i j * (rate j * pulse j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases same : j = i
      · subst j
        rw [loopless, zero_mul]
      · simp [pulse, same]
    have own := preserves pulse pulse_nonneg i
    rw [flux_transport_decomposition] at own
    have unit : pulse i = 1 := by simp [pulse]
    simpa only [unit, mul_one, no_incoming, mul_zero, add_zero, sub_nonneg] using own
  · intro bounds density density_nonneg i
    rw [flux_transport_decomposition]
    have incoming : 0 ≤ ∑ j, conductance i j * (rate j * density j) :=
      Finset.sum_nonneg fun j _ =>
        incoming_nonnegative rate_nonneg conductance_nonneg density_nonneg i j
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (bounds i)) (density_nonneg i))
      (mul_nonneg gain_nonneg incoming)

/-- A positive flux across an edge gives strictly positive density at its
destination after the step, under the local nonnegative-retention bound. -/
theorem flux_transport_spreads_positive {gain : Rat} {rate : Sector → Rat}
    {conductance : Sector → Sector → Rat} {density : Sector → Rat} {i j : Sector}
    (gain_pos : 0 < gain) (rate_nonneg : ∀ k, 0 ≤ rate k)
    (conductance_nonneg : ∀ k l, 0 ≤ conductance k l) (density_nonneg : ∀ k, 0 ≤ density k)
    (local_bound : gain * rate i * (∑ k, conductance i k) ≤ 1)
    (edge_pos : 0 < conductance i j) (rate_pos : 0 < rate j) (density_pos : 0 < density j) :
    0 < fluxTransportStep gain rate conductance density i := by
  have edge := mul_pos edge_pos (mul_pos rate_pos density_pos)
  have total := edge.trans_le (Finset.single_le_sum
    (fun k _ => incoming_nonnegative rate_nonneg conductance_nonneg density_nonneg i k)
    (Finset.mem_univ j))
  rw [flux_transport_decomposition]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr local_bound) (density_nonneg i))
    (mul_pos gain_pos total)

/-- The original two-sector step is the network with one undirected edge
of conductance `1 / (u + v)`. The false vertex is the first sector. -/
theorem flux_transport_two_sectors (gain u v x y : Rat) :
    let rate : Bool → Rat := fun i => if i then v else u
    let conductance : Bool → Bool → Rat := fun i j => if i = j then 0 else 1 / (u + v)
    let density : Bool → Rat := fun i => if i then y else x
    fluxTransportStep gain rate conductance density false = (step gain u v (x, y)).1 ∧
      fluxTransportStep gain rate conductance density true = (step gain u v (x, y)).2 := by
  simp [fluxTransportStep, Fintype.univ_bool, step, imbalance, div_eq_mul_inv]
  constructor <;> ring

/-- In flux coordinates the update coefficients are `gain * u / (u + v)` and
`gain * v / (u + v)`. -/
theorem two_sector_flux_gains (gain u v x y : Rat) :
    u * (step gain u v (x, y)).1 =
      u * x + (gain * u / (u + v)) * (v * y - u * x) ∧
    v * (step gain u v (x, y)).2 =
      v * y + (gain * v / (u + v)) * (u * x - v * y) := by
  unfold step imbalance
  simp only [div_eq_mul_inv]
  constructor <;> ring

/-- Positive flow rates and gain in `(0, 1]` give both flux updates strictly
interior convex weights. -/
theorem two_sector_flux_coefficients {gain u v : Rat}
    (hg : 0 < gain) (hgOne : gain ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    0 < gain * u / (u + v) ∧ gain * u / (u + v) < 1 ∧
      0 < gain * v / (u + v) ∧ gain * v / (u + v) < 1 := by
  have hSum := add_pos hu hv
  have hFirst : gain * u ≤ u := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hgOne hu.le
  have hSecond : gain * v ≤ v := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hgOne hv.le
  exact ⟨div_pos (mul_pos hg hu) hSum,
    (Rat.div_lt_iff hSum).mpr (by
      simpa only [one_mul] using hFirst.trans_lt (lt_add_of_pos_right _ hv)),
    div_pos (mul_pos hg hv) hSum,
    (Rat.div_lt_iff hSum).mpr (by
      simpa only [one_mul] using hSecond.trans_lt (lt_add_of_pos_left _ hu))⟩

end

end LeanPool.SuperasymmetryFlowDensity
