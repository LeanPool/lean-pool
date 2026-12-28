/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ClusterCollisionOffset.Evolution
public import Mathlib.Topology.Instances.Rat

import Mathlib.Analysis.SpecificLimits.ArithmeticGeometric

/-! # Attainment: separation, offset, stopping, driven

The sector component runs unbounded while the dragged
gas is bounded by its stopping distance, so separation
and the lensing-gas offset exceed every declared target
in finite steps. The gas attains its stopping distance
within every declared tolerance, and driven choices of
speed, mass, and starting separation attain declared
targets uniquely. Candidate only; no added numbers.
-/

namespace LeanPool.ClusterCollisionOffset

public section

open Filter Topology

theorem sepAt_exceeds_target {v u q : Rat}
    (hv : 0 < v) (hu : 0 ≤ u) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (T : Rat) :
    ∃ n : Nat, T < sepAt v u q n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T + u / (1 - q)) / v)
  refine ⟨n, ?_⟩
  have hlower : n * v - u / (1 - q) ≤ sepAt v u q n :=
    sepAt_lower_bound hu hq0 hq1 n
  rw [Rat.div_lt_iff hv] at hn
  grind

theorem offsetAt_exceeds_target {M m v u q : Rat}
    (hM : 0 < M) (hm : 0 < m) (hv : 0 < v) (hu : 0 ≤ u)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (T : Rat) :
    ∃ n : Nat, T < offsetAt M m v u q n := by
  have hsum : M + m ≠ 0 := by grind
  have hf := massFraction_pos hM hm
  obtain ⟨n, hn⟩ := sepAt_exceeds_target hv hu hq0 hq1
    (T / massFraction M m)
  refine ⟨n, ?_⟩
  rw [offsetAt_eq hsum]
  have hmul := Rat.mul_lt_mul_of_pos_left hn hf
  have heq : massFraction M m * (T / massFraction M m) = T := by
    grind
  grind

theorem offsetSectorAt_exceeds_target {M m v u q : Rat}
    (hM : 0 < M) (hm : 0 < m) (hv : 0 < v) (hu : 0 ≤ u)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (T : Rat) :
    ∃ n : Nat, T < offsetSectorAt M m v u q n := by
  have hsum : M + m ≠ 0 := by grind
  have hg := gas_fraction_pos hM hm
  obtain ⟨n, hn⟩ := sepAt_exceeds_target hv hu hq0 hq1
    (T / (m / (M + m)))
  refine ⟨n, ?_⟩
  rw [offsetSectorAt_eq hsum]
  have hmul := Rat.mul_lt_mul_of_pos_left hn hg
  have heq : (m / (M + m)) * (T / (m / (M + m))) = T := by
    grind
  grind

theorem centroidAt_exceeds_target {M m v u q : Rat}
    (hM : 0 < M) (hm : 0 < m) (hv : 0 < v) (hu : 0 ≤ u)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (T : Rat) :
    ∃ n : Nat, T < centroidAt M m v u q n := by
  obtain ⟨n, hn⟩ := offsetAt_exceeds_target hM hm hv hu
    hq0 hq1 T
  refine ⟨n, ?_⟩
  have hgas := gasPos_nonneg hu hq0 n
  simp [offsetAt, offsetGas, centroidAt] at hn ⊢
  grind

theorem gasVelocity_tendsto_zero {u q : Rat} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (gasVel u q) atTop (𝓝 0) := by
  have h : Tendsto (fun n : Nat => q ^ n * u) atTop (𝓝 (0 : Rat)) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const u
  exact h.congr fun _ => rfl

theorem gasPosition_tendsto_limit {u q : Rat} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (gasPos u q) atTop (𝓝 (u / (1 - q))) := by
  refine (tendsto_arithGeom_nhds_of_lt_one (b := u) (u₀ := 0) hq0 hq1).congr ?_
  intro n
  rw [arithGeom_zero_eq_mul_div' hq1.ne, gasPos_closed hq1.ne]

theorem gas_gap_below_tolerance {u q : Rat}
    (_hu : 0 ≤ u) (hq0 : 0 < q) (hq1 : q < 1)
    {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, u / (1 - q) - gasPos u q n < eps := by
  have hnear : u / (1 - q) - eps < u / (1 - q) := by grind
  obtain ⟨n, hn⟩ := ((gasPosition_tendsto_limit hq0.le hq1).eventually
    (eventually_gt_nhds hnear)).exists
  exact ⟨n, by grind⟩

theorem gasVel_below_tolerance {u q : Rat}
    (_hu : 0 ≤ u) (hq0 : 0 < q) (hq1 : q < 1)
    {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, gasVel u q n < eps :=
  ((gasVelocity_tendsto_zero hq0.le hq1).eventually (eventually_lt_nhds heps)).exists

theorem gasPos_within_tolerance_of_limit {u q : Rat}
    (hu : 0 ≤ u) (hq0 : 0 < q) (hq1 : q < 1)
    {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, gasPos u q n ≤ u / (1 - q)
      ∧ u / (1 - q) - gasPos u q n < eps := by
  obtain ⟨n, hn⟩ := gas_gap_below_tolerance hu hq0 hq1 heps
  exact ⟨n, gasPos_le_limit hu hq0.le hq1 n, hn⟩

theorem driven_speed_attainment {u q T : Rat}
    {n : Nat} (hn : 0 < n) :
    ∃ v : Rat, sepAt v u q n = T
      ∧ ∀ v' : Rat, sepAt v' u q n = T → v' = v := by
  refine ⟨(T + gasPos u q n) / n, ?_, ?_⟩
  · simp [sepAt, separation, sectorPos]
    have hnpos := nat_cast_pos hn
    grind
  · intro v' heq
    simp [sepAt, separation, sectorPos] at heq
    have hnpos := nat_cast_pos hn
    grind

theorem driven_offset_speed_attainment {M m u q T : Rat}
    (hM : 0 < M) (hm : 0 < m) {n : Nat} (hn : 0 < n) :
    ∃ v : Rat, offsetAt M m v u q n = T
      ∧ ∀ v' : Rat, offsetAt M m v' u q n = T → v' = v := by
  have hsum : M + m ≠ 0 := by grind
  have hf := massFraction_pos hM hm
  obtain ⟨v, hv, huniq⟩ := driven_speed_attainment
    (u := u) (q := q) (T := T / massFraction M m) hn
  refine ⟨v, ?_, ?_⟩
  · rw [offsetAt_eq hsum, hv]
    grind
  · intro v' heq
    rw [offsetAt_eq hsum] at heq
    apply huniq
    have : massFraction M m * sepAt v' u q n
        = massFraction M m * (T / massFraction M m) := by
      grind
    grind

theorem driven_mass_fraction_attainment {m f : Rat}
    (hm : 0 < m) (hf0 : 0 < f) (hf1 : f < 1) :
    ∃ M : Rat, 0 < M ∧ massFraction M m = f
      ∧ ∀ M' : Rat, 0 < M' → massFraction M' m = f → M' = M := by
  refine ⟨f * m / (1 - f), ?_, ?_, ?_⟩
  · exact div_pos_of_pos_of_pos (Rat.mul_pos hf0 hm)
      (by grind)
  · simp [massFraction]
    grind
  · intro M' hM' heq
    have h2 : f * m / (1 - f) + m ≠ 0 := by
      have hpos : 0 < f * m / (1 - f) :=
        div_pos_of_pos_of_pos (Rat.mul_pos hf0 hm) (by grind)
      grind
    have hfrac : massFraction M' m
        = massFraction (f * m / (1 - f)) m := by
      rw [heq]
      simp [massFraction]
      grind
    have hpos : 0 < f * m / (1 - f) :=
      div_pos_of_pos_of_pos (Rat.mul_pos hf0 hm) (by grind)
    exact (massFraction_eq_iff_mass_eq hm
      (by grind : (0:Rat) < M' + m)
      (by grind : (0:Rat) < f * m / (1 - f) + m)).mp hfrac

theorem driven_offset_mass_attainment {m xc xg T : Rat}
    (hm : 0 < m) (hsep : xg < xc)
    (hT0 : 0 < T) (hT1 : T < separation xc xg) :
    ∃ M : Rat, 0 < M ∧ offsetGas M m xc xg = T := by
  have hs : 0 < separation xc xg := by
    simp [separation]; grind
  obtain ⟨M, hM, hfrac, -⟩ := driven_mass_fraction_attainment
    hm (div_pos_of_pos_of_pos hT0 hs)
    (by
      rw [Rat.div_lt_iff hs]
      grind : T / separation xc xg < 1)
  refine ⟨M, hM, ?_⟩
  have hsum : M + m ≠ 0 := by grind
  rw [offsetGas_eq hsum, hfrac]
  grind

theorem sepAt_exact_target_of_driven {u q T : Rat}
    {n : Nat} (hn : 0 < n) :
    ∃ v : Rat, sepAt v u q n = T := by
  obtain ⟨v, hv, -⟩ := driven_speed_attainment hn
  exact ⟨v, hv⟩

theorem offsetAt_eventually_positive {M m v u q : Rat}
    (hM : 0 < M) (hm : 0 < m) (hv : 0 < v) (hu : 0 ≤ u)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ n : Nat, 0 < offsetAt M m v u q n :=
  offsetAt_exceeds_target hM hm hv hu hq0 hq1 0

theorem sepAt_eventually_exceeds_gas_limit {v u q : Rat}
    (hv : 0 < v) (hu : 0 ≤ u) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ n : Nat, u / (1 - q) < sepAt v u q n :=
  sepAt_exceeds_target hv hu hq0 hq1 (u / (1 - q))

/-- Main: separation attainment. Separation, both
offsets, and the lensing centroid each exceed every
declared target in finite steps, because the sector
component is unbounded and the gas is bounded. -/
theorem separation_attainment
    {M m v u q : Rat} (hM : 0 < M) (hm : 0 < m)
    (hv : 0 < v) (hu : 0 ≤ u) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (T : Rat) :
    (∃ n : Nat, T < sepAt v u q n)
      ∧ (∃ n : Nat, T < offsetAt M m v u q n)
      ∧ (∃ n : Nat, T < offsetSectorAt M m v u q n)
      ∧ (∃ n : Nat, T < centroidAt M m v u q n) :=
  ⟨sepAt_exceeds_target hv hu hq0 hq1 T,
    offsetAt_exceeds_target hM hm hv hu hq0 hq1 T,
    offsetSectorAt_exceeds_target hM hm hv hu hq0 hq1 T,
    centroidAt_exceeds_target hM hm hv hu hq0 hq1 T⟩

/-- Main: stopping-distance attainment. The gas stays
at or below its stopping distance, comes within every
declared tolerance of it, and its speed falls below
every declared tolerance. -/
theorem stopping_distance_attainment
    {u q : Rat} (hu : 0 ≤ u) (hq0 : 0 < q) (hq1 : q < 1)
    {eps : Rat} (heps : 0 < eps) :
    (∃ n : Nat, gasPos u q n ≤ u / (1 - q)
        ∧ u / (1 - q) - gasPos u q n < eps)
      ∧ (∃ n : Nat, gasVel u q n < eps)
      ∧ ∀ n : Nat, gasPos u q n ≤ u / (1 - q) :=
  ⟨gasPos_within_tolerance_of_limit hu hq0 hq1 heps,
    gasVel_below_tolerance hu hq0 hq1 heps,
    fun n => gasPos_le_limit hu (by grind) hq1 n⟩

/-- Main: driven attainment. A unique sector speed
attains any declared separation or offset target at
any positive step, and a unique positive sector mass
attains any declared mass fraction strictly between
zero and one. -/
theorem driven_attainment
    {M m u q T f : Rat} (hM : 0 < M) (hm : 0 < m)
    {n : Nat} (hn : 0 < n) (hf0 : 0 < f) (hf1 : f < 1) :
    (∃ v : Rat, sepAt v u q n = T
        ∧ ∀ v' : Rat, sepAt v' u q n = T → v' = v)
      ∧ (∃ v : Rat, offsetAt M m v u q n = T
        ∧ ∀ v' : Rat, offsetAt M m v' u q n = T → v' = v)
      ∧ (∃ M' : Rat, 0 < M' ∧ massFraction M' m = f
        ∧ ∀ M'' : Rat, 0 < M'' → massFraction M'' m = f
          → M'' = M') :=
  ⟨driven_speed_attainment hn,
    driven_offset_speed_attainment hM hm hn,
    driven_mass_fraction_attainment hm hf0 hf1⟩

end

end ClusterCollisionOffset

end LeanPool
