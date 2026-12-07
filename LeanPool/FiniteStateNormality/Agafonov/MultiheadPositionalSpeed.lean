/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.MultiheadGambler
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Positional speed of trailing heads
Observation 3.2 of Huang, Li, Lutz, and Lutz,
*Multi-Head Finite-State Dimension*, arXiv:2509.22912v2.
The positional state follows a deterministic orbit in the finite set T.
After a preperiod mu and a period lambda with mu + lambda <= |T|,
each trailing head makes a fixed number of moves in every period.
That number divided by lambda is its rational speed. The transient
and the incomplete final period give a uniform positional error at
most |T|. The same orbit period works for every trailing head.
The type T is nonempty because a machine contains a start positional
state. Thus lambda is always positive. If k = 0 there are no trailing
heads, and the family statement below is vacuous.
-/

@[expose] public section


open Filter Topology

namespace Agafonov
open scoped BigOperators
open Filter
namespace MultiheadGambler
variable {α : Type u} {T : Type v} {Q : Type w} {k : ℕ}
variable [Fintype α] [Fintype T] [Fintype Q]
/-- The number of moves made by one trailing head at a single step. -/
def positionMove (G : MultiheadGambler α T Q k) (i : Fin k) (n : ℕ) : ℕ :=
  (G.move (G.positionState n) i).toNat
/-- The number of moves made by one trailing head in a finite time block. -/
def positionMoves (G : MultiheadGambler α T Q k) (i : Fin k)
    (start length : ℕ) : ℕ :=
  ∑ t ∈ Finset.range length, G.positionMove i (start + t)
private theorem positionMove_le_one (G : MultiheadGambler α T Q k)
    (i : Fin k) (n : ℕ) : G.positionMove i n ≤ 1 := by
  cases h : G.move (G.positionState n) i <;> simp [positionMove, h]
private theorem position_add (G : MultiheadGambler α T Q k)
    (i : Fin k) (n length : ℕ) :
    G.position (n + length) i =
      G.position n i + ∑ t ∈ Finset.range length, G.positionMove i (n + t) := by
  induction length with
  | zero => simp
  | succ length ih =>
      rw [Nat.add_succ, position, ih, Finset.sum_range_succ]
      simp only [positionMove]
      omega
theorem positionMoves_le_length (G : MultiheadGambler α T Q k)
    (i : Fin k) (start length : ℕ) :
    G.positionMoves i start length ≤ length := by
  unfold positionMoves
  calc
    (∑ t ∈ Finset.range length, G.positionMove i (start + t)) ≤
        ∑ t ∈ Finset.range length, (1 : ℕ) :=
      Finset.sum_le_sum (fun t _ht => positionMove_le_one G i (start + t))
    _ = length := by simp
/-- A finite positional orbit repeats among its first |T|+1 terms. -/
theorem positionState_cycle (G : MultiheadGambler α T Q k) :
    ∃ mu period : ℕ, 0 < period ∧ mu + period ≤ Fintype.card T ∧
      G.positionState (mu + period) = G.positionState mu := by
  let f : Fin (Fintype.card T + 1) → T := fun j => G.positionState j.val
  obtain ⟨x, y, hxy, hstates⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  change G.positionState x.val = G.positionState y.val at hstates
  have hval : x.val ≠ y.val := by
    intro h
    apply hxy
    exact Fin.ext h
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hsum : x.val + (y.val - x.val) = y.val := by omega
    refine ⟨x.val, y.val - x.val, ?_, ?_, ?_⟩
    · omega
    · have hy := y.isLt
      omega
    · rw [hsum]
      exact hstates.symm
  · have hsum : y.val + (x.val - y.val) = x.val := by omega
    refine ⟨y.val, x.val - y.val, ?_, ?_, ?_⟩
    · omega
    · have hx := x.isLt
      omega
    · rw [hsum]
      exact hstates
theorem positionState_periodic (G : MultiheadGambler α T Q k)
    (mu period : ℕ)
    (hcycle : G.positionState (mu + period) = G.positionState mu) :
    ∀ t, G.positionState (mu + t + period) = G.positionState (mu + t) := by
  intro t
  induction t with
  | zero => simpa only [Nat.add_zero] using hcycle
  | succ t ih =>
      have hl : mu + (t + 1) + period =
          (mu + t + period) + 1 := by omega
      have hr : mu + (t + 1) = (mu + t) + 1 := by omega
      calc
        G.positionState (mu + (t + 1) + period) =
            G.positionState ((mu + t + period) + 1) :=
          congrArg G.positionState hl
        _ = G.nextPosition (G.positionState (mu + t + period)) := rfl
        _ = G.nextPosition (G.positionState (mu + t)) :=
          congrArg G.nextPosition ih
        _ = G.positionState ((mu + t) + 1) := rfl
        _ = G.positionState (mu + (t + 1)) :=
          congrArg G.positionState hr.symm
private theorem positionMove_periodic (G : MultiheadGambler α T Q k)
    (i : Fin k) (mu period : ℕ)
    (hperiod : ∀ t, G.positionState (mu + t + period) =
      G.positionState (mu + t)) (t : ℕ) :
    G.positionMove i (mu + t + period) = G.positionMove i (mu + t) := by
  simp [positionMove, hperiod t]
private theorem positionMove_cycle (G : MultiheadGambler α T Q k)
    (i : Fin k) (mu period : ℕ)
    (hperiod : ∀ t, G.positionState (mu + t + period) =
      G.positionState (mu + t)) (q t : ℕ) :
    G.positionMove i (mu + q * period + t) =
      G.positionMove i (mu + t) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hidx : mu + Nat.succ q * period + t =
          mu + (q * period + t) + period := by
        rw [Nat.succ_mul]
        omega
      have hidx' : mu + (q * period + t) = mu + q * period + t := by omega
      rw [hidx, positionMove_periodic G i mu period hperiod (q * period + t),
        hidx']
      exact ih
private theorem position_block (G : MultiheadGambler α T Q k)
    (i : Fin k) (mu period : ℕ)
    (hperiod : ∀ t, G.positionState (mu + t + period) =
      G.positionState (mu + t)) (q : ℕ) :
    G.position (mu + q * period) i =
      G.position mu i + q * G.positionMoves i mu period := by
  induction q with
  | zero => simp [positionMoves]
  | succ q ih =>
      have hidx : mu + Nat.succ q * period =
          (mu + q * period) + period := by
        rw [Nat.succ_mul]
        omega
      have hsum :
          G.positionMoves i (mu + q * period) period =
            G.positionMoves i mu period := by
        unfold positionMoves
        apply Finset.sum_congr rfl
        intro t _ht
        exact positionMove_cycle G i mu period hperiod q t
      calc
        G.position (mu + Nat.succ q * period) i =
            G.position ((mu + q * period) + period) i := by rw [hidx]
        _ = G.position (mu + q * period) i +
            G.positionMoves i (mu + q * period) period := by
              simpa only [positionMoves] using
                position_add G i (mu + q * period) period
        _ = (G.position mu i + q * G.positionMoves i mu period) +
            G.positionMoves i mu period := by rw [ih, hsum]
        _ = G.position mu i + Nat.succ q * G.positionMoves i mu period := by
              rw [Nat.succ_mul]
              omega
private theorem abs_sub_le_of_bounds {x y B : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxB : x ≤ B) (hyB : y ≤ B) :
    |x - y| ≤ B := by
  rw [abs_le]
  constructor <;> linarith
theorem position_bound_of_periodic (G : MultiheadGambler α T Q k)
    (mu period : ℕ) (hperiod_pos : 0 < period)
    (hbound : mu + period ≤ Fintype.card T)
    (hperiod : ∀ t, G.positionState (mu + t + period) =
      G.positionState (mu + t)) :
    ∀ i n, |(G.position n i : ℝ) -
      (n : ℝ) *
        (((G.positionMoves i mu period : ℚ) / (period : ℚ)) : ℝ)| ≤
          (Fintype.card T : ℝ) := by
  intro i n
  let p := G.positionMoves i mu period
  let v : ℝ := (p : ℝ) / (period : ℝ)
  have hperiod_real : (0 : ℝ) < (period : ℝ) := by exact_mod_cast hperiod_pos
  have hp : p ≤ period := positionMoves_le_length G i mu period
  have hv0 : 0 ≤ v := by
    dsimp [v]
    exact div_nonneg (Nat.cast_nonneg _) hperiod_real.le
  have hv1 : v ≤ 1 := by
    dsimp [v]
    apply (div_le_one hperiod_real).2
    exact_mod_cast hp
  have hcast : (((p : ℚ) / (period : ℚ)) : ℝ) = v := by
    change (((p : ℚ) / (period : ℚ)) : ℝ) =
      (p : ℝ) / (period : ℝ)
    push_cast
    ring
  change |(G.position n i : ℝ) -
      (n : ℝ) * (((p : ℚ) / (period : ℚ)) : ℝ)| ≤
        (Fintype.card T : ℝ)
  rw [hcast]
  by_cases hn : n < mu
  · have hpos0 : 0 ≤ (G.position n i : ℝ) := Nat.cast_nonneg _
    have hposle : (G.position n i : ℝ) ≤ (mu : ℝ) := by
      exact_mod_cast (le_trans (G.position_le n i) (Nat.le_of_lt hn))
    have hnv0 : 0 ≤ (n : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) hv0
    have hnvle : (n : ℝ) * v ≤ (mu : ℝ) := by
      calc
        (n : ℝ) * v ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hv1 (Nat.cast_nonneg _)
        _ = (n : ℝ) := by ring
        _ ≤ (mu : ℝ) := by exact_mod_cast (Nat.le_of_lt hn)
    have hmu : mu ≤ Fintype.card T := by omega
    exact (abs_sub_le_of_bounds hpos0 hnv0 hposle hnvle).trans
      (by exact_mod_cast hmu)
  · let q := (n - mu) / period
    let r := (n - mu) % period
    have hr : r < period := by
      dsimp [r]
      exact Nat.mod_lt _ hperiod_pos
    have hmu : mu ≤ n := Nat.le_of_not_gt hn
    have hdecomp : n = mu + q * period + r := by
      dsimp [q, r]
      calc
        n = mu + (n - mu) := (Nat.add_sub_of_le hmu).symm
        _ = mu + (((n - mu) / period) * period +
            ((n - mu) % period)) := by rw [Nat.div_add_mod']
        _ = mu + ((n - mu) / period) * period +
            ((n - mu) % period) := by omega
    let tail := G.positionMoves i (mu + q * period) r
    have htail_le : tail ≤ r := by
      dsimp [tail]
      exact positionMoves_le_length G i (mu + q * period) r
    have htail0 : 0 ≤ (tail : ℝ) := Nat.cast_nonneg _
    have htail_real : (tail : ℝ) ≤ (r : ℝ) := by exact_mod_cast htail_le
    have hposDecomp :
        G.position n i = G.position mu i + q * p + tail := by
      calc
        G.position n i = G.position (mu + q * period + r) i := by rw [hdecomp]
        _ = G.position (mu + q * period) i + tail := by
          simpa [tail, positionMoves] using position_add G i (mu + q * period) r
        _ = G.position mu i + q * p + tail := by
          rw [position_block G i mu period hperiod q]
    have hpos_real :
        (G.position n i : ℝ) =
          (G.position mu i : ℝ) + (q : ℝ) * (p : ℝ) + (tail : ℝ) := by
      exact_mod_cast hposDecomp
    have hindex_real :
        (n : ℝ) =
          (mu : ℝ) + (q : ℝ) * (period : ℝ) + (r : ℝ) := by
      exact_mod_cast hdecomp
    have hspeed :
        (n : ℝ) * v =
          (q : ℝ) * (p : ℝ) + ((mu : ℝ) + (r : ℝ)) * v := by
      rw [hindex_real]
      dsimp [v]
      field_simp [hperiod_real.ne']
      ring
    have hdiff :
        (G.position n i : ℝ) - (n : ℝ) * v =
          ((G.position mu i : ℝ) + (tail : ℝ)) -
            ((mu : ℝ) + (r : ℝ)) * v := by
      rw [hpos_real, hspeed]
      ring
    have hbase0 : 0 ≤ (G.position mu i : ℝ) := Nat.cast_nonneg _
    have hbasele : (G.position mu i : ℝ) ≤ (mu : ℝ) := by
      exact_mod_cast G.position_le mu i
    have hx0 : 0 ≤ (G.position mu i : ℝ) + (tail : ℝ) :=
      add_nonneg hbase0 htail0
    have hxle :
        (G.position mu i : ℝ) + (tail : ℝ) ≤ (mu : ℝ) + (r : ℝ) :=
      add_le_add hbasele htail_real
    have hsum0 : 0 ≤ (mu : ℝ) + (r : ℝ) :=
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hy0 : 0 ≤ ((mu : ℝ) + (r : ℝ)) * v := mul_nonneg hsum0 hv0
    have hyle :
        ((mu : ℝ) + (r : ℝ)) * v ≤ (mu : ℝ) + (r : ℝ) := by
      calc
        ((mu : ℝ) + (r : ℝ)) * v ≤ ((mu : ℝ) + (r : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hv1 hsum0
        _ = (mu : ℝ) + (r : ℝ) := by ring
    have hmr : mu + r ≤ Fintype.card T := by omega
    have habs :
        |((G.position mu i : ℝ) + (tail : ℝ)) -
            ((mu : ℝ) + (r : ℝ)) * v| ≤ (mu : ℝ) + (r : ℝ) :=
      abs_sub_le_of_bounds hx0 hy0 hxle hyle
    rw [hdiff]
    exact habs.trans (by exact_mod_cast hmr)
private theorem positionRate_tendsto_of_bound (G : MultiheadGambler α T Q k)
    (i : Fin k) (v : ℝ)
    (hbound : ∀ n, |(G.position n i : ℝ) - (n : ℝ) * v| ≤
      (Fintype.card T : ℝ)) :
    Tendsto (fun n : ℕ => (G.position n i : ℝ) / (n : ℝ))
      atTop (𝓝 v) := by
  have hdiv :
      Tendsto (fun n : ℕ => (Fintype.card T : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlower :
      Tendsto (fun n : ℕ => v - (Fintype.card T : ℝ) / (n : ℝ))
        atTop (𝓝 v) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := v)).sub hdiv
  have hupper :
      Tendsto (fun n : ℕ => v + (Fintype.card T : ℝ) / (n : ℝ))
        atTop (𝓝 v) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := v)).add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [Filter.eventually_atTop.2 ⟨1, fun _ hn => hn⟩] with n hn
    have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hparts := abs_le.mp (hbound n)
    have hquot :
        ((G.position n i : ℝ) - (n : ℝ) * v) * (n : ℝ)⁻¹ =
          (G.position n i : ℝ) / (n : ℝ) - v := by
      field_simp [hn_real.ne']
    have hmul := mul_le_mul_of_nonneg_right hparts.1
      (inv_nonneg.mpr hn_real.le)
    have hdiv' :
        -(Fintype.card T : ℝ) / (n : ℝ) ≤
          (G.position n i : ℝ) / (n : ℝ) - v := by
      rw [hquot, ← div_eq_mul_inv] at hmul
      exact hmul
    have hneg : -(Fintype.card T : ℝ) / (n : ℝ) =
        -((Fintype.card T : ℝ) / (n : ℝ)) := by ring
    rw [hneg] at hdiv'
    linarith
  · filter_upwards [Filter.eventually_atTop.2 ⟨1, fun _ hn => hn⟩] with n hn
    have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hparts := abs_le.mp (hbound n)
    have hquot :
        ((G.position n i : ℝ) - (n : ℝ) * v) * (n : ℝ)⁻¹ =
          (G.position n i : ℝ) / (n : ℝ) - v := by
      field_simp [hn_real.ne']
    have hmul := mul_le_mul_of_nonneg_right hparts.2
      (inv_nonneg.mpr hn_real.le)
    have hdiv' :
        (G.position n i : ℝ) / (n : ℝ) - v ≤
          (Fintype.card T : ℝ) / (n : ℝ) := by
      rw [hquot, ← div_eq_mul_inv] at hmul
      exact hmul
    linarith
/-- A common positional certificate for all trailing heads. -/
structure PositionalSpeedData (G : MultiheadGambler α T Q k) where
  /-- Length of the initial nonperiodic movement schedule. -/
  preperiod : ℕ
  /-- Positive length of the repeated movement cycle. -/
  period : ℕ
  period_pos : 0 < period
  orbit_bound : preperiod + period ≤ Fintype.card T
  numerator_le_period :
    ∀ i, G.positionMoves i preperiod period ≤ period
  approximation :
    ∀ i n,
      |(G.position n i : ℝ) -
        (n : ℝ) *
          (((G.positionMoves i preperiod period : ℚ) /
            (period : ℚ)) : ℝ)| ≤ (Fintype.card T : ℝ)
namespace PositionalSpeedData
variable {G : MultiheadGambler α T Q k}
/-- The rational speed of a trailing head in a common positional certificate. -/
def speed (D : PositionalSpeedData G) (i : Fin k) : ℚ :=
  (G.positionMoves i D.preperiod D.period : ℚ) / (D.period : ℚ)

/-- The real cast of the rational speed is the quotient of the real casts. -/
theorem speed_cast (D : PositionalSpeedData G) (i : Fin k) :
    ((D.speed i : ℚ) : ℝ) =
      (((G.positionMoves i D.preperiod D.period : ℚ) : ℝ)) /
        ((D.period : ℚ) : ℝ) := by
  simp only [speed, Rat.cast_div]
/-- The common period is a positive denominator no larger than |T|. -/
theorem denominatorBounds (D : PositionalSpeedData G) :
    1 ≤ D.period ∧ D.period ≤ Fintype.card T := by
  constructor
  · have hp := D.period_pos
    omega
  · have hb := D.orbit_bound
    omega
/-- The position divided by elapsed time converges to the rational speed. -/
theorem rate (D : PositionalSpeedData G) (i : Fin k) :
    Tendsto (fun n : ℕ => (G.position n i : ℝ) / (n : ℝ))
      atTop (𝓝 (D.speed i : ℝ)) :=
  positionRate_tendsto_of_bound G i (D.speed i)
    (by rw [speed_cast]; exact D.approximation i)
end PositionalSpeedData
/-- Every finite positional orbit supplies one common rational-speed certificate. -/
noncomputable def positionalSpeedData (G : MultiheadGambler α T Q k) :
    PositionalSpeedData G := by
  classical
  let mu : ℕ := Classical.choose (positionState_cycle G)
  have hex : ∃ period : ℕ,
      0 < period ∧ mu + period ≤ Fintype.card T ∧
      G.positionState (mu + period) = G.positionState mu :=
    Classical.choose_spec (positionState_cycle G)
  let period : ℕ := Classical.choose hex
  have hperiod_pos : 0 < period := (Classical.choose_spec hex).1
  have hbound : mu + period ≤ Fintype.card T :=
    (Classical.choose_spec hex).2.1
  have hcycle : G.positionState (mu + period) = G.positionState mu :=
    (Classical.choose_spec hex).2.2
  have hperiod := positionState_periodic G mu period hcycle
  exact
    { preperiod := mu
      period := period
      period_pos := hperiod_pos
      orbit_bound := hbound
      numerator_le_period := fun i => positionMoves_le_length G i mu period
      approximation :=
        position_bound_of_periodic G mu period hperiod_pos hbound hperiod }
/-- All trailing heads have rational speeds with a single common denominator.
For each head, the numerator is its number of moves in the common period.
The error bound is |T| at every time, and each position rate converges
to the corresponding rational speed. -/
theorem allTrailingHeadsHaveCommonPeriod (G : MultiheadGambler α T Q k) :
    ∃ D : PositionalSpeedData G,
      D.preperiod + D.period ≤ Fintype.card T ∧
      1 ≤ D.period ∧ D.period ≤ Fintype.card T ∧
      (∀ i, G.positionMoves i D.preperiod D.period ≤ D.period) ∧
      ∀ i,
        (∀ n,
          |(G.position n i : ℝ) -
            (n : ℝ) * (D.speed i : ℝ)| ≤ (Fintype.card T : ℝ)) ∧
        Tendsto (fun n : ℕ => (G.position n i : ℝ) / (n : ℝ))
          atTop (𝓝 (D.speed i : ℝ)) := by
  let D := positionalSpeedData G
  refine ⟨D, D.orbit_bound, D.denominatorBounds.1, D.denominatorBounds.2,
    D.numerator_le_period, ?_⟩
  intro i
  exact ⟨by rw [PositionalSpeedData.speed_cast]; exact D.approximation i, D.rate i⟩
/-- Each trailing head stays within |T| of a rational-speed line.
The speed has the form a/b with a ≤ b and 1 ≤ b ≤ |T|. -/
theorem trailingHeadSpeed (G : MultiheadGambler α T Q k) (i : Fin k) :
    ∃ a b : ℕ,
      a ≤ b ∧ 1 ≤ b ∧ b ≤ Fintype.card T ∧
      (∀ n,
        |(G.position n i : ℝ) -
          (n : ℝ) * (((a : ℚ) / (b : ℚ)) : ℝ)| ≤
            (Fintype.card T : ℝ)) ∧
      Tendsto (fun n : ℕ => (G.position n i : ℝ) / (n : ℝ))
        atTop (𝓝 (((a : ℚ) / (b : ℚ)) : ℝ)) := by
  let D := positionalSpeedData G
  refine ⟨G.positionMoves i D.preperiod D.period, D.period,
    D.numerator_le_period i, D.denominatorBounds.1, D.denominatorBounds.2,
    D.approximation i,
    by rw [← PositionalSpeedData.speed_cast]; exact D.rate i⟩
end MultiheadGambler
end Agafonov
