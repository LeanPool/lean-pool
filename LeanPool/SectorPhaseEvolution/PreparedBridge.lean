/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Dynamics
public import LeanPool.SectorPhaseEvolution.Evolution
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# PreparedStability and the finite split witness

At two sectors, the finite-family step and all its iterates agree with
PreparedStability's relaxation. The split witness keeps the same mean
and squared-deviation sum at any larger count when the extra sectors
are placed at the centre.
-/

namespace LeanPool.SectorPhaseEvolution

public section

/-- The sector relaxation power agrees with PreparedStability's `geomPow`. -/
theorem powR_eq_geomPow (a : Rat) (t : Nat) :
    powR a t = PreparedStability.geomPow a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [powR_succ, PreparedStability.geomPow_succ, ih]

/-- For two sectors the mean is the midpoint preserved by PreparedStability. -/
theorem two_sector_mean {p : SectorParams}
    (hn : p.sectors = 2) (s : SectorState) :
    mean p s = (s.x 0 + s.x 1) / 2 := by
  have hsum : sumTo s.x 2 = s.x 0 + s.x 1 := by
    rw [sumTo_succ, sumTo_succ]
    simp [sumTo]
  unfold mean total
  rw [hn, hsum]
  grind

/-- The finite-family step agrees with PreparedStability's `relaxStep` at two sectors. -/
theorem two_sector_step_eq_prepared_relaxStep
    {p : SectorParams} (hn : p.sectors = 2)
    (s : SectorState) :
    ((step p s).x 0, (step p s).x 1)
      = PreparedStability.relaxStep p.coupling
          (s.x 0) (s.x 1) := by
  have hm := two_sector_mean hn s
  apply Prod.ext <;>
    simp [step_apply, hm, PreparedStability.relaxStep] <;>
    grind

/-- The finite-family iterates agree with PreparedStability's `relaxIter` at two sectors. -/
theorem two_sector_evolve_eq_prepared_relaxIter
    {p : SectorParams} (hn : p.sectors = 2)
    (s : SectorState) (t : Nat) :
    ((evolve p s t).x 0, (evolve p s t).x 1)
      = PreparedStability.relaxIter p.coupling t
          (s.x 0, s.x 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [evolve_succ,
        two_sector_step_eq_prepared_relaxStep hn
          (evolve p s t),
        PreparedStability.relaxIter_succ, ← ih]

/-- The two coordinates are the midpoint plus or minus the scaled initial half-difference. -/
theorem two_sector_evolve_explicit_from_prepared
    {p : SectorParams} (hn : p.sectors = 2)
    (s : SectorState) (t : Nat) :
    (evolve p s t).x 0
        = (s.x 0 + s.x 1) / 2
          + PreparedStability.geomPow (1 - p.coupling) t
            * ((s.x 0 - s.x 1) / 2)
      ∧ (evolve p s t).x 1
        = (s.x 0 + s.x 1) / 2
          - PreparedStability.geomPow (1 - p.coupling) t
            * ((s.x 0 - s.x 1) / 2) := by
  have h := two_sector_evolve_eq_prepared_relaxIter hn s t
  constructor
  · have h0 := congrArg Prod.fst h
    simp only [] at h0
    rw [h0]
    exact PreparedStability.relaxIter_fst
      p.coupling (s.x 0) (s.x 1) t
  · have h1 := congrArg Prod.snd h
    simp only [] at h1
    rw [h1]
    exact PreparedStability.relaxIter_snd
      p.coupling (s.x 0) (s.x 1) t

/-- The two-sector step projected to the shared relaxation. -/
theorem step_two_eq_relaxStep {p : SectorParams} (hn : p.sectors = 2) (s : SectorState) :
    ((step p s).x 0, (step p s).x 1) =
      PreparedStability.relaxStep p.coupling (s.x 0) (s.x 1) :=
  two_sector_step_eq_prepared_relaxStep hn s

/-- The two-sector iterates projected to the shared relaxation. -/
theorem evolve_two_eq_relaxIter {p : SectorParams} (hn : p.sectors = 2)
    (s : SectorState) (t : Nat) :
    ((evolve p s t).x 0, (evolve p s t).x 1) =
      PreparedStability.relaxIter p.coupling t (s.x 0, s.x 1) :=
  two_sector_evolve_eq_prepared_relaxIter hn s t

private theorem sumTo_split (c d : Rat) (n : Nat) :
    sumTo (splitState c d).x (n + 2) = ((n + 2 : Nat) : Rat) * c := by
  induction n with
  | zero =>
      rw [sumTo_succ, sumTo_succ, splitState_zero, splitState_one]
      change (0 : Rat) + (c + d) + (c - d) = 2 * c
      ring
  | succ n ih =>
      have hstep : n + 1 + 2 = n + 2 + 1 := by omega
      simp only [hstep]
      rw [sumTo_succ, ih, splitState_other (by omega) (by omega)]
      push_cast
      ring

/-- Extra sectors at the centre preserve the mean of the split witness. -/
theorem mean_split_of_two_le {p : SectorParams} (hn : 2 ≤ p.sectors) (c d : Rat) :
    mean p (splitState c d) = c := by
  have htotal : total p (splitState c d) = (p.sectors : Rat) * c := by
    unfold total
    conv =>
      lhs
      rw [show p.sectors = (p.sectors - 2) + 2 by omega, sumTo_split]
    rw [show p.sectors - 2 + 2 = p.sectors by omega]
  rw [mean, htotal]
  exact (div_eq_iff (sectors_cast_ne_zero (by omega))).mpr (mul_comm ..)

private theorem sumTo_split_squares (c d : Rat) (n : Nat) :
    sumTo (fun i => ((splitState c d).x i - c) ^ 2) (n + 2) = 2 * d ^ 2 := by
  induction n with
  | zero =>
      rw [sumTo_succ, sumTo_succ, splitState_zero, splitState_one]
      change (0 : Rat) + (c + d - c) ^ 2 + (c - d - c) ^ 2 = 2 * d ^ 2
      ring
  | succ n ih =>
      have hstep : n + 1 + 2 = n + 2 + 1 := by omega
      simp only [hstep]
      rw [sumTo_succ, ih, splitState_other (by omega) (by omega)]
      ring

/-- The split witness has the same squared-deviation sum at every count at least two. -/
theorem variance_split_of_two_le {p : SectorParams} (hn : 2 ≤ p.sectors) (c d : Rat) :
    variance p (splitState c d) = 2 * (d * d) := by
  unfold variance deviation
  rw [mean_split_of_two_le hn c d, show p.sectors = p.sectors - 2 + 2 by omega]
  simpa only [pow_two] using sumTo_split_squares c d (p.sectors - 2)

end

end LeanPool.SectorPhaseEvolution
