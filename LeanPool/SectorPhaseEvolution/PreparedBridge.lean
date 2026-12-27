/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Dynamics
public import LeanPool.SectorPhaseEvolution.Evolution

/-!
# Relation to PreparedStability

At two sectors, the finite-family step and all its iterates agree with
PreparedStability's relaxation.
-/

namespace LeanPool.SectorPhaseEvolution

public section

/-- The sector relaxation power agrees with PreparedStability's `geomPow`. -/
theorem powR_eq_geomPow (a : Rat) (t : Nat) :
    powR a t = PreparedStability.geomPow a t := by
  induction t with
  | zero => rw [powR_zero, PreparedStability.geomPow_zero]
  | succ t ih =>
      rw [powR_succ, PreparedStability.geomPow_succ, ih]

/-- For two sectors the mean is the midpoint preserved by PreparedStability. -/
theorem two_sector_mean {p : SectorParams}
    (hn : p.sectors = 2) (s : SectorState) :
    mean p s = (s.x 0 + s.x 1) / 2 := by
  have hsum : sumTo s.x 2 = s.x 0 + s.x 1 := by
    rw [sumTo_succ, sumTo_succ]
    rw [show sumTo s.x 0 = 0 by rfl, Rat.zero_add]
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

end

end LeanPool.SectorPhaseEvolution
