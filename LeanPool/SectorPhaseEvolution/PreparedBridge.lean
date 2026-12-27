/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Dynamics
public import LeanPool.SectorPhaseEvolution.Evolution

/-!
# Consolidation with PreparedStability

PreparedStability (PR #1590) already defines the two-sector
mean-coupling update as `relaxStep` / `relaxIter` and proves
mean preservation, deviation scaling by `(1 - coupling)^n`,
variance (squared-difference) non-growth in the band
`[0, 2]`, unit-coupling equalization, and fixed uniform
states there. Those two-sector claims are NOT re-proved or
re-advertised here.

This module is the explicit bridge: at two sectors the
finite-family `step` / `evolve` of this project is exactly
PreparedStability's `relaxStep` / `relaxIter`, and `powR`
is its `geomPow`. What this project adds beyond that and
beyond the standard averaging projection (mean component
fixed, zero-mean component scaled by `1 - coupling`) is
the finite-family layer: attainment characterisations for
an arbitrary declared sector count, the driven
critical-mean / prepared distinction, finite-family
variance non-growth, phase-sign regimes at critical mean,
and the falsification bundle. The sharp-band necessity
direction still specialises to two sectors, and says so
in its statement.
-/

namespace LeanPool.SectorPhaseEvolution

public section

/-- `powR` is PreparedStability's `geomPow`: the same
recursive power, identified once instead of redeveloped. -/
theorem powR_eq_geomPow (a : Rat) (t : Nat) :
    powR a t = PreparedStability.geomPow a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [powR_succ, PreparedStability.geomPow_succ, ih]

/-- At two sectors the sector mean is the midpoint, the
mean PreparedStability's two-site update preserves. -/
theorem two_sector_mean {p : SectorParams}
    (hn : p.sectors = 2) (s : SectorState) :
    mean p s = (s.x 0 + s.x 1) / 2 := by
  have hsum : sumTo s.x 2 = s.x 0 + s.x 1 := by
    rw [sumTo_succ, sumTo_succ]
    simp [sumTo]
    grind
  unfold mean total
  rw [hn, hsum]
  grind

/-- Consolidation bridge, one step: at two sectors the
finite-family step is exactly PreparedStability's
`relaxStep`. The shared update is reused, not duplicated. -/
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

/-- Main result (consolidation bridge): at two sectors the
iterated finite-family evolution is exactly
PreparedStability's `relaxIter`. Every two-sector claim of
PreparedStability -- mean preservation, `(1 - coupling)^n`
deviation scaling, band non-growth, unit equalization,
fixed uniform states -- therefore applies to this
project's two-sector case by reference, and none of it is
re-proved or re-advertised as a main here. -/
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

/-- Two-sector coordinates read off PreparedStability's
`relaxIter_fst` / `relaxIter_snd` through the bridge:
midpoint plus/minus `geomPow (1 - coupling) t` times the
initial half-difference. Cited, not re-derived. -/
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
