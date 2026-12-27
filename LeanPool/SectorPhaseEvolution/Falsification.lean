/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.Stability

/-!
# Sector phase evolution: falsification

Candidate model only. Claims only what Lean proves.

The thresholds are exact within the model, so each one
is a kill criterion with no fitted parameter to adjust:
a wrong mean never attains the prepared state, variance
never increases inside the variance-non-growth band and
strictly grows on the two-sector split witness outside
it, no sector crosses the critical density at coupling
in `[0, 1]` from critical mean, and no
split state becomes exactly uniform in finite time at
any coupling other than `1`. A measured violation kills
a stated assumption of the dynamics — the mean coupling,
the declared coupling value, or the sector accounting —
not a parameter fit, because there is none.
-/

namespace LeanPool.SectorPhaseEvolution

public section

/-- Auxiliary witness (not a main; two-sector evolution
is PreparedStability's through PreparedBridge): the
two-sector split witness, computed
exactly through the evolution. A split of amplitude `d`
around the critical density keeps mean exactly critical,
evolves to densities `critical ± powR (factor) t * d`,
has variance exactly the squared factor power times
`2 * d * d`, and attains the prepared state if and only
if the factor power vanishes or the split was trivial. -/
theorem split_sector_witness {p : SectorParams}
    (hn : p.sectors = 2) (d : Rat) (t : Nat) :
    mean p (splitState p.critical d) = p.critical ∧
    (evolve p (splitState p.critical d) t).x 0
      = p.critical + powR (factor p) t * d ∧
    (evolve p (splitState p.critical d) t).x 1
      = p.critical - powR (factor p) t * d ∧
    variance p (evolve p (splitState p.critical d) t)
      = (powR (factor p) t * powR (factor p) t)
        * (2 * (d * d)) ∧
    (PreparedOn p (evolve p (splitState p.critical d) t)
      ↔ powR (factor p) t = 0 ∨ d = 0) := by
  have hn0 : 0 < p.sectors := by omega
  refine ⟨mean_split_two hn p.critical d, ?_, ?_, ?_,
    split_prepared_attainment_iff hn d t⟩
  · have hx := (explicit_sector_evolution hn0
      (splitState p.critical d) t 0).1
    rw [mean_split_two hn p.critical d, deviation_apply,
      splitState_zero, mean_split_two hn p.critical d] at hx
    rw [hx]; grind
  · have hx := (explicit_sector_evolution hn0
      (splitState p.critical d) t 1).1
    rw [mean_split_two hn p.critical d, deviation_apply,
      splitState_one, mean_split_two hn p.critical d] at hx
    rw [hx]; grind
  · rw [variance_evolve hn0, variance_split_two hn]

/-- Main result: falsification no-go bundle. Under the
stated hypotheses each of the following is impossible:
prepared attainment from a wrong mean at any step
count; variance increase inside the stability band;
a sector crossing the critical density at coupling in
`[0, 1]` from a critical mean; exact uniform attainment
from a split state at coupling other than `1`; and,
with two sectors, variance non-growth of the split
witness outside the band. Any one observation refutes
the corresponding stated assumption. -/
theorem falsification_no_go {p : SectorParams}
    (hn : 0 < p.sectors) :
    (∀ s : SectorState, mean p s ≠ p.critical →
      ∀ t : Nat, ¬ PreparedOn p (evolve p s t)) ∧
    (0 ≤ p.coupling ∧ p.coupling ≤ 2 →
      ∀ (s : SectorState) (t : Nat),
        variance p (evolve p s t) ≤ variance p s) ∧
    (0 ≤ p.coupling ∧ p.coupling ≤ 1 →
      ∀ (s : SectorState) (t : Nat) (i : Nat),
        mean p s = p.critical → p.critical ≤ s.x i →
        p.critical ≤ (evolve p s t).x i) ∧
    (p.coupling ≠ 1 → ∀ s : SectorState,
      ¬ UniformOn p s → ∀ t : Nat,
        ¬ UniformOn p (evolve p s t)) ∧
    (p.sectors = 2 →
      (p.coupling < 0 ∨ 2 < p.coupling) → ∀ d : Rat,
        d ≠ 0 → variance p (splitState p.critical d)
          < variance p (step p (splitState p.critical d))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hmean t
    exact no_prepared_attainment_of_wrong_mean hn hmean t
  · intro hband s t
    exact variance_evolve_le_of_band hn hband s t
  · intro hband s t i hmean hi
    exact ((phase_sign_and_overshoot hn hmean).1 hband t i).1 hi
  · intro hκ s hsplit t
    exact no_uniform_attainment_of_split hn hsplit hκ t
  · intro hn2 hout d hd
    exact variance_grows_outside_band hn2 hout hd

end

end LeanPool.SectorPhaseEvolution
