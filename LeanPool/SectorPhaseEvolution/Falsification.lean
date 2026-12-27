/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.FiniteFamily

/-!
# Exact exclusion conditions for the specified model

A wrong initial mean obstructs undriven preparation. Variance never grows
inside the coupling band and grows on the nontrivial two-sector split
outside it. From critical initial mean, coupling in `[0, 1]` preserves the
initial side of critical density. An initially nonuniform state cannot
become uniform in finitely many steps at coupling other than `1`.
-/

namespace LeanPool.SectorPhaseEvolution

public section

private theorem geomPow_eq_powR (a : Rat) (t : Nat) :
    PreparedStability.geomPow a t = powR a t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [PreparedStability.geomPow_succ, powR_succ, ih]

/-- Main result: the two-sector split witness, computed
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
  have hpair := evolve_two_eq_relaxIter hn (splitState p.critical d) t
  rw [splitState_zero, splitState_one] at hpair
  have hmean : (p.critical + d + (p.critical - d)) / 2 = p.critical := by grind
  have hsplit : (p.critical + d - (p.critical - d)) / 2 = d := by grind
  have hpower : PreparedStability.geomPow (1 - p.coupling) t = powR (factor p) t :=
    geomPow_eq_powR _ _
  refine ⟨mean_split_of_two_le (by omega) p.critical d, ?_, ?_, ?_,
    split_prepared_attainment_iff hn d t⟩
  · simpa only [PreparedStability.relaxIter_fst, hmean, hsplit, hpower] using
      congrArg Prod.fst hpair
  · simpa only [PreparedStability.relaxIter_snd, hmean, hsplit, hpower] using
      congrArg Prod.snd hpair
  · rw [variance_evolve hn0, variance_split_of_two_le (by omega)]

theorem variance_halving_threshold_iff {p : SectorParams}
    (hn : p.sectors = 2) :
    (∀ s : SectorState,
      variance p (step p s) ≤ variance p s / 2)
      ↔ factor p * factor p ≤ 1 / 2 := by
  have hn0 : 0 < p.sectors := by omega
  constructor
  · intro h
    have hwit := h (splitState p.critical 1)
    rw [variance_step hn0, variance_split_two hn] at hwit
    grind
  · intro hsq s
    rw [variance_step hn0 s]
    have hnn := variance_nonneg p s
    have hprod := mul_le_mul_of_nonneg_left hsq hnn
    grind

theorem deviation_threshold_iff {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat)
    (i : Nat) (eps : Rat) :
    absRat (deviation p (evolve p s t) i) ≤ eps
      ↔ powR (absRat (factor p)) t
          * absRat (deviation p s i) ≤ eps := by
  rw [absRat_deviation_evolve hn s t i]

theorem variance_threshold_iff {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat)
    (eps : Rat) :
    variance p (evolve p s t) ≤ eps
      ↔ (powR (factor p) t * powR (factor p) t)
          * variance p s ≤ eps := by
  rw [variance_evolve hn s t]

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

theorem concrete_split_witness :
    let p : SectorParams := ⟨2, 1 / 2, 10⟩
    mean p (splitState 10 3) = 10 ∧
    (evolve p (splitState 10 3) 1).x 0 = 23 / 2 ∧
    (evolve p (splitState 10 3) 1).x 1 = 17 / 2 ∧
    variance p (splitState 10 3) = 18 ∧
    variance p (evolve p (splitState 10 3) 1) = 9 / 2 ∧
    variance p (evolve p (splitState 10 3) 2) = 9 / 8 ∧
    ¬ PreparedOn p (evolve p (splitState 10 3) 2) := by
  intro p
  have hn : p.sectors = 2 := rfl
  have hfactor : factor p = 1 / 2 := by
    unfold factor
    show 1 - (1 / 2 : Rat) = 1 / 2
    grind
  have hwit1 := split_sector_witness hn (d := 3) (t := 1)
  have hwit2 := split_sector_witness hn (d := 3) (t := 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hwit1.1
  · rw [hwit1.2.1, hfactor, powR_one]; grind
  · rw [hwit1.2.2.1, hfactor, powR_one]; grind
  · rw [variance_split_two hn]; grind
  · rw [hwit1.2.2.2.1, hfactor, powR_one]; grind
  · rw [hwit2.2.2.2.1, hfactor]
    show (powR (1 / 2 : Rat) 2 * powR (1 / 2 : Rat) 2)
        * (2 * (3 * 3)) = 9 / 8
    rw [powR_succ, powR_succ, powR_zero]
    grind
  · rw [hwit2.2.2.2.2, hfactor]
    intro h
    rcases h with h | h
    · rw [powR_eq_zero_iff] at h
      grind
    · grind

/-- Main result: capstone. For a state at the critical
mean inside the stability band, the evolution preserves
the mean, is given explicitly sector by sector, rescales
the variance by the exact squared factor power and
never increases it, keeps every sector on its initial
side of the critical density when the coupling is also
at most `1`, attains the prepared state exactly under
the stated characterisation, and leaves the prepared
state itself fixed. Candidate model only: the sector
count, coupling, and critical density are declared
inputs, and no physical observation is claimed. -/
theorem capstone_sector_phase_evolution {p : SectorParams}
    (hn : 0 < p.sectors)
    (hband : 0 ≤ p.coupling ∧ p.coupling ≤ 2)
    {s : SectorState} (hmean : mean p s = p.critical)
    (t : Nat) :
    mean p (evolve p s t) = p.critical ∧
    (∀ i : Nat, (evolve p s t).x i
      = p.critical + powR (factor p) t * deviation p s i) ∧
    variance p (evolve p s t)
      = (powR (factor p) t * powR (factor p) t)
        * variance p s ∧
    variance p (evolve p s t) ≤ variance p s ∧
    (p.coupling ≤ 1 → ∀ i : Nat,
      (p.critical ≤ s.x i →
        p.critical ≤ (evolve p s t).x i) ∧
      (s.x i ≤ p.critical →
        (evolve p s t).x i ≤ p.critical)) ∧
    (PreparedOn p (evolve p s t)
      ↔ powR (factor p) t = 0 ∨ UniformOn p s) ∧
    PreparedOn p (evolve p (preparedState p) t) := by
  refine ⟨?_, ?_, variance_evolve hn s t,
    variance_evolve_le_of_band hn hband s t, ?_, ?_,
    (prepared_state_stable hn hband).1 t⟩
  · rw [mean_evolve_preserved hn s t, hmean]
  · intro i
    have hx := (explicit_sector_evolution hn s t i).1
    rw [hmean] at hx
    exact hx
  · intro hκ i
    exact (phase_sign_and_overshoot hn hmean).1
      ⟨hband.1, hκ⟩ t i
  · rw [prepared_attainment_iff hn s t, hmean]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨rfl, h⟩

end

end LeanPool.SectorPhaseEvolution
