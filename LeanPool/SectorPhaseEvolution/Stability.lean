/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.Attainment

/-!
# Sector phase evolution: variance non-growth band

Candidate model only. Claims only what Lean proves.

The band `[0, 2]` is variance non-growth for the stated
dynamics, nothing stronger. Finite-family sufficiency:
at any declared sector count, variance after any number
of steps is no larger than initially inside the band.
Sharpness necessity is a two-sector statement (hypothesis
in the statement), witnessed by the split state; the
two-sector update itself is PreparedStability's, reused
through PreparedBridge. Phase-sign regimes assume the
initial mean equals the critical density: inside
`[0, 1]` no sector crosses critical at any step count,
while overshoot above `1` and amplification below `0`
are one step from strictly above critical.
-/

namespace LeanPool.SectorPhaseEvolution

public section

theorem factor_sq_le_one_iff {p : SectorParams} :
    factor p * factor p ≤ 1
      ↔ 0 ≤ p.coupling ∧ p.coupling ≤ 2 := by
  rw [sq_le_one_iff]
  unfold factor
  constructor <;> intro h <;> constructor <;> grind

theorem factor_sq_lt_one_iff {p : SectorParams} :
    factor p * factor p < 1
      ↔ 0 < p.coupling ∧ p.coupling < 2 := by
  rw [sq_lt_one_iff]
  unfold factor
  constructor <;> intro h <;> constructor <;> grind

theorem one_lt_factor_sq_iff {p : SectorParams} :
    1 < factor p * factor p
      ↔ p.coupling < 0 ∨ 2 < p.coupling := by
  rw [one_lt_sq_iff]
  unfold factor
  constructor <;> intro h
  · rcases h with h | h
    · exact Or.inr (by grind)
    · exact Or.inl (by grind)
  · rcases h with h | h
    · exact Or.inr (by grind)
    · exact Or.inl (by grind)

theorem variance_step_le_of_band {p : SectorParams}
    (hn : 0 < p.sectors)
    (hband : 0 ≤ p.coupling ∧ p.coupling ≤ 2)
    (s : SectorState) :
    variance p (step p s) ≤ variance p s := by
  rw [variance_step hn s]
  have hsq : factor p * factor p ≤ 1 :=
    factor_sq_le_one_iff.mpr hband
  have hnn := variance_nonneg p s
  have hprod := mul_le_mul_of_nonneg_left hsq hnn
  grind

/-- Main result: finite-family variance non-growth.
For an arbitrary declared sector count (not only the two
sectors of PreparedStability), coupling in `[0, 2]`
makes the unnormalized sector variance after any number
of steps no larger than initially. This is variance
non-growth for the stated dynamics, not a claim of
physical stability. -/
theorem variance_evolve_le_of_band {p : SectorParams}
    (hn : 0 < p.sectors)
    (hband : 0 ≤ p.coupling ∧ p.coupling ≤ 2)
    (s : SectorState) (t : Nat) :
    variance p (evolve p s t) ≤ variance p s := by
  rw [variance_evolve hn s t]
  have hsq : powR (factor p) t * powR (factor p) t ≤ 1 :=
    powR_sq_le_one (factor_sq_le_one_iff.mpr hband) t
  have hnn := variance_nonneg p s
  have hprod := mul_le_mul_of_nonneg_left hsq hnn
  grind

theorem variance_evolve_succ_le_of_band {p : SectorParams}
    (hn : 0 < p.sectors)
    (hband : 0 ≤ p.coupling ∧ p.coupling ≤ 2)
    (s : SectorState) (t : Nat) :
    variance p (evolve p s (t + 1))
      ≤ variance p (evolve p s t) := by
  rw [evolve_succ]
  exact variance_step_le_of_band hn hband _

theorem absRat_deviation_evolve_le_of_band
    {p : SectorParams} (hn : 0 < p.sectors)
    (hband : 0 ≤ p.coupling ∧ p.coupling ≤ 2)
    (s : SectorState) (t : Nat) (i : Nat) :
    absRat (deviation p (evolve p s t) i)
      ≤ absRat (deviation p s i) := by
  rw [absRat_deviation_evolve hn s t i]
  have habs : absRat (factor p) ≤ 1 := by
    have hsq : factor p * factor p ≤ 1 :=
      factor_sq_le_one_iff.mpr hband
    have hb := sq_le_one_iff.mp hsq
    rw [absRat_le_iff (by grind : (0 : Rat) ≤ 1)]
    constructor <;> grind
  have hpow : powR (absRat (factor p)) t ≤ 1 :=
    powR_le_one (absRat_nonneg _) habs t
  have hnn := absRat_nonneg (deviation p s i)
  have hprod := mul_le_mul_of_nonneg_left hpow hnn
  grind

/-- Auxiliary bundle (not a main; fixed uniform states
and band non-growth at two sectors are PreparedStability's,
see PreparedBridge): prepared stability. Inside the coupling
band `[0, 2]` the prepared state evolves to itself at
every step count, and every perturbation with the
critical mean has variance no larger after any number of
steps than before, nonincreasing step by step, with
every sector deviation no larger in absolute value than
initially. The variance is an exact Lyapunov quantity
for the prepared phase, not an estimated one. -/
theorem prepared_state_stable {p : SectorParams}
    (hn : 0 < p.sectors)
    (hband : 0 ≤ p.coupling ∧ p.coupling ≤ 2) :
    (∀ t : Nat, PreparedOn p (evolve p (preparedState p) t)) ∧
    (∀ (s : SectorState) (t : Nat),
      mean p s = p.critical →
      variance p (evolve p s t) ≤ variance p s ∧
      variance p (evolve p s (t + 1))
        ≤ variance p (evolve p s t)) ∧
    (∀ (s : SectorState) (t : Nat) (i : Nat),
      absRat (deviation p (evolve p s t) i)
        ≤ absRat (deviation p s i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t i _
    exact evolve_prepared hn t i
  · intro s t _
    exact ⟨variance_evolve_le_of_band hn hband s t,
      variance_evolve_succ_le_of_band hn hband s t⟩
  · intro s t i
    exact absRat_deviation_evolve_le_of_band hn hband s t i

/-- Main result: variance non-growth band, sharp.
Necessity is a TWO-SECTOR statement and the hypothesis
`p.sectors = 2` is in the statement: with two sectors,
variance never increases in one step, for every state,
if and only if the coupling lies in `[0, 2]` (variance
non-growth for the stated dynamics, nothing stronger).
Sufficiency at arbitrary finite sector count is
`variance_evolve_le_of_band`. Necessity is witnessed by
the explicit split
state around the critical density, whose variance is
exactly `2` and whose stepped variance is exactly twice
the squared factor. -/
theorem stability_band_iff {p : SectorParams}
    (hn : p.sectors = 2) :
    (∀ s : SectorState,
      variance p (step p s) ≤ variance p s)
      ↔ 0 ≤ p.coupling ∧ p.coupling ≤ 2 := by
  have hn0 : 0 < p.sectors := by omega
  constructor
  · intro h
    have hwit := h (splitState p.critical 1)
    rw [variance_step hn0, variance_split_two hn] at hwit
    have hsq : factor p * factor p ≤ 1 := by grind
    exact factor_sq_le_one_iff.mp hsq
  · intro hband s
    exact variance_step_le_of_band hn0 hband s

theorem variance_grows_outside_band {p : SectorParams}
    (hn : p.sectors = 2)
    (hout : p.coupling < 0 ∨ 2 < p.coupling) {d : Rat}
    (hd : d ≠ 0) :
    variance p (splitState p.critical d)
      < variance p (step p (splitState p.critical d)) := by
  have hn0 : 0 < p.sectors := by omega
  rw [variance_step hn0, variance_split_two hn]
  have hsq : 1 < factor p * factor p :=
    one_lt_factor_sq_iff.mpr hout
  have hpos : (0 : Rat) < 2 * (d * d) := by
    have := sq_pos_of_ne hd
    grind
  have hprod := mul_lt_mul_of_pos_left hsq hpos
  grind

/-- Auxiliary (not a main; two-sector contraction is
PreparedStability's): strict contraction in the interior of
the band. At every coupling strictly between `0` and
`2`, every genuinely split state has strictly smaller
variance after one step and after any positive number
of steps. Exact uniformity is approached in variance
but, by the attainment characterisation, is not reached
in finite time except at unit coupling. -/
theorem strict_contraction_interior {p : SectorParams}
    (hn : 0 < p.sectors)
    (hint : 0 < p.coupling ∧ p.coupling < 2)
    {s : SectorState} (hsplit : ¬ UniformOn p s)
    {t : Nat} (ht : t ≠ 0) :
    variance p (step p s) < variance p s ∧
    variance p (evolve p s t) < variance p s := by
  have hvpos : 0 < variance p s :=
    (variance_pos_iff s).mpr hsplit
  have hsq : factor p * factor p < 1 :=
    factor_sq_lt_one_iff.mpr hint
  constructor
  · rw [variance_step hn s]
    have hprod := mul_lt_mul_of_pos_left hsq hvpos
    grind
  · rw [variance_evolve hn s t]
    have hpow : powR (factor p) t * powR (factor p) t < 1 :=
      powR_sq_lt_one hsq ht
    have hprod := mul_lt_mul_of_pos_left hpow hvpos
    grind

theorem deviation_sign_evolve_of_factor_nonneg
    {p : SectorParams} (hn : 0 < p.sectors)
    (hfactor : 0 ≤ factor p) (s : SectorState)
    (t : Nat) (i : Nat) :
    (0 ≤ deviation p s i →
      0 ≤ deviation p (evolve p s t) i) ∧
    (deviation p s i ≤ 0 →
      deviation p (evolve p s t) i ≤ 0) := by
  rw [deviation_evolve hn s t i]
  have hpow : 0 ≤ powR (factor p) t :=
    powR_nonneg hfactor t
  constructor
  · intro h
    exact Rat.mul_nonneg hpow h
  · intro h
    have hprod : (0 : Rat)
        ≤ powR (factor p) t * (-deviation p s i) :=
      Rat.mul_nonneg hpow (by grind)
    grind

/-- Main result: phase sign and overshoot, hypotheses
visible: the initial mean equals the critical density
(`hmean`). Then coupling in `[0, 1]` never moves a
sector across the critical density at any step count.
The overshoot and amplification clauses are ONE STEP
from strictly above critical: coupling above `1`
overshoots such a sector to strictly below critical in
one step, and negative coupling amplifies it strictly
further above in one step. -/
theorem phase_sign_and_overshoot {p : SectorParams}
    (hn : 0 < p.sectors) {s : SectorState}
    (hmean : mean p s = p.critical) :
    (0 ≤ p.coupling ∧ p.coupling ≤ 1 →
      ∀ (t : Nat) (i : Nat),
        (p.critical ≤ s.x i →
          p.critical ≤ (evolve p s t).x i) ∧
        (s.x i ≤ p.critical →
          (evolve p s t).x i ≤ p.critical)) ∧
    (1 < p.coupling → ∀ i : Nat,
      p.critical < s.x i → (step p s).x i < p.critical) ∧
    (p.coupling < 0 → ∀ i : Nat,
      p.critical < s.x i → s.x i < (step p s).x i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hband t i
    have hfactor : 0 ≤ factor p := by
      unfold factor; grind
    have hsign := deviation_sign_evolve_of_factor_nonneg
      hn hfactor s t i
    have hx := (explicit_sector_evolution hn s t i).1
    rw [hmean] at hx
    constructor
    · intro hi
      have hdev : 0 ≤ deviation p s i := by
        rw [deviation_apply, hmean]; grind
      have hdev' := hsign.1 hdev
      rw [deviation_apply, mean_evolve_preserved hn s t,
        hmean] at hdev'
      grind
    · intro hi
      have hdev : deviation p s i ≤ 0 := by
        rw [deviation_apply, hmean]; grind
      have hdev' := hsign.2 hdev
      rw [deviation_apply, mean_evolve_preserved hn s t,
        hmean] at hdev'
      grind
  · intro hκ i hi
    rw [step_eq_mean_add_factor, hmean, deviation_apply,
      hmean]
    have hfactor : factor p < 0 := by
      unfold factor; grind
    have hprod : factor p * (s.x i - p.critical) < 0 := by
      have := Rat.mul_pos (show (0 : Rat) < -factor p by grind)
        (show (0 : Rat) < s.x i - p.critical by grind)
      grind
    grind
  · intro hκ i hi
    rw [step_apply, hmean]
    have hprod : (0 : Rat)
        < (-p.coupling) * (s.x i - p.critical) :=
      Rat.mul_pos (by grind) (by grind)
    grind

end

end LeanPool.SectorPhaseEvolution
