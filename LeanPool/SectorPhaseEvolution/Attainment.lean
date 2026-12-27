/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.Evolution

/-!
# Sector phase evolution: attainment

Candidate model only. Claims only what Lean proves.

Attainment is characterised exactly, not approximated.
The evolved state is uniform if and only if the factor
power has annihilated the deviations or the initial
state was already uniform. It is the prepared critical
state if and only if, in addition, the initial mean is
the critical density: the mean is preserved, so a wrong
mean is an absolute obstruction, while a right mean with
unit coupling attains the prepared state in one step
from every initial state. A constant uniform drive,
exhibited explicitly, repairs a wrong mean in any
prescribed positive number of steps. Attainment is not
unique: genuinely different histories attain the same
prepared state.
-/

namespace LeanPool.SectorPhaseEvolution

public section

/-- Main result: uniform attainment characterised
exactly. The evolved state is uniform on the declared
sectors if and only if the factor power is zero — unit
coupling with at least one step — or the initial state
was already uniform. There is no gradual finite-time
arrival at exact uniformity from a split state at any
other coupling. -/
theorem uniform_attainment_iff {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat) :
    UniformOn p (evolve p s t)
      ↔ powR (factor p) t = 0 ∨ UniformOn p s := by
  constructor
  · intro h
    have hv : variance p (evolve p s t) = 0 :=
      (variance_eq_zero_iff _).mpr h
    rw [variance_evolve hn s t] at hv
    rcases mul_eq_zero_iff.mp hv with hpow | hvar
    · exact Or.inl (sq_eq_zero_iff.mp hpow)
    · exact Or.inr ((variance_eq_zero_iff s).mp hvar)
  · intro h i hi
    have hx := (explicit_sector_evolution hn s t i).1
    rw [mean_evolve_preserved hn s t, hx]
    rcases h with hpow | huni
    · rw [hpow]; grind
    · rw [deviation_eq_zero_of_uniformOn huni hi]; grind

/-- Main result: prepared attainment characterised
exactly. The evolved state is the prepared critical
state on the declared sectors if and only if the
initial mean is the critical density and either the
factor power annihilates the deviations or the initial
state was already uniform. The mean condition is not
removable: evolution preserves the mean. -/
theorem prepared_attainment_iff {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat) :
    PreparedOn p (evolve p s t)
      ↔ mean p s = p.critical
        ∧ (powR (factor p) t = 0 ∨ UniformOn p s) := by
  constructor
  · intro h
    have hmean : mean p s = p.critical := by
      have h1 := mean_eq_of_preparedOn hn h
      rw [mean_evolve_preserved hn s t] at h1
      exact h1
    refine ⟨hmean, ?_⟩
    rw [← uniform_attainment_iff hn s t]
    intro i hi
    rw [h i hi, mean_evolve_preserved hn s t, hmean]
  · intro h i hi
    have hx := (explicit_sector_evolution hn s t i).1
    rw [hx, h.1]
    rcases h.2 with hpow | huni
    · rw [hpow]; grind
    · rw [deviation_eq_zero_of_uniformOn huni hi]; grind

theorem prepared_attainment_of_coupling_one
    {p : SectorParams} (hn : 0 < p.sectors)
    (hκ : p.coupling = 1) {s : SectorState}
    (hmean : mean p s = p.critical) {t : Nat} (ht : t ≠ 0) :
    PreparedOn p (evolve p s t) := by
  rw [prepared_attainment_iff hn s t]
  refine ⟨hmean, Or.inl ?_⟩
  rw [powR_eq_zero_iff]
  exact ⟨factor_of_coupling_one hκ, ht⟩

theorem uniform_attainment_of_coupling_one
    {p : SectorParams} (hn : 0 < p.sectors)
    (hκ : p.coupling = 1) (s : SectorState)
    {t : Nat} (ht : t ≠ 0) :
    UniformOn p (evolve p s t) := by
  rw [uniform_attainment_iff hn s t]
  refine Or.inl ?_
  rw [powR_eq_zero_iff]
  exact ⟨factor_of_coupling_one hκ, ht⟩

theorem no_prepared_attainment_of_wrong_mean
    {p : SectorParams} (hn : 0 < p.sectors)
    {s : SectorState} (hmean : mean p s ≠ p.critical)
    (t : Nat) : ¬ PreparedOn p (evolve p s t) := by
  intro h
  exact hmean ((prepared_attainment_iff hn s t).mp h).1

theorem no_uniform_attainment_of_split
    {p : SectorParams} (hn : 0 < p.sectors)
    {s : SectorState} (hsplit : ¬ UniformOn p s)
    (hκ : p.coupling ≠ 1) (t : Nat) :
    ¬ UniformOn p (evolve p s t) := by
  intro h
  rcases (uniform_attainment_iff hn s t).mp h with hpow | huni
  · have hfactor : factor p = 0 := by
      by_cases ht : t = 0
      · subst ht
        rw [powR_zero] at hpow
        grind
      · exact (powR_eq_zero_iff.mp hpow).1
    exact hκ (factor_eq_zero_iff.mp hfactor)
  · exact hsplit huni

/-- Main result: one-step attainment characterised.
Unit coupling attains the prepared state in one step
from every initial state with the critical mean; and
unit coupling is necessary for one-step uniform
attainment from any genuinely split state. The
one-step preparation coupling is therefore unique. -/
theorem one_step_attainment_characterised
    {p : SectorParams} (hn : 0 < p.sectors) :
    (p.coupling = 1 → ∀ s : SectorState,
      mean p s = p.critical →
      PreparedOn p (evolve p s 1)) ∧
    ((∃ s : SectorState, ¬ UniformOn p s ∧
      UniformOn p (evolve p s 1)) → p.coupling = 1) := by
  constructor
  · intro hκ s hmean
    exact prepared_attainment_of_coupling_one hn hκ hmean
      (by omega)
  · rintro ⟨s, hsplit, huni⟩
    rcases (uniform_attainment_iff hn s 1).mp huni
      with hpow | huni0
    · rw [powR_one] at hpow
      exact factor_eq_zero_iff.mp hpow
    · exact absurd huni0 hsplit

theorem prepared_attainment_persists {p : SectorParams}
    (hn : 0 < p.sectors) {s : SectorState} {t : Nat}
    (h : PreparedOn p (evolve p s t)) (k : Nat) :
    PreparedOn p (evolve p s (t + k)) := by
  have hmean := ((prepared_attainment_iff hn s t).mp h).1
  have hdisj := ((prepared_attainment_iff hn s t).mp h).2
  rw [prepared_attainment_iff hn s (t + k)]
  refine ⟨hmean, ?_⟩
  rcases hdisj with hpow | huni
  · refine Or.inl ?_
    rw [powR_add, hpow]; grind
  · exact Or.inr huni

theorem uniform_attainment_persists {p : SectorParams}
    (hn : 0 < p.sectors) {s : SectorState} {t : Nat}
    (h : UniformOn p (evolve p s t)) (k : Nat) :
    UniformOn p (evolve p s (t + k)) := by
  rcases (uniform_attainment_iff hn s t).mp h
    with hpow | huni
  · rw [uniform_attainment_iff hn s (t + k)]
    refine Or.inl ?_
    rw [powR_add, hpow]; grind
  · rw [uniform_attainment_iff hn s (t + k)]
    exact Or.inr huni

/-- Main result: driven attainment by explicit
construction. For any prescribed positive number of
steps, the constant uniform deposit
`g = (critical - mean) / t` drives the mean exactly to
the critical density, the variance evolves by the same
exact factor square as undriven, and at unit coupling
the driven state is exactly the prepared state. The
drive repairs the mean obstruction that undriven
evolution cannot. -/
theorem driven_prepared_attainment {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) {t : Nat}
    (ht : (t : Rat) ≠ 0) :
    ∃ g : Rat, g = (p.critical - mean p s) / (t : Rat) ∧
      mean p (evolveDriven p g s t) = p.critical ∧
      variance p (evolveDriven p g s t)
        = (powR (factor p) t * powR (factor p) t)
          * variance p s ∧
      (p.coupling = 1 →
        PreparedOn p (evolveDriven p g s t)) := by
  refine ⟨(p.critical - mean p s) / (t : Rat), rfl, ?_,
    variance_evolveDriven hn _ s t, ?_⟩
  · rw [mean_evolveDriven hn]
    grind
  · intro hκ i _
    have ht0 : t ≠ 0 := by
      intro htz
      apply ht
      rw [htz]
      grind
    rw [explicit_driven_evolution hn]
    have hpow : powR (factor p) t = 0 := by
      rw [powR_eq_zero_iff]
      exact ⟨factor_of_coupling_one hκ, ht0⟩
    rw [hpow]
    grind

theorem driven_mean_attainment_iff {p : SectorParams}
    (hn : 0 < p.sectors) (g : Rat) (s : SectorState)
    {t : Nat} (ht : (t : Rat) ≠ 0) :
    mean p (evolveDriven p g s t) = p.critical
      ↔ g = (p.critical - mean p s) / (t : Rat) := by
  rw [mean_evolveDriven hn]
  constructor
  · intro h
    grind
  · intro h
    rw [h]
    grind

theorem driven_prepared_iff {p : SectorParams}
    (hn : 0 < p.sectors) (g : Rat) (s : SectorState)
    (t : Nat) :
    PreparedOn p (evolveDriven p g s t)
      ↔ mean p s + (t : Rat) * g = p.critical
        ∧ (powR (factor p) t = 0 ∨ UniformOn p s) := by
  constructor
  · intro h
    have hmean : mean p s + (t : Rat) * g = p.critical := by
      have h1 := mean_eq_of_preparedOn hn h
      rw [mean_evolveDriven hn] at h1
      exact h1
    refine ⟨hmean, ?_⟩
    by_cases hpow : powR (factor p) t = 0
    · exact Or.inl hpow
    · refine Or.inr ?_
      rw [← variance_eq_zero_iff]
      have hv : variance p (evolveDriven p g s t) = 0 := by
        rw [variance_eq_zero_iff]
        intro i hi
        rw [h i hi, mean_evolveDriven hn, hmean]
      rw [variance_evolveDriven hn] at hv
      rcases mul_eq_zero_iff.mp hv with hsq | hvar
      · exact absurd (sq_eq_zero_iff.mp hsq) hpow
      · exact hvar
  · intro h i hi
    rw [explicit_driven_evolution hn, h.1]
    rcases h.2 with hpow | huni
    · rw [hpow]; grind
    · rw [deviation_eq_zero_of_uniformOn huni hi]; grind

/-- Main result: attainment is not unique. At unit
coupling with two sectors, the prepared state itself
and a genuinely split state around the critical density
both evolve to the prepared state in one step, while
their initial sector densities and variances differ.
Knowing the attained state does not identify the
history that attained it. -/
theorem attainment_nonunique {p : SectorParams}
    (hn : p.sectors = 2) (hκ : p.coupling = 1)
    {d : Rat} (hd : d ≠ 0) :
    PreparedOn p (evolve p (preparedState p) 1) ∧
    PreparedOn p (evolve p (splitState p.critical d) 1) ∧
    (splitState p.critical d).x 0
      ≠ (preparedState p).x 0 ∧
    variance p (splitState p.critical d)
      ≠ variance p (preparedState p) := by
  have hn0 : 0 < p.sectors := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact prepared_attainment_of_coupling_one hn0 hκ
      (mean_prepared hn0) (by omega)
  · exact prepared_attainment_of_coupling_one hn0 hκ
      (mean_split_two hn p.critical d) (by omega)
  · rw [splitState_zero]
    show p.critical + d ≠ p.critical
    grind
  · rw [variance_split_two hn, variance_prepared hn0]
    have hpos := sq_pos_of_ne hd
    grind

theorem split_prepared_attainment_iff {p : SectorParams}
    (hn : p.sectors = 2) (d : Rat) (t : Nat) :
    PreparedOn p (evolve p (splitState p.critical d) t)
      ↔ powR (factor p) t = 0 ∨ d = 0 := by
  have hn0 : 0 < p.sectors := by omega
  rw [prepared_attainment_iff hn0,
    mean_split_two hn p.critical d]
  constructor
  · intro h
    rcases h.2 with hpow | huni
    · exact Or.inl hpow
    · refine Or.inr ?_
      by_cases hd : d = 0
      · exact hd
      · exact absurd huni
          (not_uniformOn_split_two hn hd)
  · intro h
    refine ⟨rfl, ?_⟩
    rcases h with hpow | hd
    · exact Or.inl hpow
    · refine Or.inr ?_
      intro i hi
      rw [mean_split_two hn p.critical d]
      by_cases h0 : i = 0
      · subst h0
        rw [splitState_zero, hd]; grind
      · by_cases h1 : i = 1
        · subst h1
          rw [splitState_one, hd]; grind
        · rw [splitState_other h0 h1]

end

end LeanPool.SectorPhaseEvolution
