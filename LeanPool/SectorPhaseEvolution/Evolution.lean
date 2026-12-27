/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.Basic

/-!
# Sector phase evolution: iterated evolution

Candidate model only. Claims only what Lean proves.

The specified step moves every sector the declared
coupling fraction of its distance toward the common
mean. The auxiliary formulas here (mean preservation,
explicit evolved densities, exact variance rescaling)
are the standard averaging projection -- mean component
fixed, zero-mean component scaled by `1 - coupling` --
whose two-sector form is PreparedStability's; they are
infrastructure for the finite-family mains, not mains
themselves. See PreparedBridge for the consolidation.
-/

namespace LeanPool.SectorPhaseEvolution

public section

/-! ## One step -/

theorem step_apply (p : SectorParams) (s : SectorState)
    (i : Nat) :
    (step p s).x i
      = s.x i + p.coupling * (mean p s - s.x i) := rfl

theorem step_eq_mean_add_factor (p : SectorParams)
    (s : SectorState) (i : Nat) :
    (step p s).x i
      = mean p s + factor p * deviation p s i := by
  rw [step_apply]
  unfold factor deviation
  grind

theorem total_step {p : SectorParams} (hn : 0 < p.sectors)
    (s : SectorState) : total p (step p s) = total p s := by
  unfold total
  have hsum : sumTo (step p s).x p.sectors
      = sumTo s.x p.sectors
        + p.coupling * ((p.sectors : Rat) * mean p s
          - sumTo s.x p.sectors) := by
    rw [sumTo_congr (g := fun i =>
      s.x i + p.coupling * (mean p s - s.x i))
      (fun i _ => step_apply p s i)]
    rw [sumTo_add, sumTo_mul_left, sumTo_sub, sumTo_const]
  rw [hsum]
  have hmean : (p.sectors : Rat) * mean p s = total p s := by
    rw [total_eq_sectors_mul_mean hn s]
  unfold total at hmean
  rw [hmean]
  grind

theorem mean_step {p : SectorParams} (hn : 0 < p.sectors)
    (s : SectorState) : mean p (step p s) = mean p s := by
  unfold mean
  rw [total_step hn s]

theorem deviation_step {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (i : Nat) :
    deviation p (step p s) i = factor p * deviation p s i := by
  rw [deviation_apply, mean_step hn s,
    step_eq_mean_add_factor, deviation_apply]
  grind

theorem variance_step {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) :
    variance p (step p s)
      = (factor p * factor p) * variance p s := by
  unfold variance
  rw [sumTo_congr (g := fun i =>
    (factor p * factor p)
      * (deviation p s i * deviation p s i))
    (fun i _ => by rw [deviation_step hn s i]; grind)]
  rw [sumTo_mul_left]

theorem step_uniform {p : SectorParams} (hn : 0 < p.sectors)
    (a : Rat) (i : Nat) :
    (step p (uniformState a)).x i = a := by
  rw [step_eq_mean_add_factor, mean_uniform hn a,
    deviation_uniform hn a i]
  grind

theorem factor_eq_zero_iff {p : SectorParams} :
    factor p = 0 ↔ p.coupling = 1 := by
  unfold factor
  constructor <;> intro h <;> grind

theorem factor_of_coupling_one {p : SectorParams}
    (h : p.coupling = 1) : factor p = 0 :=
  factor_eq_zero_iff.mpr h

theorem step_sub_step (p : SectorParams) (s : SectorState)
    (i j : Nat) :
    (step p s).x i - (step p s).x j
      = factor p * (s.x i - s.x j) := by
  rw [step_eq_mean_add_factor, step_eq_mean_add_factor]
  unfold factor deviation
  grind

/-! ## Iteration -/

theorem evolve_zero (p : SectorParams) (s : SectorState) :
    evolve p s 0 = s := rfl

theorem evolve_succ (p : SectorParams) (s : SectorState)
    (t : Nat) :
    evolve p s (t + 1) = step p (evolve p s t) := rfl

theorem total_evolve {p : SectorParams} (hn : 0 < p.sectors)
    (s : SectorState) (t : Nat) :
    total p (evolve p s t) = total p s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, total_step hn, ih]

/-- Auxiliary (not a main; two-sector case is
PreparedStability's mean preservation, see
PreparedBridge): the common sector mean is preserved
through any number of evolution steps, for every initial
state. The coupling redistributes density between
sectors; it creates and destroys none. In particular a
state whose mean is not the critical density can never
evolve into the prepared state. -/
theorem mean_evolve_preserved {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat) :
    mean p (evolve p s t) = mean p s := by
  unfold mean
  rw [total_evolve hn s t]

theorem deviation_evolve {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat)
    (i : Nat) :
    deviation p (evolve p s t) i
      = powR (factor p) t * deviation p s i := by
  induction t with
  | zero =>
    rw [evolve_zero, powR_zero]; grind
  | succ t ih =>
    rw [evolve_succ, deviation_step hn, ih, powR_succ]
    grind

/-- Auxiliary (not a main; this is the standard
averaging-projection decomposition, mean component fixed
and zero-mean component scaled, whose two-sector form is
PreparedStability's): explicit evolution. After `t` steps
every sector density is the initial common mean plus
the initial deviation rescaled by the declared factor
raised to the step count. This one formula is the
mechanism behind attainment, stability, sign behaviour,
and every falsification threshold in the project. -/
theorem explicit_sector_evolution {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat)
    (i : Nat) :
    (evolve p s t).x i
      = mean p s + powR (factor p) t * deviation p s i ∧
    mean p (evolve p s t) = mean p s ∧
    deviation p (evolve p s t) i
      = powR (factor p) t * deviation p s i := by
  refine ⟨?_, mean_evolve_preserved hn s t,
    deviation_evolve hn s t i⟩
  have hdev := deviation_evolve hn s t i
  unfold deviation at hdev
  rw [mean_evolve_preserved hn s t] at hdev
  rw [deviation_apply]
  grind

theorem evolve_uniform {p : SectorParams}
    (hn : 0 < p.sectors) (a : Rat) (t : Nat) (i : Nat) :
    (evolve p (uniformState a) t).x i = a := by
  have h := (explicit_sector_evolution hn (uniformState a) t i).1
  rw [mean_uniform hn a, deviation_uniform hn a i] at h
  rw [h]; grind

theorem evolve_prepared {p : SectorParams}
    (hn : 0 < p.sectors) (t : Nat) (i : Nat) :
    (evolve p (preparedState p) t).x i = p.critical :=
  evolve_uniform hn p.critical t i

theorem evolve_sub_evolve {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat)
    (i j : Nat) :
    (evolve p s t).x i - (evolve p s t).x j
      = powR (factor p) t * (s.x i - s.x j) := by
  have hi := (explicit_sector_evolution hn s t i).1
  have hj := (explicit_sector_evolution hn s t j).1
  rw [hi, hj]
  unfold deviation
  grind

theorem variance_evolve {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat) :
    variance p (evolve p s t)
      = (powR (factor p) t * powR (factor p) t)
        * variance p s := by
  unfold variance
  rw [sumTo_congr (g := fun i =>
    (powR (factor p) t * powR (factor p) t)
      * (deviation p s i * deviation p s i))
    (fun i _ => by rw [deviation_evolve hn s t i]; grind)]
  rw [sumTo_mul_left]

theorem absRat_deviation_evolve {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) (t : Nat)
    (i : Nat) :
    absRat (deviation p (evolve p s t) i)
      = powR (absRat (factor p)) t
        * absRat (deviation p s i) := by
  rw [deviation_evolve hn s t i, absRat_mul, powR_absRat]

/-! ## Driven evolution -/

theorem drivenStep_apply (p : SectorParams) (g : Rat)
    (s : SectorState) (i : Nat) :
    (drivenStep p g s).x i = (step p s).x i + g := rfl

theorem total_drivenStep {p : SectorParams}
    (hn : 0 < p.sectors) (g : Rat) (s : SectorState) :
    total p (drivenStep p g s)
      = total p s + (p.sectors : Rat) * g := by
  unfold total
  rw [sumTo_congr (g := fun i => (step p s).x i + g)
    (fun i _ => drivenStep_apply p g s i)]
  rw [sumTo_add, sumTo_const]
  have h := total_step hn s
  unfold total at h
  rw [h]

theorem mean_drivenStep {p : SectorParams}
    (hn : 0 < p.sectors) (g : Rat) (s : SectorState) :
    mean p (drivenStep p g s) = mean p s + g := by
  unfold mean
  rw [total_drivenStep hn g s]
  have hn' := sectors_cast_ne_zero hn
  grind

theorem deviation_drivenStep {p : SectorParams}
    (hn : 0 < p.sectors) (g : Rat) (s : SectorState)
    (i : Nat) :
    deviation p (drivenStep p g s) i
      = factor p * deviation p s i := by
  rw [deviation_apply, mean_drivenStep hn g s,
    drivenStep_apply, step_eq_mean_add_factor,
    deviation_apply]
  grind

theorem mean_evolveDriven {p : SectorParams}
    (hn : 0 < p.sectors) (g : Rat) (s : SectorState)
    (t : Nat) :
    mean p (evolveDriven p g s t)
      = mean p s + (t : Rat) * g := by
  induction t with
  | zero => simp [evolveDriven] <;> grind
  | succ t ih =>
    show mean p (drivenStep p g (evolveDriven p g s t)) = _
    rw [mean_drivenStep hn g, ih]
    have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by
      grind
    rw [hcast]; grind

theorem deviation_evolveDriven {p : SectorParams}
    (hn : 0 < p.sectors) (g : Rat) (s : SectorState)
    (t : Nat) (i : Nat) :
    deviation p (evolveDriven p g s t) i
      = powR (factor p) t * deviation p s i := by
  induction t with
  | zero =>
    show deviation p s i = powR (factor p) 0 * deviation p s i
    rw [powR_zero]; grind
  | succ t ih =>
    show deviation p (drivenStep p g (evolveDriven p g s t)) i
      = powR (factor p) (t + 1) * deviation p s i
    rw [deviation_drivenStep hn g, ih, powR_succ]
    grind

theorem explicit_driven_evolution {p : SectorParams}
    (hn : 0 < p.sectors) (g : Rat) (s : SectorState)
    (t : Nat) (i : Nat) :
    (evolveDriven p g s t).x i
      = (mean p s + (t : Rat) * g)
        + powR (factor p) t * deviation p s i := by
  have hdev := deviation_evolveDriven hn g s t i
  unfold deviation at hdev
  rw [mean_evolveDriven hn g s t] at hdev
  rw [deviation_apply]
  grind

theorem variance_evolveDriven {p : SectorParams}
    (hn : 0 < p.sectors) (g : Rat) (s : SectorState)
    (t : Nat) :
    variance p (evolveDriven p g s t)
      = (powR (factor p) t * powR (factor p) t)
        * variance p s := by
  unfold variance
  rw [sumTo_congr (g := fun i =>
    (powR (factor p) t * powR (factor p) t)
      * (deviation p s i * deviation p s i))
    (fun i _ => by
      rw [deviation_evolveDriven hn g s t i]; grind)]
  rw [sumTo_mul_left]

end

end LeanPool.SectorPhaseEvolution
