/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SuperasymmetryFlowDensity.Basic
import LeanPool.PreparedStability.Dynamics

/-! # Transfer evolution toward flux balance

Candidate dynamics, declared gain only. Each step
transfers density from the high-flux sector to the
low-flux sector in proportion to the imbalance.
Total density is conserved exactly; imbalance and
deviation from equilibrium multiply by exactly
`1 - g` per step. No added numbers.
-/

namespace LeanPool.SuperasymmetryFlowDensity

public section

/-- One transfer step at declared gain `g` and flow
rates `u` and `v`. -/
@[expose] def step (g u v : Rat)
    (s : Rat × Rat) : Rat × Rat :=
  (s.1 - g * imbalance s.1 s.2 u v / (u + v),
    s.2 + g * imbalance s.1 s.2 u v / (u + v))

/-- Iterated transfer evolution. -/
@[expose] def evolve (g u v : Rat)
    (s : Rat × Rat) : Nat → Rat × Rat
  | 0 => s
  | n + 1 => step g u v (evolve g u v s n)

/-- One driven transfer step: the ordinary step plus
an extra declared transfer `d` from first sector to
second. -/
@[expose] def drivenStep (g u v d : Rat)
    (s : Rat × Rat) : Rat × Rat :=
  ((step g u v s).1 - d, (step g u v s).2 + d)

theorem evolve_zero (g u v : Rat) (s : Rat × Rat) :
    evolve g u v s 0 = s := rfl

theorem evolve_succ (g u v : Rat) (s : Rat × Rat)
    (n : Nat) :
    evolve g u v s (n + 1)
      = step g u v (evolve g u v s n) := rfl

theorem step_total (g u v : Rat) (s : Rat × Rat) :
    (step g u v s).1 + (step g u v s).2
      = s.1 + s.2 := by
  unfold step
  grind

theorem step_imbalance {g u v : Rat}
    (huv : u + v ≠ 0) (s : Rat × Rat) :
    imbalance (step g u v s).1 (step g u v s).2
        u v
      = (1 - g) * imbalance s.1 s.2 u v := by
  unfold step imbalance
  grind

theorem step_fst_sub_eqX {g x y u v : Rat}
    (huv : u + v ≠ 0) :
    (step g u v (x, y)).1 - eqX x y u v
      = (1 - g) * (x - eqX x y u v) := by
  unfold step
  have h := x_sub_eqX (x := x) (y := y)
    (u := u) (v := v) huv
  grind

theorem step_snd_sub_eqY {g x y u v : Rat}
    (huv : u + v ≠ 0) :
    (step g u v (x, y)).2 - eqY x y u v
      = (1 - g) * (y - eqY x y u v) := by
  unfold step
  have h := y_sub_eqY (x := x) (y := y)
    (u := u) (v := v) huv
  grind

theorem step_fst_move {g x y u v : Rat}
    (huv : u + v ≠ 0) :
    (step g u v (x, y)).1 - x
      = -g * (x - eqX x y u v) := by
  have h := step_fst_sub_eqX (g := g) (x := x)
    (y := y) (u := u) (v := v) huv
  grind

theorem step_snd_move {g x y u v : Rat}
    (huv : u + v ≠ 0) :
    (step g u v (x, y)).2 - y
      = -g * (y - eqY x y u v) := by
  have h := step_snd_sub_eqY (g := g) (x := x)
    (y := y) (u := u) (v := v) huv
  grind

theorem step_fst_eq_self_iff {g x y u v : Rat}
    (huv : u + v ≠ 0) :
    (step g u v (x, y)).1 = x
      ↔ g = 0 ∨ imbalance x y u v = 0 := by
  unfold step
  constructor
  · intro h
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      by_cases hi : imbalance x y u v = 0
      · exact hi
      · exfalso
        have hnum :
            g * imbalance x y u v ≠ 0 := by grind
        grind
  · intro h
    rcases h with hg | hi
    · rw [hg]
      grind
    · rw [hi]
      grind

theorem step_snd_eq_self_iff {g x y u v : Rat}
    (huv : u + v ≠ 0) :
    (step g u v (x, y)).2 = y
      ↔ g = 0 ∨ imbalance x y u v = 0 := by
  have hTotal := step_total g u v (x, y)
  rw [← step_fst_eq_self_iff (g := g) (x := x) (y := y) huv]
  grind

theorem step_of_balance {g x y u v : Rat}
    (h : imbalance x y u v = 0) :
    step g u v (x, y) = (x, y) := by
  unfold step
  rw [h]
  grind

/-- Translate the unequal-rate equilibrium to the equal-density midpoint. -/
@[expose] def equilibriumShift (u v : Rat) (s : Rat × Rat) : Rat × Rat :=
  let offset := eqX s.1 s.2 u v - (s.1 + s.2) / 2
  (s.1 - offset, s.2 + offset)

private theorem equilibriumShift_sum (u v : Rat) (s : Rat × Rat) :
    (equilibriumShift u v s).1 + (equilibriumShift u v s).2 = s.1 + s.2 := by
  unfold equilibriumShift
  grind

private theorem equilibriumShift_half_diff {u v : Rat} (huv : u + v ≠ 0)
    (s : Rat × Rat) :
    ((equilibriumShift u v s).1 - (equilibriumShift u v s).2) / 2 =
      imbalance s.1 s.2 u v / (u + v) := by
  have h := x_sub_eqX (x := s.1) (y := s.2) (u := u) (v := v) huv
  unfold equilibriumShift
  grind

/-- At fixed total density, translating the equilibrium to the midpoint converts
the two-sector transfer with either equal or unequal rates to the pooled relaxation
step at the same gain, provided the sum of the flow rates is nonzero. -/
private theorem equilibriumShift_step {u v : Rat} (huv : u + v ≠ 0) (g : Rat) (s : Rat × Rat) :
    equilibriumShift u v (step g u v s) =
      PreparedStability.relaxStep g (equilibriumShift u v s).1 (equilibriumShift u v s).2 := by
  have hTotal := step_total g u v s
  apply Prod.ext
  · rw [PreparedStability.relaxStep_fst, equilibriumShift_half_diff huv]
    simp only [equilibriumShift]
    unfold eqX
    rw [hTotal]
    unfold step
    grind
  · rw [PreparedStability.relaxStep_snd, equilibriumShift_half_diff huv]
    simp only [equilibriumShift]
    unfold eqX
    rw [hTotal]
    unfold step
    grind

private theorem equilibriumShift_evolve {g u v : Rat} (huv : u + v ≠ 0)
    (s : Rat × Rat) (n : Nat) :
    equilibriumShift u v (evolve g u v s n) =
      PreparedStability.relaxIter g n (equilibriumShift u v s) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ, equilibriumShift_step huv, ih, PreparedStability.relaxIter_succ]

private theorem geomPow_eq_power (r : Rat) (n : Nat) :
    PreparedStability.geomPow r n = r ^ n := by
  induction n with
  | zero => rw [PreparedStability.geomPow_zero, Rat.pow_zero]
  | succ k ih => rw [PreparedStability.geomPow_succ, Rat.pow_succ, ih, Rat.mul_comm]

theorem evolve_total (g u v : Rat) (s : Rat × Rat) (n : Nat) :
    (evolve g u v s n).1 + (evolve g u v s n).2 = s.1 + s.2 := by
  by_cases huv : u + v = 0
  · induction n with
    | zero => rfl
    | succ k ih => rw [evolve_succ, step_total, ih]
  · have h := PreparedStability.relaxIter_sum g
      (equilibriumShift u v s).1 (equilibriumShift u v s).2 n
    change (PreparedStability.relaxIter g n (equilibriumShift u v s)).1 +
      (PreparedStability.relaxIter g n (equilibriumShift u v s)).2 =
        (equilibriumShift u v s).1 + (equilibriumShift u v s).2 at h
    rw [← equilibriumShift_evolve huv, equilibriumShift_sum, equilibriumShift_sum] at h
    exact h

theorem evolve_imbalance {g u v : Rat}
    (huv : u + v ≠ 0) (s : Rat × Rat) (n : Nat) :
    imbalance (evolve g u v s n).1 (evolve g u v s n).2 u v
      = (1 - g) ^ n * imbalance s.1 s.2 u v := by
  have h := PreparedStability.relaxIter_diff g
    (equilibriumShift u v s).1 (equilibriumShift u v s).2 n
  change (PreparedStability.relaxIter g n (equilibriumShift u v s)).1 -
    (PreparedStability.relaxIter g n (equilibriumShift u v s)).2 =
      PreparedStability.geomPow (1 - g) n *
        ((equilibriumShift u v s).1 - (equilibriumShift u v s).2) at h
  rw [← equilibriumShift_evolve huv, geomPow_eq_power] at h
  have hNew := equilibriumShift_half_diff huv (evolve g u v s n)
  have hOld := equilibriumShift_half_diff huv s
  grind

theorem evolve_fst {g x y u v : Rat}
    (huv : u + v ≠ 0) (n : Nat) :
    (evolve g u v (x, y) n).1
      = eqX x y u v + (1 - g) ^ n * (x - eqX x y u v) := by
  have hImbalance := evolve_imbalance huv (x, y) (g := g) n
  have hTotal := evolve_total g u v (x, y) n
  have hNew := x_sub_eqX (u := u) (v := v) (x := (evolve g u v (x, y) n).1)
    (y := (evolve g u v (x, y) n).2) huv
  have hOld := x_sub_eqX (u := u) (v := v) (x := x) (y := y) huv
  unfold eqX at hNew hOld ⊢
  rw [hTotal, hImbalance] at hNew
  grind

theorem evolve_snd {g x y u v : Rat}
    (huv : u + v ≠ 0) (n : Nat) :
    (evolve g u v (x, y) n).2
      = eqY x y u v + (1 - g) ^ n * (y - eqY x y u v) := by
  have hImbalance := evolve_imbalance huv (x, y) (g := g) n
  have hTotal := evolve_total g u v (x, y) n
  have hNew := y_sub_eqY (u := u) (v := v) (x := (evolve g u v (x, y) n).1)
    (y := (evolve g u v (x, y) n).2) huv
  have hOld := y_sub_eqY (u := u) (v := v) (x := x) (y := y) huv
  unfold eqY at hNew hOld ⊢
  rw [hTotal, hImbalance] at hNew
  grind

theorem evolve_eqX {g x y u v : Rat} (n : Nat) :
    eqX (evolve g u v (x, y) n).1
        (evolve g u v (x, y) n).2 u v
      = eqX x y u v := by
  unfold eqX
  rw [evolve_total]

theorem evolve_eqY {g x y u v : Rat} (n : Nat) :
    eqY (evolve g u v (x, y) n).1
        (evolve g u v (x, y) n).2 u v
      = eqY x y u v := by
  unfold eqY
  rw [evolve_total]

theorem evolve_asym_sum {g x y u v : Rat}
    (hxy : x + y ≠ 0) (huv : u + v ≠ 0)
    (n : Nat) :
    densAsym (evolve g u v (x, y) n).1
        (evolve g u v (x, y) n).2
      + flowAsym u v
      = (1 - g) ^ n
        * (densAsym x y + flowAsym u v) := by
  have htot : (evolve g u v (x, y) n).1
      + (evolve g u v (x, y) n).2 = x + y :=
    evolve_total g u v (x, y) n
  have h1 := asym_sum_eq
    (x := (evolve g u v (x, y) n).1)
    (y := (evolve g u v (x, y) n).2)
    (u := u) (v := v) (by rw [htot]; exact hxy) huv
  have h2 := asym_sum_eq (x := x) (y := y)
    (u := u) (v := v) hxy huv
  have h3 := evolve_imbalance (g := g) (u := u)
    (v := v) huv (x, y) n
  rw [htot] at h1
  grind

theorem evolve_densAsym {g x y u v : Rat}
    (hxy : x + y ≠ 0) (huv : u + v ≠ 0)
    (n : Nat) :
    densAsym (evolve g u v (x, y) n).1
        (evolve g u v (x, y) n).2
      = -flowAsym u v
        + (1 - g) ^ n
          * (densAsym x y + flowAsym u v) := by
  have h := evolve_asym_sum (g := g) (x := x)
    (y := y) (u := u) (v := v) hxy huv n
  grind

theorem step_energy {g x y u v : Rat}
    (huv : u + v ≠ 0) :
    energy (step g u v (x, y)).1
        (step g u v (x, y)).2 u v
      = (1 - g) * (1 - g) * energy x y u v := by
  unfold energy
  have h := step_imbalance (g := g) (u := u)
    (v := v) huv (x, y)
  rw [h]
  grind

theorem evolve_energy {g x y u v : Rat}
    (huv : u + v ≠ 0) (n : Nat) :
    energy (evolve g u v (x, y) n).1
        (evolve g u v (x, y) n).2 u v
      = (1 - g) ^ n * (1 - g) ^ n
        * energy x y u v := by
  unfold energy
  have h := evolve_imbalance (g := g) (u := u)
    (v := v) huv (x, y) n
  rw [h]
  grind

theorem driven_total (g u v d : Rat)
    (s : Rat × Rat) :
    (drivenStep g u v d s).1
        + (drivenStep g u v d s).2
      = s.1 + s.2 := by
  unfold drivenStep
  have h := step_total g u v s
  grind

theorem driven_imbalance {g u v d : Rat}
    (huv : u + v ≠ 0) (s : Rat × Rat) :
    imbalance (drivenStep g u v d s).1
        (drivenStep g u v d s).2 u v
      = (1 - g) * imbalance s.1 s.2 u v
        - d * (u + v) := by
  unfold drivenStep imbalance
  have h := step_imbalance (g := g) (u := u)
    (v := v) huv s
  unfold imbalance at h
  grind

theorem driven_fst {g x y u v d : Rat}
    (huv : u + v ≠ 0) :
    (drivenStep g u v d (x, y)).1 - eqX x y u v
      = (1 - g) * (x - eqX x y u v) - d := by
  unfold drivenStep
  have h := step_fst_sub_eqX (g := g) (x := x)
    (y := y) (u := u) (v := v) huv
  grind

/-! ## Main declarations: evolution -/

/-- Transfer step: total conserved exactly,
imbalance and both deviations multiply by exactly
`1 - g`, each sector moves by gain times its gap to
equilibrium, still exactly at zero gain or balance,
and balance is a fixed point. -/
theorem step_transfer
    {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v) :
    (step g u v (x, y)).1
        + (step g u v (x, y)).2 = x + y
      ∧ imbalance (step g u v (x, y)).1
            (step g u v (x, y)).2 u v
          = (1 - g) * imbalance x y u v
      ∧ (step g u v (x, y)).1 - eqX x y u v
          = (1 - g) * (x - eqX x y u v)
      ∧ (step g u v (x, y)).2 - eqY x y u v
          = (1 - g) * (y - eqY x y u v)
      ∧ (step g u v (x, y)).1 - x
          = -g * (x - eqX x y u v)
      ∧ (step g u v (x, y)).2 - y
          = -g * (y - eqY x y u v)
      ∧ ((step g u v (x, y)).1 = x
          ↔ g = 0 ∨ imbalance x y u v = 0)
      ∧ ((step g u v (x, y)).2 = y
          ↔ g = 0 ∨ imbalance x y u v = 0)
      ∧ (imbalance x y u v = 0
          → step g u v (x, y) = (x, y)) := by
  have huv : u + v ≠ 0 := by grind
  exact ⟨step_total g u v (x, y),
    step_imbalance huv (x, y),
    step_fst_sub_eqX huv, step_snd_sub_eqY huv,
    step_fst_move huv, step_snd_move huv,
    step_fst_eq_self_iff huv,
    step_snd_eq_self_iff huv,
    fun h => step_of_balance h⟩

/-- Closed-form evolution at every time: total,
imbalance, and both densities around equilibrium. -/
theorem closed_form_evolution
    {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (n : Nat) :
    (evolve g u v (x, y) n).1
        + (evolve g u v (x, y) n).2 = x + y
      ∧ imbalance (evolve g u v (x, y) n).1
            (evolve g u v (x, y) n).2 u v
          = (1 - g) ^ n * imbalance x y u v
      ∧ (evolve g u v (x, y) n).1
          = eqX x y u v
            + (1 - g) ^ n * (x - eqX x y u v)
      ∧ (evolve g u v (x, y) n).2
          = eqY x y u v
            + (1 - g) ^ n * (y - eqY x y u v)
      ∧ eqX (evolve g u v (x, y) n).1
            (evolve g u v (x, y) n).2 u v
          = eqX x y u v
      ∧ eqY (evolve g u v (x, y) n).1
            (evolve g u v (x, y) n).2 u v
          = eqY x y u v := by
  have huv : u + v ≠ 0 := by grind
  exact ⟨evolve_total g u v (x, y) n,
    evolve_imbalance huv (x, y) n,
    evolve_fst huv n, evolve_snd huv n,
    evolve_eqX n, evolve_eqY n⟩

/-- Asymmetry evolution: density asymmetry relaxes
toward negative flow asymmetry, the exact
superasymmetric target, with the same deviation
factor. -/
theorem asymmetry_evolution
    {g x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (n : Nat) :
    densAsym (evolve g u v (x, y) n).1
        (evolve g u v (x, y) n).2
      + flowAsym u v
      = (1 - g) ^ n
        * (densAsym x y + flowAsym u v)
      ∧ densAsym (evolve g u v (x, y) n).1
            (evolve g u v (x, y) n).2
          = -flowAsym u v
            + (1 - g) ^ n
              * (densAsym x y + flowAsym u v) := by
  have hxy : x + y ≠ 0 := by grind
  have huv : u + v ≠ 0 := by grind
  exact ⟨evolve_asym_sum hxy huv n,
    evolve_densAsym hxy huv n⟩

/-- Dissipation: weighted imbalance energy is
nonnegative, zero exactly at balance, equals total
flow times squared deviation, and multiplies by the
squared deviation factor each step and in closed
form. -/
theorem dissipation
    {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (n : Nat) :
    0 ≤ energy x y u v
      ∧ (energy x y u v = 0
          ↔ imbalance x y u v = 0)
      ∧ energy x y u v
          = (u + v) * ((x - eqX x y u v)
              * (x - eqX x y u v))
      ∧ energy (step g u v (x, y)).1
            (step g u v (x, y)).2 u v
          = (1 - g) * (1 - g) * energy x y u v
      ∧ energy (evolve g u v (x, y) n).1
            (evolve g u v (x, y) n).2 u v
          = (1 - g) ^ n * (1 - g) ^ n
            * energy x y u v := by
  have huv : u + v ≠ 0 := by grind
  exact ⟨energy_nonneg hu hv,
    energy_eq_zero_iff huv,
    energy_eq_weighted_deviation huv,
    step_energy huv, evolve_energy huv n⟩
