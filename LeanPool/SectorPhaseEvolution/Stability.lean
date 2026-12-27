/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.Attainment
public import LeanPool.SectorPhaseEvolution.PreparedBridge

/-!
# Variance and critical-side behavior

One step rescales the squared-deviation sum by the square of `1 - coupling`.
In the band `[0, 2]` the sum never increases, and it strictly decreases in
the interior on nonuniform states. At any count of at least two, a state
with two split coordinates and the rest at the centre witnesses growth
outside the band. With critical initial mean, coupling in `[0, 1]` preserves
the initial side of critical density. A sector initially above critical
crosses below it in one step when coupling exceeds `1`, and moves farther
above it in one step when coupling is negative.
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

/-- Main result: prepared stability. Inside the coupling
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

/-- The sharp variance non-growth band for every sector count at least two,
even when testing only initial states whose mean is the critical density. -/
theorem critical_mean_variance_band_iff {p : SectorParams} (hn : 2 ≤ p.sectors) :
    (∀ s : SectorState, mean p s = p.critical → variance p (step p s) ≤ variance p s) ↔
      0 ≤ p.coupling ∧ p.coupling ≤ 2 := by
  have hpositive : 0 < p.sectors := by omega
  constructor
  · intro h
    have hsplit := h (splitState p.critical 1) (mean_split_of_two_le hn _ _)
    rw [variance_step hpositive, variance_split_of_two_le hn] at hsplit
    exact factor_sq_le_one_iff.mp (by grind)
  · intro h s _
    exact variance_step_le_of_band hpositive h s

/-- Zero and one declared sector have vanishing variance for every state. -/
theorem variance_eq_zero_of_count_le_one {p : SectorParams} (hn : p.sectors ≤ 1)
    (s : SectorState) : variance p s = 0 := by
  obtain h | h : p.sectors = 0 ∨ p.sectors = 1 := by omega
  · simp [variance, h, sumTo]
  · rw [variance_eq_zero_iff]
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0, mean, total, h, sumTo_succ]
    simp [sumTo]
    grind

/-- For arbitrary sector count, one-step variance non-growth holds for all
states exactly in the coupling band or in the degenerate counts zero and one. -/
theorem variance_band_all_counts {p : SectorParams} :
    (∀ s : SectorState, variance p (step p s) ≤ variance p s) ↔
      p.sectors ≤ 1 ∨ (0 ≤ p.coupling ∧ p.coupling ≤ 2) := by
  constructor
  · intro h
    by_cases hn : p.sectors ≤ 1
    · exact Or.inl hn
    · exact Or.inr ((critical_mean_variance_band_iff (by omega)).mp (fun s _ => h s))
  · rintro (hn | hband) s
    · rw [variance_eq_zero_of_count_le_one hn, variance_eq_zero_of_count_le_one hn]
      exact Rat.le_refl
    · by_cases hn : p.sectors ≤ 1
      · rw [variance_eq_zero_of_count_le_one hn, variance_eq_zero_of_count_le_one hn]
        exact Rat.le_refl
      · exact variance_step_le_of_band (by omega) hband s

/-- Main result: the stability band is sharp. With two
sectors, the variance never increases in one step, for
every state, if and only if the coupling lies in
`[0, 2]`. Necessity is witnessed by the explicit split
state around the critical density, whose variance is
exactly `2` and whose stepped variance is exactly twice
the squared factor. -/
theorem stability_band_iff {p : SectorParams}
    (hn : p.sectors = 2) :
    (∀ s : SectorState,
      variance p (step p s) ≤ variance p s)
      ↔ 0 ≤ p.coupling ∧ p.coupling ≤ 2 := by
  constructor
  · intro h
    exact (critical_mean_variance_band_iff (by omega)).mp (fun s _ => h s)
  · intro h s
    exact variance_step_le_of_band (by omega) h s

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

theorem variance_preserved_at_band_edges
    {p : SectorParams} (hn : 0 < p.sectors)
    (hedge : p.coupling = 0 ∨ p.coupling = 2)
    (s : SectorState) (t : Nat) :
    variance p (evolve p s t) = variance p s := by
  rw [variance_evolve hn s t]
  have hsq : powR (factor p) t * powR (factor p) t = 1 := by
    rw [powR_sq]
    have hbase : factor p * factor p = 1 := by
      unfold factor
      rcases hedge with h | h <;> rw [h] <;> grind
    rw [hbase]
    induction t with
    | zero => rw [powR_zero]
    | succ t ih => rw [powR_succ, ih]; grind
  rw [hsq]; grind

/-- Main result: strict contraction in the interior of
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

theorem variance_evolve_lt_of_interior_succ
    {p : SectorParams} (hn : 0 < p.sectors)
    (hint : 0 < p.coupling ∧ p.coupling < 2)
    {s : SectorState} (hsplit : ¬ UniformOn p s)
    (t : Nat) :
    variance p (evolve p s (t + 1)) < variance p s :=
  (strict_contraction_interior hn hint hsplit
    (by omega)).2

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

/-- Main result: phase sign and overshoot. With the
critical mean, coupling in `[0, 1]` never moves a
sector across the critical density at any step count;
coupling above `1` overshoots a sector strictly above
critical to strictly below critical in one step; and
negative coupling amplifies a sector strictly above
critical strictly further above in one step. The three
regimes are exact and mutually exclusive. -/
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

theorem order_evolve_of_factor_nonneg {p : SectorParams}
    (hn : 0 < p.sectors) (hfactor : 0 ≤ factor p)
    (s : SectorState) (t : Nat) {i j : Nat}
    (hij : s.x i ≤ s.x j) :
    (evolve p s t).x i ≤ (evolve p s t).x j := by
  have hdiff := evolve_sub_evolve hn s t i j
  have hpow : 0 ≤ powR (factor p) t :=
    powR_nonneg hfactor t
  have hprod : (0 : Rat)
      ≤ powR (factor p) t * (s.x j - s.x i) :=
    Rat.mul_nonneg hpow (by grind)
  grind

end

end LeanPool.SectorPhaseEvolution
