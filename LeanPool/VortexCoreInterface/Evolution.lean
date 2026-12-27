/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Basic

/-! # Vortex core interface: phase and ramp evolution

A tracer at fixed radius accumulates phase at the
angular rate; two tracers shear because the inner
angular rate is larger, and their phase difference
grows without bound in finite steps. A radius ramp
crosses the core width in finite steps, speed
rising step to step while the ramp is inside the
core and falling step to step once it is outside:
the turnover is visible in the dynamics, not only
in the profile. Candidate only, no added numbers,
declared inputs only. Greg D. Partin C19 credited
distinctly in the card and formalization, not a
coauthor, no C19 result used.
-/

namespace LeanPool.VortexCoreInterface

public section

theorem phaseSum_closed (G sigma r : Rat) (n : Nat) :
    phaseSum G sigma r n
      = n * angular G sigma r := by
  induction n with
  | zero => simp [phaseSum]
  | succ k ih =>
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    show phaseSum G sigma r k + angular G sigma r
        = ((k + 1 : Nat) : Rat) * angular G sigma r
    rw [ih, hcast]
    grind

theorem speedSum_closed (G sigma r : Rat) (n : Nat) :
    speedSum G sigma r n = n * speed G sigma r := by
  induction n with
  | zero => simp [speedSum]
  | succ k ih =>
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    show speedSum G sigma r k + speed G sigma r
        = ((k + 1 : Nat) : Rat) * speed G sigma r
    rw [ih, hcast]
    grind

theorem phaseSum_step (G sigma r : Rat) (n : Nat) :
    phaseSum G sigma r (n + 1) - phaseSum G sigma r n
      = angular G sigma r := by
  show (phaseSum G sigma r n + angular G sigma r)
      - phaseSum G sigma r n
    = angular G sigma r
  grind

theorem phase_shear_closed
    (G sigma r1 r2 : Rat) (n : Nat) :
    phaseSum G sigma r1 n - phaseSum G sigma r2 n
      = n * (angular G sigma r1
        - angular G sigma r2) := by
  rw [phaseSum_closed, phaseSum_closed]
  grind

theorem phase_shear_pos {G sigma r1 r2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (h1 : 0 ≤ r1) (h2 : r1 < r2) {n : Nat}
    (hn : 0 < n) :
    0 < phaseSum G sigma r1 n
      - phaseSum G sigma r2 n := by
  rw [phase_shear_closed]
  have hanti := angular_anti_radius hG hs h1 h2
  have hcast : (0 : Rat) < n := nat_cast_pos hn
  exact Rat.mul_pos hcast (by grind)

theorem phase_exceeds_target {G sigma r t : Rat}
    (hG : 0 < G) (hs : 0 < sigma) :
    ∃ n : Nat, t < phaseSum G sigma r n := by
  have hang : 0 < angular G sigma r :=
    angular_pos hG hs
  obtain ⟨n, hn⟩ := exists_nat_gt
    (t / angular G sigma r)
  refine ⟨n, ?_⟩
  rw [phaseSum_closed]
  have h2 : t / angular G sigma r < n := hn
  rw [div_lt_iff_of_pos hang] at h2
  grind

theorem shear_exceeds_target {G sigma r1 r2 t : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (h1 : 0 ≤ r1) (h2 : r1 < r2) :
    ∃ n : Nat, t < phaseSum G sigma r1 n
      - phaseSum G sigma r2 n := by
  have hanti := angular_anti_radius hG hs h1 h2
  have hdiff : 0 < angular G sigma r1
      - angular G sigma r2 := by grind
  obtain ⟨n, hn⟩ := exists_nat_gt
    (t / (angular G sigma r1 - angular G sigma r2))
  refine ⟨n, ?_⟩
  rw [phase_shear_closed]
  have h2 : t / (angular G sigma r1
      - angular G sigma r2) < n := hn
  rw [div_lt_iff_of_pos hdiff] at h2
  grind

theorem ramp_step (r0 d : Rat) (n : Nat) :
    ramp r0 d (n + 1) - ramp r0 d n = d := by
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  show (r0 + ((n + 1 : Nat) : Rat) * d)
      - (r0 + n * d) = d
  rw [hcast]
  grind

theorem ramp_mono {r0 d : Rat} (hd : 0 < d)
    {m n : Nat} (h : m ≤ n) :
    ramp r0 d m ≤ ramp r0 d n := by
  show r0 + m * d ≤ r0 + n * d
  have hcast : (m : Rat) ≤ n := by
    induction n with
    | zero =>
      have : m = 0 := by omega
      rw [this]; grind
    | succ k ih =>
      by_cases hm : m ≤ k
      · have hle := ih hm
        have hcast2 : (((k + 1 : Nat)) : Rat)
            = (k : Rat) + 1 := by simp
        rw [hcast2]
        grind
      · have : m = k + 1 := by omega
        rw [this]; grind
  have hmul : (m : Rat) * d ≤ (n : Rat) * d :=
    Rat.mul_le_mul_of_nonneg_right hcast (by grind)
  grind

theorem ramp_crosses_width {r0 d sigma : Rat}
    (hd : 0 < d) :
    ∃ n : Nat, sigma ≤ ramp r0 d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((sigma - r0) / d)
  refine ⟨n, ?_⟩
  have h2 : (sigma - r0) / d < n := hn
  rw [div_lt_iff_of_pos hd] at h2
  show sigma ≤ r0 + n * d
  grind

theorem ramp_speed_rises_inside
    {G sigma r0 d : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hr0 : 0 < r0) (hd : 0 < d)
    {n : Nat} (hinside : ramp r0 d (n + 1) ≤ sigma) :
    speed G sigma (ramp r0 d n)
      < speed G sigma (ramp r0 d (n + 1)) := by
  have hstep := ramp_step r0 d n
  have hpos : 0 < ramp r0 d n := by
    show 0 < r0 + n * d
    have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
    have hmul : 0 ≤ (n : Rat) * d :=
      Rat.mul_nonneg hnn (by grind)
    grind
  apply speed_mono_inside hG hs hpos _ hinside
  grind

theorem ramp_speed_falls_outside
    {G sigma r0 d : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hd : 0 < d)
    {n : Nat} (houtside : sigma ≤ ramp r0 d n) :
    speed G sigma (ramp r0 d (n + 1))
      < speed G sigma (ramp r0 d n) := by
  have hstep := ramp_step r0 d n
  apply speed_mono_outside hG hs houtside
  grind

theorem speedSum_deviation_peak
    {G sigma r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hr : 0 ≤ r) (n : Nat) :
    speedSum G sigma r n
        - n * peakSpeed G sigma
      = n * (speed G sigma r - peakSpeed G sigma)
      ∧ speedSum G sigma r n
        ≤ n * peakSpeed G sigma := by
  constructor
  · rw [speedSum_closed]
    grind
  · rw [speedSum_closed]
    have hle := speed_le_peak hG hs hr
    have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
    exact Rat.mul_le_mul_of_nonneg_left hle hnn

/-! ## Main declarations: evolution -/

theorem evolution_closed_form
    {G sigma r0 d r t : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (_hr0 : 0 < r0) (hd : 0 < d) :
    (∀ n : Nat, phaseSum G sigma r n
      = n * angular G sigma r)
      ∧ (∀ n : Nat, speedSum G sigma r n
        = n * speed G sigma r)
      ∧ (∃ n : Nat, sigma ≤ ramp r0 d n)
      ∧ (∃ n : Nat, t < phaseSum G sigma r n)
      ∧ (∀ n : Nat, ramp r0 d (n + 1)
        - ramp r0 d n = d) := by
  refine ⟨fun n => phaseSum_closed G sigma r n,
    fun n => speedSum_closed G sigma r n,
    ramp_crosses_width hd,
    phase_exceeds_target hG hs,
    fun n => ramp_step r0 d n⟩

theorem phase_accumulation
    {G sigma r1 r2 t : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (h1 : 0 < r1) (h2 : r1 < r2) :
    (∀ n : Nat, phaseSum G sigma r1 n
        - phaseSum G sigma r2 n
      = n * (angular G sigma r1
        - angular G sigma r2))
      ∧ (∃ n : Nat, t < phaseSum G sigma r1 n
        - phaseSum G sigma r2 n)
      ∧ angular G sigma r2 < angular G sigma r1
      ∧ (∀ n : Nat, 0 < n
        → 0 < phaseSum G sigma r1 n
          - phaseSum G sigma r2 n) := by
  refine ⟨fun n => phase_shear_closed G sigma r1 r2 n,
    shear_exceeds_target hG hs (by grind) h2,
    angular_anti_radius hG hs (by grind) h2,
    fun n hn => phase_shear_pos hG hs (by grind) h2 hn⟩
