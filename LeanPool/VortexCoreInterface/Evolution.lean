/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Basic

import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! # Vortex core interface: phase and ramp evolution

A tracer at fixed radius accumulates phase at the
angular rate; two tracers shear because the inner
angular rate is larger, and their phase difference
grows without bound in finite steps. A radius ramp
crosses the core width in finite steps. Two consecutive sampled speeds compare
by the product of their radii, so the sampled turnover can occur at a radius
different from the continuous peak. Candidate only, no added numbers,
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
    change phaseSum G sigma r k + angular G sigma r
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
    change speedSum G sigma r k + speed G sigma r
        = ((k + 1 : Nat) : Rat) * speed G sigma r
    rw [ih, hcast]
    grind

theorem phaseSum_step (G sigma r : Rat) (n : Nat) :
    phaseSum G sigma r (n + 1) - phaseSum G sigma r n
      = angular G sigma r := by
  change (phaseSum G sigma r n + angular G sigma r)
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
  change (r0 + ((n + 1 : Nat) : Rat) * d)
      - (r0 + n * d) = d
  rw [hcast]
  grind

theorem ramp_mono {r0 d : Rat} (hd : 0 < d)
    {m n : Nat} (h : m ≤ n) :
    ramp r0 d m ≤ ramp r0 d n := by
  change r0 + m * d ≤ r0 + n * d
  have hcast : (m : Rat) ≤ n := by exact_mod_cast h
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
  change sigma ≤ r0 + n * d
  grind

theorem ramp_speed_rises_inside
    {G sigma r0 d : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hr0 : 0 < r0) (hd : 0 < d)
    {n : Nat} (hinside : ramp r0 d (n + 1) ≤ sigma) :
    speed G sigma (ramp r0 d n)
      < speed G sigma (ramp r0 d (n + 1)) := by
  have hstep := ramp_step r0 d n
  have hpos : 0 < ramp r0 d n := by
    change 0 < r0 + n * d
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
    (hs : 0 < sigma) (n : Nat) :
    speedSum G sigma r n
        - n * peakSpeed G sigma
      = n * (speed G sigma r - peakSpeed G sigma)
      ∧ speedSum G sigma r n
        ≤ n * peakSpeed G sigma := by
  constructor
  · rw [speedSum_closed]
    grind
  · rw [speedSum_closed]
    have hle := speed_le_peak (r := r) hG hs
    have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
    exact Rat.mul_le_mul_of_nonneg_left hle hnn

/-! ## Main declarations: evolution -/

theorem evolution_closed_form
    {G sigma r0 d r t : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hd : 0 < d) :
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

/-- Consecutive samples compare by the product of their radii, even across the core. -/
theorem sampled_speed_comparison {G sigma r₀ d : Rat}
    (hG : 0 < G) (hσ : 0 < sigma) (hd : 0 < d) (n : Nat) :
    let r₁ := ramp r₀ d n
    let r₂ := ramp r₀ d (n + 1)
    (speed G sigma r₁ < speed G sigma r₂ ↔ r₁ * r₂ < sigma * sigma) ∧
      (speed G sigma r₂ < speed G sigma r₁ ↔ sigma * sigma < r₁ * r₂) ∧
      (speed G sigma r₁ = speed G sigma r₂ ↔ r₁ * r₂ = sigma * sigma) := by
  intro r₁ r₂
  have hstep : r₁ < r₂ := by
    dsimp [r₁, r₂]
    have h := ramp_step r₀ d n
    grind
  have hpositive := Rat.mul_pos hG (sub_pos.mpr hstep)
  have hrise : speed G sigma r₁ < speed G sigma r₂ ↔ r₁ * r₂ < sigma * sigma := by
    rw [speed_lt_speed_iff_factor_pos hσ, ← zero_mul (G * (r₂ - r₁))]
    have hc := Rat.mul_lt_mul_left hpositive (a := 0) (b := sigma * sigma - r₁ * r₂)
    grind
  have htie : speed G sigma r₁ = speed G sigma r₂ ↔ r₁ * r₂ = sigma * sigma := by
    rw [speed_eq_iff (ne_of_gt hG) hσ]
    exact or_iff_right (ne_of_lt hstep)
  exact ⟨hrise, by grind, htie⟩

/-- The first consecutive pair whose radius product reaches the squared core width
starts at a sampled maximum. All earlier steps increase and all later steps decrease.
That pair ties exactly when its product equals the squared width. -/
theorem sampled_turnover {G sigma r₀ d : Rat}
    (hG : 0 < G) (hσ : 0 < sigma) (h₀ : 0 < r₀) (hd : 0 < d) :
    let velocity (n : Nat) := speed G sigma (ramp r₀ d n)
    ∃ k : Nat,
      (∀ n : Nat, n < k → velocity n < velocity (n + 1)) ∧
      velocity (k + 1) ≤ velocity k ∧
      (velocity k = velocity (k + 1) ↔ ramp r₀ d k * ramp r₀ d (k + 1) = sigma * sigma) ∧
      (∀ n : Nat, k < n → velocity (n + 1) < velocity n) ∧
      (∀ n : Nat, velocity n ≤ velocity k) := by
  classical
  intro velocity
  let product (n : Nat) := ramp r₀ d n * ramp r₀ d (n + 1)
  have hpos (n : Nat) : 0 < ramp r₀ d n := by
    have hn := ramp_mono (r0 := r₀) hd (Nat.zero_le n)
    have hzero : ramp r₀ d 0 = r₀ := by simp [ramp]
    rw [hzero] at hn
    exact h₀.trans_le hn
  have hstrict {m n : Nat} (h : m < n) : product m < product n := by
    have hrise : ramp r₀ d m < ramp r₀ d (m + 1) := by
      have hstep := ramp_step r₀ d m
      grind
    have hm : ramp r₀ d m < ramp r₀ d n :=
      hrise.trans_le (ramp_mono hd (by omega))
    have hnm := ramp_mono (r0 := r₀) hd (show m + 1 ≤ n + 1 by omega)
    exact (Rat.mul_lt_mul_of_pos_right hm (hpos (m + 1))).trans_le
      (Rat.mul_le_mul_of_nonneg_left hnm (by have h := hpos n; grind))
  have hex : ∃ n : Nat, sigma * sigma ≤ product n := by
    obtain ⟨n, hn⟩ := ramp_crosses_width (sigma := sigma) (r0 := r₀) hd
    have hn' := hn.trans (ramp_mono hd (Nat.le_succ n))
    refine ⟨n, ?_⟩
    have h1 := Rat.mul_le_mul_of_nonneg_right hn (by grind : 0 ≤ sigma)
    have h2 := Rat.mul_le_mul_of_nonneg_left hn' (hpos n).le
    exact h1.trans h2
  let k := Nat.find hex
  have hk : sigma * sigma ≤ product k := Nat.find_spec hex
  have hbefore (n : Nat) (hn : n < k) : velocity n < velocity (n + 1) := by
    apply (sampled_speed_comparison hG hσ hd n).1.2
    change product n < sigma * sigma
    by_contra! hn'
    exact (Nat.not_le_of_gt hn) (Nat.find_min' hex hn')
  have hafter (n : Nat) (hn : k < n) : velocity (n + 1) < velocity n :=
    (sampled_speed_comparison hG hσ hd n).2.1.2 (hk.trans_lt (hstrict hn))
  have hstep (n : Nat) (hn : k ≤ n) : velocity (n + 1) ≤ velocity n := by
    rcases Nat.eq_or_lt_of_le hn with he | hlt
    · rw [← he]
      exact le_of_not_gt fun h =>
        (not_lt_of_ge hk) ((sampled_speed_comparison hG hσ hd k).1.1 h)
    · exact (hafter n hlt).le
  have hleft {n m : Nat} (hnm : n ≤ m) (hm : m ≤ k) : velocity n ≤ velocity m := by
    induction m with
    | zero =>
      have hn : n = 0 := by omega
      rw [hn]
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hnm with he | hlt
      · rw [he]
      · exact (ih (by omega) (by omega)).trans ((hbefore m (by omega)).le)
  have hright (n : Nat) (hn : k ≤ n) : velocity n ≤ velocity k := by
    induction n with
    | zero =>
      have he : k = 0 := by omega
      rw [he]
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hn with he | hlt
      · rw [he]
      · exact (hstep n (by omega)).trans (ih (by omega))
  exact ⟨k, hbefore, hstep k le_rfl, (sampled_speed_comparison hG hσ hd k).2.2,
    hafter, fun n => (le_total n k).elim (fun h => hleft h le_rfl) (hright n)⟩

/-- If bounded measurement error is less than half the model gap to the best samples
outside the turnover pair, every sample outside the pair reads lower than its first
sample. This includes the boundary case when the ramp starts at its maximum. -/
theorem sampled_peak_localized_under_error {G sigma r₀ d : Rat}
    (hG : 0 < G) (hσ : 0 < sigma) (h₀ : 0 < r₀) (hd : 0 < d) :
    let velocity (n : Nat) := speed G sigma (ramp r₀ d n)
    ∃ k : Nat, (∀ n : Nat, velocity n ≤ velocity k) ∧
      ∀ (error : Rat) (observed : Nat → Rat),
        (∀ n : Nat, velocity n - error ≤ observed n ∧ observed n ≤ velocity n + error) →
        (0 < k → velocity (k - 1) + 2 * error < velocity k) →
        velocity (k + 2) + 2 * error < velocity k →
        ∀ n : Nat, n < k ∨ k + 1 < n → observed n < observed k := by
  intro velocity
  obtain ⟨k, hUp, _, _, hDown, hMax⟩ := sampled_turnover hG hσ h₀ hd
  have hLeft {i j : Nat} (hij : i ≤ j) (hjk : j ≤ k) : velocity i ≤ velocity j := by
    induction j with
    | zero =>
      have hi : i = 0 := by omega
      simp [hi]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (hUp j (by omega)).le
  have hRight {i j : Nat} (hi : k < i) (hij : i ≤ j) : velocity j ≤ velocity i := by
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      simp [hi0]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · rw [h]
      · exact (hDown j (by omega)).le.trans (ih (by omega))
  refine ⟨k, hMax, fun error observed hErr hPrev hNext n hn => ?_⟩
  have hGap : velocity n + 2 * error < velocity k := by
    rcases hn with h | h
    · have hBound := hLeft (i := n) (j := k - 1) (by omega) (by omega)
      have hPrev' := hPrev (by omega)
      linarith
    · have hBound := hRight (i := k + 2) (j := n) (by omega) (by omega)
      linarith
  have hObs := (hErr n).2
  have hPeak := (hErr k).1
  linarith

end

end VortexCoreInterface

end LeanPool
