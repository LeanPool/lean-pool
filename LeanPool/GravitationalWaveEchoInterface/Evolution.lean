/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravitationalWaveEchoInterface.Basic

/-! # Echo and width evolution, closed forms

The state pairs independent rational amplitude and width recurrences. Retention, gain,
target, starting amplitude and width are inputs. The evolving timing observations are
developed in `Observation`. -/

namespace LeanPool.GravitationalWaveEchoInterface

public section

/-- Cavity width at the start of a round trip. -/
@[expose] def cavityWidth (gain target initial : Rat) : Nat → Rat
  | 0 => initial
  | n + 1 => widthStep gain target (cavityWidth gain target initial n)

/-- Paired state evolution with independent amplitude and width coordinates. -/
@[expose] def evolve (R g target A w : Rat) (n : Nat) : Rat × Rat :=
  (echoAmp A R n, cavityWidth g target w n)

theorem evolve_zero (R g target A w : Rat) :
    evolve R g target A w 0 = (A, w) := by
  unfold evolve cavityWidth
  rw [echoAmp_zero]

theorem evolve_succ (R g target A w : Rat) (n : Nat) :
    evolve R g target A w (n + 1)
      = (R * (evolve R g target A w n).1,
          widthStep g target (evolve R g target A w n).2) := by
  unfold evolve
  rw [echoAmp_succ]
  rfl

theorem evolve_fst (R g target A w : Rat) (n : Nat) :
    (evolve R g target A w n).1 = echoAmp A R n := rfl

theorem widthStep_sub_target (g target w : Rat) :
    widthStep g target w - target
      = (1 - g) * (w - target) := by
  unfold widthStep; grind

theorem evolve_snd_sub_target (R g target A w : Rat)
    (n : Nat) :
    (evolve R g target A w n).2 - target
      = powR (1 - g) n * (w - target) := by
  induction n with
  | zero => grind [evolve, cavityWidth, powR]
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    rw [widthStep_sub_target, ih, powR_succ]; grind

theorem evolve_snd (R g target A w : Rat) (n : Nat) :
    (evolve R g target A w n).2
      = target + powR (1 - g) n * (w - target) := by
  have h := evolve_snd_sub_target R g target A w n
  grind

theorem echoAmp_sign_flip {A R : Rat} (hR : R < 0)
    (n : Nat) :
    echoAmp A R (n + 1) = - (absR R * echoAmp A R n) := by
  rw [echoAmp_succ, absR_of_nonpos (by grind)]; grind

theorem echoAmp_abs_decay_step {A R : Rat}
    (hR : absR R < 1) (hA : A ≠ 0) (n : Nat)
    (hRn : R ≠ 0 ∨ n = 0) :
    absR (echoAmp A R (n + 1)) < absR (echoAmp A R n) := by
  rw [echoAmp_succ, absR_mul]
  have hpos : 0 < absR (echoAmp A R n) := by
    rw [absR_echoAmp]
    apply Rat.mul_pos (absR_pos_of_ne hA)
    by_cases hn : n = 0
    · rw [hn]; grind [powR]
    · apply powR_pos
      cases hRn with
      | inl hr => exact absR_pos_of_ne hr
      | inr hn2 => exact absurd hn2 hn
  have hm := (Rat.mul_lt_mul_right hpos).mpr hR
  grind

theorem width_deviation_abs (R g target A w : Rat)
    (n : Nat) :
    absR ((evolve R g target A w n).2 - target)
      = powR (absR (1 - g)) n * absR (w - target) := by
  rw [evolve_snd_sub_target, absR_mul, absR_powR]

theorem evolve_of_target_start {R g target A : Rat}
    (n : Nat) :
    (evolve R g target A target n).2 = target := by
  rw [evolve_snd]; grind

theorem echoAmp_eq_zero_iff {A R : Rat} {n : Nat} :
    echoAmp A R n = 0 ↔ A = 0 ∨ (R = 0 ∧ 0 < n) := by
  unfold echoAmp
  constructor
  · intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 => exact Or.inl h1
    | inr h1 =>
      by_cases hn : n = 0
      · rw [hn] at h1; simp [powR] at h1
      · exact Or.inr ⟨(powR_eq_zero_iff (by omega)).mp h1,
          by omega⟩
  · intro h
    cases h with
    | inl h1 => rw [h1]; grind
    | inr hc =>
      obtain ⟨hr, hn⟩ := hc
      rw [hr]
      cases n with
      | zero => omega
      | succ k => grind [powR]

theorem width_finite_arrival_iff
    {R g target A w : Rat} {n : Nat} :
    (evolve R g target A w n).2 = target
      ↔ w = target ∨ (g = 1 ∧ 0 < n) := by
  rw [evolve_snd]
  constructor
  · intro h
    have hprod : powR (1 - g) n * (w - target) = 0 := by grind
    cases Rat.mul_eq_zero.mp hprod with
    | inl h1 =>
      by_cases hn : n = 0
      · rw [hn] at h1; simp [powR] at h1
      · have : (1:Rat) - g = 0 :=
          (powR_eq_zero_iff (by omega)).mp h1
        exact Or.inr ⟨by grind, by omega⟩
    | inr h1 => exact Or.inl (by grind)
  · intro h
    cases h with
    | inl hw => rw [hw]; grind
    | inr hc =>
      obtain ⟨hg, hn⟩ := hc
      have : powR (1 - g) n = 0 := by
        have e : (1:Rat) - g = 0 := by grind
        rw [e]
        cases n with
        | zero => omega
        | succ k => grind [powR]
      rw [this]; grind

theorem cavity_echo_closed (A r s : Rat) (n : Nat) :
    echoAmp A (retention r s) n
      = A * powR (r * s) n := rfl


/-! ## Main declarations -/

theorem coupled_evolution_closed_form (R g target A w : Rat) (n : Nat) :
    (evolve R g target A w n).1 = echoAmp A R n ∧ (evolve R g target A w n).2 = target + powR (1 - g) n * (w - target) ∧ absR ((evolve R g target A w n).2 - target) = powR (absR (1 - g)) n * absR (w - target) :=
  ⟨evolve_fst R g target A w n, evolve_snd R g target A w n, width_deviation_abs R g target A w n⟩

theorem finite_arrival_obstruction {A R g target w : Rat} {n : Nat} :
    (echoAmp A R n = 0 ↔ A = 0 ∨ (R = 0 ∧ 0 < n)) ∧ ((evolve R g target A w n).2 = target ↔ w = target ∨ (g = 1 ∧ 0 < n)) :=
  ⟨echoAmp_eq_zero_iff, width_finite_arrival_iff⟩
