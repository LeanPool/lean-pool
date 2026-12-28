/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravitationalWaveEchoInterface.Evolution

/-! # Identification, obstructions, kill criteria

Candidate model only. No added numbers. Two echoes
identify retention, delay plus declared speed
identifies width, energy ratio identifies retention
squared. Energy alone cannot identify sign, delay
alone cannot identify width, one echo alone cannot
separate starting amplitude from retention: each
obstruction is proved by explicit alternatives with
identical readout. Kill criteria are exact model
impossibilities; mismatch kills, no refit. -/

namespace LeanPool.GravitationalWaveEchoInterface

public section

theorem energy_sign_blind (E R : Rat) (n : Nat) :
    echoEnergy E (-R) n = echoEnergy E R n := by
  unfold echoEnergy; grind

theorem no_energy_sign_function :
    ¬ ∃ f : Rat → Rat, ∀ R : Rat, f (R * R) = R := by
  rintro ⟨f, hf⟩
  have h1 := hf 1
  have h2 := hf (-1)
  grind

theorem delay_scale_blind {L c k : Rat}
    (hk : k ≠ 0) (hc : c ≠ 0) :
    delay (k * L) (k * c) = delay L c := by
  unfold delay; grind

theorem no_delay_width_function :
    ¬ ∃ f : Rat → Rat,
      ∀ L c : Rat, 0 < L → 0 < c → f (delay L c) = L := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 1 (by grind) (by grind)
  have h2 := hf 2 2 (by grind) (by grind)
  have e : delay 2 2 = delay 1 1 := by
    simpa only [Rat.mul_one] using
      (delay_scale_blind (k := 2) (L := 1) (c := 1) (by grind) (by grind))
  rw [e] at h2
  grind

theorem single_echo_blind {A R k : Rat}
    (hk : k ≠ 0) :
    echoAmp (k * A) (R / k) 1 = echoAmp A R 1 := by
  rw [echoAmp_one, echoAmp_one]; grind

theorem no_single_echo_retention_function :
    ¬ ∃ f : Rat → Rat,
      ∀ A R : Rat, A ≠ 0 → f (echoAmp A R 1) = R := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 1 (by grind)
  have h2 := hf 2 (1 / 2) (by grind)
  have e : echoAmp 2 (1 / 2) 1 = echoAmp 1 1 1 := by
    simpa only [Rat.mul_one] using (single_echo_blind (k := 2) (A := 1) (R := 1) (by grind))
  rw [e] at h2
  grind


/-! ## Main declarations -/

theorem energy_sign_obstruction (E R : Rat) (n : Nat) :
    echoEnergy E (-R) n = echoEnergy E R n ∧ ¬ ∃ f : Rat → Rat, ∀ x : Rat, f (x * x) = x :=
  ⟨energy_sign_blind E R n, no_energy_sign_function⟩

theorem delay_single_echo_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ L c : Rat, 0 < L → 0 < c → f (delay L c) = L) ∧ (¬ ∃ f : Rat → Rat, ∀ A R : Rat, A ≠ 0 → f (echoAmp A R 1) = R) ∧ ∀ {L c k : Rat}, k ≠ 0 → c ≠ 0 → delay (k * L) (k * c) = delay L c :=
  ⟨no_delay_width_function, no_single_echo_retention_function, fun hk hc => delay_scale_blind hk hc⟩

theorem falsification_kill_criteria {p q A R : Rat} (hp : 0 < p) (hq : 0 < q) (hA : A ≠ 0) (n : Nat) :
    absR (reflect p q) < 1 ∧ (absR R < 1 → R ≠ 0 ∨ n = 0 → absR (echoAmp A R (n + 1)) < absR (echoAmp A R n)) ∧ echoEnergy A (-R) n = echoEnergy A R n ∧ (echoAmp A R n = 0 → R = 0 ∧ 0 < n) :=
  ⟨absR_reflect_lt_one hp hq, fun h hr => echoAmp_abs_decay_step h hA n hr, energy_sign_blind A R n, fun h => by have := echoAmp_eq_zero_iff.mp h; cases this with | inl h1 => exact absurd h1 hA | inr h2 => exact h2⟩
