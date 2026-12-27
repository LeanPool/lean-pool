/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceWidthEvolution.Regimes

/-! # Falsification kill criteria and capstone

Each kill criterion is a statement about evolved states
that the specified dynamics makes impossible: a reflected
peak at or above the sharp peak at positive width, train
energy above the attenuated bound, wrong-sign reflection
against the impedance ordering, an outgoing signal before
the incident stream arrives, an energy jump unequal to
the storage-plus-dissipation account, steady-state
attenuation, or an alternating response at the sharp
amplitude. Observing any of these in a system claimed to
realize this layer dynamics kills the claim at those
parameters; the parameters cannot be retuned after the
fact because the peak ratio identifies `q = k * w`
exactly. Candidate only; physical realization remains
open.
-/

namespace LeanPool.InterfaceWidthEvolution

public section

theorem peak_exceeding_sharp_kills {zL zR q : Rat}
    (hq : 0 < q) {A : Rat}
    (hA : reflCoeff zL zR * A ≠ 0) (t : Nat) :
    ¬ absR (reflCoeff zL zR * A)
      ≤ absR (reflected zL zR q (spike A) 0 t) := by
  have h1 := reflected_spike_abs_lt_sharp hq hA t
  grind

theorem train_energy_exceeding_kills {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (A : Rat) (n : Nat) :
    ¬ energyAtten q * (A * A / zL)
      < sumR (fun t => reflected zL zR q (spike A) 0 t
            * reflected zL zR q (spike A) 0 t / zL
          + transmitted zL zR q (spike A) 0 t
              * transmitted zL zR q (spike A) 0 t
              / zR) n := by
  have h1 := spike_train_energy_le hL hR hq A n
  grind

theorem wrong_sign_kills {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 < q)
    {A : Rat} (hA : 0 < A) (t : Nat) :
    (zL < zR
      → ¬ reflected zL zR q (spike A) 0 t ≤ 0)
    ∧ (zR < zL
      → ¬ 0 ≤ reflected zL zR q (spike A) 0 t)
    ∧ (zL = zR
      → reflected zL zR q (spike A) 0 t = 0) := by
  have hsign : (0 < reflected zL zR q (spike A) 0 t
        ↔ 0 < reflCoeff zL zR)
      ∧ (reflected zL zR q (spike A) 0 t < 0
        ↔ reflCoeff zL zR < 0) :=
    reflected_spike_sign hq hA t
  refine ⟨?_, ?_, ?_⟩
  · intro hlt hle
    have h1 : 0 < reflCoeff zL zR :=
      (refl_pos_iff hL hR).mpr hlt
    have h2 : 0 < reflected zL zR q (spike A) 0 t :=
      hsign.1.mpr h1
    grind
  · intro hlt hle
    have h1 : reflCoeff zL zR < 0 :=
      (refl_neg_iff hL hR).mpr hlt
    have h2 : reflected zL zR q (spike A) 0 t < 0 :=
      hsign.2.mpr h1
    grind
  · intro h
    exact ((no_reflection_iff_matched hL hR
      (by grind) A t).2 h).1

theorem early_signal_kills {zL zR q : Rat}
    (hq : 0 ≤ q) (a : Nat → Rat) (t : Nat)
    (h : ∀ s, s ≤ t → a s = 0) :
    reflected zL zR q a 0 t = 0
      ∧ transmitted zL zR q a 0 t = 0 :=
  no_output_before_arrival hq a t h

theorem energy_jump_kills {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (x a : Rat) :
    inFlux zL a
      - outFlux zL zR (stepLayer q x a)
      = (storage zL q (stepLayer q x a)
          - storage zL q x)
        + dissipation zL q x a := by
  have h1 := energy_balance_step hL hR hq x a
  grind

theorem steady_attenuation_kills {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) (t : Nat) :
    evolve q (fun _ => A) A t = A
      ∧ reflected zL zR q (fun _ => A) A t
        = reflCoeff zL zR * A := by
  constructor
  · exact evolve_const_fixed hq A t
  · simp only [reflected]
    rw [evolve_const_fixed hq]

theorem alternating_sharp_kills {zL zR q : Rat}
    (hq : 0 < q) {A : Rat}
    (hA : reflCoeff zL zR * A ≠ 0) (t : Nat) :
    ¬ absR (reflCoeff zL zR * A)
      ≤ absR (reflected zL zR q
          (fun s => altSign s * A)
          (altOrbit q A 0) t) := by
  have h1 := alt_reflected_abs_lt_sharp hq hA t
  grind

theorem retuning_kills {zL zR q q' : Rat}
    (hq : 0 ≤ q) (hq' : 0 ≤ q') {A : Rat}
    (hA : reflCoeff zL zR * A ≠ 0)
    (h : reflected zL zR q (spike A) 0 0
      = reflected zL zR q' (spike A) 0 0) :
    q = q' := by
  have h1 : atten q = atten q' := by
    have e1 := peak_ratio_eq_atten hq hA
    have e2 := peak_ratio_eq_atten hq' hA
    rw [h] at e1
    grind
  exact atten_injective hq hq' h1

/-! ## Main declarations -/

theorem falsification_kill_criteria :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 < q) (A : Rat)
      (_hA : reflCoeff zL zR * A ≠ 0)
      (_hApos : 0 < A) (a : Nat → Rat) (x : Rat)
      (n t : Nat),
      ¬ absR (reflCoeff zL zR * A)
          ≤ absR (reflected zL zR q (spike A) 0 t)
        ∧ ¬ energyAtten q * (A * A / zL)
          < sumR (fun s => reflected zL zR q
                (spike A) 0 s
                * reflected zL zR q (spike A) 0 s / zL
              + transmitted zL zR q (spike A) 0 s
                  * transmitted zL zR q (spike A) 0 s
                  / zR) n
        ∧ (zL < zR
          → ¬ reflected zL zR q (spike A) 0 t ≤ 0)
        ∧ (zR < zL
          → ¬ 0 ≤ reflected zL zR q (spike A) 0 t)
        ∧ ((∀ s, s ≤ t → a s = 0)
          → reflected zL zR q a 0 t = 0
            ∧ transmitted zL zR q a 0 t = 0)
        ∧ inFlux zL (a t)
            - outFlux zL zR (stepLayer q x (a t))
          = (storage zL q (stepLayer q x (a t))
              - storage zL q x)
            + dissipation zL q x (a t)
        ∧ reflected zL zR q (fun _ => A) A t
          = reflCoeff zL zR * A
        ∧ ¬ absR (reflCoeff zL zR * A)
          ≤ absR (reflected zL zR q
              (fun s => altSign s * A)
              (altOrbit q A 0) t) := by
  intro zL zR q hL hR hq A hA hApos a x n t
  have hsign := wrong_sign_kills hL hR hq hApos t
  exact ⟨peak_exceeding_sharp_kills hq hA t,
    train_energy_exceeding_kills hL hR (by grind) A n,
    hsign.1, hsign.2.1,
    fun h => early_signal_kills (by grind) a t h,
    energy_jump_kills hL hR (by grind) x (a t),
    (steady_attenuation_kills (by grind) A t).2,
    alternating_sharp_kills hq hA t⟩

theorem capstone_interface_width_evolution :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 ≤ q) (A : Rat) (n t : Nat),
      reflected zL zR q (spike A) 0 0
          = atten q * (reflCoeff zL zR * A)
        ∧ sumR (fun s => reflected zL zR q
              (spike A) 0 s) n
          = reflCoeff zL zR * A
            * (1 - powR (retention q) n)
        ∧ sumR (fun s => reflected zL zR q
                (spike A) 0 s
                * reflected zL zR q (spike A) 0 s / zL
              + transmitted zL zR q (spike A) 0 s
                  * transmitted zL zR q (spike A) 0 s
                  / zR) n
          = energyAtten q * (A * A / zL)
            * (1 - powR (retention q * retention q) n)
        ∧ evolve q (fun _ => A) A t = A
        ∧ absR (reflected zL zR q
              (fun s => altSign s * A)
              (altOrbit q A 0) t)
          = energyAtten q
            * absR (reflCoeff zL zR * A)
        ∧ reflFrac zL zR + transFrac zL zR = 1
        ∧ (reflCoeff zL zR * A ≠ 0
          → 1 / (reflected zL zR q (spike A) 0 0
              / (reflCoeff zL zR * A)) - 1 = q) := by
  intro zL zR q hL hR hq A n t
  exact ⟨reflected_spike_peak hq A,
    reflected_train_sum hq A n,
    spike_train_energy hL hR hq A n,
    evolve_const_fixed hq A t,
    alt_reflected_abs hq A t,
    frac_partition hL hR,
    fun hA => q_of_peak_ratio hq hA⟩

end

end LeanPool.InterfaceWidthEvolution
