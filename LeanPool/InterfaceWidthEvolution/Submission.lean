/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.InterfaceWidthEvolution.Attainment
public import LeanPool.InterfaceWidthEvolution.Basic
public import LeanPool.InterfaceWidthEvolution.Evolution
public import LeanPool.InterfaceWidthEvolution.Falsification
public import LeanPool.InterfaceWidthEvolution.Regimes

/-! # Interface filter exercises

The exercises cover the stated rational filter and its exact response laws. -/

open LeanPool.InterfaceWidthEvolution

challenge_pair

public theorem evolution_linear_contraction_challenge :
    ∀ {q : Rat} (_hq : 0 ≤ q) (a b : Nat → Rat)
      (x0 y0 c : Rat) (t : Nat),
      evolve q (fun s => a s + b s) (x0 + y0) t
          = evolve q a x0 t + evolve q b y0 t
        ∧ evolve q (fun s => c * a s) (c * x0) t
          = c * evolve q a x0 t
        ∧ evolve q (fun _ => 0) 0 t = 0
        ∧ evolve q a x0 t - evolve q a y0 t
          = powR (retention q) t * (x0 - y0)
        ∧ abs (evolve q a x0 t - evolve q a y0 t)
          = powR (retention q) t * abs (x0 - y0)
        ∧ abs (evolve q a x0 t - evolve q a y0 t)
          ≤ abs (x0 - y0) := evolution_linear_contraction

public theorem causality_and_bounds_challenge :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 ≤ q) (a b : Nat → Rat) (x0 M : Rat)
      (_ha : ∀ s, abs (a s) ≤ M)
      (t : Nat),
      ((∀ s, s < t → a s = b s)
          → evolve q a x0 t = evolve q b x0 t)
        ∧ ((∀ s, s ≤ t → a s = 0)
          → reflected zL zR q a 0 t = 0
            ∧ transmitted zL zR q a 0 t = 0)
        ∧ abs (evolve q a x0 t)
          ≤ powR (retention q) t * abs x0
            + (1 - powR (retention q) t) * M
        ∧ abs (reflected zL zR q a x0 t)
          ≤ powR (retention q) (t + 1) * abs x0
            + (1 - powR (retention q) (t + 1)) * M := causality_and_bounds

public theorem energy_balance_storage_dissipation_challenge :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 ≤ q) (a : Nat → Rat) (x0 x : Rat)
      (n t : Nat),
      inFlux zL (a t)
          = outFlux zL zR (stepLayer q x (a t))
            + (storage zL q (stepLayer q x (a t))
              - storage zL q x)
            + dissipation zL q x (a t)
        ∧ 0 ≤ storage zL q x
        ∧ 0 ≤ dissipation zL q x (a t)
        ∧ sumR (fun s => inFlux zL (a s)) n
          = sumR (fun s => outFlux zL zR
                (evolve q a x0 (s + 1))) n
            + (storage zL q (evolve q a x0 n)
              - storage zL q x0)
            + sumR (fun s => dissipation zL q
                (evolve q a x0 s) (a s)) n
        ∧ sumR (fun s => outFlux zL zR
              (evolve q a x0 (s + 1))) n
          ≤ sumR (fun s => inFlux zL (a s)) n
            + storage zL q x0 := energy_balance_storage_dissipation

public theorem sharp_output_error_energy_challenge :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 ≤ q) (a : Nat → Rat) (x0 : Rat) (n : Nat),
      sumR (sharpOutputError zL zR q a x0) n =
        retention q * sumR (fun t => dissipation zL q (evolve q a x0 t) (a t)) n ∧
      sumR (sharpOutputError zL zR q a x0) n ≤
        q ^ 2 * sumR (fun t => inFlux zL (incidentIncrement a x0 t)) n := sharp_output_error_energy

public theorem sharp_coefficients_derived_challenge :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d x0 : Rat) (s : Nat → Rat) (t : Nat),
      a + matchL zL zR a d = matchR zL zR a d + d
        ∧ (a - matchL zL zR a d) / zL
          = (matchR zL zR a d - d) / zR
        ∧ (∀ b c : Rat, a + b = c + d
            → (a - b) / zL = (c - d) / zR
            → b = matchL zL zR a d
              ∧ c = matchR zL zR a d)
        ∧ matchL zL zR a 0 = reflCoeff zL zR * a
        ∧ matchR zL zR a 0 = transCoeff zL zR * a
        ∧ reflected zL zR 0 s x0 t
          = reflCoeff zL zR * s t
        ∧ transmitted zL zR 0 s x0 t
          = transCoeff zL zR * s t
        ∧ transCoeff zL zR = 1 + reflCoeff zL zR := sharp_coefficients_derived

public theorem peak_reflection_attenuation_challenge :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A : Rat)
      (t : Nat),
      evolve q (spike A) 0 (t + 1)
          = atten q * powR (retention q) t * A
        ∧ reflected zL zR q (spike A) 0 0
          = atten q * (reflCoeff zL zR * A)
        ∧ transmitted zL zR q (spike A) 0 0
          = atten q * (transCoeff zL zR * A)
        ∧ abs (reflected zL zR q (spike A) 0 t)
          = atten q * powR (retention q) t
            * abs (reflCoeff zL zR * A)
        ∧ abs (reflected zL zR q (spike A) 0 t)
          ≤ atten q * abs (reflCoeff zL zR * A)
        ∧ (0 < q → reflCoeff zL zR * A ≠ 0
          → abs (reflected zL zR q (spike A) 0 t)
            < abs (reflCoeff zL zR * A)) := peak_reflection_attenuation

public theorem train_amplitude_sum_preserved_challenge :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A : Rat)
      (n : Nat),
      sumR (fun t => reflected zL zR q (spike A) 0 t) n
          = reflCoeff zL zR * A
            * (1 - powR (retention q) n)
        ∧ sumR (fun t => transmitted zL zR q
              (spike A) 0 t) n
          = transCoeff zL zR * A
            * (1 - powR (retention q) n)
        ∧ abs (sumR (fun t => reflected zL zR q
              (spike A) 0 t) n)
          ≤ abs (reflCoeff zL zR * A) := train_amplitude_sum_preserved

public theorem reflected_energy_attenuation_challenge :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 ≤ q) (A : Rat) (n : Nat),
      sumR (fun t => reflected zL zR q (spike A) 0 t
              * reflected zL zR q (spike A) 0 t / zL
            + transmitted zL zR q (spike A) 0 t
                * transmitted zL zR q (spike A) 0 t
                / zR) n
          = energyAtten q * (A * A / zL)
            * (1 - powR (retention q * retention q) n)
        ∧ sumR (fun t => reflected zL zR q (spike A) 0 t
              * reflected zL zR q (spike A) 0 t / zL) n
          = energyAtten q * reflFrac zL zR
            * (A * A / zL)
            * (1 - powR (retention q * retention q) n)
        ∧ sumR (fun t => reflected zL zR q (spike A) 0 t
              * reflected zL zR q (spike A) 0 t / zL
            + transmitted zL zR q (spike A) 0 t
                * transmitted zL zR q (spike A) 0 t
                / zR) n
          ≤ energyAtten q * (A * A / zL) := reflected_energy_attenuation

public theorem steady_mode_attained_challenge :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A x0 : Rat)
      (t : Nat),
      stepLayer q A A = A
        ∧ evolve q (fun _ => A) A t = A
        ∧ evolve q (fun _ => A) x0 t
          = A + powR (retention q) t * (x0 - A)
        ∧ evolve q (fun _ => A) 0 t
          = (1 - powR (retention q) t) * A
        ∧ reflected zL zR q (fun _ => A) x0 t
            - reflCoeff zL zR * A
          = reflCoeff zL zR
            * powR (retention q) (t + 1) * (x0 - A)
        ∧ (0 < q
          → abs (reflected zL zR q (fun _ => A) x0 t
              - reflCoeff zL zR * A)
            ≤ q / (q + (t + 1 : Nat))
              * abs (reflCoeff zL zR * (x0 - A))) := steady_mode_attained

public theorem oscillatory_mode_attenuated_challenge :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A x0 : Rat)
      (t : Nat),
      evolve q (fun s => altSign s * A)
            (altOrbit q A 0) t
          = altOrbit q A t
        ∧ evolve q (fun s => altSign s * A) x0 t
          = altOrbit q A t
            + powR (retention q) t
              * (x0 - altOrbit q A 0)
        ∧ reflected zL zR q (fun s => altSign s * A)
              (altOrbit q A 0) t
          = energyAtten q
            * (reflCoeff zL zR * (altSign t * A))
        ∧ abs (reflected zL zR q
              (fun s => altSign s * A)
              (altOrbit q A 0) t)
          = energyAtten q
            * abs (reflCoeff zL zR * A)
        ∧ (0 < q → reflCoeff zL zR * A ≠ 0
          → abs (reflected zL zR q
                (fun s => altSign s * A)
                (altOrbit q A 0) t)
            < abs (reflCoeff zL zR * A)) := oscillatory_mode_attenuated

public theorem sign_and_range_regimes_challenge :
    ∀ {zL zR q1 q2 : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq1 : 0 ≤ q1) (_hq2 : q1 < q2) (A : Rat)
      (t : Nat),
      (0 < reflCoeff zL zR ↔ zL < zR)
        ∧ (reflCoeff zL zR < 0 ↔ zR < zL)
        ∧ abs (reflCoeff zL zR) < 1
        ∧ 0 < transCoeff zL zR ∧ transCoeff zL zR < 2
        ∧ (1 < transCoeff zL zR ↔ zL < zR)
        ∧ 0 < atten q1 ∧ atten q1 ≤ 1
        ∧ atten q2 < atten q1
        ∧ energyAtten q2 ≤ energyAtten q1
        ∧ retention q1 < retention q2
        ∧ (0 < q1 → 0 < A
          → (0 < reflected zL zR q1 (spike A) 0 t
              ↔ 0 < reflCoeff zL zR)
            ∧ (reflected zL zR q1 (spike A) 0 t < 0
              ↔ reflCoeff zL zR < 0)) := sign_and_range_regimes

public theorem sharp_limit_recovery_challenge :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A eps : Rat)
      (_heps : 0 < eps),
      reflected zL zR 0 (spike A) 0 0
          = reflCoeff zL zR * A
        ∧ abs (reflected zL zR q (spike A) 0 0
            - reflCoeff zL zR * A)
          ≤ q * abs (reflCoeff zL zR * A)
        ∧ 1 - energyAtten q ≤ 2 * q
        ∧ retention q ≤ q
        ∧ ∃ delta : Rat, 0 < delta ∧ ∀ q' : Rat,
            0 ≤ q' → q' < delta
            → abs (reflected zL zR q' (spike A) 0 0
                  - reflCoeff zL zR * A) < eps := sharp_limit_recovery

public theorem wide_interface_limit_challenge :
    ∀ {zL zR : Rat} (A eps : Rat) (_heps : 0 < eps),
      (∃ Q : Rat, ∀ q : Rat, Q ≤ q
        → abs (reflected zL zR q (spike A) 0 0) < eps)
        ∧ ∃ Q : Rat, ∀ q : Rat, Q ≤ q
          → atten q < eps ∧ energyAtten q < eps
            ∧ 1 - retention q < eps := wide_interface_limit

public theorem identifiability_kw_challenge :
    ∀ {zL zR q q' k1 w1 k2 w2 : Rat}
      (_hq : 0 ≤ q) (_hq' : 0 ≤ q') (A : Rat)
      (_hA : reflCoeff zL zR * A ≠ 0)
      (a : Nat → Rat) (x0 : Rat) (t : Nat),
      reflected zL zR q (spike A) 0 0
            / (reflCoeff zL zR * A)
          = atten q
        ∧ 1 / (reflected zL zR q (spike A) 0 0
            / (reflCoeff zL zR * A)) - 1 = q
        ∧ (atten q = atten q' → q = q')
        ∧ (retention q = retention q' → q = q')
        ∧ (widthParam k1 w1 = widthParam k2 w2
          → evolve (widthParam k1 w1) a x0 t
            = evolve (widthParam k2 w2) a x0 t
            ∧ reflected zL zR (widthParam k1 w1) a x0 t
              = reflected zL zR (widthParam k2 w2)
                  a x0 t)
        ∧ widthParam 2 3 = widthParam 3 2
        ∧ (2 : Rat) ≠ 3 := identifiability_kw

public theorem falsification_kill_criteria_challenge :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 < q) (A : Rat)
      (_hA : reflCoeff zL zR * A ≠ 0)
      (_hApos : 0 < A) (a : Nat → Rat) (x : Rat)
      (n t : Nat),
      ¬ abs (reflCoeff zL zR * A)
          ≤ abs (reflected zL zR q (spike A) 0 t)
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
        ∧ ¬ abs (reflCoeff zL zR * A)
          ≤ abs (reflected zL zR q
              (fun s => altSign s * A)
              (altOrbit q A 0) t) := falsification_kill_criteria

public theorem capstone_interface_width_evolution_challenge :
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
        ∧ abs (reflected zL zR q
              (fun s => altSign s * A)
              (altOrbit q A 0) t)
          = energyAtten q
            * abs (reflCoeff zL zR * A)
        ∧ reflFrac zL zR + transFrac zL zR = 1
        ∧ (reflCoeff zL zR * A ≠ 0
          → 1 / (reflected zL zR q (spike A) 0 0
              / (reflCoeff zL zR * A)) - 1 = q) := capstone_interface_width_evolution
