/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.CoupledInterfaceIdentification.Basic
public import LeanPool.CoupledInterfaceIdentification.Dynamics
public import LeanPool.CoupledInterfaceIdentification.Falsification
public import LeanPool.CoupledInterfaceIdentification.Readouts

open LeanPool.CoupledInterfaceIdentification

challenge_pair

theorem equilibrium_characterization_challenge :
∀ {S : State}, Valid S →
      (Equilibrium S ↔ S.width = eqWidth S)
        ∧ (step { S with width := eqWidth S }).width
            = eqWidth S
        ∧ (step S).width - eqWidth S
            = (1 - S.comp) * (S.width - eqWidth S) := equilibrium_characterization

theorem transient_closed_form_challenge :
∀ {S : State}, Valid S → ∀ (n : Nat) (w : Rat),
      (iter S n).width - eqWidth S
          = powR (1 - S.comp) n
            * (S.width - eqWidth S)
        ∧ phase (iter S n) w
            - w * (eqWidth S / carrier S)
          = (w / carrier S)
            * (powR (1 - S.comp) n
              * (S.width - eqWidth S)) := transient_closed_form

theorem carrier_velocity_decomposition_challenge :
∀ {S : State}, Valid S →
      carrier S * (S.p + S.q) = S.f + S.g
        ∧ velocity S * (S.p + S.q) = S.f - S.g
        ∧ (carrier S + velocity S) * (S.p + S.q)
            = 2 * S.f
        ∧ (carrier S - velocity S) * (S.p + S.q)
            = 2 * S.g
        ∧ (velocity S = 0 ↔ S.f = S.g)
        ∧ absR (velocity S) < carrier S := carrier_velocity_decomposition

theorem sharp_bounds_challenge :
∀ {S : State}, Valid S →
    -1 < sharp S ∧ sharp S < 1
      ∧ (0 < sharp S ↔ S.p < S.q)
      ∧ (sharp S = 0 ↔ S.p = S.q) := sharp_bounds

theorem mass_identifies_width_challenge :
∀ {S T : State}, Valid S → Valid T →
      mass S * S.col = S.width
        ∧ 0 < mass S
        ∧ (S.col = T.col → mass S = mass T →
            S.width = T.width) := mass_identifies_width

theorem bounce_two_wavenumber_identifies_width_challenge :
∀ {S : State}, Valid S → ∀ {k1 k2 : Rat},
      0 ≤ k1 → 0 ≤ k2 →
      bounce S k1 - bounce S k2
          = S.width
            * (k2 * bounce S k2 - k1 * bounce S k1)
        ∧ (k2 * bounce S k2 - k1 * bounce S k1 ≠ 0 →
            S.width
              = (bounce S k1 - bounce S k2)
                / (k2 * bounce S k2
                  - k1 * bounce S k1))
        ∧ bounce S k1 * (1 + k1 * S.width) = sharp S
        ∧ bounce S k2 * (1 + k2 * S.width) = sharp S := bounce_two_wavenumber_identifies_width

theorem phase_identifies_carrier_challenge :
∀ {S : State}, Valid S → ∀ {w : Rat}, 0 < w →
      phase S w * carrier S = w * S.width
        ∧ 0 < phase S w
        ∧ carrier S = w * S.width / phase S w
        ∧ tau S = S.width / carrier S := phase_identifies_carrier

theorem bounce_sign_and_attenuation_challenge :
∀ {S : State}, Valid S → ∀ {k : Rat}, 0 < k →
      (0 < bounce S k ↔ 0 < sharp S)
        ∧ (bounce S k = 0 ↔ sharp S = 0)
        ∧ (sharp S ≠ 0 →
            absR (bounce S k) < absR (sharp S))
        ∧ (S.p = S.q → bounce S k = 0) := bounce_sign_and_attenuation

theorem phase_eq_load_iff_carrier_relation_challenge :
∀ {S : State}, Valid S → ∀ {k w : Rat},
      (phase S w = k * S.width ↔ w = k * carrier S) := phase_eq_load_iff_carrier_relation

theorem overdetermination_consistency_challenge :
∀ {S : State}, Valid S → Equilibrium S →
      ∀ {k1 k2 w : Rat}, 0 ≤ k1 → 0 ≤ k2 →
      mass S * S.col
          * (k2 * bounce S k2 - k1 * bounce S k1)
          = bounce S k1 - bounce S k2
        ∧ phase S w * carrier S
            = w * (S.spread / S.comp)
        ∧ phase S w * (S.f + S.g)
            = w * (S.spread / S.comp) * (S.p + S.q)
        ∧ bounce S k1
            * (1 + k1 * (S.spread / S.comp))
            = sharp S := overdetermination_consistency

theorem kill_criteria_challenge :
(∀ {col m b1 b2 k1 k2 : Rat},
      m * col * (k2 * b2 - k1 * b1) ≠ b1 - b2 →
      0 ≤ k1 → 0 ≤ k2 →
      ∀ {S : State}, Valid S → Equilibrium S →
        S.col = col → mass S = m →
        bounce S k1 = b1 → bounce S k2 = b2 → False)
    ∧ ∀ {S : State}, Valid S → Equilibrium S →
        ∀ {w x : Rat},
        x ≠ w * (S.spread / S.comp) / carrier S →
        phase S w ≠ x := kill_criteria

theorem uniqueness_from_channels_challenge :
∀ {S T : State}, Valid S → Valid T →
      Equilibrium S → Equilibrium T →
      S.col = T.col → mass S = mass T →
      ∀ {k w : Rat}, 0 ≤ k → 0 < w →
      bounce S k = bounce T k →
      phase S w = phase T w →
      S.width = T.width ∧ carrier S = carrier T
        ∧ S.spread / S.comp = T.spread / T.comp
        ∧ sharp S = sharp T := uniqueness_from_channels

theorem scaling_degeneracy_challenge :
∀ {S : State}, Valid S → ∀ {t u : Rat},
      0 < t → 0 < u →
      Valid (scaled S t u)
        ∧ carrier (scaled S t u) = carrier S
        ∧ velocity (scaled S t u) = velocity S
        ∧ sharp (scaled S t u) = sharp S
        ∧ eqWidth (scaled S t u) = eqWidth S
        ∧ mass (scaled S t u) = mass S
        ∧ (∀ k : Rat,
            bounce (scaled S t u) k = bounce S k)
        ∧ (∀ w : Rat,
            phase (scaled S t u) w = phase S w)
        ∧ (Equilibrium S → Equilibrium (scaled S t u)) := scaling_degeneracy

theorem kernel_obstruction_challenge :
∀ {S : State}, Valid S → ∀ {k : Rat}, 0 < k →
      (1 + k * S.width) * (1 + k * S.width)
          ≠ 1 + (k * S.width) * (k * S.width)
        ∧ 0 < k * S.width := kernel_obstruction

theorem coupled_identification_capstone_challenge :
∀ {S : State}, Valid S → Equilibrium S →
      S.width = S.spread / S.comp
        ∧ (∀ {k1 k2 : Rat}, 0 ≤ k1 → 0 ≤ k2 →
            mass S * S.col
                * (k2 * bounce S k2
                  - k1 * bounce S k1)
              = bounce S k1 - bounce S k2)
        ∧ (∀ {w : Rat},
            phase S w * carrier S
              = w * (S.spread / S.comp))
        ∧ (∀ {k : Rat}, 0 < k →
            (1 + k * S.width) * (1 + k * S.width)
              ≠ 1 + (k * S.width) * (k * S.width))
        ∧ absR (velocity S) < carrier S := coupled_identification_capstone

