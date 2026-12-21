/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.BondGraphs.Energy

/-!
# Two bond graphs: a series RLC circuit and a DC motor

## Series RLC circuit

A voltage source `V`, a resistor `R`, an inductor `L` and a capacitor `C` in series share their
current: their four bonds meet at a single `1`-junction. With current `i` and capacitor voltage
`v`, the junction law (the efforts balance) is Kirchhoff's voltage law
`L i' = V - R i - v`, and the capacitor law is `C v' = i`. The stored energy is
`(L i² + C v²) / 2` (`rlcEnergy`). We prove:

* `rlc_power_balance`: the power entering the four elements sums to zero;
* `rlc_energy_balance`: the energy changes at the rate `V i - R i²`;
* `deriv_rlcEnergy_le`: the differential dissipation inequality for `R ≥ 0` bounds the
  energy derivative by the supplied power `V i`;
* `antitone_rlcEnergy`: without a source, the energy is nonincreasing if `R ≥ 0` and the
  circuit evolution satisfies the stated laws at every time.

## DC motor

An armature circuit (source `V`, resistance `R`, inductance `L`) drives through a gyrator of
constant `k` a rotor of inertia `J` with viscous friction `b` and load torque `τ`. Two
`1`-junctions (common current `i`, common angular velocity `ω`) are linked by the gyrator,
whose efforts entering the gyrator are `k ω` on the electrical side and `-(k i)` on the
mechanical side. The junction laws are `L i' = V - R i - k ω` and
`J ω' = k i - b ω - τ`. The stored energy is `(L i² + J ω²) / 2` (`dcMotorEnergy`). We prove:

* `gyrator_power`: the gyrator conserves power;
* `dcMotor_power_balance`: the power entering the six elements sums to zero;
* `dcMotor_energy_balance`: the energy changes at the rate `V i - R i² - b ω² - τ ω`;
* `deriv_dcMotorEnergy_le`: the differential dissipation inequality for `R, b ≥ 0` bounds the
  energy derivative by the net supplied power `V i - τ ω`.
-/

@[expose] public section

noncomputable section

namespace LeanPool.BondGraphs

section RLC

/-- The energy `(L i² + C v²) / 2` stored in a series RLC circuit with current `i` and
capacitor voltage `v`. -/
def rlcEnergy (L C : ℝ) (i v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (L * (i t * i t) + C * (v t * v t)) / 2

/-- The `1`-junction of a series RLC circuit conserves power: with the common current `i` and
the efforts `-V`, `R i`, `L i'`, `v` on the source, resistor, inductor and capacitor bonds, the
total power vanishes. -/
theorem rlc_power_balance {L R : ℝ} {V i v : ℝ → ℝ} {t i' : ℝ}
    (hL : L * i' = V t - R * i t - v t) :
    i t * -V t + i t * (R * i t) + i t * (L * i') + i t * v t = 0 := by
  linear_combination i t * hL

/-- **Energy balance of a series RLC circuit.** -/
theorem rlc_energy_balance {L C R : ℝ} {V i v : ℝ → ℝ} {t i' v' : ℝ}
    (hi : HasDerivAt i i' t) (hv : HasDerivAt v v' t)
    (hL : L * i' = V t - R * i t - v t) (hC : C * v' = i t) :
    HasDerivAt (rlcEnergy L C i v) (V t * i t - R * (i t * i t)) t := by
  have h := (((hi.fun_mul hi).const_mul L).fun_add ((hv.fun_mul hv).const_mul C)).div_const 2
  refine h.congr_deriv ?_
  linear_combination i t * hL + v t * hC

/-- **Differential dissipation inequality for a series RLC circuit.** When the circuit laws
hold at the given time and the resistance is nonnegative, the stored energy derivative is at
most the supplied power `V i`. -/
theorem deriv_rlcEnergy_le {L C R : ℝ} {V i v : ℝ → ℝ} {t i' v' : ℝ} (hR : 0 ≤ R)
    (hi : HasDerivAt i i' t) (hv : HasDerivAt v v' t)
    (hL : L * i' = V t - R * i t - v t) (hC : C * v' = i t) :
    deriv (rlcEnergy L C i v) t ≤ V t * i t := by
  rw [(rlc_energy_balance hi hv hL hC).deriv]
  linarith [mul_nonneg hR (mul_self_nonneg (i t))]

/-- **Free decay of a series RLC circuit.** Without a source and with nonnegative
resistance, the stored energy is nonincreasing when the circuit laws hold at every time. -/
theorem antitone_rlcEnergy {L C R : ℝ} {i v i' v' : ℝ → ℝ} (hR : 0 ≤ R)
    (hi : ∀ t, HasDerivAt i (i' t) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hL : ∀ t, L * i' t = -(R * i t) - v t) (hC : ∀ t, C * v' t = i t) :
    Antitone (rlcEnergy L C i v) := by
  have hE : ∀ t, HasDerivAt (rlcEnergy L C i v) (0 * i t - R * (i t * i t)) t := fun t =>
    rlc_energy_balance (V := fun _ => 0) (hi t) (hv t)
      (by linarith [hL t] : L * i' t = 0 - R * i t - v t) (hC t)
  refine antitone_of_deriv_nonpos (fun t => (hE t).differentiableAt) fun t => ?_
  rw [(hE t).deriv]
  linarith [mul_nonneg hR (mul_self_nonneg (i t))]

end RLC

section Motor

/-- The energy `(L i² + J ω²) / 2` stored in a DC motor with armature current `i` and angular
velocity `ω`. -/
def dcMotorEnergy (L J : ℝ) (i ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  (L * (i t * i t) + J * (ω t * ω t)) / 2

/-- A gyrator of constant `k` conserves power: with flows `i`, `ω` and efforts `k ω`, `-(k i)`
on its two bonds, the total power vanishes. -/
theorem gyrator_power (k i ω : ℝ) : i * (k * ω) + ω * -(k * i) = 0 := by
  ring

/-- The junction structure of a DC motor conserves power: the power entering the source, the
armature resistance and inductance, the rotor inertia, the friction and the load sums to
zero. -/
theorem dcMotor_power_balance {L J R b k : ℝ} {V τ i ω : ℝ → ℝ} {t i' ω' : ℝ}
    (hL : L * i' = V t - R * i t - k * ω t) (hJ : J * ω' = k * i t - b * ω t - τ t) :
    i t * -V t + i t * (R * i t) + i t * (L * i') + ω t * (J * ω') + ω t * (b * ω t) +
      ω t * τ t = 0 := by
  linear_combination i t * hL + ω t * hJ

/-- **Energy balance of a DC motor.** -/
theorem dcMotor_energy_balance {L J R b k : ℝ} {V τ i ω : ℝ → ℝ} {t i' ω' : ℝ}
    (hi : HasDerivAt i i' t) (hω : HasDerivAt ω ω' t)
    (hL : L * i' = V t - R * i t - k * ω t) (hJ : J * ω' = k * i t - b * ω t - τ t) :
    HasDerivAt (dcMotorEnergy L J i ω)
      (V t * i t - R * (i t * i t) - b * (ω t * ω t) - τ t * ω t) t := by
  have h := (((hi.fun_mul hi).const_mul L).fun_add ((hω.fun_mul hω).const_mul J)).div_const 2
  refine h.congr_deriv ?_
  linear_combination i t * hL + ω t * hJ

/-- **Differential dissipation inequality for a DC motor.** When the motor equations hold at
the given time and resistance and friction are nonnegative, the stored energy derivative is at
most the net supplied power `V i - τ ω`. -/
theorem deriv_dcMotorEnergy_le {L J R b k : ℝ} {V τ i ω : ℝ → ℝ} {t i' ω' : ℝ}
    (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hi : HasDerivAt i i' t) (hω : HasDerivAt ω ω' t)
    (hL : L * i' = V t - R * i t - k * ω t) (hJ : J * ω' = k * i t - b * ω t - τ t) :
    deriv (dcMotorEnergy L J i ω) t ≤ V t * i t - τ t * ω t := by
  rw [(dcMotor_energy_balance hi hω hL hJ).deriv]
  linarith [mul_nonneg hR (mul_self_nonneg (i t)), mul_nonneg hb (mul_self_nonneg (ω t))]

end Motor

end LeanPool.BondGraphs
