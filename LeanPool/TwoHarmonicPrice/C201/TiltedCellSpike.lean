/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201.NilpotentTransfer
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The literal C201 tilted-cell pulse

`(f,p,g)` means `(f,m' f',exp(i n y))`. The real-linear operator `cellA`
and nilpotent `cellJ` are exactly those obtained from
`-m' f'' - b f' + (rho + epsilon*n²) f = rho*g`.
The local transfer theorem allows a genuine ODE solution as input. It does
not assert existence of the twisted-boundary solution or a Markov process.
-/

@[expose] public section

noncomputable section

open Set

namespace C201.TiltedCell

/-- Stores the complex solution value, momentum, and source of a tilted mode. -/
abbrev State :=
  ℂ × (ℂ × ℂ)

/-- Projects the tilted mode onto its solution value by a continuous real linear map. -/
def fCoord : State →L[ℝ] ℂ :=
  ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
/-- Projects the tilted mode onto its momentum by a continuous real linear map. -/
def pCoord : State →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
/-- Projects the tilted mode onto its source by a continuous real linear map. -/
def gCoord : State →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

/-- The actual source-coupling pulse: `J(f,p,g)=(0,f-g,0)`. -/
def cellJ : State →L[ℝ] State :=
  (0 : State →L[ℝ] ℂ).prod ((fCoord - gCoord).prod 0)

@[simp]
theorem cellJ_apply (v : State) : cellJ v = (0, v.1 - v.2.2, 0) :=
  rfl

theorem cellJ_nilpotent (v : State) : cellJ (cellJ v) = 0 := by simp

/-- The exact positive-elliptic mode's constant coefficient, with no density division. -/
def cellA (m b ε : ℝ) (n : ℤ) : State →L[ℝ] State :=
  (((m : ℂ)⁻¹) • pCoord).prod
    (((((ε * (n : ℝ) ^ 2 : ℝ) : ℂ) • fCoord) - (((b / m : ℝ) : ℂ) • pCoord)).prod
      ((Complex.I * (n : ℂ)) • gCoord))

@[simp]
theorem cellA_apply (m b ε : ℝ) (n : ℤ) (v : State) :
    cellA m b ε n v =
      ((m : ℂ)⁻¹ * v.2.1, ((ε * (n : ℝ) ^ 2 : ℝ) : ℂ) * v.1 - ((b / m : ℝ) : ℂ) * v.2.1,
        (Complex.I * (n : ℂ)) * v.2.2) :=
  rfl

/-- Literal coordinate readback of the mode equation. -/
theorem cellODE_readback (m b ε ρ : ℝ) (n : ℤ) (v : State) :
    cellA m b ε n v + ρ • cellJ v =
      ((m : ℂ)⁻¹ * v.2.1,
        -((b / m : ℝ) : ℂ) * v.2.1 + ((ε * (n : ℝ) ^ 2 : ℝ) : ℂ) * v.1 +
          (ρ : ℂ) * (v.1 - v.2.2),
        (Complex.I * (n : ℂ)) * v.2.2) := by
  ext <;> simp [cellA_apply, cellJ_apply, Complex.real_smul, sub_eq_add_neg, add_comm]
  ring

theorem cellShear_readback (q : ℝ) (v : State) :
    SpikeTransfer.shear cellJ q v = (v.1, v.2.1 + (q : ℂ) * (v.1 - v.2.2), v.2.2) := by
  ext <;> simp [SpikeTransfer.shear_apply, Complex.real_smul]

/-- Explicit mass-dependent factors; they are independent of the spike height and width. -/
def pulseFactor (L : ℝ) : ℝ :=
  1 + L * ‖cellJ‖
/-- Gives the pulse growth bound as the squared mass factor times the operator norm. -/
def pulseRate (m b ε : ℝ) (n : ℤ) (L : ℝ) : ℝ :=
  (pulseFactor L) ^ 2 * ‖cellA m b ε n‖

/-- The exact three-coordinate cell transfer, including the derivative jump.
In the limit of vanishing width its right-hand side tends to zero for fixed
cell parameters and bounded initial state.
-/
theorem cell_endpoint_transfer_bound (m b ε : ℝ) (n : ℤ) {q ρ : ℝ → ℝ} {U : ℝ → State}
    {a z L : ℝ} (haz : a ≤ z) (hL : 0 ≤ L) (hqa : q a = 0) (hqz : q z = L)
    (hq : ∀ t ∈ Icc a z, HasDerivAt q (ρ t) t)
    (hU : ∀ t ∈ Icc a z, HasDerivAt U (cellA m b ε n (U t) + ρ t • cellJ (U t)) t)
    (hmass : ∀ t ∈ Icc a z, |q t| ≤ L) :
    ‖U z - ((U a).1, (U a).2.1 + (L : ℂ) * ((U a).1 - (U a).2.2), (U a).2.2)‖ ≤
      pulseFactor L * pulseRate m b ε n L * ‖U a‖ * Real.exp (pulseRate m b ε n L * (z - a)) *
        (z - a) := by
  simpa only [pulseFactor, pulseRate, ← SpikeTransfer.shear_apply, cellShear_readback] using
    SpikeTransfer.endpoint_transfer_bound (cellA m b ε n) cellJ cellJ_nilpotent haz hL hqa hqz
      hq hU hmass

/-- Uniform control *inside* the pulse. The first component is unchanged by a
nilpotent shear, so its value varies by `O(width)` while momentum stays bounded.
This is the local estimate needed when integrating the value against the density.
-/
theorem cell_partial_pulse_bound (m b ε : ℝ) (n : ℤ) {q ρ : ℝ → ℝ} {U : ℝ → State} {a z L : ℝ}
    (haz : a ≤ z) (hL : 0 ≤ L) (hqa : q a = 0) (hq : ∀ t ∈ Icc a z, HasDerivAt q (ρ t) t)
    (hU : ∀ t ∈ Icc a z, HasDerivAt U (cellA m b ε n (U t) + ρ t • cellJ (U t)) t)
    (hmass : ∀ t ∈ Icc a z, |q t| ≤ L) :
    ∀ t ∈ Icc a z,
      ‖(U t).2.1‖ ≤ pulseFactor L * ‖U a‖ * Real.exp (pulseRate m b ε n L * (z - a)) ∧
        ‖(U t).1 - (U a).1‖ ≤
          pulseFactor L * pulseRate m b ε n L * ‖U a‖ *
              Real.exp (pulseRate m b ε n L * (z - a)) *
            (t - a) := by
  intro t ht
  obtain ⟨hstate, herror⟩ :=
    SpikeTransfer.pulse_bounds (cellA m b ε n) cellJ cellJ_nilpotent haz hL hqa hq hU hmass t
      ht
  constructor
  · exact ((norm_fst_le (U t).2).trans (norm_snd_le (U t))).trans hstate
  · have hf := norm_fst_le (U t - SpikeTransfer.shear cellJ (q t) (U a))
    simpa only [Prod.fst_sub, cellShear_readback, pulseFactor, pulseRate] using
      hf.trans herror

end C201.TiltedCell
