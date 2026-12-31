/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CoupledInterfaceIdentification.Dynamics

/-!
# Readout identification from the one coupled state

Candidate model only. Each channel is a defined
function of the coupled state, and each identification
below recovers a state quantity from that channel
alone: mass recovers the evolving width, bounce at
two wavenumbers recovers the same width with no sharp
amplitude needed, and phase recovers the carrier.
Because the width recovered is the dynamics width,
the channels must agree with each other and with
equilibrium; that agreement is the over-determination
proved in the falsification module.
-/

namespace LeanPool.CoupledInterfaceIdentification

public section

/-- Main: mass channel identifies the evolving width.
Mass times column is the width, mass is positive,
and two states with the same column and same mass
readout have the same width. -/
theorem mass_identifies_width :
    ∀ {S T : State}, Valid S → Valid T →
      mass S * S.col = S.width
        ∧ 0 < mass S
        ∧ (S.col = T.col → mass S = mass T →
            S.width = T.width) := by
  intro S T hS hT
  have hcol : S.col ≠ 0 := by
    have := hS.2.2.2.2.2.2.2; grind
  refine ⟨?_, mass_pos hS, ?_⟩
  · unfold mass; grind
  · intro hcolST hmass
    unfold mass at hmass
    rw [← hcolST] at hmass
    have h1 : S.width / S.col * S.col
        = T.width / S.col * S.col := by rw [hmass]
    grind

/-- Bounce at one wavenumber recovers the sharp
density contrast: bounce times load factor is sharp. -/
theorem bounce_recovers_sharp {S : State} (hS : Valid S)
    {k : Rat} (hk : 0 ≤ k) :
    bounce S k * (1 + k * S.width) = sharp S := by
  have hw : 0 < S.width := hS.2.2.2.2.2.2.1
  have hden : (0 : Rat) < 1 + k * S.width := by
    have h := Rat.mul_nonneg hk (by grind : (0:Rat) ≤ S.width)
    grind
  unfold bounce
  grind

/-- Main: bounce at two wavenumbers identifies the
evolving width with no sharp amplitude needed. The
difference of the two bounce readouts is the width
times an explicit readout combination, so whenever
that combination is nonzero the width is recovered
exactly from the two magnitudes alone. The recovered
width is the dynamics width, not a second declared
sigma. -/
theorem bounce_two_wavenumber_identifies_width :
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
        ∧ bounce S k2 * (1 + k2 * S.width) = sharp S := by
  intro S hS k1 k2 hk1 hk2
  have h1 := bounce_recovers_sharp hS hk1
  have h2 := bounce_recovers_sharp hS hk2
  refine ⟨?_, ?_, h1, h2⟩
  · grind
  · intro hne
    have hid : bounce S k1 - bounce S k2
        = S.width
          * (k2 * bounce S k2 - k1 * bounce S k1) := by
      grind
    rw [hid]
    grind

/-- Main: phase channel identifies the carrier.
Phase times carrier is frequency times the evolving
width, phase is positive at positive frequency, and
carrier is recovered exactly from phase and width.
The carrier recovered is the flux-over-density
carrier of the same state. -/
theorem phase_identifies_carrier :
    ∀ {S : State}, Valid S → ∀ {w : Rat}, 0 < w →
      phase S w * carrier S = w * S.width
        ∧ 0 < phase S w
        ∧ carrier S = w * S.width / phase S w
        ∧ tau S = S.width / carrier S := by
  intro S hS w hw
  have hcar : 0 < carrier S := carrier_pos hS
  have hwidth : 0 < S.width := hS.2.2.2.2.2.2.1
  have hphase : 0 < phase S w := by
    unfold phase
    exact Rat.mul_pos hw (tau_pos hS)
  refine ⟨?_, hphase, ?_, rfl⟩
  · unfold phase tau
    grind
  · have h1 : phase S w * carrier S = w * S.width := by
      unfold phase tau; grind
    grind

/-- Main: bounce sign and attenuation inside the
coupled state. At positive wavenumber the bounce
keeps the sharp sign exactly, is strictly attenuated
in magnitude when sharp is nonzero, and matched
densities give zero bounce at every wavenumber: the
equal-density null. -/
theorem bounce_sign_and_attenuation :
    ∀ {S : State}, Valid S → ∀ {k : Rat}, 0 < k →
      (0 < bounce S k ↔ 0 < sharp S)
        ∧ (bounce S k = 0 ↔ sharp S = 0)
        ∧ (sharp S ≠ 0 →
            absR (bounce S k) < absR (sharp S))
        ∧ (S.p = S.q → bounce S k = 0) := by
  intro S hS k hk
  have hw : 0 < S.width := hS.2.2.2.2.2.2.1
  have hden : (0 : Rat) < 1 + k * S.width := by
    have h := Rat.mul_pos hk hw; grind
  have hrec : bounce S k * (1 + k * S.width)
      = sharp S := bounce_recovers_sharp hS (by grind)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bounce
    rw [Rat.lt_div_iff hden]; grind
  · unfold bounce
    constructor <;> intro h <;> grind
  · intro hsharp
    by_cases hpos : 0 ≤ sharp S
    · have hb : 0 ≤ bounce S k := by
        unfold bounce
        exact div_nonneg_of_nonneg_of_pos hpos hden
      rw [absR_of_nonneg hb, absR_of_nonneg hpos]
      unfold bounce
      rw [Rat.div_lt_iff hden]
      have hkw : 0 < k * S.width := Rat.mul_pos hk hw
      have hsharppos : 0 < sharp S := by grind
      have h := Rat.mul_pos hsharppos hkw
      grind
    · have hb : bounce S k ≤ 0 := by
        have h := div_nonneg_of_nonneg_of_pos
          (show (0 : Rat) ≤ -sharp S by grind) hden
        have e : (-sharp S) / (1 + k * S.width)
            = -bounce S k := by
          unfold bounce
          rw [Rat.div_def, Rat.div_def]; grind
        grind
      rw [absR_of_nonpos hb,
        absR_of_nonpos (by grind : sharp S ≤ 0)]
      have e : -bounce S k
          = (-sharp S) / (1 + k * S.width) := by
        unfold bounce
        rw [Rat.div_def, Rat.div_def]; grind
      rw [e, Rat.div_lt_iff hden]
      have hkw : 0 < k * S.width := Rat.mul_pos hk hw
      have hsharppos : 0 < -sharp S := by grind
      have h := Rat.mul_pos hsharppos hkw
      grind
  · intro hpq
    have hsharp : sharp S = 0 := (sharp_bounds hS).2.2.2.mpr hpq
    unfold bounce
    rw [hsharp]; grind

/-- Main: phase coordinate equals magnitude load
exactly when frequency equals wavenumber times
carrier. Agreement between a phase scan and a
magnitude scan of the same coupled interface pins
the carrier relation with no refit; disagreement
kills that carrier relation for this state. -/
theorem phase_eq_load_iff_carrier_relation :
    ∀ {S : State}, Valid S → ∀ {k w : Rat},
      (phase S w = k * S.width ↔ w = k * carrier S) := by
  intro S hS k w
  have hw : 0 < S.width := hS.2.2.2.2.2.2.1
  have hcar : 0 < carrier S := carrier_pos hS
  unfold phase tau
  constructor <;> intro h
  · have h1 : w * (S.width / carrier S) * carrier S
        = k * S.width * carrier S := by rw [h]
    grind
  · rw [h]
    grind

end

end LeanPool.CoupledInterfaceIdentification
