/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CoupledInterfaceIdentification.Readouts

/-!
# Over-determination, kill criteria, uniqueness,
# degeneracy, and kernel obstruction

Candidate model only. At equilibrium the coupled
state has its width forced by spreading over
compression and its carrier forced by fluxes over
densities, so the three channels have no free
parameter left to absorb a disagreement. Measured
mass, bounce, and phase readouts must satisfy the
explicit relations below; violating one means no
valid equilibrium coupled state produced them. That
is the falsifiable content. Uniqueness and scaling
degeneracy state exactly what the channels do and
do not identify.
-/

namespace LeanPool.CoupledInterfaceIdentification

public section

/-- Main: over-determination consistency at
equilibrium. Mass and two-wavenumber bounce obey an
explicit relation with no sharp amplitude and no
width left free; phase is forced to frequency times
equilibrium width over carrier; bounce at equilibrium
recovers the density contrast at the forced width.
Any two channels predict the third with no refit. -/
theorem overdetermination_consistency :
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
            = sharp S := by
  intro S hS heq k1 k2 w hk1 hk2
  have hwidth : S.width = eqWidth S :=
    (equilibrium_characterization hS).1.mp heq
  have hmass : mass S * S.col = S.width :=
    (mass_identifies_width hS hS).1
  have hbid := (bounce_two_wavenumber_identifies_width
    hS hk1 hk2).1
  have hcar : carrier S * (S.p + S.q) = S.f + S.g :=
    (carrier_velocity_decomposition hS).1
  have hcar0 : carrier S ≠ 0 := by
    have := carrier_pos hS; grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmass]; exact hbid.symm
  · unfold eqWidth at hwidth
    unfold phase tau
    rw [← hwidth]; grind
  · have hphase : phase S w * carrier S
        = w * (S.spread / S.comp) := by
      unfold eqWidth at hwidth
      unfold phase tau
      rw [← hwidth]; grind
    have h1 : phase S w * (carrier S * (S.p + S.q))
        = w * (S.spread / S.comp) * (S.p + S.q) := by
      rw [← hphase]; grind
    rw [hcar] at h1
    grind
  · have hrec := bounce_recovers_sharp hS hk1
    unfold eqWidth at hwidth
    rw [← hwidth]
    exact hrec

/-- Main: kill criteria. If measured mass and bounce
readouts violate the consistency relation at a known
column, no valid equilibrium coupled state with that
column produced them. If a measured phase differs
from the forced equilibrium prediction, no valid
equilibrium coupled state with those dynamics
parameters produced it. Violation kills the coupled
model for that interface; there is no parameter left
to refit. -/
theorem kill_criteria :
    (∀ {col m b1 b2 k1 k2 : Rat},
      m * col * (k2 * b2 - k1 * b1) ≠ b1 - b2 →
      0 ≤ k1 → 0 ≤ k2 →
      ∀ {S : State}, Valid S → Equilibrium S →
        S.col = col → mass S = m →
        bounce S k1 = b1 → bounce S k2 = b2 → False)
    ∧ ∀ {S : State}, Valid S → Equilibrium S →
        ∀ {w x : Rat},
        x ≠ w * (S.spread / S.comp) / carrier S →
        phase S w ≠ x := by
  refine ⟨?_, ?_⟩
  · intro col m b1 b2 k1 k2 hviol hk1 hk2 S hS heq
      hcol hmass hb1 hb2
    -- The identity itself needs no sign on wavenumbers:
    -- it is the two-wavenumber identity of the state.
    have hmass' : mass S * S.col = S.width :=
      (mass_identifies_width hS hS).1
    have hrec1 : bounce S k1 * (1 + k1 * S.width)
        = sharp S := bounce_recovers_sharp hS hk1
    have hrec2 : bounce S k2 * (1 + k2 * S.width)
        = sharp S := bounce_recovers_sharp hS hk2
    have hid : bounce S k1 - bounce S k2
        = S.width
          * (k2 * bounce S k2 - k1 * bounce S k1) := by
      grind
    apply hviol
    rw [← hmass, ← hcol, ← hb1, ← hb2, hmass']
    exact hid.symm
  · intro S hS heq w x hx hphase
    apply hx
    have hwidth : S.width = eqWidth S :=
      (equilibrium_characterization hS).1.mp heq
    rw [← hphase]
    unfold eqWidth at hwidth
    unfold phase tau
    rw [← hwidth]
    have hcar0 : carrier S ≠ 0 := by
      have := carrier_pos hS; grind
    grind

/-- Main: uniqueness from the channels. Two valid
equilibrium states with the same column agreeing on
mass, bounce at one wavenumber, and phase at a
positive frequency agree on width, carrier,
equilibrium ratio spreading over compression, and
sharp density contrast. The channels identify the
coupled state up to the scaling degeneracy below. -/
theorem uniqueness_from_channels :
    ∀ {S T : State}, Valid S → Valid T →
      Equilibrium S → Equilibrium T →
      S.col = T.col → mass S = mass T →
      ∀ {k w : Rat}, 0 ≤ k → 0 < w →
      bounce S k = bounce T k →
      phase S w = phase T w →
      S.width = T.width ∧ carrier S = carrier T
        ∧ S.spread / S.comp = T.spread / T.comp
        ∧ sharp S = sharp T := by
  intro S T hS hT heqS heqT hcol hmass k w hk hw
    hbounce hphase
  have hwidth : S.width = T.width :=
    (mass_identifies_width hS hT).2.2 hcol hmass
  have hcarS : phase S w * carrier S = w * S.width :=
    (phase_identifies_carrier hS hw).1
  have hcarT : phase T w * carrier T = w * T.width :=
    (phase_identifies_carrier hT hw).1
  have hphasepos : 0 < phase S w :=
    (phase_identifies_carrier hS hw).2.1
  have hcarrier : carrier S = carrier T := by
    have h1 : phase S w * carrier S
        = phase S w * carrier T := by
      rw [hcarS, hphase, hcarT, hwidth]
    grind
  have heqwidthS : S.width = S.spread / S.comp := by
    have h := (equilibrium_characterization hS).1.mp heqS
    unfold eqWidth at h; exact h
  have heqwidthT : T.width = T.spread / T.comp := by
    have h := (equilibrium_characterization hT).1.mp heqT
    unfold eqWidth at h; exact h
  have hsharp : sharp S = sharp T := by
    have h1 := bounce_recovers_sharp hS hk
    have h2 := bounce_recovers_sharp hT hk
    rw [hbounce, hwidth] at h1
    rw [← h1, h2]
  exact ⟨hwidth, hcarrier,
    by rw [← heqwidthS, ← heqwidthT, hwidth], hsharp⟩

/-- Scaled state: densities and fluxes scaled by
`t`, compression and spreading scaled by `u`, width
and column carried. -/
@[expose] def scaled (S : State) (t u : Rat) : State :=
  { p := t * S.p, q := t * S.q, f := t * S.f,
    g := t * S.g, comp := u * S.comp,
    spread := u * S.spread, width := S.width,
    col := S.col }

/-- Main: constructive scaling degeneracy. Scaling
densities and fluxes together and compression and
spreading together gives a distinct valid state with
identical carrier, velocity, sharp contrast,
equilibrium width, and identical mass, bounce, and
phase readouts, and equilibrium is preserved. The
channels identify ratios, never the individual
densities, fluxes, compression, or spreading. -/
theorem scaling_degeneracy :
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
        ∧ (Equilibrium S → Equilibrium (scaled S t u)) := by
  intro S hS t u ht hu
  obtain ⟨hp, hq, hf, hg, hc, hs, hw, hcol⟩ := hS
  have ht0 : t ≠ 0 := by grind
  have hu0 : u ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · unfold scaled Valid
    exact ⟨Rat.mul_pos ht hp, Rat.mul_pos ht hq,
      Rat.mul_pos ht hf, Rat.mul_pos ht hg,
      Rat.mul_pos hu hc, Rat.mul_pos hu hs, hw, hcol⟩
  · unfold carrier scaled; grind
  · unfold velocity scaled; grind
  · unfold sharp scaled; grind
  · unfold eqWidth scaled; grind
  · intro k
    unfold bounce scaled sharp
    grind
  · intro w
    unfold phase tau carrier scaled
    grind
  · intro heq
    unfold Equilibrium at heq ⊢
    rw [step_width] at heq
    rw [step_width]
    unfold scaled
    have hscaled : u * ((1 - S.comp) * S.width + S.spread)
        = u * S.width := by rw [heq]
    grind

/-- Main: kernel obstruction inside the coupled
dynamics. At positive wavenumber and positive
evolving width, the magnitude ansatz denominator
`(1 + k * width) ^ 2` and the Laplace denominator
`1 + (k * width) ^ 2` cannot agree, so at most one
kernel is exact for this state and the phase channel
decides. They agree only at zero load, which a valid
state at positive wavenumber never reaches. -/
theorem kernel_obstruction :
    ∀ {S : State}, Valid S → ∀ {k : Rat}, 0 < k →
      (1 + k * S.width) * (1 + k * S.width)
          ≠ 1 + (k * S.width) * (k * S.width)
        ∧ 0 < k * S.width := by
  intro S hS k hk
  have hw : 0 < S.width := hS.2.2.2.2.2.2.1
  have hload : 0 < k * S.width := Rat.mul_pos hk hw
  refine ⟨?_, hload⟩
  intro h
  grind

/-- Main: capstone. One coupled state, equilibrium
forced, three channels over-determining it, kill
criteria with no refit, uniqueness up to scaling
degeneracy, and kernel obstruction at positive load.
Candidate only: sigma and carrier are identified
inside the model, not derived from nature, and
nothing is measured. -/
theorem coupled_identification_capstone :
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
        ∧ absR (velocity S) < carrier S := by
  intro S hS heq
  have hwidth : S.width = eqWidth S :=
    (equilibrium_characterization hS).1.mp heq
  refine ⟨?_, ?_, ?_, ?_,
    (carrier_velocity_decomposition hS).2.2.2.2.2⟩
  · unfold eqWidth at hwidth; exact hwidth
  · intro k1 k2 hk1 hk2
    exact (overdetermination_consistency (w := 0)
      hS heq hk1 hk2).1
  · intro w
    exact (overdetermination_consistency (k1 := 0)
      (k2 := 0) hS heq (by grind) (by grind)).2.1
  · intro k hk
    exact (kernel_obstruction hS hk).1

end

end LeanPool.CoupledInterfaceIdentification
