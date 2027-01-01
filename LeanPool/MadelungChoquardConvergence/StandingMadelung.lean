/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.ContinuumStress
public import LeanPool.SchrodingerPoissonConvergence.ChoquardLiveConvergence

/-! # Madelung closure for the available standing limit -/

@[expose] public section

namespace C19Madelung

open Complex Filter C19SchrodingerPoisson C19Core.CoarseGraining
open LeanGauge.Matter (cross)
open scoped Topology
noncomputable section

/-- The square-root form of the quantum stress, with explicit derivative
values. Here r is the nonzero density amplitude, rho = r². -/
theorem quantumStress_amplitude (r ra rb rab : ℝ) (hr : r ≠ 0) :
    (kinetic / 2) * ((2 * r * ra) * (2 * r * rb) / r ^ 2 -
      2 * (ra * rb + r * rab)) = kinetic * (ra * rb - r * rab) := by
  field_simp [hr]
  ring

/-- Differentiating the Bohm potential gives the divergence of this
amplitude stress once the two mixed Hessian terms cancel. -/
theorem quantumStress_divergence_bohm {r L : ℝ → ℝ} {t dr dL : ℝ}
    (hr : HasDerivAt r dr t) (hL : HasDerivAt L dL t) (h0 : r t ≠ 0) :
    HasDerivAt (fun x => -kinetic * L x / r x)
      (kinetic * (dr * L t - r t * dL) / (r t) ^ 2) t := by
  have h := (hL.const_mul (-kinetic)).div hr h0
  convert h using 1
  ring

/-- Bohm potential computed from the standing matter amplitude. -/
def standingBohm (A : MacroPoint → ℝ) (x : MacroPoint) : ℝ :=
  -kinetic * continuumLap A x / A x

/-- The nonzero region of any certified standing profile has zero flow
and the exact hydrostatic potential balance. The Poisson equation is
for the same A and V as the standing Schrödinger equation. -/
theorem standing_madelung_at {A V : MacroPoint → ℝ} {freq C : ℝ}
    (H : StandingWeightedProfile A V freq C) (x : MacroPoint) (hx : A x ≠ 0) :
    V x + standingBohm A x = freq ∧
      12 * continuumLap V x = 19 * (A x) ^ 2 := by
  constructor
  · unfold standingBohm kinetic
    field_simp [hx]
    linear_combination -(1 / 2 : ℝ) * H.matterEq x
  · exact sub_eq_zero.mp (H.regulatorEq x)

theorem standing_zero_current (phase : ℂ) (r dr : ℝ) :
    cross (phase * (r : ℂ)) (phase * (dr : ℂ)) = 0 := by
  simp [cross, Complex.mul_re, Complex.mul_im]
  ring

/-- Along any material-profile line with nonzero amplitude at the base
point, the χ force and the derivative of the Bohm potential cancel. -/
theorem standing_force_balance {A V : MacroPoint → ℝ} {freq C : ℝ}
    (H : StandingWeightedProfile A V freq C) {line : ℝ → MacroPoint} {t dv : ℝ}
    (hline : ContinuousAt line t) (hx : A (line t) ≠ 0)
    (hV : HasDerivAt (fun s => V (line s)) dv t) :
    HasDerivAt (fun s => standingBohm A (line s)) (-dv) t := by
  have hnonzero := (H.matterSmooth.continuous.continuousAt.comp hline).eventually_ne hx
  have heq : (fun s => standingBohm A (line s)) =ᶠ[𝓝 t] (fun s => freq - V (line s)) := by
    filter_upwards [hnonzero] with s hs
    have ht := (standing_madelung_at H (line s) hs).1
    linarith
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  have h := (hasDerivAt_const t freq).sub hV
  change HasDerivAt (fun s => freq - V (line s)) (0 - dv) t at h
  simpa only [zero_sub] using h

/-- One nonzero Choquard profile obeys the standing balance everywhere
that its density is positive. Its fields are the profiles selected and
evolved in the native standing convergence theorem. -/
theorem choquard_standing_madelung :
    ∃ a > 0, ∃ t₀ : ℝ, ∃ L > 1, ∃ C ≥ 0,
      let A := choquardMatterProfile a t₀
      let V := choquardRegulatorProfile a t₀ L
      StandingWeightedProfile A V (choquardFrequency L) C ∧
      (∀ x, A x ≠ 0 → V x + standingBohm A x = choquardFrequency L) ∧
      (∀ x, 12 * continuumLap V x = 19 * (A x) ^ 2) ∧
      ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
        ∀ T : ℝ, 0 ≤ T → ∃ K > 0, ∃ eta > 0,
          ∀ t h : ℝ, 0 < t → t ≤ eta → 0 < h → h ≤ 1 / 32 → h ≤ t ^ 2 →
            let m := b * t
            let freq := choquardFrequency L
            let p := matter (m ^ 4) (realSample (m ^ 2) A)
            let c := regulator (m ^ 4) (fun i => V (samplePoint (m ^ 2) i))
            let w := standingRoot h (361 + 38 * m ^ 4 * freq)
            let live := standingLive h w p c
            let ref := standingReference w p c
            ‖p 0‖ / t ^ 4 = (6 * Real.sqrt 2 / 19) * b ^ 4 * a ∧
            ∀ n : ℕ, (n : ℝ) * (h * t ^ 4) ≤ T → ∀ i,
              ‖((live n).1 i - (ref n).1 i) / (t : ℂ) ^ 4‖ ≤ K * t ∧
              ‖((live n).2 i - (ref n).2 i) / (t : ℂ) ^ 4‖ ≤ K * t := by
  obtain ⟨a, ha, t₀, L, hL, C, hC, H, b, hb, hb₁, htrack⟩ :=
    choquard_live_slow_time_convergence
  refine ⟨a, ha, t₀, L, hL, C, hC, H, fun x hx => (standing_madelung_at H x hx).1,
    fun x => sub_eq_zero.mp (H.regulatorEq x), b, hb, hb₁, ?_⟩
  intro T hT
  obtain ⟨K, hK, eta, hEta, h⟩ := htrack T hT
  refine ⟨K, hK, eta, hEta, ?_⟩
  intro t dt ht htEta hdt hsmall hdtMesh
  obtain ⟨hcenter, hfields⟩ := h t dt ht htEta hdt hsmall hdtMesh
  exact ⟨hcenter, fun n hn i => ⟨(hfields n hn i).1, (hfields n hn i).2.1⟩⟩

end
end C19Madelung
