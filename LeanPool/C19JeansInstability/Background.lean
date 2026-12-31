/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.AmplitudeTangent

/-! # The exact occupied background -/

@[expose] public section
namespace C19Jeans

open C19Core.CoarseGraining LeanDirac Complex
noncomputable section

/-- The native time step in the fixed dimensionless calculation. -/
def timeStep : ℝ := 1 / 19

/-- Matter occupancy required to keep the uniform regulator at rest. -/
def occupation (b : ℝ) : ℝ := -calibrationWell b

/-- The constant matter rate on the same occupied background. -/
def restRate (b : ℝ) : ℝ := occupation b + b

/-- Admissible occupied backgrounds with a stable positive matter carrier. -/
structure Background (b : ℝ) : Prop where
  positive : 0 < b
  belowVacuum : b < 361
  carrierBand : restRate b ≤ 361

/-- Positive matter amplitude of the exact uniform background. -/
def matterAmplitude (b : ℝ) : ℝ := Real.sqrt (occupation b)

/-- Positive regulator amplitude of the same background. -/
def chiAmplitude (b : ℝ) : ℝ := Real.sqrt b

/-- Positive native centered-step carrier. -/
def carrier (b : ℝ) : ℂ := harmonicPhaseStep timeStep (restRate b)

theorem occupation_pos {b : ℝ} (hb : b < 361) : 0 < occupation b := by
  unfold occupation calibrationWell
  have he : b - (19 : ℝ)^2 = -(361 - b) := by ring
  rw [he, Odd.neg_pow (by decide : Odd (5 : ℕ)), mul_neg, neg_div, neg_neg]
  have h : 0 < 361 - b := sub_pos.mpr hb
  positivity

theorem background_rate_pos {b : ℝ} (hb : Background b) : 0 < restRate b :=
  add_pos (occupation_pos hb.belowVacuum) hb.positive

theorem carrier_stable {b : ℝ} (hb : Background b) :
    0 ≤ centeredPhaseRateSq timeStep (restRate b) := by
  unfold centeredPhaseRateSq timeStep
  apply mul_nonneg (background_rate_pos hb).le
  norm_num
  linarith [hb.carrierBand]

theorem carrier_unit {b : ℝ} (hb : Background b) : normSq (carrier b) = 1 :=
  (harmonicPhaseStep_laws _ _ (carrier_stable hb)).1

theorem carrier_real {b : ℝ} (hb : Background b) : 1 / 2 ≤ (carrier b).re := by
  change 1 / 2 ≤ 1 - (1 / 19 : ℝ)^2 * restRate b / 2
  linarith [hb.carrierBand]

@[simp] theorem matter_sq {b : ℝ} (hb : Background b) :
    matterAmplitude b ^ 2 = occupation b :=
  Real.sq_sqrt (occupation_pos hb.belowVacuum).le

@[simp] theorem chi_sq {b : ℝ} (hb : Background b) : chiAmplitude b ^ 2 = b :=
  Real.sq_sqrt hb.positive.le

/-- Orthogonal Ψ and χ directors in the published polarized representation. -/
def layer {Site : Type} (u v : Site → ℂ) : State Site :=
  stateOfLayer (polarizedLayer u v fun _ => 0)

/-- Uniform occupied V3.7 orbit, with its regulator selected by the bare well. -/
def history {Site : Type} (b : ℝ) (n : ℕ) : State Site :=
  layer (fun _ => carrier b ^ n * (matterAmplitude b : ℂ))
    (fun _ => (chiAmplitude b : ℂ))

theorem stencil_const {Site : Type} (g : C19Lattice Site) (z : ℂ) (i : Site) :
    spectralRulerForce g (fun _ => z) i = 0 := by
  simp [spectralRulerForce]

theorem exact_history {Site : Type} [Fintype Site] (g : C19Lattice Site)
    {b : ℝ} (hb : Background b) (n : ℕ) :
    LeanGauge.advance timeStep (c19Bond g) (history b n) (history b (n + 1)) =
      history b (n + 2) := by
  let u : Site → ℂ := fun _ => 1
  have hn (i : Site) : normSq (u i) = 1 := by simp [u]
  have hs (i : Site) : spectralRulerForce g u i = -(0 : ℂ) * u i := by
    simp [u, stencil_const]
  have hs₂ (i : Site) : spectralRulerForce g (u*u) i = -(0 : ℂ) * (u*u) i := by
    simp [u, Pi.mul_def, stencil_const]
  have rates : polarizedRates (occupation b) b 0 0 0 0 0 = ⟨restRate b, 0, 0⟩ := by
    simp [polarizedRates, restRate, occupation]
  have good : let r := polarizedRates (occupation b) b 0 0 0 0 0
      0 ≤ centeredPhaseRateSq timeStep r.psi ∧
        0 ≤ centeredPhaseRateSq timeStep r.probe ∧
        0 ≤ centeredPhaseRateSq timeStep r.reference := by
    rw [rates]
    exact ⟨carrier_stable hb, by simp [centeredPhaseRateSq], by simp [centeredPhaseRateSq]⟩
  have h := polarized_history_exact g u u u (occupation b) b 0 0 0 0 0 timeStep
    (occupation_pos hb.belowVacuum).le hb.positive.le le_rfl hn hn hn hs hs hs₂ hs₂ n good
  have zeroClock : harmonicPhaseStep timeStep 0 = 1 := by
    apply Complex.ext <;> simp [harmonicPhaseStep, centeredPhaseRateSq]
  simpa [history, layer, polarizedHistory, rates, restRate, carrier, clockAmplitude,
    matterAmplitude, chiAmplitude, u, zeroClock] using h

theorem occupied_seed : Background 289 := by
  constructor <;> norm_num [restRate, occupation, calibrationWell]

end
end C19Jeans
