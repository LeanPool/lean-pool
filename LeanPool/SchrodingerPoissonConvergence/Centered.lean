/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Scaling

/-! # Residuals in the centered update after removal of the discrete carrier -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining Complex
noncomputable section

variable {Site : Type}

/-- Unit matter carrier with the trace and frequency of the native rest update. -/
structure Carrier (h : ℝ) (z : ℂ) (mu : ℝ) : Prop where
  unit : ‖z‖ = 1
  trace : z + star z = 2 - (h : ℂ) ^ 2 * 361
  skew : z - star z = (h : ℂ) * (-2 * I * (mu : ℂ))

/-- Magnitude of the rest carrier's centered phase rate. -/
def carrierFrequency (h : ℝ) : ℝ := Real.sqrt (centeredPhaseRateSq h 361)

/-- One native step of the negative-frequency rest carrier used for demodulation. -/
def carrierStep (h : ℝ) : ℂ := star (harmonicPhaseStep h 361)

theorem carrier_exact (h : ℝ) (hst : 0 ≤ centeredPhaseRateSq h 361) :
    Carrier h (carrierStep h) (carrierFrequency h) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [carrierStep, norm_star]
    have hu := (harmonicPhaseStep_laws h 361 hst).1
    rw [Complex.normSq_eq_norm_sq] at hu
    nlinarith [norm_nonneg (harmonicPhaseStep h 361)]
  · apply Complex.ext <;>
      simp [carrierStep, harmonicPhaseStep, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  · apply Complex.ext <;>
      simp [carrierStep, carrierFrequency, harmonicPhaseStep, Complex.mul_re, Complex.mul_im]
    ring

theorem carrier_frequency_error (h : ℝ) (hst : 0 ≤ centeredPhaseRateSq h 361) :
    |carrierFrequency h - 19| ≤ (6859 / 4 : ℝ) * h ^ 2 := by
  have hm : 0 ≤ carrierFrequency h := Real.sqrt_nonneg _
  have hs : (carrierFrequency h) ^ 2 = 361 - (130321 / 4 : ℝ) * h ^ 2 := by
    unfold carrierFrequency
    rw [Real.sq_sqrt hst]
    unfold centeredPhaseRateSq
    ring
  have hu : carrierFrequency h ≤ 19 := by nlinarith [sq_nonneg h]
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  nlinarith [mul_nonneg hm (sub_nonneg.mpr hu)]

/-- One centered defect in the frame whose current carrier phase is one. -/
def psiDefect (g : C19Lattice Site) (h e : ℝ) (z : ℂ)
    (prev A next : Profile Site) (V : Site → ℝ) (i : Site) : ℂ :=
  (e : ℂ) * z * next i -
    scalarCenteredStep h ((e : ℂ) * star z * prev i) (matter e A i)
      (psiForce g (matter e A) (regulator e V) i)

/-- The regulator is evaluated on the same middle layer as the matter row. -/
def chiDefect (g : C19Lattice Site) (h e : ℝ)
    (A : Profile Site) (prev V next : Site → ℝ) (i : Site) : ℂ :=
  regulator e next i -
    scalarCenteredStep h (regulator e prev i) (regulator e V i)
      (chiForce g (matter e A) (regulator e V) i)

theorem defects_from_native_step [Fintype Site] (g : C19Lattice Site) (h e : ℝ) (z : ℂ)
    (prev A next : Profile Site) (oldV V newV : Site → ℝ) (i : Site) :
    let old := stateOfLayer (layer (fun j => (e : ℂ) * star z * prev j) (regulator e oldV))
    let now := stateOfLayer (layer (matter e A) (regulator e V))
    let proposed := layer (fun j => (e : ℂ) * z * next j) (regulator e newV)
    let advanced := vectorLayer (LeanGauge.advance h (c19Bond g) old now)
    ((proposed i).1 0 - (advanced i).1 0, (proposed i).2 1 - (advanced i).2 1) =
      (psiDefect g h e z prev A next V i, chiDefect g h e A oldV V newV i) := by
  dsimp only
  rw [native_step]
  rfl

theorem psi_defect_eq (g : C19Lattice Site) (h e mu : ℝ) (z : ℂ)
    (phase : Carrier h z mu) (prev A next : Profile Site) (V : Site → ℝ)
    (i : Site) (B Em Ep K P : ℂ)
    (hprev : prev i = A i - (h : ℂ) * e * B + ((h : ℂ) * e) ^ 2 * Em)
    (hnext : next i = A i + (h : ℂ) * e * B + ((h : ℂ) * e) ^ 2 * Ep)
    (hK : stencil g A i = (e : ℂ) * K)
    (hP : stencil g (fun j => V j * A j) i = (e : ℂ) * P) :
    psiDefect g h e z prev A next V i =
      (h : ℂ) ^ 2 * (e : ℂ) ^ 2 *
        ((-2 * I * (mu : ℂ) * B - K + 38 * V i * A i) +
          (e : ℂ) * (z * Ep + star z * Em - psiTail e (V i) (A i) K P)) := by
  unfold psiDefect
  rw [hprev, hnext, psi_force_expansion g e A V i K P hK hP]
  simp only [scalarCenteredStep, matter]
  linear_combination (e : ℂ) * A i * phase.trace +
    (h : ℂ) * (e : ℂ) ^ 2 * B * phase.skew

theorem chi_defect_eq (g : C19Lattice Site) (h e : ℝ)
    (A : Profile Site) (oldV V newV : Site → ℝ)
    (i : Site) (C K P U : ℂ)
    (ht : (newV i : ℂ) - 2 * V i + oldV i = ((h : ℂ) * e) ^ 2 * C)
    (hK : stencil g A i = (e : ℂ) * K)
    (hP : stencil g (fun j => V j * A j) i = (e : ℂ) * P)
    (hU : stencil g (fun j => (V j : ℂ)) i = (e : ℂ) * U) :
    chiDefect g h e A oldV V newV i =
      (h : ℂ) ^ 2 * (e : ℂ) ^ 2 *
        ((19 * (Complex.normSq (A i) : ℂ) - U) +
          (e : ℂ) * (C - chiTail e (V i) (A i) K P)) := by
  unfold chiDefect
  rw [chi_force_expansion g e A V i K P U hK hP hU]
  simp only [scalarCenteredStep, regulator]
  push_cast
  linear_combination (e : ℂ) * ht

end
end C19SchrodingerPoisson
