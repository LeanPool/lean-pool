/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Spectrum

/-! # Fourier synthesis for the exact centered C19 spring -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex MeasureTheory Filter Stage1Native.SharedAction
open LeanDirac C19Core.CoarseGraining
noncomputable section

/-- Cubic lattice character at the scaled momentum `eps • k`. -/
def fourierPhase (eps : ℝ) (i : CubicSite) (k : Momentum) : ℂ :=
  cubicLatticeCharacter (eps • k) i

/-- Lebesgue measure restricted to the resolved momentum cube. -/
def spectrumMeasure (eps : ℝ) : Measure Momentum :=
  volume.restrict (frequencyCube eps)

/-- Inverse Fourier superposition of the supplied amplitude on the frequency cube. -/
def synthesize (eps : ℝ) (f : Momentum → ℂ) (i : CubicSite) : ℂ :=
  ∫ k, fourierPhase eps i k * f k ∂spectrumMeasure eps

theorem fourier_phase_norm (eps : ℝ) (i : CubicSite) (k : Momentum) :
    ‖fourierPhase eps i k‖ = 1 := by
  simp [fourierPhase, cubicLatticeCharacter, Complex.norm_exp_I_mul_ofReal]

theorem fourier_phase_measurable (eps : ℝ) (i : CubicSite) :
    Measurable (fourierPhase eps i) := by
  unfold fourierPhase cubicLatticeCharacter latticePhase
  fun_prop

private theorem core_symbol (k : Momentum) : regulatorSymbol k = LeanDirac.c19TransportSymbol k :=
  rfl

private theorem reversal_phase (k : Momentum) (d : LeanDirac.C19Neighbor) :
    LeanDirac.c19PhaseAngle k (LeanDirac.c19Reverse d) = -LeanDirac.c19PhaseAngle k d := by
  unfold LeanDirac.c19PhaseAngle
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [LeanDirac.c19_reverse_coord, Int.cast_neg, mul_neg]

private theorem reversal_character (k : Momentum) (d : LeanDirac.C19Neighbor) :
    LeanDirac.c19Character k (LeanDirac.c19Reverse d) = star (LeanDirac.c19Character k d) := by
  unfold LeanDirac.c19Character
  rw [reversal_phase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

private theorem symbol_complex (k : Momentum) :
    2 * (∑ d : LeanDirac.C19Neighbor,
      (LeanDirac.c19Weight d : ℂ) * (LeanDirac.c19Character k d - 1)) =
      -(regulatorSymbol k : ℂ) := by
  have hswap : (∑ d : LeanDirac.C19Neighbor, (LeanDirac.c19Weight d : ℂ) *
      star (LeanDirac.c19Character k d)) =
      ∑ d : LeanDirac.C19Neighbor, (LeanDirac.c19Weight d : ℂ) *
        LeanDirac.c19Character k d := by
    let r : LeanDirac.C19Neighbor ≃ LeanDirac.C19Neighbor :=
      ⟨LeanDirac.c19Reverse, LeanDirac.c19Reverse, LeanDirac.c19_reverse_involutive,
        LeanDirac.c19_reverse_involutive⟩
    apply Fintype.sum_equiv r
    intro d
    change _ = (LeanDirac.c19Weight (LeanDirac.c19Reverse d) : ℂ) *
      LeanDirac.c19Character k (LeanDirac.c19Reverse d)
    rw [LeanDirac.c19_reverse_weight, reversal_character]
  have hnorm (d : LeanDirac.C19Neighbor) : (normSq (1 - LeanDirac.c19Character k d) : ℂ) =
      2 - LeanDirac.c19Character k d - star (LeanDirac.c19Character k d) := by
    rw [← Complex.mul_conj, ← Complex.star_def, star_sub, star_one]
    have hu : LeanDirac.c19Character k d * star (LeanDirac.c19Character k d) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [LeanDirac.c19Character, Complex.norm_exp_I_mul_ofReal]
    linear_combination hu
  rw [core_symbol]
  unfold LeanDirac.c19TransportSymbol
  push_cast
  simp_rw [hnorm, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hswap]
  simp_rw [mul_comm _ (2 : ℂ), ← Finset.mul_sum, mul_one]
  ring

private theorem stencil_sum (f : Profile CubicSite) (i : CubicSite) :
    stencil infiniteC19 f i = 2 * ∑ d : LeanDirac.C19Neighbor,
      (LeanDirac.c19Weight d : ℂ) * (f (infiniteC19Neighbor i d) - f i) := by
  change (∑ d : LeanDirac.C19Neighbor,
      (2 * LeanDirac.c19Weight d : ℝ) •
        (f (infiniteC19Neighbor i d) - f i)) = _
  simp only [Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem stencil_fourier_phase (eps : ℝ) (k : Momentum) (i : CubicSite) :
    stencil infiniteC19 (fun j => fourierPhase eps j k) i =
      -(regulatorSymbol (eps • k) : ℂ) * fourierPhase eps i k := by
  rw [stencil_sum]
  simp only [fourierPhase]
  simp_rw [cubic_character_neighbor]
  have he (d : LeanDirac.C19Neighbor) :
      (LeanDirac.c19Weight d : ℂ) *
        (cubicLatticeCharacter (eps • k) i * LeanDirac.c19Character (eps • k) d -
          cubicLatticeCharacter (eps • k) i) =
      ((LeanDirac.c19Weight d : ℂ) * (LeanDirac.c19Character (eps • k) d - 1)) *
        cubicLatticeCharacter (eps • k) i := by ring
  simp_rw [he, ← Finset.sum_mul, ← mul_assoc, symbol_complex]

private theorem integrable_phase_mul (eps : ℝ) (i : CubicSite) {f : Momentum → ℂ}
    (hf : Integrable f (spectrumMeasure eps)) :
    Integrable (fun k => fourierPhase eps i k * f k) (spectrumMeasure eps) :=
  hf.bdd_mul (fourier_phase_measurable eps i).aestronglyMeasurable
    (Eventually.of_forall fun k => (fourier_phase_norm eps i k).le)

theorem synthesize_add (eps : ℝ) {f g : Momentum → ℂ}
    (hf : Integrable f (spectrumMeasure eps)) (hg : Integrable g (spectrumMeasure eps))
    (i : CubicSite) :
    synthesize eps (fun k => f k + g k) i =
      synthesize eps f i + synthesize eps g i := by
  simp only [synthesize, mul_add,
    integral_add (integrable_phase_mul eps i hf) (integrable_phase_mul eps i hg)]

theorem synthesize_sub (eps : ℝ) {f g : Momentum → ℂ}
    (hf : Integrable f (spectrumMeasure eps)) (hg : Integrable g (spectrumMeasure eps))
    (i : CubicSite) :
    synthesize eps (fun k => f k - g k) i =
      synthesize eps f i - synthesize eps g i := by
  simp only [synthesize, mul_sub,
    integral_sub (integrable_phase_mul eps i hf) (integrable_phase_mul eps i hg)]

theorem synthesize_scale (eps : ℝ) (a : ℂ) (f : Momentum → ℂ) (i : CubicSite) :
    synthesize eps (fun k => a * f k) i = a * synthesize eps f i := by
  unfold synthesize
  simp_rw [mul_left_comm _ a, integral_const_mul]

theorem synthesize_div (eps : ℝ) (a : ℂ) (f : Momentum → ℂ) (i : CubicSite) :
    synthesize eps (fun k => f k / a) i = synthesize eps f i / a := by
  simp only [div_eq_mul_inv, mul_comm _ a⁻¹, synthesize_scale]

theorem stencil_synthesize (eps : ℝ) {f : Momentum → ℂ}
    (hf : Integrable f (spectrumMeasure eps)) (i : CubicSite) :
    stencil infiniteC19 (synthesize eps f) i =
      synthesize eps (fun k => -(regulatorSymbol (eps • k) : ℂ) * f k) i := by
  let b (d : LeanDirac.C19Neighbor) (k : Momentum) :=
    (LeanDirac.c19Weight d : ℂ) *
      ((fourierPhase eps (infiniteC19Neighbor i d) k * f k) -
        fourierPhase eps i k * f k)
  have hb (d : LeanDirac.C19Neighbor) : Integrable (b d) (spectrumMeasure eps) :=
    ((integrable_phase_mul eps _ hf).sub (integrable_phase_mul eps i hf)).const_mul _
  rw [stencil_sum]
  have hs (d : LeanDirac.C19Neighbor) :
      (LeanDirac.c19Weight d : ℂ) *
        (synthesize eps f (infiniteC19Neighbor i d) - synthesize eps f i) =
      ∫ k, b d k ∂spectrumMeasure eps := by
    unfold synthesize b
    rw [integral_const_mul, integral_sub (integrable_phase_mul eps _ hf)
      (integrable_phase_mul eps i hf)]
  simp_rw [hs]
  rw [← integral_finsetSum _ (fun d _ => hb d), ← integral_const_mul]
  unfold synthesize
  apply integral_congr_ae
  filter_upwards [] with k
  have hx : (∑ d : LeanDirac.C19Neighbor, b d k) =
      (∑ d : LeanDirac.C19Neighbor, (LeanDirac.c19Weight d : ℂ) *
        (fourierPhase eps (infiniteC19Neighbor i d) k - fourierPhase eps i k)) * f k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    unfold b
    ring
  rw [hx, ← mul_assoc]
  rw [← stencil_sum (fun j => fourierPhase eps j k) i, stencil_fourier_phase]
  ring

end
end C19SchrodingerPoisson
