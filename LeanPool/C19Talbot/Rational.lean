/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.Native
public import Mathlib.Analysis.Fourier.ZMod

/-! # The rational Talbot law and its native-tick limit -/

@[expose] public section

open C19Wigner C19SpeedLimit Complex

namespace C19Talbot

noncomputable section

/-- The periodic quadratic phase on the residues of the rational denominator. -/
def chirp (p : ℤ) (q : ℕ) [NeZero q] (r : ZMod q) : ℂ :=
  ZMod.stdAddChar ((p : ZMod q) * r^2)

/-- Normalized quadratic Gauss sum for one shifted copy. -/
def gaussWeight (p : ℤ) (q : ℕ) [NeZero q] (r : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ZMod.dft (chirp p q) r

theorem gaussWeight_sum (p : ℤ) (q : ℕ) [NeZero q] (r : ZMod q) :
    gaussWeight p q r =
      (q : ℂ)⁻¹ * ∑ s : ZMod q, ZMod.stdAddChar (-(s*r)) * chirp p q s := by
  simp [gaussWeight, ZMod.dft_apply, smul_eq_mul]

/-- Shift on the circle associated with a residue. -/
def translateBy (q : ℕ) (r : ZMod q) : ℝ :=
  2 * Real.pi * (r.val : ℝ) / q

theorem real_rational_chirp (p m : ℤ) (q : ℕ) [NeZero q] :
    unitPhase (((p : ℝ) / q * (2 * Real.pi)) * (m : ℝ)^2) =
      chirp p q (m : ZMod q) := by
  unfold chirp
  have hc : (p : ZMod q) * (m : ZMod q)^2 = ((p * m^2 : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [hc, ZMod.stdAddChar_coe]
  unfold unitPhase
  push_cast
  congr 1
  ring

theorem translated_harmonic (q : ℕ) [NeZero q] (r : ZMod q) (m : ℤ) :
    unitPhase ((m : ℝ) * translateBy q r) = ZMod.stdAddChar (r * (m : ZMod q)) := by
  have hr : r * (m : ZMod q) = ((↑r.val * m : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hr, ZMod.stdAddChar_coe]
  unfold unitPhase translateBy
  push_cast
  congr 1
  ring

/-- The Gauss weights reconstruct the chirp on every residue, using
Mathlib's checked inverse finite Fourier transform. -/
theorem gauss_reconstruct (p : ℤ) (q : ℕ) [NeZero q] (s : ZMod q) :
    ∑ r : ZMod q, gaussWeight p q r * ZMod.stdAddChar (r*s) = chirp p q s := by
  calc
    _ = ZMod.dft.symm (ZMod.dft (chirp p q)) s := by
      rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [gaussWeight, smul_eq_mul]
      ring
    _ = _ := congrFun (ZMod.dft.symm_apply_apply (chirp p q)) s

variable {ι : Type*} [Fintype ι]

/-- At any rational fraction of the revival time, the wavefunction is
the coherent sum of translated initial packets with Gauss weights.
Zero weights and coincidences are permitted, so this includes even
denominators and fractions that have not been reduced. -/
theorem rational_revival (m : ι → ℤ) (a : ι → ℂ) (x : ℝ)
    (p : ℤ) (q : ℕ) [NeZero q] :
    quadraticPacket m a ((p : ℝ) / q * (2 * Real.pi)) x =
      ∑ r : ZMod q, gaussWeight p q r * initialPacket m a (x + translateBy q r) := by
  unfold quadraticPacket initialPacket
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_rational_chirp, ← gauss_reconstruct]
  simp_rw [Finset.mul_sum, mul_add (m i : ℝ), unitPhase_add, translated_harmonic]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- On the actual committed C19 ticks, the complete rational-time pattern
converges uniformly at the sampled locations for any fixed finite band.
Nonnegative fractions have a forward native observation tick. -/
theorem native_rational_revival {h : ℝ} (hs : StableBand h) (m : ι → ℤ) (a : ι → ℂ)
    (p : ℤ) (hp : 0 ≤ p) (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : ℤ),
      ‖nativeEnvelope L h m a
          (atTick h (gridSpacing L) ((p : ℝ) / q * revivalTime h)) j x -
        (∑ r : ZMod q, gaussWeight p q r *
          initialPacket m a (gridSpacing L * x + translateBy q r))‖ < η := by
  have ht : 0 ≤ (p : ℝ) / q * revivalTime h :=
    mul_nonneg (div_nonneg (by exact_mod_cast hp) (by positivity)) (revivalTime_pos hs).le
  obtain ⟨N, hN⟩ := nativeEnvelope_converges hs m a ((p : ℝ) / q * revivalTime h) hη
  refine ⟨N, fun L _ hL j x => ?_⟩
  have hb := hN L hL j x _ ht le_rfl
  rw [revival_angle hs, rational_revival] at hb
  exact hb

end
end C19Talbot
