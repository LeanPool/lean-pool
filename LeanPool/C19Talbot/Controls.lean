/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.Rational

/-! # Controls for normalization, phase sign, and rational denominator -/

@[expose] public section

open Complex C19Wigner

namespace C19Talbot

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- At the full revival angle every integer mode has its original phase. -/
theorem full_revival (m : ι → ℤ) (a : ι → ℂ) (x : ℝ) :
    quadraticPacket m a (2 * Real.pi) x = initialPacket m a x := by
  unfold quadraticPacket initialPacket
  apply Finset.sum_congr rfl
  intro j _
  have hp := unitPhase_int_period 0 (m j * m j)
  push_cast at hp
  rw [zero_add, ← pow_two] at hp
  rw [hp]
  simp [unitPhase]

/-- The rational Fourier construction agrees with the direct parity
calculation at one quarter for every finite input band. -/
theorem gauss_quarter_agrees (m : ι → ℤ) (a : ι → ℂ) (x : ℝ) :
    (∑ r : ZMod 4, gaussWeight 1 4 r * initialPacket m a (x + translateBy 4 r)) =
      quarterStay * initialPacket m a x + quarterShift * initialPacket m a (x + Real.pi) := by
  rw [← rational_revival m a x 1 4]
  rw [show ((1 : ℤ) : ℝ) / (4 : ℕ) * (2 * Real.pi) = Real.pi / 2 by push_cast; ring]
  exact quarter_revival m a x

/-- Both translated copies carry nonzero coefficients of equal weight. -/
theorem quarter_weights :
    normSq quarterStay = 1 / 2 ∧ normSq quarterShift = 1 / 2 := by
  norm_num [quarterStay, quarterShift, Complex.normSq_div, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

/-- The sign-sensitive two-mode control has initial value two and
quarter-revival value one plus i in the native positive-time convention. -/
theorem quarter_two_mode_control :
    initialPacket (fun j : Fin 2 => (j.val : ℤ)) (fun _ => 1) 0 = 2 ∧
      quadraticPacket (fun j : Fin 2 => (j.val : ℤ)) (fun _ => 1) (Real.pi / 2) 0 = 1 + I := by
  constructor
  · simp [initialPacket, unitPhase]
  · rw [quarter_revival]
    have hp : unitPhase Real.pi = -1 := by
      unfold unitPhase
      rw [mul_comm, Complex.exp_pi_mul_I]
    unfold quarterStay
    simp [initialPacket, Fin.sum_univ_two, show unitPhase 0 = 1 by simp [unitPhase], hp]

end
end C19Talbot
