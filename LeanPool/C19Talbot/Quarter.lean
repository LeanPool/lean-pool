/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanTalbotDerivation. The original notice follows.

MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import LeanPool.C19Wigner.PacketLimit

/-! # The quarter Talbot revival -/

@[expose] public section

open Complex C19Wigner

namespace C19Talbot

noncomputable section

theorem unitPhase_add (a b : ℝ) : unitPhase (a + b) = unitPhase a * unitPhase b := by
  simp only [unitPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem unitPhase_int_period (a : ℝ) (k : ℤ) :
    unitPhase (a + 2 * Real.pi * (k : ℝ)) = unitPhase a := by
  rw [unitPhase_add]
  have hp : unitPhase (2 * Real.pi * (k : ℝ)) = 1 := by
    unfold unitPhase
    push_cast
    rw [show I * (2 * (Real.pi : ℂ) * (k : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [hp, mul_one]

private theorem unitPhase_pi : unitPhase Real.pi = -1 := by
  unfold unitPhase
  rw [mul_comm, Complex.exp_pi_mul_I]

private theorem unitPhase_half_pi : unitPhase (Real.pi / 2) = I := by
  unfold unitPhase
  push_cast
  rw [mul_comm, Complex.exp_pi_div_two_mul_I]

/-- The coefficient of the unshifted copy at a quarter revival, for the
native positive-time Fourier phase. -/
def quarterStay : ℂ := (1 + I) / 2

/-- The coefficient of the copy translated by half the spatial period. -/
def quarterShift : ℂ := (1 - I) / 2

/-- An integer harmonic acquires phase 1 or i according to its parity.
The two values are the Fourier expansion of the original and shifted copy. -/
theorem quarter_multiplier (m : ℤ) :
    unitPhase ((Real.pi / 2) * (m : ℝ)^2) =
      quarterStay + quarterShift * unitPhase (Real.pi * (m : ℝ)) := by
  let k := m / 2
  rcases (show m = 2 * k ∨ m = 2 * k+1 by dsimp [k]; omega) with he | ho
  · rw [he]
    push_cast
    rw [show Real.pi / 2 * (2 * (k : ℝ))^2 = 0 + 2 * Real.pi * ((k*k : ℤ) : ℝ) by push_cast; ring,
      show Real.pi * (2 * (k : ℝ)) = 0 + 2 * Real.pi * (k : ℝ) by ring,
      unitPhase_int_period, unitPhase_int_period]
    simp [unitPhase, quarterStay, quarterShift]
    ring
  · rw [ho]
    push_cast
    rw [show Real.pi / 2 * (2 * (k : ℝ) + 1)^2 =
        Real.pi / 2 + 2 * Real.pi * ((k*k+k : ℤ) : ℝ) by push_cast; ring,
      show Real.pi * (2 * (k : ℝ) + 1) = Real.pi + 2 * Real.pi * (k : ℝ) by ring,
      unitPhase_int_period, unitPhase_int_period, unitPhase_pi, unitPhase_half_pi]
    unfold quarterStay quarterShift
    ring

variable {ι : Type*} [Fintype ι]

/-- A fixed finite Fourier packet on the circle of circumference (2π). -/
def initialPacket (m : ι → ℤ) (a : ι → ℂ) (x : ℝ) : ℂ :=
  ∑ j, a j * unitPhase ((m j : ℝ) * x)

/-- Free evolution in the dimensionless quadratic phase variable. -/
def quadraticPacket (m : ι → ℤ) (a : ι → ℂ) (angle x : ℝ) : ℂ :=
  ∑ j, a j * unitPhase ((m j : ℝ) * x) * unitPhase (angle * (m j : ℝ)^2)

/-- At a quarter of the full revival, the entire finite-band wavefunction
is a coherent sum of two translates, with exact complex coefficients. -/
theorem quarter_revival (m : ι → ℤ) (a : ι → ℂ) (x : ℝ) :
    quadraticPacket m a (Real.pi / 2) x =
      quarterStay * initialPacket m a x + quarterShift * initialPacket m a (x + Real.pi) := by
  unfold quadraticPacket initialPacket
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [quarter_multiplier, mul_add (m j : ℝ), unitPhase_add,
    mul_comm (m j : ℝ) Real.pi]
  ring

end
end C19Talbot
