/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanWignerDerivation. The original notice follows.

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

public import LeanPool.C19QuantumSpeedLimit.PeriodicPacket
public import Mathlib.Data.Nat.Prime.Basic

/-! # Midpoint coordinates and periodic C19 character identities -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex ComplexConjugate

namespace C19Wigner

noncomputable section

/-- A site of the three-dimensional periodic C19 lattice. -/
abbrev Site := PeriodicCubicSite

/-- Half of a lattice vector is single-valued when the period is odd. -/
def halve (L : ℕ) (ho : Odd L) (v : Site L) : Site L :=
  fun i => (↑((ZMod.unitOfCoprime 2 ho.coprime_two_left)⁻¹) : ZMod L) * v i

private theorem half_scalar_mul_two (L : ℕ) (ho : Odd L) :
    (↑((ZMod.unitOfCoprime 2 ho.coprime_two_left)⁻¹) : ZMod L) * 2 = 1 := by
  simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
    (Units.inv_mul (ZMod.unitOfCoprime 2 ho.coprime_two_left))

theorem halve_double (L : ℕ) (ho : Odd L) (v : Site L) :
    halve L ho (v + v) = v := by
  funext i
  change (↑((ZMod.unitOfCoprime 2 ho.coprime_two_left)⁻¹) : ZMod L) * (v i + v i) = v i
  rw [← two_mul, ← mul_assoc, half_scalar_mul_two L ho, one_mul]

theorem double_halve (L : ℕ) (ho : Odd L) (v : Site L) :
    halve L ho v + halve L ho v = v := by
  funext i
  change _ * v i + _ * v i = v i
  rw [← mul_add, ← two_mul, ← mul_assoc, half_scalar_mul_two L ho, one_mul]

theorem doubling_injective (L : ℕ) (ho : Odd L) : Function.Injective (fun q : Site L => q + q) :=
  Function.LeftInverse.injective (halve_double L ho)

/-- Pass from midpoint and half-separation to the original ordered pair. -/
def endpoints (L : ℕ) (ho : Odd L) : Site L × Site L ≃ Site L × Site L where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p := (halve L ho (p.1 + p.2), halve L ho (p.1 - p.2))
  left_inv p := by
    dsimp only
    apply Prod.ext
    · rw [show (p.1 + p.2) + (p.1 - p.2) = p.1 + p.1 by abel, halve_double]
    · rw [show (p.1 + p.2) - (p.1 - p.2) = p.2 + p.2 by abel, halve_double]
  right_inv p := by
    have ha := double_halve L ho (p.1 + p.2)
    have hb := double_halve L ho (p.1 - p.2)
    dsimp only
    apply Prod.ext
    · apply (Function.LeftInverse.injective (halve_double L ho))
      dsimp only
      rw [show (halve L ho (p.1 + p.2) + halve L ho (p.1 - p.2)) +
          (halve L ho (p.1 + p.2) + halve L ho (p.1 - p.2)) =
            (halve L ho (p.1 + p.2) + halve L ho (p.1 + p.2)) +
              (halve L ho (p.1 - p.2) + halve L ho (p.1 - p.2)) by abel,
        ha, hb]
      abel
    · apply (Function.LeftInverse.injective (halve_double L ho))
      dsimp only
      rw [show (halve L ho (p.1 + p.2) - halve L ho (p.1 - p.2)) +
          (halve L ho (p.1 + p.2) - halve L ho (p.1 - p.2)) =
            (halve L ho (p.1 + p.2) + halve L ho (p.1 + p.2)) -
              (halve L ho (p.1 - p.2) + halve L ho (p.1 - p.2)) by abel,
        ha, hb]
      abel

variable (L : ℕ) [NeZero L]

theorem character_zero_label (x : Site L) : torusChar L 0 x = 1 := by
  simp [torusChar]

theorem character_add_label (a b x : Site L) :
    torusChar L (a + b) x = torusChar L a x * torusChar L b x := by
  simp [torusChar, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem character_norm (a x : Site L) : ‖torusChar L a x‖ = 1 := by
  change ‖ZMod.stdAddChar (∑ i, a i * x i)‖ = 1
  rw [ZMod.stdAddChar_apply]
  simp

theorem character_conj_label (a x : Site L) :
    conj (torusChar L a x) = torusChar L (-a) x := by
  have hm := character_norm L a x
  have hm' : normSq (torusChar L a x) = 1 := by
    rw [← Complex.sq_norm, hm, one_pow]
  have hu : torusChar L a x * conj (torusChar L a x) = 1 := by
    rw [Complex.mul_conj, hm', ofReal_one]
  have hv : torusChar L a x * torusChar L (-a) x = 1 := by
    rw [← character_add_label, add_neg_cancel, character_zero_label]
  apply mul_left_cancel₀ (show torusChar L a x ≠ 0 by intro hz; simp [hz] at hm)
  exact hu.trans hv.symm

theorem character_sub_label (a b x : Site L) :
    torusChar L (a - b) x = torusChar L a x * conj (torusChar L b x) := by
  rw [sub_eq_add_neg, character_add_label, character_conj_label]

theorem character_sum (a : Site L) :
    ∑ x, torusChar L a x = if a = 0 then (Fintype.card (Site L) : ℂ) else 0 := by
  classical
  rw [AddChar.sum_eq_ite]
  have hz : torusChar L 0 = 0 := by ext x; exact character_zero_label L x
  simp only [← hz, (torusChar_bijective L).injective.eq_iff]

end
end C19Wigner
