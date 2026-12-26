/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Projection

/-! # The alternating resource and one-sided cubical rotations -/

@[expose] public section

noncomputable section

namespace C19Teleportation

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Bell
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

/-- The scale of a normalized alternating pair, including its phase. -/
def balanced (z : ℂ) : Prop := conj z * z = 1 / 2

/-- Extract the scale from the same normalized record used in the Bell proof. -/
def scale (w : CubicalCell8) : ℂ := OneWord.unit w 0 1

/-- Two spin indices of an alternating pair. -/
def pair (z : ℂ) : Coeff := ![![0, z], ![-z, 0]]

theorem balanced_nonzero {z : ℂ} (hz : balanced z) : z ≠ 0 := by
  intro h
  norm_num [balanced, h] at hz

theorem balanced_norm {z : ℂ} (hz : balanced z) : Complex.normSq z = 1 / 2 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, mul_comm, hz]
  norm_num

theorem resource (w : CubicalCell8) (hw : w 6 ≠ 0) :
    OneWord.unit w = pair (scale w) ∧ balanced (scale w) := by
  obtain ⟨hp, h00, h01, h10, h11⟩ := OneWord.normalized w hw
  constructor
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [pair, scale, h00, h01, h10, h11]
  · unfold balanced scale
    rw [h01, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, hp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

theorem resource_iff (w : CubicalCell8) : balanced (scale w) ↔ w 6 ≠ 0 := by
  refine ⟨fun h e => balanced_nonzero h ?_, fun h => (resource w h).2⟩
  simp [scale, OneWord.unit, (OneWord.entries w).2.1, e]

/-- The four alternatives use the identity and the three π turns, in axis order. -/
def rotor (a : Fin 4) (v : UniformCell2) : UniformCell2 :=
  ![v, CommonTurn.spin Real.pi 0 v, CommonTurn.spin Real.pi 1 v,
    CommonTurn.spin Real.pi 2 v] a

theorem turns (v : UniformCell2) :
    rotor 0 v = v ∧
    rotor 1 v = ![I * v 0, -I * v 1] ∧
    rotor 2 v = ![-v 1, v 0] ∧
    rotor 3 v = ![-I * v 1, -I * v 0] := by
  obtain ⟨hz, hy, hx⟩ := CommonTurn.components Real.pi v
  simp [rotor, hz, hy, hx]

theorem twice (a : Fin 4) (v : UniformCell2) :
    rotor a (rotor a v) = if a = 0 then v else -v := by
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [(turns _).1, (turns _).2.1, (turns _).2.2.1, (turns _).2.2.2, ← mul_assoc]

theorem rotor_scale (a : Fin 4) (c : ℂ) (v : UniformCell2) :
    rotor a (c • v) = c • rotor a v := by
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [(turns _).1, (turns _).2.1, (turns _).2.2.1, (turns _).2.2.2, mul_left_comm]

theorem rotor_add (a : Fin 4) (v u : UniformCell2) :
    rotor a (v + u) = rotor a v + rotor a u := by
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [(turns _).1, (turns _).2.1, (turns _).2.2.1, (turns _).2.2.2, mul_add]
  ring

/-- Rotate just the first spin. A simultaneous turn would leave the pair fixed. -/
def onFirst (a : Fin 4) (T : Coeff) : Coeff :=
  fun i j => rotor a (fun k => T k j) i

/-- The four analysis states. -/
def bell (z : ℂ) (a : Fin 4) : Coeff := onFirst a (pair z)

theorem from_record (w : CubicalCell8) (hw : w 6 ≠ 0) (a : Fin 4) :
    bell (scale w) a = onFirst a (OneWord.unit w) := by
  rw [(resource w hw).1]
  rfl

theorem tables (z : ℂ) :
    bell z 0 = pair z ∧
    bell z 1 = ![![0, I * z], ![I * z, 0]] ∧
    bell z 2 = ![![z, 0], ![0, z]] ∧
    bell z 3 = ![![I * z, 0], ![0, -I * z]] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bell, onFirst, pair, (turns _).1, (turns _).2.1, (turns _).2.2.1,
      (turns _).2.2.2]

end C19Teleportation
