/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153StepTwo
/-! # The centering choice and pointwise second-order bound of (D.4) -/

@[expose] public section

noncomputable section
open scoped lp

namespace C153.SlowParity

open FastSmoothing IntegerSmoothing

/-- The parity of an observation, `true` exactly on the even lattice. -/
def evenClass (x : ℕ) : Bool := decide (x % 2 = 0)

/-- Lattice coordinate of the origin of a parity class. -/
def baseClass (b : Bool) : ℤ := if b then 0 else 1

/-- The parity-class lattice point immediately on the left of the common
mean, so its successor is within one unit of the mean. -/
def parityCenter (m : ℝ) (b : Bool) : ℤ :=
  2 * ⌊(m - (baseClass b : ℝ)) / 2⌋ + baseClass b

/-- The index of `x` relative to its own parity center. -/
def parityIndex (m : ℝ) (x : ℕ) : ℤ :=
  ((x : ℤ) - parityCenter m (evenClass x)) / 2

theorem class_coordinate (m : ℝ) (x : ℕ) :
    (x : ℤ) = parityCenter m (evenClass x) + 2 * parityIndex m x := by
  unfold parityIndex parityCenter
  have hx : (x : ℤ) % 2 = baseClass (evenClass x) := by
    have hh : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hh with h | h
    · have hx₀ : (x : ℤ) % 2 = 0 := by omega
      simp [baseClass, evenClass, h, hx₀]
    · have hx₁ : (x : ℤ) % 2 = 1 := by omega
      simp [baseClass, evenClass, h, hx₁]
  omega

theorem center_range (m : ℝ) (b : Bool) :
    (parityCenter m b : ℝ) ≤ m ∧ m ≤ (parityCenter m b : ℝ) + 2 := by
  let y := (m - (baseClass b : ℝ)) / 2
  have hl := Int.floor_le y
  have hu := Int.lt_floor_add_one y
  dsimp only [y] at hl hu
  simp only [parityCenter, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  constructor <;> linarith only [hl, hu]

/-- The linear approximation to the translation at a displacement, computed
within its own parity lattice. -/
def linearParityShift (m : ℝ) (x : ℕ) (f : Mass) : Mass :=
  shift (parityCenter m (evenClass x)) f +
    (parityIndex m x : ℝ) • shift (parityCenter m (evenClass x)) (diffTwo f)

theorem translate_sub_linearParityShift (m : ℝ) (x : ℕ) (f : Mass) :
    shift (x : ℤ) f - linearParityShift m x f =
      shift (parityCenter m (evenClass x)) (remainderTwo (parityIndex m x) f) := by
  ext y
  simp only [linearParityShift, remainderTwo, FunLike.coe_sub, FunLike.coe_add,
    FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift_apply]
  have h := class_coordinate m x
  rw [show y - (x : ℤ) =
    y - parityCenter m (evenClass x) - 2 * parityIndex m x by omega]
  ring

/-- The exact centering estimate contributing (operatorname{Var}/4+1/8)
for one normalized path law. -/
theorem norm_translate_error (m : ℝ) (x : ℕ) (f : Mass) :
    ‖shift (x : ℤ) f - linearParityShift m x f‖ ≤
      (((x : ℝ) - m) ^ 2 / 4 + 1 / 8) * ‖diffTwo (diffTwo f)‖ := by
  rw [translate_sub_linearParityShift, norm_shift]
  refine (norm_remainderTwo (parityIndex m x) f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let c := (parityCenter m (evenClass x) : ℝ)
  let j := (parityIndex m x : ℝ)
  have hx : (x : ℝ) = c + 2 * j := by
    dsimp only [c, j]
    exact_mod_cast class_coordinate m x
  obtain ⟨hl, hh⟩ : c ≤ m ∧ m ≤ c + 2 := center_range m (evenClass x)
  have hc : (m - c - 1) ^ 2 ≤ 1 := by
    have ha := mul_nonneg (show 0 ≤ 1 - (m - c - 1) by linarith)
      (show 0 ≤ 1 + (m - c - 1) by linarith)
    nlinarith only [ha]
  change j * (j - 1) / 2 ≤ ((x : ℝ) - m) ^ 2 / 4 + 1 / 8
  nlinarith only [sq_nonneg (((x : ℝ) - m) - (m - c - 1)), hc, hx,
    congrArg (fun y : ℝ ↦ (y - c - 1) ^ 2) hx]

private theorem parity_index_real (m : ℝ) (x : ℕ) :
    (parityIndex m x : ℝ) = ((x : ℝ) - (parityCenter m (evenClass x) : ℝ)) / 2 := by
  have h : (x : ℝ) = (parityCenter m (evenClass x) : ℝ) + 2 * (parityIndex m x : ℝ) :=
    by exact_mod_cast class_coordinate m x
  linarith only [h]

/-- Each class contributes the constant and first-moment term at its own
center. The chosen center is shared by any law with the same mean. -/
def classLinearShift (m : ℝ) (b : Bool) (f : Mass) (M J : ℝ) : Mass :=
  M • shift (parityCenter m b) f +
    ((J - (parityCenter m b : ℝ) * M) / 2) • shift (parityCenter m b) (diffTwo f)

theorem linearParityShift_split (m : ℝ) (x : ℕ) (f : Mass) :
    linearParityShift m x f =
      classLinearShift m true f (classMassTest true x) (classFirstTest true x) +
      classLinearShift m false f (classMassTest false x) (classFirstTest false x) := by
  rw [linearParityShift, parity_index_real]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with h | h <;>
    simp [evenClass, h, classLinearShift, classMassTest, classFirstTest]

end C153.SlowParity
