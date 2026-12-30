/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153DefectConv
/-! # Finite binomial expansion of the real convolution power -/

@[expose] public section

noncomputable section
open scoped BigOperators lp

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity

/-- A type alias for using finite semiring operations on the verified ℓ¹ convolution. -/
def ConvolutionRing := Mass

instance : CommSemiring ConvolutionRing where
  __ := (inferInstance : AddCommGroup Mass)
  mul := conv
  one := atom 0
  mul_assoc := conv_assoc
  one_mul := conv_atom_zero_left
  mul_one := conv_atom_zero_right
  zero_mul := conv_zero_left
  mul_zero := conv_zero_right
  left_distrib := conv_add_right
  right_distrib := conv_add_left
  mul_comm := conv_comm
  natCast n := n • atom 0
  natCast_zero := by
    change (0 : ℕ) • (atom 0 : Mass) = 0
    exact zero_nsmul _
  natCast_succ n := by
    change (n + 1) • (atom 0 : Mass) = n • atom 0 + atom 0
    exact succ_nsmul _ _

/-- Type alias introduction, with no change to the underlying mass. -/
def asRing (f : Mass) : ConvolutionRing := f

/-- Forget finite semiring operations. -/
def fromRing (f : ConvolutionRing) : Mass := f

/-- The recursive convolution power is the power in the exact finite semiring. -/
theorem convPower_ring (f : Mass) (n : ℕ) : convPower f n = fromRing (asRing f ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [convPower, pow_succ, ih]; rfl

private theorem fromRing_sum {ι : Type*} (s : Finset ι) (f : ι → ConvolutionRing) :
    fromRing (∑ i ∈ s, f i) = ∑ i ∈ s, fromRing (f i) := rfl

/-- The classical finite binomial formula, with multiplication instantiated
by the exact convolution of integer masses. -/
theorem convPower_add (f g : Mass) (n : ℕ) :
    convPower (f + g) n = ∑ ij ∈ Finset.antidiagonal n,
      (n.choose ij.1 : ℝ) • conv (convPower f ij.1) (convPower g ij.2) := by
  rw [convPower_ring]
  change fromRing ((asRing f + asRing g) ^ n) = _
  have h : (asRing f + asRing g) ^ n =
      ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 • (asRing f ^ ij.1 * asRing g ^ ij.2) :=
    (Commute.all (asRing f) (asRing g)).add_pow' n
  refine (congrArg fromRing h).trans ?_
  rw [fromRing_sum]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [convPower_ring, Nat.cast_smul_eq_nsmul]
  rfl

theorem convPower_smul (r : ℝ) (f : Mass) (n : ℕ) :
    convPower (r • f) n = r ^ n • convPower f n := by
  induction n with
  | zero => simp [convPower]
  | succ n ih =>
    rw [convPower, convPower, ih, conv_smul_left, conv_smul_right, smul_smul, pow_succ]

theorem convPower_atom (a : ℤ) (n : ℕ) :
    convPower (atom a) n = atom ((n : ℤ) * a) := by
  induction n with
  | zero => simp [convPower]
  | succ n ih => rw [convPower, ih, conv_atom_add, Nat.cast_succ, add_mul, one_mul]

/-- The convolution mixture of two integer probability masses after (n)
independent choices between components. -/
theorem convPower_mixture (b : ℝ) (A B : Mass) (n : ℕ) :
    convPower (b • A + (1 - b) • B) n =
      ∑ k ∈ Finset.range (n + 1), CXS61Lean3.TV.binMass n b k •
        conv (convPower A k) (convPower B (n - k)) := by
  rw [convPower_add]
  simp_rw [convPower_smul, conv_smul_left, conv_smul_right, smul_smul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k _
  rw [CXS61Lean3.TV.binMass]
  congr 1
  ring

end C153.FastDefect
