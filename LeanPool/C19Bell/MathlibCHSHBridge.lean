/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from the MIT-licensed upstream repository gpartin/LeanBellDerivation
at exact revision 57c9e02d3c901facca83d10f27afce79ce1af0aa.
Preserve the upstream copyright and MIT permission notice.
-/
module

public import LeanPool.C19Bell.Bound
public import Mathlib.Algebra.Star.CHSH
public import Mathlib.Algebra.Order.Star.Real

/-! # Independent CHSH target for separated binary native meters

The actual two-region free-history trace is reduced by native finite
propagation, not by imposing abstract factorization on its outputs. For binary
meters, the four native readouts form Mathlib's independently defined
commutative ordered-star-ring CHSH tuple. The independent inequality and its
sign-reversed version then bound the same native ensemble correlations.
Fractional meters remain covered by the existing broader native theorem.
This is the local obstruction, not a noncommutative operator realization of
the joint-pair readout or an experimental outcome-frequency claim.
-/

@[expose] public noncomputable section
namespace C19Bell
open LeanEinstein.Stage1 C19Born

variable {n : ℕ} {A B : Set Site}

/-- A binary meter is a concrete readout from a native evolved trace, with a
specified output sign. It is included in the existing bounded meter type. -/
abbrev BinaryMeter (n : ℕ) (zone : Set Site) :=
  Bool → Trace n zone → Bool

/-- Encode the actual binary meter output as a signed real result. -/
def binaryValue (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem binaryValue_sq (b : Bool) : binaryValue b ^ 2 = 1 := by
  cases b <;> norm_num [binaryValue]

@[simp] theorem binaryValue_abs (b : Bool) : |binaryValue b| = 1 := by
  cases b <;> norm_num [binaryValue]

/-- No artificial probability or independent source is introduced. The
bounded readout is precisely the given native trace's binary decision. -/
def BinaryMeter.toMeter (M : BinaryMeter n A) : Meter n A :=
  fun a trace => ⟨binaryValue (M a trace), by rw [binaryValue_abs]⟩

/-- Read the left native meter with a fixed reference setting on the right. -/
def leftNative (h : ℝ) (t : Trial n A B) (M : BinaryMeter n A) (a : Bool) : ℝ :=
  binaryValue (M a (traceAt n A (t.history h a false)))

/-- Read the right native meter with a fixed reference setting on the left. -/
def rightNative (h : ℝ) (t : Trial n A B) (M : BinaryMeter n B) (b : Bool) : ℝ :=
  binaryValue (M b (traceAt n B (t.history h false b)))

/-- Native separation identifies the product with the fixed local readouts
for both settings, even though the two traces may share correlated sources. -/
theorem binary_product_native (h : ℝ) (t : Trial n A B)
    (L : BinaryMeter n A) (R : BinaryMeter n B) (a b : Bool) :
    product h t L.toMeter R.toMeter a b =
      leftNative h t L a * rightNative h t R b := by
  unfold product leftNative rightNative BinaryMeter.toMeter
  dsimp only
  rw [(t.separated h a b).1, (t.separated h a b).2]

/-- The actual native readings supply the independent target's four
self-adjoint involutions and all cross commutativity conditions. -/
theorem binary_native_CHSHTuple (h : ℝ) (t : Trial n A B)
    (L : BinaryMeter n A) (R : BinaryMeter n B) :
    IsCHSHTuple (leftNative h t L false) (leftNative h t L true)
      (rightNative h t R false) (rightNative h t R true) := by
  constructor
  · exact binaryValue_sq _
  · exact binaryValue_sq _
  · exact binaryValue_sq _
  · exact binaryValue_sq _
  · simp
  · simp
  · simp
  · simp
  · exact mul_comm _ _
  · exact mul_comm _ _
  · exact mul_comm _ _
  · exact mul_comm _ _

/-- Reversing both left signs gives the second independent tuple. This
is the opposite convention for the very same native outcomes. -/
theorem negate_left_CHSHTuple {a b c d : ℝ} (T : IsCHSHTuple a b c d) :
    IsCHSHTuple (-a) (-b) c d := by
  constructor
  · simpa using T.A₀_inv
  · simpa using T.A₁_inv
  · exact T.B₀_inv
  · exact T.B₁_inv
  · simp
  · simp
  · exact T.B₀_sa
  · exact T.B₁_sa
  · exact mul_comm _ _
  · exact mul_comm _ _
  · exact mul_comm _ _
  · exact mul_comm _ _

/-- This invokes Mathlib's exact ordered-star-ring theorem twice, not the
native scalar proof or a restated CHSH bound. -/
theorem mathlib_CHSH_abs {a b c d : ℝ} (T : IsCHSHTuple a b c d) :
    |a*c+a*d+b*c-b*d| ≤ 2 := by
  have hi := CHSH_inequality_of_comm a b c d T
  have lo := CHSH_inequality_of_comm (-a) (-b) c d (negate_left_CHSHTuple T)
  exact abs_le.mpr ⟨by linarith, hi⟩

/-- The independently formalized inequality now applies to the underlying
native free-history products themselves, not an arbitrary table. -/
theorem binary_trial_mathlib_bound (h : ℝ) (t : Trial n A B)
    (L : BinaryMeter n A) (R : BinaryMeter n B) :
    |score (product h t L.toMeter R.toMeter)| ≤ 2 := by
  simp only [score, binary_product_native]
  exact mathlib_CHSH_abs (binary_native_CHSHTuple h t L R)

variable {ι : Type} [Fintype ι]

/-- One and the same ensemble weights for all four settings transport the
independent per-history inequality to the native correlation operator.
The history dependence has not been discarded; the separation theorem is
used before averaging and no outcome-dependent conditioning is allowed. -/
theorem binary_ensemble_mathlib_bound (h : ℝ) (t : ι → Trial n A B)
    (L : BinaryMeter n A) (R : BinaryMeter n B)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    |score (correlations h t L.toMeter R.toMeter w)| ≤ 2 := by
  have eq : score (correlations h t L.toMeter R.toMeter w) =
      ∑ i, w i * score (product h (t i) L.toMeter R.toMeter) := by
    simp only [score, correlations, mul_sub, mul_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (binary_trial_mathlib_bound h (t i) L R) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, total, one_mul]

end C19Bell
