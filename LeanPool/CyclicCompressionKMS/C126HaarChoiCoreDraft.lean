/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ChoiKrausRealization
public import LeanPool.CyclicCompressionKMS.C126ContinuousLawPhysicalStates
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Continuous measure-and-prepare data give a positive Choi integral and a finite Kraus channel
on all complex inputs. The effect and preparation data are intermediate inputs. The
representation specialization is developed separately. -/

@[expose] public section

noncomputable section
namespace C126HaarChoiCoreDraft

open MeasureTheory C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousExpectationBridge C126ContinuousLawPhysicalStates
open C126ChoiKrausRealization C126PsdPurification
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y]
  [DecidableEq A] [DecidableEq B]

/-- The explicit complex trace coefficient, with its correct index order. -/
def pair (E X : Rect A A) : ℂ := ∑ i, ∑ j, E j i * X i j

omit [DecidableEq A] in
theorem pair_eq_trace (E X : Rect A A) : pair E X = Matrix.trace (E * X) := by
  unfold pair
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]

omit [DecidableEq A] in
theorem pair_sum (E : Y → Rect A A) (X : Rect A A) :
    pair (∑ z, E z) X = ∑ z, pair (E z) X := by
  simp only [pair, Matrix.sum_apply, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem pair_one (X : Rect A A) : pair 1 X = Matrix.trace X := by
  rw [pair_eq_trace, Matrix.one_mul]

omit [DecidableEq A] in
/-- Born coefficients are genuinely nonnegative complex reals, derived from
PSD factors. No numerical or Hermitian-only probability axiom is assumed. -/
theorem pair_nonneg (E X : Rect A A) (hE : E.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ pair E X := by
  classical
  let P := purificationFactor X
  have hf : P * Pᴴ = X := purificationFactor_factorization X hX
  have hP : (Pᴴ * E * P).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      hE.mul_mul_conjTranspose_same Pᴴ
  have ht : Matrix.trace (Pᴴ * E * P) = Matrix.trace (E * X) := by
    rw [Matrix.trace_mul_cycle, hf, Matrix.trace_mul_comm]
  rw [pair_eq_trace, ← ht]
  exact hP.trace_nonneg

/-- Unnormalized Choi matrix: trace is dim(input), not one. -/
def slice (E : Y → Rect A A) (t : Y → Mat B) : Rect (B × A) (B × A) :=
  ∑ z, (Matrix.of (t z)) ⊗ₖ (E z)ᵀ

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem slice_entry (E : Y → Rect A A) (t : Y → Mat B)
    (b c : B) (i j : A) :
    slice E t (b,i) (c,j) = ∑ z, t z b c * E z j i := by
  simp only [slice, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.transpose_apply]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem slice_posSemidef (E : Y → Rect A A) (t : Y → Mat B)
    (hE : ∀ z, (E z).PosSemidef)
    (ht : ∀ z, Density (Matrix.of (t z))) : (slice E t).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro z _
  exact (ht z).1.kronecker (hE z).transpose

omit [Fintype A] [DecidableEq B] in
theorem slice_partialTrace (E : Y → Rect A A) (t : Y → Mat B)
    (hE : ∑ z, E z = 1) (ht : ∀ z, Density (Matrix.of (t z))) (i j : A) :
    (∑ b, slice E t (b,i) (b,j)) = (1 : Rect A A) i j := by
  simp only [slice_entry]
  rw [Finset.sum_comm]
  have htr (z : Y) : (∑ b, t z b b) = 1 := (ht z).2
  simp only [← Finset.sum_mul, htr, one_mul]
  have he := congrFun (congrFun hE j) i
  simpa only [Matrix.sum_apply, Matrix.one_apply, eq_comm] using he

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- All-input measure/prepare action of the correctly transposed Choi slice. -/
theorem slice_action (E : Y → Rect A A) (t : Y → Mat B)
    (X : Rect A A) (b c : B) :
    choiAction (slice E t) X b c = ∑ z, pair (E z) X * t z b c := by
  simp only [choiAction, Matrix.of_apply, slice_entry, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp only [pair, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

section CompactIntegral
variable {G : Type} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν]
  (E : G → Y → Rect A A) (t : G → Y → Mat B)
  (hEc : ∀ z i j, Continuous (fun g => E g z i j))
  (htc : ∀ z b c, Continuous (fun g => t g z b c))

include hEc htc in
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem continuous_slice_entry (x y : B × A) :
    Continuous (fun g => slice (E g) (t g) x y) := by
  rcases x with ⟨b,i⟩
  rcases y with ⟨c,j⟩
  simp only [slice_entry]
  exact continuous_finsetSum _ (fun z _ => (htc z b c).mul (hEc z j i))

include hEc htc in
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem integrable_slice_entry (x y : B × A) :
    Integrable (fun g => slice (E g) (t g) x y) ν :=
  integrable_of_compact_continuous ν _ (continuous_slice_entry E t hEc htc x y)

/-- The Choi matrix obtained by integrating the outcome-dependent Choi slices. -/
def integratedChoi : Rect (B × A) (B × A) :=
  Matrix.of (entrywiseIntegral ν (fun g => Matrix.of.symm (slice (E g) (t g))))

include hEc htc in
omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem integratedChoi_posSemidef [Finite A]
    (hE : ∀ g z, (E g z).PosSemidef)
    (ht : ∀ g z, Density (Matrix.of (t g z))) :
    (integratedChoi ν E t).PosSemidef := by
  let _ : Fintype A := Fintype.ofFinite A
  apply entrywiseIntegral_posSemidef ν _
    (fun x y => integrable_slice_entry ν E t hEc htc x y)
  intro g
  exact slice_posSemidef (E g) (t g) (hE g) (ht g)

include hEc htc in
omit [Fintype A] [DecidableEq B] in
theorem integratedChoi_partialTrace
    (hE : ∀ g, ∑ z, E g z = 1)
    (ht : ∀ g z, Density (Matrix.of (t g z))) (i j : A) :
    (∑ b, integratedChoi ν E t (b,i) (b,j)) = (1 : Rect A A) i j := by
  change (∑ b, ∫ g, slice (E g) (t g) (b,i) (b,j) ∂ν) = _
  rw [← integral_finsetSum Finset.univ (fun b _ =>
    integrable_slice_entry ν E t hEc htc (b,i) (b,j))]
  have hs (g : G) : (∑ b, slice (E g) (t g) (b,i) (b,j)) = (1 : Rect A A) i j :=
    slice_partialTrace (E g) (t g) (hE g) (ht g) i j
  simp only [hs]
  simp

include hEc htc in
omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem integratedChoi_action (X : Rect A A) (b c : B) :
    choiAction (integratedChoi ν E t) X b c =
      ∫ g, ∑ z, pair (E g z) X * t g z b c ∂ν := by
  have hi (i j : A) : Integrable
      (fun g => slice (E g) (t g) (b,i) (c,j) * X i j) ν :=
    (integrable_slice_entry ν E t hEc htc (b,i) (c,j)).mul_const _
  change (∑ i, ∑ j, (∫ g, slice (E g) (t g) (b,i) (c,j) ∂ν) * X i j) = _
  simp_rw [← integral_mul_const]
  have hj (i : A) :
      (∑ j, ∫ g, slice (E g) (t g) (b,i) (c,j) * X i j ∂ν) =
        ∫ g, ∑ j, slice (E g) (t g) (b,i) (c,j) * X i j ∂ν :=
    (integral_finsetSum Finset.univ (fun j _ => hi i j)).symm
  simp_rw [hj]
  rw [← integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hi i j))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  exact slice_action (E g) (t g) X b c

/-- The actual finite Kraus map is defined, rather than supplied as a premise. -/
def channel : Mat A →ₗ[ℂ] Mat B := choiLinear (integratedChoi ν E t)

include hEc htc in
theorem channel_complete
    (hE : ∀ g z, (E g z).PosSemidef) (hSum : ∀ g, ∑ z, E g z = 1)
    (ht : ∀ g z, Density (Matrix.of (t g z))) :
    Complete (choiKraus (integratedChoi ν E t)) :=
  choiKraus_complete _ (integratedChoi_posSemidef ν E t hEc htc hE ht)
    (integratedChoi_partialTrace ν E t hEc htc hSum ht)

omit [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G] [IsProbabilityMeasure ν] in
theorem channel_represents :
    Represents (choiKraus (integratedChoi ν E t)) (channel ν E t) :=
  choiLinear_represents _

include hEc htc in
theorem channel_all_input
    (hE : ∀ g z, (E g z).PosSemidef)
    (ht : ∀ g z, Density (Matrix.of (t g z))) (X : Mat A) (b c : B) :
    channel ν E t X b c = ∫ g, ∑ z, pair (E g z) (Matrix.of X) * t g z b c ∂ν := by
  have ha := congrFun (congrFun (choiLinear_action (integratedChoi ν E t)
    (integratedChoi_posSemidef ν E t hEc htc hE ht) X) b) c
  exact ha.trans (integratedChoi_action ν E t hEc htc (Matrix.of X) b c)

end CompactIntegral
end C126HaarChoiCoreDraft

-- Ordinary audits of every explicit owned declaration and representation field.
