/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CanonicalGuardExpressions
public import LeanPool.WeightedClockIdentifiability.PhysicalTransferExpressions
public import LeanPool.WeightedClockIdentifiability.TwoPortGapPolynomials
public import LeanPool.WeightedClockIdentifiability.Partial43Observations

/-! Actual DRE10 generic43 expressions on an arbitrary finite ambient network.
The family is the canonical selected numerator B chart (including every
candidate division operand) together with the 21 prescribed raw-reading
differences. Leaf semantics use actual killed/normalization units, including
zero boundary rates; positive physical adapters require ordinary connectivity.
Nonempty/open/dense conclusions in this module retain explicit valid nonzero
expression witnesses. A topology-specific boundary realization is separate.
Only the unweighted effective-rate model is claimed here. -/

@[expose] public section

namespace CXS6106n.Connected43GuardExpressions

open Matrix CXS61.PhysicalResponse CXS61.PartialStationarity
open CellObservationUniqueness ObservationSeparation SparseDeterminants
open MatrixObservations LocalMatrixObservations K4BranchCompleteness
open RationalCertificateClearing
open scoped BigOperators
noncomputable section

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The values assigned to the rate variables of the polynomial ring. -/
abbrev rateAssignment (f r : E → ℝ) : E × Bool → ℝ :=
  PhysicalTransferExpressions.rateAssignment f r

omit [Fintype E] [DecidableEq E] in
theorem rateAssignment_eta (x : E × Bool → ℝ) :
    rateAssignment (fun e => x (e,false)) (fun e => x (e,true)) = x := by
  ext p
  cases p with
  | mk e b => cases b <;> rfl

/-- The rational expressions for the selected entries of `B`. -/
def selectedBExpression (src dst : E → Fin (n + 1)) (cell : Fin 6 → E) :
    CanonicalGuardExpressions.ExpressionMatrix (E × Bool) :=
  (PhysicalTransferExpressions.expressionB src dst).submatrix cell cell

omit [DecidableEq E] in
/-- Evaluation is the actual selected full-killed-inverse B, at all real rates.
It is not a substituted smaller-network transfer or an assumed seed equality. -/
theorem selectedB_evaluate (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (f r : E → ℝ) :
    CanonicalGuardExpressions.evaluatedMatrix (selectedBExpression src dst cell)
      (rateAssignment f r) = (physicalB src dst f r).submatrix cell cell := by
  ext i j
  exact PhysicalTransferExpressions.expressionB_evaluate src dst f r (cell i) (cell j)

omit [DecidableEq E] in
theorem expressionB_valid_of_killed_det (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hS : (killed (rateGenerator src dst f r)).det ≠ 0) (e g : E) :
    (PhysicalTransferExpressions.expressionB src dst e g).ValidAt
      (rateAssignment f r) := by
  change True ∧ True ∧ PhysicalTransferPolynomials.evaluation f r
    (PhysicalTransferPolynomials.denominatorB src dst) ≠ 0
  exact ⟨trivial,trivial,by rwa [PhysicalTransferPolynomials.eval_denominatorB]⟩

omit [DecidableEq E] in
/-- This adapter permits boundary rates and assumes only the actual killed unit. -/
theorem expressionB_valid_of_killed_unit (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hS : IsUnit (killed (rateGenerator src dst f r))) (e g : E) :
    (PhysicalTransferExpressions.expressionB src dst e g).ValidAt
      (rateAssignment f r) :=
  expressionB_valid_of_killed_det src dst f r
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hS)) e g

omit [DecidableEq E] in
theorem selectedB_valid_of_killed_unit (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (f r : E → ℝ) (hS : IsUnit (killed (rateGenerator src dst f r))) :
    ∀ i j, (selectedBExpression src dst cell i j).ValidAt (rateAssignment f r) :=
  fun i j => expressionB_valid_of_killed_unit src dst f r hS (cell i) (cell j)

omit [DecidableEq E] in
theorem selectedB_valid_connected (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (f r : E → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst) :
    ∀ i j, (selectedBExpression src dst cell i j).ValidAt (rateAssignment f r) := by
  classical
  exact fun i j => expressionB_valid_of_killed_det src dst f r
    (ConnectedEdgeResponse.physical_prerequisites src dst f r hf hr hc).2.1
      (cell i) (cell j)

/-- The rate generator with the specified controls applied. -/
def controlledGenerator (src dst : E → Fin (n + 1)) (f r b : E → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  rateGenerator src dst (fun e => b e * f e) (fun e => b e * r e)

omit [DecidableEq E] in
/-- Exact inverse-defined root law, even at zero boundary rates once the actual
normalization determinant is nonzero. No root-star support or response premise. -/
theorem readingExpression_spec_of_normalized_det (src dst : E → Fin (n + 1))
    (f r b : E → ℝ) (hM : (normalized (controlledGenerator src dst f r b)).det ≠ 0) :
    (ControlledReadingPolynomials.readingExpression src dst b).ValidAt (rateAssignment f r) ∧
    (ControlledReadingPolynomials.readingExpression src dst b).evaluate (rateAssignment f r) =
      law (controlledGenerator src dst f r b) 0 := by
  constructor
  · change True ∧ True ∧ PhysicalTransferPolynomials.evaluation f r
      (ControlledReadingPolynomials.controlledDenominatorA src dst b) ≠ 0
    refine ⟨trivial,trivial,?_⟩
    rwa [ControlledReadingPolynomials.eval_controlledDenominatorA]
  · change PhysicalTransferPolynomials.evaluation f r
        (ControlledReadingPolynomials.controlledDenominatorB src dst b) *
      (PhysicalTransferPolynomials.evaluation f r
        (ControlledReadingPolynomials.controlledDenominatorA src dst b))⁻¹ = _
    rw [ControlledReadingPolynomials.eval_controlledDenominatorA,
      ControlledReadingPolynomials.eval_controlledDenominatorB, ← div_eq_mul_inv]
    exact (TwoPortGapPolynomials.law_root_det _ hM).symm

omit [DecidableEq E] in
theorem readingExpression_spec_of_normalized_unit (src dst : E → Fin (n + 1))
    (f r b : E → ℝ) (hM : IsUnit (normalized (controlledGenerator src dst f r b))) :
    (ControlledReadingPolynomials.readingExpression src dst b).ValidAt (rateAssignment f r) ∧
    (ControlledReadingPolynomials.readingExpression src dst b).evaluate (rateAssignment f r) =
      law (controlledGenerator src dst f r b) 0 :=
  readingExpression_spec_of_normalized_det src dst f r b
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hM))

omit [DecidableEq E] in
theorem controlled_normalized_det_connected (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst)
    (b : E → ℝ) (hb : ∀ e, 0 < b e) :
    (normalized (controlledGenerator src dst f r b)).det ≠ 0 := by
  classical
  exact (ConnectedEdgeResponse.physical_prerequisites src dst
    (fun e => b e * f e) (fun e => b e * r e)
    (fun e => mul_pos (hb e) (hf e)) (fun e => mul_pos (hb e) (hr e)) hc).1

omit [DecidableEq E] in
theorem readingExpression_spec_connected (src dst : E → Fin (n + 1)) (f r b : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hb : ∀ e, 0 < b e)
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst) :
    (ControlledReadingPolynomials.readingExpression src dst b).ValidAt (rateAssignment f r) ∧
    (ControlledReadingPolynomials.readingExpression src dst b).evaluate (rateAssignment f r) =
      law (controlledGenerator src dst f r b) 0 :=
  readingExpression_spec_of_normalized_det src dst f r b
    (controlled_normalized_det_connected src dst f r hf hr hc b hb)

omit [DecidableEq E] in
theorem readingExpression_actual_of_normalized_det (src dst : E → Fin (n + 1))
    (f r c : E → ℝ) (θ : ℝ)
    (hM : (normalized (controlledGenerator src dst f r
      (PhysicalCellObservations.barrier c))).det ≠ 0) :
    ConnectedEdgeResponse.reading src dst f r θ c = θ *
      (ControlledReadingPolynomials.readingExpression src dst
        (PhysicalCellObservations.barrier c)).evaluate (rateAssignment f r) := by
  rw [(readingExpression_spec_of_normalized_det src dst f r _ hM).2]
  rfl

theorem singletonDifference_spec_of_normalized_det (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (e : E) (θ : ℝ)
    (h1 : (normalized (controlledGenerator src dst f r
      (PhysicalCellObservations.barrier (singletonIncrement e 1)))).det ≠ 0)
    (h2 : (normalized (controlledGenerator src dst f r
      (PhysicalCellObservations.barrier (singletonIncrement e 2)))).det ≠ 0) :
    (ControlledReadingPolynomials.singletonDifferenceExpression src dst e).ValidAt
      (rateAssignment f r) ∧
    ConnectedEdgeResponse.reading src dst f r θ (singletonIncrement e 1) -
      ConnectedEdgeResponse.reading src dst f r θ (singletonIncrement e 2) =
      θ * (ControlledReadingPolynomials.singletonDifferenceExpression src dst e).evaluate
        (rateAssignment f r) := by
  constructor
  · exact ⟨(readingExpression_spec_of_normalized_det src dst f r _ h1).1,
      (readingExpression_spec_of_normalized_det src dst f r _ h2).1⟩
  · rw [readingExpression_actual_of_normalized_det src dst f r _ θ h1,
      readingExpression_actual_of_normalized_det src dst f r _ θ h2]
    change θ * _ - θ * _ = θ * (_ + -_)
    ring

theorem pairDifference_spec_of_normalized_det (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (e g : E) (θ : ℝ)
    (h1 : (normalized (controlledGenerator src dst f r
      (PhysicalCellObservations.barrier (pairIncrement e g 1)))).det ≠ 0)
    (h2 : (normalized (controlledGenerator src dst f r
      (PhysicalCellObservations.barrier (pairIncrement e g 2)))).det ≠ 0) :
    (ControlledReadingPolynomials.pairDifferenceExpression src dst e g).ValidAt
      (rateAssignment f r) ∧
    ConnectedEdgeResponse.reading src dst f r θ (pairIncrement e g 1) -
      ConnectedEdgeResponse.reading src dst f r θ (pairIncrement e g 2) =
      θ * (ControlledReadingPolynomials.pairDifferenceExpression src dst e g).evaluate
        (rateAssignment f r) := by
  constructor
  · exact ⟨(readingExpression_spec_of_normalized_det src dst f r _ h1).1,
      (readingExpression_spec_of_normalized_det src dst f r _ h2).1⟩
  · rw [readingExpression_actual_of_normalized_det src dst f r _ θ h1,
      readingExpression_actual_of_normalized_det src dst f r _ θ h2]
    change θ * _ - θ * _ = θ * (_ + -_)
    ring

theorem singletonDifference_spec_of_normalized_unit (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (e : E) (θ : ℝ)
    (h1 : IsUnit (normalized (controlledGenerator src dst f r
      (PhysicalCellObservations.barrier (singletonIncrement e 1)))))
    (h2 : IsUnit (normalized (controlledGenerator src dst f r
      (PhysicalCellObservations.barrier (singletonIncrement e 2))))) :
    (ControlledReadingPolynomials.singletonDifferenceExpression src dst e).ValidAt
      (rateAssignment f r) ∧
    ConnectedEdgeResponse.reading src dst f r θ (singletonIncrement e 1) -
      ConnectedEdgeResponse.reading src dst f r θ (singletonIncrement e 2) =
      θ * (ControlledReadingPolynomials.singletonDifferenceExpression src dst e).evaluate
        (rateAssignment f r) :=
  singletonDifference_spec_of_normalized_det src dst f r e θ
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h1))
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h2))

theorem pairDifference_spec_of_normalized_unit (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (e g : E) (θ : ℝ)
    (h1 : IsUnit (normalized (controlledGenerator src dst f r
      (PhysicalCellObservations.barrier (pairIncrement e g 1)))))
    (h2 : IsUnit (normalized (controlledGenerator src dst f r
      (PhysicalCellObservations.barrier (pairIncrement e g 2))))) :
    (ControlledReadingPolynomials.pairDifferenceExpression src dst e g).ValidAt
      (rateAssignment f r) ∧
    ConnectedEdgeResponse.reading src dst f r θ (pairIncrement e g 1) -
      ConnectedEdgeResponse.reading src dst f r θ (pairIncrement e g 2) =
      θ * (ControlledReadingPolynomials.pairDifferenceExpression src dst e g).evaluate
        (rateAssignment f r) :=
  pairDifference_spec_of_normalized_det src dst f r e g θ
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h1))
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h2))

theorem singletonDifference_spec_connected (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst) (e : E) (θ : ℝ) :
    (ControlledReadingPolynomials.singletonDifferenceExpression src dst e).ValidAt
      (rateAssignment f r) ∧
    ConnectedEdgeResponse.reading src dst f r θ (singletonIncrement e 1) -
      ConnectedEdgeResponse.reading src dst f r θ (singletonIncrement e 2) =
      θ * (ControlledReadingPolynomials.singletonDifferenceExpression src dst e).evaluate
        (rateAssignment f r) :=
  singletonDifference_spec_of_normalized_det src dst f r e θ
    (controlled_normalized_det_connected src dst f r hf hr hc _
      (PhysicalCellObservations.singleton_barrier_positive e 1 (by norm_num)))
    (controlled_normalized_det_connected src dst f r hf hr hc _
      (PhysicalCellObservations.singleton_barrier_positive e 2 (by norm_num)))

theorem pairDifference_spec_connected (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst) (e g : E) (θ : ℝ) :
    (ControlledReadingPolynomials.pairDifferenceExpression src dst e g).ValidAt
      (rateAssignment f r) ∧
    ConnectedEdgeResponse.reading src dst f r θ (pairIncrement e g 1) -
      ConnectedEdgeResponse.reading src dst f r θ (pairIncrement e g 2) =
      θ * (ControlledReadingPolynomials.pairDifferenceExpression src dst e g).evaluate
        (rateAssignment f r) :=
  pairDifference_spec_of_normalized_det src dst f r e g θ
    (controlled_normalized_det_connected src dst f r hf hr hc _
      (PhysicalCellObservations.pair_barrier_positive e g 1 (by norm_num)))
    (controlled_normalized_det_connected src dst f r hf hr hc _
      (PhysicalCellObservations.pair_barrier_positive e g 2 (by norm_num)))

theorem cellGuard_valid_connected (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst) (cell : Fin 6 → E)
    (i : ControlledReadingPolynomials.NonflatGuardIndex) :
    (ControlledReadingPolynomials.cellGuardExpression src dst cell i).ValidAt
      (rateAssignment f r) := by
  cases i with
  | inl i => exact (singletonDifference_spec_connected src dst f r hf hr hc (cell i) 1).1
  | inr p => exact (pairDifference_spec_connected src dst f r hf hr hc
      (cell p.val.1) (cell p.val.2) 1).1

/-- The indices of the nonvanishing guards for the reference chart. -/
abbrev GuardIndex := Sum CanonicalGuardExpressions.GuardIndex
  ControlledReadingPolynomials.NonflatGuardIndex

/-- Actual ambient Fin6 numerator chart plus the 21 actual protocol differences.
No generic29 determinant or support-set family is substituted. -/
def expressions (src dst : E → Fin (n + 1)) (cell : Fin 6 → E) :
    GuardIndex → RationalExpression (E × Bool)
  | .inl g => CanonicalGuardExpressions.guardExpressions (selectedBExpression src dst cell) g
  | .inr g => ControlledReadingPolynomials.cellGuardExpression src dst cell g

/-- The polynomial factors whose nonvanishing defines the admissible set. -/
def factors (src dst : E → Fin (n + 1)) (cell : Fin 6 → E) :
    GuardIndex → PhysicalTransferPolynomials.RatePolynomial E :=
  fun g => (expressions src dst cell g).clearedFactor

/-- The parameter locus where every required guard is nonzero. -/
def goodSet (src dst : E → Fin (n + 1)) (cell : Fin 6 → E) : Set (E × Bool → ℝ) :=
  positiveLocus (expressions src dst cell)

theorem nonflat_guard_count : Fintype.card ControlledReadingPolynomials.NonflatGuardIndex = 21 := by
  decide

/-- Ordered product guards and all candidate division operands are kept, so
the finite family has 124 numerator-chart guards and 21 raw nonflat guards. -/
theorem guard_count : Fintype.card GuardIndex = 145 := by
  have hchart : Fintype.card CanonicalGuardExpressions.GuardIndex = 124 := by
    decide +kernel
  rw [Fintype.card_sum, hchart, nonflat_guard_count]

theorem goodSet_eq_polynomial_locus (src dst : E → Fin (n + 1)) (cell : Fin 6 → E) :
    goodSet src dst cell = PositiveGenericSet.positiveGoodSet (factors src dst cell) :=
  positiveLocus_eq_polynomial_locus _

omit [DecidableEq E] in
/-- Useful boundary adapter for the topology-specific seed construction. -/
theorem selectedB_seedB_guard_witness (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (f r : E → ℝ) (hS : IsUnit (killed (rateGenerator src dst f r)))
    (he : (physicalB src dst f r).submatrix cell cell = K4SeedUniqueness.seedB) :
    ∀ g, (CanonicalGuardExpressions.guardExpressions (selectedBExpression src dst cell) g).ValidAt
        (rateAssignment f r) ∧
      (CanonicalGuardExpressions.guardExpressions (selectedBExpression src dst cell) g).evaluate
        (rateAssignment f r) ≠ 0 := by
  apply CanonicalGuardExpressions.seedB_guard_family_witness
  · exact selectedB_valid_of_killed_unit src dst cell f r hS
  · rw [selectedB_evaluate,he]

open Partial43Observations

/-- The actual connected-law raw table, before baseline division. -/
def rawTable (m : PhysicalCell n E) : ObservationTable (Fin 6) where
  singleton1 i := m.reading (singletonIncrement (m.cell i) 1)
  singleton2 i := m.reading (singletonIncrement (m.cell i) 2)
  pair1 i j := m.reading (pairIncrement (m.cell i) (m.cell j) 1)
  pair2 i j := m.reading (pairIncrement (m.cell i) (m.cell j) 2)

theorem cellGuard_values_raw_nonflat (m : PhysicalCell n E)
    (hn : ∀ i, (ControlledReadingPolynomials.cellGuardExpression m.src m.dst m.cell i).evaluate
      (rateAssignment m.f m.r) ≠ 0) :
    NonflatTable (fun i j : Fin 6 => i ≠ j) (rawTable m) := by
  constructor
  · intro i heq
    have hd := (singletonDifference_spec_connected m.src m.dst m.f m.r m.fpos m.rpos
      m.connected (m.cell i) m.θ).2
    have hv := mul_ne_zero (ne_of_gt m.θpos) (hn (.inl i))
    apply hv
    change m.reading (singletonIncrement (m.cell i) 1) =
      m.reading (singletonIncrement (m.cell i) 2) at heq
    change m.θ * (ControlledReadingPolynomials.singletonDifferenceExpression m.src m.dst
      (m.cell i)).evaluate (rateAssignment m.f m.r) = 0
    rw [← hd]
    change m.reading _ - m.reading _ = 0
    rw [heq,sub_self]
  · intro i j hij heq
    have hp : (ControlledReadingPolynomials.pairDifferenceExpression m.src m.dst
        (m.cell i) (m.cell j)).evaluate (rateAssignment m.f m.r) ≠ 0 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hn (.inr ⟨(i,j),hlt⟩)
      · rw [ControlledReadingPolynomials.pairDifference_comm]
        exact hn (.inr ⟨(j,i),hgt⟩)
    have hd := (pairDifference_spec_connected m.src m.dst m.f m.r m.fpos m.rpos
      m.connected (m.cell i) (m.cell j) m.θ).2
    have hv := mul_ne_zero (ne_of_gt m.θpos) hp
    apply hv
    change m.reading (pairIncrement (m.cell i) (m.cell j) 1) =
      m.reading (pairIncrement (m.cell i) (m.cell j) 2) at heq
    rw [← hd]
    change m.reading _ - m.reading _ = 0
    rw [heq,sub_self]

/-- Positive baseline and the actual determinant response derive the selected
transfer-table nonflatness from raw readings under ordinary connectivity. -/
theorem raw_nonflat_transfer_nonflat (m : PhysicalCell n E)
    (hraw : NonflatTable (fun i j : Fin 6 => i ≠ j) (rawTable m)) :
    NonflatTable (fun i j : Fin 6 => i ≠ j) (table m.A m.B) := by
  have hb : ConnectedEdgeResponse.reading m.src m.dst m.f m.r m.θ 0 ≠ 0 := by
    rw [ConnectedEdgeResponse.baseline_reading]
    exact mul_ne_zero (ne_of_gt m.θpos) (ne_of_gt
      (ConnectedEdgeResponse.physical_prerequisites m.src m.dst m.f m.r
        m.fpos m.rpos m.connected).2.2.2)
  constructor
  · intro i heq
    apply hraw.singleton i
    change ConnectedEdgeResponse.reading m.src m.dst m.f m.r m.θ (singletonIncrement (m.cell i) 1) =
      ConnectedEdgeResponse.reading m.src m.dst m.f m.r m.θ (singletonIncrement (m.cell i) 2)
    apply (div_left_inj₀ hb).mp
    rw [ConnectedEdgeResponse.reading_response m.src m.dst m.f m.r _ m.θ m.fpos m.rpos
        (PhysicalCellObservations.singleton_barrier_positive (m.cell i) 1 (by norm_num))
        m.θpos m.connected,
      ConnectedEdgeResponse.reading_response m.src m.dst m.f m.r _ m.θ m.fpos m.rpos
        (PhysicalCellObservations.singleton_barrier_positive (m.cell i) 2 (by norm_num))
        m.θpos m.connected]
    simpa only [table,PhysicalCell.A,PhysicalCell.B,selected_singleton] using heq
  · intro i j hij heq
    apply hraw.pair i j hij
    change ConnectedEdgeResponse.reading m.src m.dst m.f m.r m.θ
        (pairIncrement (m.cell i) (m.cell j) 1) =
      ConnectedEdgeResponse.reading m.src m.dst m.f m.r m.θ
        (pairIncrement (m.cell i) (m.cell j) 2)
    apply (div_left_inj₀ hb).mp
    rw [ConnectedEdgeResponse.reading_response m.src m.dst m.f m.r _ m.θ m.fpos m.rpos
        (PhysicalCellObservations.pair_barrier_positive (m.cell i) (m.cell j) 1 (by norm_num))
        m.θpos m.connected,
      ConnectedEdgeResponse.reading_response m.src m.dst m.f m.r _ m.θ m.fpos m.rpos
        (PhysicalCellObservations.pair_barrier_positive (m.cell i) (m.cell j) 2 (by norm_num))
        m.θpos m.connected]
    simpa only [table,PhysicalCell.A,PhysicalCell.B,
      selected_pair _ _ m.cell m.cell_injective i j hij] using heq

/-- Construct the reference chart from the nonvanishing guards. -/
def goodSetReferenceChart (m : PhysicalCell n E)
    (hx : rateAssignment m.f m.r ∈ goodSet m.src m.dst m.cell) : Chart m.B := by
  have hn : ∀ g, (CanonicalGuardExpressions.guardExpressions
      (selectedBExpression m.src m.dst m.cell) g).evaluate (rateAssignment m.f m.r) ≠ 0 :=
    fun g => (hx.2 (.inl g)).2
  have hf : ∃ C : Rows, CanonicalGuardExpressions.evaluatedMatrix
      (selectedBExpression m.src m.dst m.cell) (rateAssignment m.f m.r) = C * U4 := by
    rw [selectedB_evaluate]
    exact (CellFactorization.physical_cell_factors m.src m.dst m.f m.r m.cell
      (PartialLocalFactors.vertexMap m.w) m.tails m.heads).2
  have hc := CanonicalGuardExpressions.chartFromExpressionValues
    (selectedBExpression m.src m.dst m.cell) (rateAssignment m.f m.r) hf hn
  simpa only [selectedB_evaluate,PhysicalCell.B] using hc

theorem goodSet_transfer_nonflat (m : PhysicalCell n E)
    (hx : rateAssignment m.f m.r ∈ goodSet m.src m.dst m.cell) :
    NonflatTable (fun i j : Fin 6 => i ≠ j) (table m.A m.B) :=
  raw_nonflat_transfer_nonflat m (cellGuard_values_raw_nonflat m (fun i => (hx.2 (.inr i)).2))

/-- The actual finite family identifies the original triangle affinity against
EVERY positive compatible connected competitor, with independent dimension and
edge type. Only the reference has the expression chart/nonflat guard premise. -/
theorem goodSet_actual43_identifies_original_affinity
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E')
    (hx : rateAssignment m.f m.r ∈ goodSet m.src m.dst m.cell)
    (hobs : PhysicalCell.Matches43 m m') :
    m'.NormalizedRates = m.NormalizedRates ∧
      m'.cycleExponential = m.cycleExponential ∧ m'.cycleAffinity = m.cycleAffinity :=
  PhysicalCell.actual43_identifies_original_affinity m m' hobs
    (goodSet_transfer_nonflat m hx) (goodSetReferenceChart m hx)

theorem factors_witnesses_of_expression_witnesses (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hw : ∀ g : GuardIndex, ∃ x : E × Bool → ℝ,
      (expressions src dst cell g).ValidAt x ∧ (expressions src dst cell g).evaluate x ≠ 0) :
    ∀ g, ∃ x : E × Bool → ℝ, MvPolynomial.eval x (factors src dst cell g) ≠ 0 := by
  intro g
  obtain ⟨x,hv,he⟩ := hw g
  exact ⟨x,(RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mpr
    ⟨RationalExpression.validAt_safety _ _ hv,he⟩⟩

/-- Every pole/numerator factor is retained in this nonzero finite product.
Actual expression witnesses remain premises for later forest realization. -/
theorem finite_product_nonzero_of_expression_witnesses (src dst : E → Fin (n + 1))
    (cell : Fin 6 → E)
    (hw : ∀ g : GuardIndex, ∃ x : E × Bool → ℝ,
      (expressions src dst cell g).ValidAt x ∧ (expressions src dst cell g).evaluate x ≠ 0) :
    (∏ g : GuardIndex, factors src dst cell g) ≠ 0 := by
  classical
  simpa using PositiveGenericSet.finite_product_nonzero Finset.univ (factors src dst cell)
    (fun g _ => factors_witnesses_of_expression_witnesses src dst cell hw g)

theorem nonempty_open_of_expression_witnesses (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hw : ∀ g : GuardIndex, ∃ x : E × Bool → ℝ,
      (expressions src dst cell g).ValidAt x ∧ (expressions src dst cell g).evaluate x ≠ 0) :
    IsOpen (goodSet src dst cell) ∧ (goodSet src dst cell).Nonempty :=
  nonempty_open_positive_locus_of_valid _ hw

/-- The supplied actual witnesses prove nonvanishing arbitrarily near every
nonnegative ambient assignment, without a positive-witness or continuity premise. -/
theorem arbitrarily_near_nonnegative_of_expression_witnesses
    (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hw : ∀ g : GuardIndex, ∃ z : E × Bool → ℝ,
      (expressions src dst cell g).ValidAt z ∧ (expressions src dst cell g).evaluate z ≠ 0)
    (x : E × Bool → ℝ) (hx : ∀ p, 0 ≤ x p) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ goodSet src dst cell, dist x y < ε := by
  obtain ⟨y,hy,hg⟩ := PositiveGenericSet.simultaneous_nonvanishing_in_box Finset.univ
    (factors src dst cell)
    (fun g _ => factors_witnesses_of_expression_witnesses src dst cell hw g)
    (fun p => Set.Ioo (x p) (x p + ε))
    (fun p => Set.Ioo_infinite (by linarith))
  refine ⟨y,?_,?_⟩
  · rw [goodSet_eq_polynomial_locus]
    exact ⟨fun p => lt_of_le_of_lt (hx p) (hy p).1,fun g => hg g (by simp)⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro p
    rw [Real.dist_eq,abs_of_nonpos (by linarith [(hy p).1])]
    linarith [(hy p).2]

theorem positive_orthant_subset_closure_of_expression_witnesses
    (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hw : ∀ g : GuardIndex, ∃ z : E × Bool → ℝ,
      (expressions src dst cell g).ValidAt z ∧ (expressions src dst cell g).evaluate z ≠ 0) :
    {x : E × Bool → ℝ | ∀ p, 0 < x p} ⊆ closure (goodSet src dst cell) := by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  exact arbitrarily_near_nonnegative_of_expression_witnesses src dst cell hw x
    (fun p => (hx p).le) ε hε

end
end CXS6106n.Connected43GuardExpressions
