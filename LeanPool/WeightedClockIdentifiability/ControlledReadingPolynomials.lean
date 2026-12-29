/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalTransferPolynomials
public import LeanPool.WeightedClockIdentifiability.RationalCertificateClearing
public import LeanPool.WeightedClockIdentifiability.PhysicalCellObservations
public import LeanPool.WeightedClockIdentifiability.K4ObservationBridge
public import Mathlib.Algebra.MvPolynomial.Monad

/-! Fixed symmetric controls act by polynomial substitution in the base rate
variables. Actual positive stationary readings and their raw two-amplitude
differences are explicit rational expressions, with all denominators guarded. -/

@[expose] public section

namespace CXS6106n.ControlledReadingPolynomials
open PhysicalTransferPolynomials RationalCertificateClearing
open PhysicalCellObservations ObservationSeparation SparseDeterminants
open CXS61.PhysicalResponse CXS61.PositiveResponse
noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- The values assigned to the rate variables of the polynomial ring. -/
def rateAssignment (f r : E → ℝ) : E × Bool → ℝ :=
  fun p => if p.2 then r p.1 else f p.1

/-- A fixed symmetric multiplier scales both directional variables of an edge. -/
def controlSubstitution (b : E → ℝ) : RatePolynomial E →ₐ[ℝ] RatePolynomial E :=
  MvPolynomial.aeval (fun p => MvPolynomial.C (b p.1) * MvPolynomial.X p)

omit [Fintype E] [DecidableEq E] in
theorem eval_controlSubstitution (f r b : E → ℝ) (P : RatePolynomial E) :
    evaluation f r (controlSubstitution b P) =
      evaluation (fun e => b e * f e) (fun e => b e * r e) P := by
  simp only [evaluation, controlSubstitution, MvPolynomial.eval,
    MvPolynomial.map_aeval, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_comp_C, map_mul,
    MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', RingHom.id_apply]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext p
  cases p with
  | mk e k => cases k <;> rfl

/-- The controlled denominator polynomial for the `A` response. -/
def controlledDenominatorA (src dst : E → Fin (n + 1)) (b : E → ℝ) : RatePolynomial E :=
  controlSubstitution b (denominatorA src dst)

/-- The controlled denominator polynomial for the `B` response. -/
def controlledDenominatorB (src dst : E → Fin (n + 1)) (b : E → ℝ) : RatePolynomial E :=
  controlSubstitution b (denominatorB src dst)

omit [DecidableEq E] in
theorem eval_controlledDenominatorA (src dst : E → Fin (n + 1)) (f r b : E → ℝ) :
    evaluation f r (controlledDenominatorA src dst b) =
      (normalized (rateGenerator src dst
        (fun e => b e * f e) (fun e => b e * r e))).det := by
  rw [controlledDenominatorA, eval_controlSubstitution, eval_denominatorA]

omit [DecidableEq E] in
theorem eval_controlledDenominatorB (src dst : E → Fin (n + 1)) (f r b : E → ℝ) :
    evaluation f r (controlledDenominatorB src dst b) =
      (killed (rateGenerator src dst
        (fun e => b e * f e) (fun e => b e * r e))).det := by
  rw [controlledDenominatorB, eval_controlSubstitution, eval_denominatorB]

/-- The theta=1 physical sensor reading: substituted det S divided by det M. -/
def readingExpression (src dst : E → Fin (n + 1)) (b : E → ℝ) :
    RationalExpression (E × Bool) :=
  RationalExpression.div
    (.polynomial (controlledDenominatorB src dst b))
    (.polynomial (controlledDenominatorA src dst b))

omit [DecidableEq E] in
theorem readingExpression_positive_spec (src dst : E → Fin (n + 1)) (f r b : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hb : ∀ e, 0 < b e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    (readingExpression src dst b).ValidAt (rateAssignment f r) ∧
    (readingExpression src dst b).evaluate (rateAssignment f r) =
      positiveLaw (rateGenerator src dst
        (fun e => b e * f e) (fun e => b e * r e)) 0 := by
  classical
  have hL := rateGenerator_positive_sensor src dst
    (fun e => b e * f e) (fun e => b e * r e)
    (fun e => mul_pos (hb e) (hf e)) (fun e => mul_pos (hb e) (hr e)) hsupport
  have hM := (positive_generator_determinants _ hL).1
  have hπ := (positiveLaw_stationary_unique _ hL).1
  constructor
  · change (True ∧ True ∧ MvPolynomial.eval (rateAssignment f r)
      (controlledDenominatorA src dst b) ≠ 0)
    refine ⟨trivial,trivial,?_⟩
    change evaluation f r (controlledDenominatorA src dst b) ≠ 0
    rwa [eval_controlledDenominatorA]
  · change MvPolynomial.eval (rateAssignment f r) (controlledDenominatorB src dst b) *
      (MvPolynomial.eval (rateAssignment f r) (controlledDenominatorA src dst b))⁻¹ = _
    change evaluation f r (controlledDenominatorB src dst b) *
      (evaluation f r (controlledDenominatorA src dst b))⁻¹ = _
    rw [eval_controlledDenominatorA,eval_controlledDenominatorB,
      ← div_eq_mul_inv]
    exact (stationary_root_eq_det_ratio _ _ hπ hM).symm

omit [DecidableEq E] in
/-- Dilution multiplies the actual expression; it is not hidden in a rate variable. -/
theorem readingExpression_actual_reading (src dst : E → Fin (n + 1))
    (f r c : E → ℝ) (θ : ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ∀ e, 0 < barrier c e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    reading src dst f r θ c = θ *
      (readingExpression src dst (barrier c)).evaluate (rateAssignment f r) := by
  rw [(readingExpression_positive_spec src dst f r (barrier c) hf hr hc hsupport).2]
  rfl

/-- The difference of readings at the two levels of a singleton intervention. -/
def singletonDifferenceExpression (src dst : E → Fin (n + 1)) (e : E) :
    RationalExpression (E × Bool) :=
  RationalExpression.sub
    (readingExpression src dst (barrier (singletonIncrement e 1)))
    (readingExpression src dst (barrier (singletonIncrement e 2)))

/-- The difference of readings at the two levels of a pair intervention. -/
def pairDifferenceExpression (src dst : E → Fin (n + 1)) (e g : E) :
    RationalExpression (E × Bool) :=
  RationalExpression.sub
    (readingExpression src dst (barrier (pairIncrement e g 1)))
    (readingExpression src dst (barrier (pairIncrement e g 2)))

theorem singletonDifference_valid (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) (e : E) :
    (singletonDifferenceExpression src dst e).ValidAt (rateAssignment f r) :=
  ⟨(readingExpression_positive_spec _ _ f r _ hf hr
      (PhysicalCellObservations.singleton_barrier_positive e 1 (by norm_num)) hsupport).1,
    (readingExpression_positive_spec _ _ f r _ hf hr
      (PhysicalCellObservations.singleton_barrier_positive e 2 (by norm_num)) hsupport).1⟩

theorem pairDifference_valid (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) (e g : E) :
    (pairDifferenceExpression src dst e g).ValidAt (rateAssignment f r) :=
  ⟨(readingExpression_positive_spec _ _ f r _ hf hr
      (PhysicalCellObservations.pair_barrier_positive e g 1 (by norm_num)) hsupport).1,
    (readingExpression_positive_spec _ _ f r _ hf hr
      (PhysicalCellObservations.pair_barrier_positive e g 2 (by norm_num)) hsupport).1⟩

theorem singletonDifference_reading (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (θ : ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) (e : E) :
    reading src dst f r θ (singletonIncrement e 1) -
      reading src dst f r θ (singletonIncrement e 2) =
    θ * (singletonDifferenceExpression src dst e).evaluate (rateAssignment f r) := by
  rw [readingExpression_actual_reading _ _ f r _ θ hf hr
      (PhysicalCellObservations.singleton_barrier_positive e 1 (by norm_num)) hsupport,
    readingExpression_actual_reading _ _ f r _ θ hf hr
      (PhysicalCellObservations.singleton_barrier_positive e 2 (by norm_num)) hsupport]
  change θ * _ - θ * _ = θ * (_ + -_)
  ring

theorem pairDifference_reading (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (θ : ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) (e g : E) :
    reading src dst f r θ (pairIncrement e g 1) -
      reading src dst f r θ (pairIncrement e g 2) =
    θ * (pairDifferenceExpression src dst e g).evaluate (rateAssignment f r) := by
  rw [readingExpression_actual_reading _ _ f r _ θ hf hr
      (PhysicalCellObservations.pair_barrier_positive e g 1 (by norm_num)) hsupport,
    readingExpression_actual_reading _ _ f r _ θ hf hr
      (PhysicalCellObservations.pair_barrier_positive e g 2 (by norm_num)) hsupport]
  change θ * _ - θ * _ = θ * (_ + -_)
  ring

/-- Nonzero explicit guards imply actual selected raw-table nonflatness for
all positive dilutions; no desired response or raw nonflatness is assumed. -/
theorem difference_guards_imply_raw_nonflat (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0))
    (cell : Fin 6 → E)
    (hs : ∀ i, (singletonDifferenceExpression src dst (cell i)).evaluate (rateAssignment f r) ≠ 0)
    (hp : ∀ i j, i ≠ j → (pairDifferenceExpression src dst (cell i) (cell j)).evaluate
      (rateAssignment f r) ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    NonflatTable (fun i j : Fin 6 => i ≠ j) (rawTable src dst f r θ cell) := by
  constructor
  · intro i heq
    have hd := singletonDifference_reading src dst f r θ hf hr hsupport (cell i)
    change reading src dst f r θ (singletonIncrement (cell i) 1) =
      reading src dst f r θ (singletonIncrement (cell i) 2) at heq
    have hn := mul_ne_zero (ne_of_gt hθ) (hs i)
    apply hn
    rw [← hd, heq, sub_self]
  · intro i j hij heq
    have hd := pairDifference_reading src dst f r θ hf hr hsupport (cell i) (cell j)
    change reading src dst f r θ (pairIncrement (cell i) (cell j) 1) =
      reading src dst f r θ (pairIncrement (cell i) (cell j) 2) at heq
    have hn := mul_ne_zero (ne_of_gt hθ) (hp i j hij)
    apply hn
    rw [← hd, heq, sub_self]

/-- Only unordered distinct pairs occur in the finite nonflat guard family. -/
abbrev NonflatGuardIndex := Sum (Fin 6) {p : Fin 6 × Fin 6 // p.1 < p.2}

/-- The singleton or pair difference testing nonflat readings in the selected cell. -/
def cellGuardExpression (src dst : E → Fin (n + 1)) (cell : Fin 6 → E) :
    NonflatGuardIndex → RationalExpression (E × Bool)
  | Sum.inl i => singletonDifferenceExpression src dst (cell i)
  | Sum.inr p => pairDifferenceExpression src dst (cell p.val.1) (cell p.val.2)

theorem pairDifference_comm (src dst : E → Fin (n + 1)) (e g : E) :
    pairDifferenceExpression src dst e g = pairDifferenceExpression src dst g e := by
  have hc (d : ℝ) : pairIncrement e g d = pairIncrement g e d := by
    ext i
    simp only [pairIncrement, or_comm]
  simp only [pairDifferenceExpression, hc]

theorem cellGuard_valid (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0))
    (cell : Fin 6 → E) (i : NonflatGuardIndex) :
    (cellGuardExpression src dst cell i).ValidAt (rateAssignment f r) := by
  cases i with
  | inl i => exact singletonDifference_valid src dst f r hf hr hsupport (cell i)
  | inr p => exact pairDifference_valid src dst f r hf hr hsupport (cell p.val.1) (cell p.val.2)

/-- Every positive point in the explicit finite guard locus gives actual raw
nonflatness for every positive dilution. The support is the known global graph. -/
theorem cellGuard_positive_locus_raw_nonflat (src dst : E → Fin (n + 1))
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0))
    (cell : Fin 6 → E) (x : E × Bool → ℝ)
    (hx : x ∈ positiveLocus (cellGuardExpression src dst cell)) (θ : ℝ) (hθ : 0 < θ) :
    NonflatTable (fun i j : Fin 6 => i ≠ j)
      (rawTable src dst (fun e => x (e,false)) (fun e => x (e,true)) θ cell) := by
  have ha : rateAssignment (fun e => x (e,false)) (fun e => x (e,true)) = x := by
    ext p
    cases p with
    | mk e k => cases k <;> rfl
  apply difference_guards_imply_raw_nonflat src dst _ _
    (fun e => hx.1 (e,false)) (fun e => hx.1 (e,true)) hsupport cell ?_ ?_ θ hθ
  · intro i
    rw [ha]
    exact (hx.2 (Sum.inl i)).2
  · intro i j hij
    rw [ha]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hx.2 (Sum.inr ⟨(i,j),hlt⟩)).2
    · rw [pairDifference_comm]
      exact (hx.2 (Sum.inr ⟨(j,i),hgt⟩)).2

/-- Explicit polynomial factors include both all pole guards and nonflat numerators. -/
def cellNonflatFactor (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (i : NonflatGuardIndex) : RatePolynomial E :=
  (cellGuardExpression src dst cell i).clearedFactor

theorem cellNonflatFactor_nonzero_implies_raw_nonflat (src dst : E → Fin (n + 1))
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0))
    (cell : Fin 6 → E) (x : E × Bool → ℝ) (hpos : ∀ p, 0 < x p)
    (hfactors : ∀ i, MvPolynomial.eval x (cellNonflatFactor src dst cell i) ≠ 0)
    (θ : ℝ) (hθ : 0 < θ) :
    NonflatTable (fun i j : Fin 6 => i ≠ j)
      (rawTable src dst (fun e => x (e,false)) (fun e => x (e,true)) θ cell) := by
  apply cellGuard_positive_locus_raw_nonflat src dst hsupport cell x ?_ θ hθ
  refine ⟨hpos,fun i => ?_⟩
  exact (RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mp (hfactors i)

/-- The exact graph-independent generic-set interface still requires witnesses
for the actual guard expressions; no graph witness realization is assumed. -/
theorem cellGuard_nonempty_open_locus (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hw : ∀ i : NonflatGuardIndex, ∃ x : E × Bool → ℝ,
      (cellGuardExpression src dst cell i).ValidAt x ∧
        (cellGuardExpression src dst cell i).evaluate x ≠ 0) :
    IsOpen (positiveLocus (cellGuardExpression src dst cell)) ∧
      (positiveLocus (cellGuardExpression src dst cell)).Nonempty :=
  nonempty_open_positive_locus_of_valid _ hw

/-- Protocol increments are exactly the symmetric multipliers used by the
physical K4 witness, including arbitrary real model rates and dilution. -/
theorem k4_protocol_reading (f r : K4BranchCompleteness.Edge → ℝ) (θ : ℝ) (s : Fin 43) :
    reading K4ObservationBridge.src K4ObservationBridge.dst f r θ
      (K4ObservationBridge.protocolIncrement s) =
    K4ObservationBridge.physicalObservation f r θ s := by
  have hc : barrier (K4ObservationBridge.protocolIncrement s) =
      K4ObservationBridge.multipliers s := by
    rw [← K4ObservationBridge.protocol_is_actual]
    ext e
    simp only [barrier, add_sub_cancel]
  unfold reading K4ObservationBridge.physicalObservation K4ObservationBridge.generator
  rw [hc]

theorem k4_seed_singletonDifference_nonzero (e : K4BranchCompleteness.Edge) :
    (singletonDifferenceExpression K4ObservationBridge.src K4ObservationBridge.dst e).evaluate
      (rateAssignment K4ObservationBridge.referenceForward
        K4ObservationBridge.referenceReverse) ≠ 0 := by
  have hd := singletonDifference_reading K4ObservationBridge.src K4ObservationBridge.dst
    K4ObservationBridge.referenceForward K4ObservationBridge.referenceReverse 1
    K4ObservationBridge.reference_rates_positive.1 K4ObservationBridge.reference_rates_positive.2
    K4ObservationBridge.k4_sensor_support e
  have hn : reading K4ObservationBridge.src K4ObservationBridge.dst
      K4ObservationBridge.referenceForward K4ObservationBridge.referenceReverse 1
        (singletonIncrement e 1) ≠
    reading K4ObservationBridge.src K4ObservationBridge.dst
      K4ObservationBridge.referenceForward K4ObservationBridge.referenceReverse 1
        (singletonIncrement e 2) := by
    rw [← K4ObservationBridge.protocol_singleton1 e, ← K4ObservationBridge.protocol_singleton2 e,
      k4_protocol_reading, k4_protocol_reading,
      K4ObservationBridge.reference_sensor_observations,
      K4ObservationBridge.reference_sensor_observations]
    fin_cases e <;> norm_num [K4ObservationBridge.singletonSetting, K4Witness.observations]
  rw [one_mul] at hd
  rw [← hd]
  exact sub_ne_zero.mpr hn

theorem k4_seed_pairDifference_nonzero (e g : K4BranchCompleteness.Edge) (heg : e ≠ g) :
    (pairDifferenceExpression K4ObservationBridge.src K4ObservationBridge.dst e g).evaluate
      (rateAssignment K4ObservationBridge.referenceForward
        K4ObservationBridge.referenceReverse) ≠ 0 := by
  have hd := pairDifference_reading K4ObservationBridge.src K4ObservationBridge.dst
    K4ObservationBridge.referenceForward K4ObservationBridge.referenceReverse 1
    K4ObservationBridge.reference_rates_positive.1 K4ObservationBridge.reference_rates_positive.2
    K4ObservationBridge.k4_sensor_support e g
  have hn : reading K4ObservationBridge.src K4ObservationBridge.dst
      K4ObservationBridge.referenceForward K4ObservationBridge.referenceReverse 1
        (pairIncrement e g 1) ≠
    reading K4ObservationBridge.src K4ObservationBridge.dst
      K4ObservationBridge.referenceForward K4ObservationBridge.referenceReverse 1
        (pairIncrement e g 2) := by
    rw [← K4ObservationBridge.protocol_pair1 e g heg, ← K4ObservationBridge.protocol_pair2 e g heg,
      k4_protocol_reading, k4_protocol_reading,
      K4ObservationBridge.reference_sensor_observations,
      K4ObservationBridge.reference_sensor_observations]
    fin_cases e <;> fin_cases g
    all_goals try contradiction
    all_goals norm_num [K4ObservationBridge.pairSetting, K4Witness.observations]
  rw [one_mul] at hd
  rw [← hd]
  exact sub_ne_zero.mpr hn

/-- All individual validity/nonzero witness premises are discharged at the
actual prime-rate K4. No determinant polynomial is expanded. -/
theorem k4_seed_guard_witnesses : ∀ i : NonflatGuardIndex,
    ∃ x : Fin 6 × Bool → ℝ,
      (cellGuardExpression K4ObservationBridge.src K4ObservationBridge.dst id i).ValidAt x ∧
      (cellGuardExpression K4ObservationBridge.src K4ObservationBridge.dst id i).evaluate x ≠
        0 := by
  intro i
  refine ⟨rateAssignment K4ObservationBridge.referenceForward K4ObservationBridge.referenceReverse,
    cellGuard_valid _ _ _ _ K4ObservationBridge.reference_rates_positive.1
      K4ObservationBridge.reference_rates_positive.2 K4ObservationBridge.k4_sensor_support id i,?_⟩
  cases i with
  | inl e => exact k4_seed_singletonDifference_nonzero e
  | inr p => exact k4_seed_pairDifference_nonzero p.val.1 p.val.2 (ne_of_lt p.property)

theorem k4_nonflat_factor_polynomial_nonzero (i : NonflatGuardIndex) :
    cellNonflatFactor K4ObservationBridge.src K4ObservationBridge.dst id i ≠ 0 :=
  RationalExpression.clearedFactor_nonzero_of_valid_witness _ (k4_seed_guard_witnesses i)

/-- Concrete K4 nonflat factors give an actual nonempty Euclidean open positive
rate locus. Every point has actual raw nonflatness for every positive dilution.
Only nonflat guards are covered; branch/discriminant guards remain separate. -/
theorem k4_nonflat_positive_open_locus :
    IsOpen (positiveLocus (cellGuardExpression K4ObservationBridge.src K4ObservationBridge.dst
      id)) ∧
    (positiveLocus (cellGuardExpression K4ObservationBridge.src K4ObservationBridge.dst
      id)).Nonempty ∧
    ∀ x ∈ positiveLocus (cellGuardExpression K4ObservationBridge.src K4ObservationBridge.dst id),
      ∀ θ : ℝ, 0 < θ → NonflatTable (fun i j : Fin 6 => i ≠ j)
        (rawTable K4ObservationBridge.src K4ObservationBridge.dst
          (fun e => x (e,false)) (fun e => x (e,true)) θ id) := by
  obtain ⟨ho,hn⟩ := cellGuard_nonempty_open_locus _ _ id k4_seed_guard_witnesses
  exact ⟨ho,hn,fun x hx θ hθ => cellGuard_positive_locus_raw_nonflat _ _
    K4ObservationBridge.k4_sensor_support id x hx θ hθ⟩

end
end CXS6106n.ControlledReadingPolynomials
