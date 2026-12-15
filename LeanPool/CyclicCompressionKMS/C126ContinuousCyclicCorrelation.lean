/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ContinuousLawPhysicalStates
public import LeanPool.CyclicCompressionKMS.C126TraceNormCore
public import LeanPool.CyclicCompressionKMS.C126TraceNormProducts
public import LeanPool.CyclicCompressionKMS.C126TraceNormContinuity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Trace

/-!
# Whole-catalyst bounds for the singular-value trace norm

The conditional helpers are named `_of_norm_facts`. The endpoints
`actual_cyclic_bounds` and `actual_cyclic_physical_bounds` discharge all
seven norm facts using the singular-value definition, positive semidefinite
and tensor-product facts, and trace norm continuity.

The law uses Bochner integration with explicit integrability. A fixed real
adjoint-trace witness bounds the integrated matrix. The entire normalized
catalyst atom stays at the same q in the common law. The integral bound,
output, return, emission, and e/2e bounds are derived from the inputs.
-/

@[expose] public section

noncomputable section
namespace C126ContinuousCyclicCorrelation

open MeasureTheory C126TypedCyclicDraft C126ContinuousExpectationBridge
open C126ContinuousLawPhysicalStates C126TypedCyclicPhysicalRealization
open C126TraceNormCore
open scoped BigOperators ComplexOrder
attribute [local instance] Classical.propDecidable

/-- Complex-linear fixed-witness trace pairing. Its real part is definitionally
compatible with the proposed core `dualPair`; it is not a new norm. -/
def complexPairLinear {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) : Mat A →ₗ[ℂ] ℂ := by
  classical
  exact
    { toFun := fun X => LinearMap.trace ℂ (EuclideanSpace ℂ A)
        (B.toLinearMap.adjoint ∘ₗ Matrix.toEuclideanLin X)
      map_add' := by
        intro X Y
        change LinearMap.trace ℂ (EuclideanSpace ℂ A)
            (B.toLinearMap.adjoint ∘ₗ Matrix.toEuclideanLin (Matrix.of X + Matrix.of Y)) =
          LinearMap.trace ℂ (EuclideanSpace ℂ A)
            (B.toLinearMap.adjoint ∘ₗ Matrix.toEuclideanLin (Matrix.of X)) +
          LinearMap.trace ℂ (EuclideanSpace ℂ A)
            (B.toLinearMap.adjoint ∘ₗ Matrix.toEuclideanLin (Matrix.of Y))
        rw [(Matrix.toEuclideanLin : Matrix A A ℂ ≃ₗ[ℂ] _).map_add]
        simp [LinearMap.comp_add]
      map_smul' := by
        intro z X
        change LinearMap.trace ℂ (EuclideanSpace ℂ A)
            (B.toLinearMap.adjoint ∘ₗ Matrix.toEuclideanLin (z • Matrix.of X)) =
          z • LinearMap.trace ℂ (EuclideanSpace ℂ A)
            (B.toLinearMap.adjoint ∘ₗ Matrix.toEuclideanLin (Matrix.of X))
        rw [(Matrix.toEuclideanLin : Matrix A A ℂ ≃ₗ[ℂ] _).map_smul]
        simp [LinearMap.comp_smul] }

/-- The real part of the trace-duality pairing with an operator on the Euclidean index space. -/
def realDualPair {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (X : Mat A) : ℝ :=
  (complexPairLinear B X).re

/-- Finite-dimensional linear continuity is only used for a fixed witness. -/
def realDualPairCLM {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) : Mat A →L[ℝ] ℝ :=
  Complex.reCLM.comp ((complexPairLinear B).restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem realDualPairCLM_apply {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (X : Mat A) :
    realDualPairCLM B X = realDualPair B X := rfl

/-- Coordinate evaluations identify entrywise and finite-dimensional Bochner
integrals. This does not assign any global linearity to a totalized integral. -/
def entryCLM {A : Type} (a b : A) : Mat A →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj b : (A → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj a : Mat A →L[ℂ] (A → ℂ))

theorem entrywiseIntegral_eq_integral {Q A : Type} [MeasurableSpace Q] [Fintype A]
    (mu : Measure Q) (X : Q → Mat A) (hX : Integrable X mu) :
    entrywiseIntegral mu X = ∫ q, X q ∂mu := by
  funext a b
  exact (entryCLM a b).integral_comp_comm hX

/-- The witness B stays fixed before and throughout the scalar integration. -/
theorem fixed_dual_integral {Q A : Type} [MeasurableSpace Q] [Fintype A]
    (mu : Measure Q) (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A)
    (X : Q → Mat A) (hX : Integrable X mu) :
    realDualPair B (entrywiseIntegral mu X) = ∫ q, realDualPair B (X q) ∂mu := by
  rw [entrywiseIntegral_eq_integral mu X hX]
  exact ((realDualPairCLM B).integral_comp_comm hX).symm

/-- Exact equality with the accepted core's REAL adjoint-trace pairing.
Both sides reduce to Re Tr(B.toLinearMap.adjoint composed with toEuclideanLin X).
This equality supplies no new norm or assumed duality statement. -/
theorem realDualPair_eq_dualPair {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (X : Mat A) :
    realDualPair B X = C126TraceNormCore.dualPair B X := by
  classical
  rfl

/-- Actual inhabitant of the maximizing-witness interface. -/
theorem actual_dualMax :
    ∀ {A : Type} [Fintype A] (X : Mat A),
      ∃ B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A,
        ‖B‖ ≤ 1 ∧ realDualPair B X = traceNorm X := by
  intro A instA X
  obtain ⟨B, hB, hPair⟩ := C126TraceNormCore.exists_dualPair_eq_traceNorm X
  exact ⟨B, hB, (realDualPair_eq_dualPair B X).trans hPair⟩

/-- Actual inhabitant of the fixed-contraction upper-bound interface. -/
theorem actual_dualBound :
    ∀ {A : Type} [Fintype A] (X : Mat A)
      (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A),
        ‖B‖ ≤ 1 → realDualPair B X ≤ traceNorm X := by
  intro A instA X B hB
  rw [realDualPair_eq_dualPair]
  exact C126TraceNormCore.dualPair_le_traceNorm X B hB

/-- Continuity of the sum of singular values in the original finite Pi topology. -/
theorem actual_normContinuous :
    ∀ {A : Type} [Fintype A], Continuous (fun X : Mat A => traceNorm X) :=
  C126TraceNormContinuity.normContinuous

/-- Matrix.of makes the raw-matrix/product-module interface explicit.
It is the literal same tensor, without a norm comparison or dimension factor. -/
theorem actual_normTensor :
    ∀ {A B : Type} [Fintype A] [Fintype B] (X : Mat A) (Y : Mat B),
      traceNorm (tensor X Y) = traceNorm X * traceNorm Y := by
  intro A B instA instB X Y
  change traceNorm (tensor (Matrix.of X) (Matrix.of Y)) =
    traceNorm (Matrix.of X) * traceNorm (Matrix.of Y)
  exact C126TraceNormProducts.traceNorm_tensor (Matrix.of X) (Matrix.of Y)

/-- Apply the genuine product theorem to the SAME Matrix.of X whose PSD
proof is supplied. Both traceNorm and tr conversions are definitional. -/
theorem actual_normPSD :
    ∀ {A : Type} [Fintype A] (X : Mat A),
      (Matrix.of X).PosSemidef → traceNorm X = (tr X).re := by
  intro A instA X hX
  change traceNorm (Matrix.of X) = (tr (Matrix.of X)).re
  exact C126TraceNormProducts.traceNorm_positive_trace (Matrix.of X) hX

/-- Actual core triangle, with no abstract norm bundle. -/
theorem actual_normAdd :
    ∀ {A : Type} [Fintype A] (X Y : Mat A),
      traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  intro A instA X Y
  exact C126TraceNormCore.traceNorm_add_le X Y

/-- Actual core negation invariance. -/
theorem actual_normNeg :
    ∀ {A : Type} [Fintype A] (X : Mat A), traceNorm (-X) = traceNorm X := by
  intro A instA X
  exact C126TraceNormCore.traceNorm_neg X

section IncomingDuality

/- GENERIC HELPER FACT PARAMETERS. Their concrete inhabitants are proved-source
applications above and are passed explicitly by the public endpoints below.
They concern arbitrary finite matrices and Euclidean contractions only.
They do not assume any integral bound, law state, output, return, or e/2e. -/
variable
  (dualMax : ∀ {A : Type} [Fintype A] (X : Mat A),
    ∃ B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A,
      ‖B‖ ≤ 1 ∧ realDualPair B X = traceNorm X)
  (dualBound : ∀ {A : Type} [Fintype A] (X : Mat A)
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A),
      ‖B‖ ≤ 1 → realDualPair B X ≤ traceNorm X)

include dualMax dualBound in
/-- Genuine entrywise-integral trace-norm inequality derived from ONE maximizing
witness for the integrated matrix and scalar real integral monotonicity.
There is no supremum/integral interchange and no matrix-norm substitution. -/
theorem traceNorm_entrywiseIntegral_le {Q A : Type} [MeasurableSpace Q] [Fintype A]
    (mu : Measure Q) (X : Q → Mat A) (hX : Integrable X mu)
    (hN : Integrable (fun q => traceNorm (X q)) mu) :
    traceNorm (entrywiseIntegral mu X) ≤ ∫ q, traceNorm (X q) ∂mu := by
  obtain ⟨B, hB, hMax⟩ := dualMax (entrywiseIntegral mu X)
  calc
    traceNorm (entrywiseIntegral mu X) =
        realDualPair B (entrywiseIntegral mu X) := hMax.symm
    _ = ∫ q, realDualPair B (X q) ∂mu := fixed_dual_integral mu B X hX
    _ ≤ ∫ q, traceNorm (X q) ∂mu :=
      integral_mono ((realDualPairCLM B).integrable_comp hX) hN
        (fun q => dualBound (X q) B hB)

end IncomingDuality

/-- ONE WHOLE normalized catalyst atom, on the complete dependent flagged
catalyst basis. The error comparison changes only its external emitted factor. -/
def wholeAtom {S T : Type} (rho : Mat S) (theta : Mat T) (m : ℕ) : Mat (Cat S T m) :=
  fun x y => ((m + 1 : ℕ) : ℂ)⁻¹ * diagonal (atom rho theta m) x y

/-- Explicit normalized flag cancellation: n=m+1 is positive even for m=0.
There is no dependence on the catalyst dimension in this identity. -/
theorem wholeAtom_trace {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Mat T) (hrho : tr rho = 1) (htheta : tr theta = 1)
    (m : ℕ) : tr (wholeAtom rho theta m) = 1 := by
  classical
  have hn : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  unfold wholeAtom
  simp only [tr, ← Finset.mul_sum]
  change ((m + 1 : ℕ) : ℂ)⁻¹ * tr (diagonal (atom rho theta m)) = 1
  rw [tr_diagonal]
  have hEach : (fun j : Fin (m + 1) => tr (atom rho theta m j)) =
      (fun _ => (1 : ℂ)) := funext (tr_atom rho theta hrho htheta m)
  rw [hEach]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
    inv_mul_cancel₀ hn

theorem wholeAtom_density {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Mat T)
    (hrho : Density (Matrix.of rho)) (htheta : Density (Matrix.of theta)) (m : ℕ) :
    Density (Matrix.of (wholeAtom rho theta m)) := by
  have h := normalized_diagonal_density (atom rho theta m)
    (fun j => atom_density rho theta hrho htheta m j)
  convert h using 1
  funext x y
  simp [wholeAtom]

/-- The same lawTau is the entrywise integral of the whole normalized atom. -/
theorem lawTau_eq_integral_whole {Q S T : Type} [MeasurableSpace Q]
    (mu : Measure Q) (rho : Mat S) (theta : Q → Mat T) (m : ℕ) :
    lawTau mu rho theta m = entrywiseIntegral mu (fun q => wholeAtom rho (theta q) m) := by
  classical
  funext x y
  rcases x with ⟨j,x⟩
  rcases y with ⟨k,y⟩
  by_cases h : j = k
  · subst k
    simp only [lawTau, wholeAtom, entrywiseIntegral, diagonal, dite_eq_left rfl]
    exact (integral_const_mul _ _).symm
  · simp [lawTau, wholeAtom, entrywiseIntegral, diagonal, h]

/-- The same lawOmega retains joint dependence inside ONE common integral. -/
theorem lawOmega_eq_integral_whole {Q S T : Type} [MeasurableSpace Q]
    (mu : Measure Q) (rho : Mat S) (theta : Q → Mat T) (m : ℕ) :
    lawOmega mu rho theta m = entrywiseIntegral mu
      (fun q => tensor (theta q) (wholeAtom rho (theta q) m)) := by
  classical
  funext x y
  rcases x with ⟨t,j,x⟩
  rcases y with ⟨u,k,y⟩
  by_cases h : j = k
  · subst k
    simp only [lawOmega, wholeAtom, entrywiseIntegral, diagonal, jointDiagonal,
      tensor, dite_true]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun _ => by ring)
  · simp [lawOmega, wholeAtom, entrywiseIntegral, diagonal, jointDiagonal, tensor, h]

theorem entrywiseIntegral_sub {Q A : Type} [MeasurableSpace Q]
    (mu : Measure Q) (X Y : Q → Mat A)
    (hX : ∀ a b, Integrable (fun q => X q a b) mu)
    (hY : ∀ a b, Integrable (fun q => Y q a b) mu) :
    entrywiseIntegral mu (fun q => X q - Y q) =
      entrywiseIntegral mu X - entrywiseIntegral mu Y := by
  funext a b
  exact integral_sub (hX a b) (hY a b)

theorem tensor_entrywiseIntegral {Q A B : Type} [MeasurableSpace Q]
    (mu : Measure Q) (x : Mat A) (Y : Q → Mat B) :
    tensor x (entrywiseIntegral mu Y) = entrywiseIntegral mu (fun q => tensor x (Y q)) := by
  funext a b
  exact (integral_const_mul _ _).symm

theorem law_difference_integral {Q S T : Type} [MeasurableSpace Q]
    (mu : Measure Q) (rho : Mat S) (theta : Q → Mat T) (sigma : Mat T) (m : ℕ)
    (hJoint : ∀ a b, Integrable
      (fun q => tensor (theta q) (wholeAtom rho (theta q) m) a b) mu)
    (hRef : ∀ a b, Integrable
      (fun q => tensor sigma (wholeAtom rho (theta q) m) a b) mu) :
    lawOmega mu rho theta m - tensor sigma (lawTau mu rho theta m) =
      entrywiseIntegral mu (fun q => tensor (theta q - sigma) (wholeAtom rho (theta q) m)) := by
  rw [lawOmega_eq_integral_whole, lawTau_eq_integral_whole, tensor_entrywiseIntegral,
    ← entrywiseIntegral_sub mu _ _ hJoint hRef]
  congr 1
  funext q a b
  exact (sub_mul _ _ _).symm

/-- The integral of the unhalved trace-norm discrepancy from the target. -/
def rawError {Q T : Type} [MeasurableSpace Q] [Fintype T]
    (mu : Measure Q) (theta : Q → Mat T) (sigma : Mat T) : ℝ :=
  ∫ q, traceNorm (theta q - sigma) ∂mu

/-- The standard trace-distance convention. -/
def distance {A : Type} [Fintype A] (x y : Mat A) : ℝ := traceNorm (x - y) / 2

/-- e is the integral trace distance to sigma, not the unhalved norm error. -/
def error {Q T : Type} [MeasurableSpace Q] [Fintype T]
    (mu : Measure Q) (theta : Q → Mat T) (sigma : Mat T) : ℝ := rawError mu theta sigma / 2

theorem error_eq_integral_distance {Q T : Type} [MeasurableSpace Q] [Fintype T]
    (mu : Measure Q) (theta : Q → Mat T) (sigma : Mat T) :
    error mu theta sigma = ∫ q, distance (theta q) sigma ∂mu := by
  unfold error rawError distance
  exact (integral_div (2 : ℝ) _).symm

section CompactContinuous

variable {Q : Type} [MeasurableSpace Q] [TopologicalSpace Q] [CompactSpace Q]
  [OpensMeasurableSpace Q] (mu : Measure Q) [IsProbabilityMeasure mu]

omit [MeasurableSpace Q] [CompactSpace Q] [OpensMeasurableSpace Q] in
/-- No products of arbitrary L1 functions are claimed integrable. All entries
below are continuous coordinate polynomials on the actual compact law domain. -/
theorem continuous_wholeAtom_entry {S T : Type} (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b)) (m : ℕ)
    (x y : Cat S T m) : Continuous (fun q => wholeAtom rho (theta q) m x y) := by
  classical
  rcases x with ⟨j,x⟩
  rcases y with ⟨k,y⟩
  by_cases h : j = k
  · subst k
    simp only [wholeAtom, diagonal, dite_true]
    exact continuous_const.mul (continuous_atom_entry rho theta hc m j x y)
  · simpa only [wholeAtom, diagonal, dite_eq_right h, mul_zero] using
      (continuous_const : Continuous (fun _ : Q => (0 : ℂ)))

omit [MeasurableSpace Q] [CompactSpace Q] [OpensMeasurableSpace Q] in
theorem continuous_whole_joint_entry {S T : Type} (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b)) (m : ℕ)
    (a b : T × Cat S T m) :
    Continuous (fun q => tensor (theta q) (wholeAtom rho (theta q) m) a b) :=
  (hc a.1 b.1).mul (continuous_wholeAtom_entry rho theta hc m a.2 b.2)

omit [MeasurableSpace Q] [CompactSpace Q] [OpensMeasurableSpace Q] in
theorem continuous_whole_error_entry {S T : Type} (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b)) (sigma : Mat T) (m : ℕ)
    (a b : T × Cat S T m) :
    Continuous (fun q => tensor (theta q - sigma) (wholeAtom rho (theta q) m) a b) :=
  ((hc a.1 b.1).sub continuous_const).mul
    (continuous_wholeAtom_entry rho theta hc m a.2 b.2)

theorem matrix_integrable_of_continuous_entries {A : Type} [Fintype A]
    (X : Q → Mat A) (hc : ∀ a b, Continuous (fun q => X q a b)) : Integrable X mu := by
  have hC : Continuous X := continuous_pi (fun a => continuous_pi (hc a))
  exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace X)

/- Generic helper continuity parameter, concretely bound by actual_normContinuous
in the public endpoints. No trace-normed-space instance is assumed; ordinary
Pi topology is used only for genuine integration and continuity. -/
variable (normContinuous : ∀ {A : Type} [Fintype A], Continuous (fun X : Mat A => traceNorm X))

include normContinuous in
theorem norm_integrable_of_continuous_entries {A : Type} [Fintype A]
    (X : Q → Mat A) (hc : ∀ a b, Continuous (fun q => X q a b)) :
    Integrable (fun q => traceNorm (X q)) mu := by
  have hC : Continuous X := continuous_pi (fun a => continuous_pi (hc a))
  exact (normContinuous.comp hC).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include normContinuous in
/-- Needed actual atom, joint/error matrices and real norm errors are all in
the genuine integral domain, including the complete catalyst and zero-copy unit. -/
theorem compact_whole_integrability {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b)) (sigma : Mat T) (m : ℕ) :
    Integrable (fun q => wholeAtom rho (theta q) m) mu ∧
      Integrable (fun q => tensor (theta q) (wholeAtom rho (theta q) m)) mu ∧
      Integrable (fun q => tensor (theta q - sigma) (wholeAtom rho (theta q) m)) mu ∧
      Integrable (fun q => traceNorm (theta q - sigma)) mu ∧
      Integrable (fun q =>
        traceNorm (tensor (theta q - sigma) (wholeAtom rho (theta q) m))) mu := by
  refine ⟨matrix_integrable_of_continuous_entries mu _
    (continuous_wholeAtom_entry rho theta hc m),
    matrix_integrable_of_continuous_entries mu _ (continuous_whole_joint_entry rho theta hc m),
    matrix_integrable_of_continuous_entries mu _
      (continuous_whole_error_entry rho theta hc sigma m),
    norm_integrable_of_continuous_entries mu normContinuous _
      (fun a b => (hc a b).sub continuous_const),
    norm_integrable_of_continuous_entries mu normContinuous _
      (continuous_whole_error_entry rho theta hc sigma m)⟩

variable
  (dualMax : ∀ {A : Type} [Fintype A] (X : Mat A),
    ∃ B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A,
      ‖B‖ ≤ 1 ∧ realDualPair B X = traceNorm X)
  (dualBound : ∀ {A : Type} [Fintype A] (X : Mat A)
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A),
      ‖B‖ ≤ 1 → realDualPair B X ≤ traceNorm X)
  (normTensor : ∀ {A B : Type} [Fintype A] [Fintype B] (X : Mat A) (Y : Mat B),
    traceNorm (tensor X Y) = traceNorm X * traceNorm Y)
  (normPSD : ∀ {A : Type} [Fintype A] (X : Mat A),
    (Matrix.of X).PosSemidef → traceNorm X = (tr X).re)

include normContinuous dualMax dualBound normTensor normPSD in
/-- The retained atom is the WHOLE normalized full-catalyst matrix at q.
Its norm is one by PSD and exact trace; no flag or dimension multiplier enters. -/
theorem omega_reference_bound {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (sigma : Mat T) (m : ℕ) :
    traceNorm (lawOmega mu rho theta m - tensor sigma (lawTau mu rho theta m)) ≤
      rawError mu theta sigma := by
  obtain ⟨_, _, hError, _, hErrorNorm⟩ :=
    compact_whole_integrability mu normContinuous rho theta hc sigma m
  have hJoint : ∀ a b, Integrable
      (fun q => tensor (theta q) (wholeAtom rho (theta q) m) a b) mu :=
    fun a b => integrable_of_compact_continuous mu _
      (continuous_whole_joint_entry rho theta hc m a b)
  have hRef : ∀ a b, Integrable
      (fun q => tensor sigma (wholeAtom rho (theta q) m) a b) mu :=
    fun a b => integrable_of_compact_continuous mu _
      (continuous_const.mul (continuous_wholeAtom_entry rho theta hc m a.2 b.2))
  rw [law_difference_integral mu rho theta sigma m hJoint hRef]
  calc
    _ ≤ ∫ q, traceNorm (tensor (theta q - sigma) (wholeAtom rho (theta q) m)) ∂mu :=
      traceNorm_entrywiseIntegral_le dualMax dualBound mu _ hError hErrorNorm
    _ = rawError mu theta sigma := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun q => by
        have hD := wholeAtom_density rho (theta q) hrho (htheta q) m
        change traceNorm (tensor (theta q - sigma) (wholeAtom rho (theta q) m)) =
          traceNorm (theta q - sigma)
        rw [normTensor, normPSD _ hD.1]
        have ht : tr (wholeAtom rho (theta q) m) = 1 :=
          wholeAtom_trace rho (theta q) hrho.2 (htheta q).2 m
        rw [ht]
        simp)

include normContinuous dualMax dualBound in
theorem mean_reference_bound {T : Type} [Fintype T]
    (theta : Q → Mat T) (hc : ∀ a b, Continuous (fun q => theta q a b)) (sigma : Mat T) :
    traceNorm (entrywiseIntegral mu theta - sigma) ≤ rawError mu theta sigma := by
  have hEntry : ∀ a b, Integrable (fun q => theta q a b) mu :=
    fun a b => integrable_of_compact_continuous mu _ (hc a b)
  have hConst : ∀ a b, Integrable (fun _ : Q => sigma a b) mu :=
    fun a b => integrable_const _
  have hConstInt : entrywiseIntegral mu (fun _ : Q => sigma) = sigma := by
    funext a b
    simp [entrywiseIntegral]
  have hDiff : entrywiseIntegral mu theta - sigma =
      entrywiseIntegral mu (fun q => theta q - sigma) := by
    rw [entrywiseIntegral_sub mu theta (fun _ => sigma) hEntry hConst, hConstInt]
  rw [hDiff]
  exact traceNorm_entrywiseIntegral_le dualMax dualBound mu _
    (matrix_integrable_of_continuous_entries mu _ (fun a b => (hc a b).sub continuous_const))
    (norm_integrable_of_continuous_entries mu normContinuous _
      (fun a b => (hc a b).sub continuous_const))

variable
  (normAdd : ∀ {A : Type} [Fintype A] (X Y : Mat A),
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y)
  (normNeg : ∀ {A : Type} [Fintype A] (X : Mat A), traceNorm (-X) = traceNorm X)

include normContinuous dualMax dualBound normTensor normPSD normAdd normNeg in
/-- e/2e for the SAME literal actualCyclicMap, full normalized lawTau and its
literal emitted marginal. Actual output, entire return and emission are
applications of the accepted source theorem, never incoming assumptions. -/
theorem actual_cyclic_bounds_of_norm_facts {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T) (sigma : Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (_hsigma : Density (Matrix.of sigma)) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hLaw : F (power rho (m + 1)) =
      entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    let tau0 := lawTau mu rho theta m
    let out := actualCyclicMap m F (tensor rho tau0)
    out = lawOmega mu rho theta m ∧
      leftTrace out = tau0 ∧
      rightTrace out = entrywiseIntegral mu theta ∧
      distance out (tensor sigma tau0) ≤ error mu theta sigma ∧
      distance out (tensor (rightTrace out) tau0) ≤ 2 * error mu theta sigma := by
  classical
  dsimp only
  obtain ⟨hOut, hReturn, hEmit⟩ := compact_continuous_law_realized_actual_endpoints
    mu rho theta hc hrho.2 (fun q => (htheta q).2) m F hLaw
  have hRef := omega_reference_bound mu normContinuous dualMax dualBound normTensor normPSD
    rho theta hc hrho htheta sigma m
  refine ⟨hOut, hReturn, hEmit, ?_, ?_⟩
  · rw [hOut]
    dsimp [distance, error]
    linarith
  · have hRef := omega_reference_bound mu normContinuous dualMax dualBound normTensor normPSD
      rho theta hc hrho htheta sigma m
    have hMean := mean_reference_bound mu normContinuous dualMax dualBound theta hc sigma
    have hTau := (compact_law_states mu rho theta hc hrho htheta m).1
    have hTauNorm : traceNorm (lawTau mu rho theta m) = 1 := by
      rw [normPSD _ hTau.1]
      have ht : tr (lawTau mu rho theta m) = 1 := hTau.2
      rw [ht]
      simp
    have hRev : traceNorm (sigma - entrywiseIntegral mu theta) ≤ rawError mu theta sigma := by
      have heq : sigma - entrywiseIntegral mu theta =
          -(entrywiseIntegral mu theta - sigma) := by abel
      rw [heq, normNeg]
      exact hMean
    have hJoin : lawOmega mu rho theta m -
          tensor (entrywiseIntegral mu theta) (lawTau mu rho theta m) =
        (lawOmega mu rho theta m - tensor sigma (lawTau mu rho theta m)) +
          tensor (sigma - entrywiseIntegral mu theta) (lawTau mu rho theta m) := by
      funext a b
      simp only [tensor, Pi.sub_apply, Pi.add_apply]
      ring
    have hRaw : traceNorm (lawOmega mu rho theta m -
        tensor (entrywiseIntegral mu theta) (lawTau mu rho theta m)) ≤
        2 * rawError mu theta sigma := by
      rw [hJoin]
      calc
        _ ≤ traceNorm (lawOmega mu rho theta m - tensor sigma (lawTau mu rho theta m)) +
            traceNorm (tensor (sigma - entrywiseIntegral mu theta) (lawTau mu rho theta m)) :=
          normAdd _ _
        _ = traceNorm (lawOmega mu rho theta m - tensor sigma (lawTau mu rho theta m)) +
            traceNorm (sigma - entrywiseIntegral mu theta) := by rw [normTensor, hTauNorm, mul_one]
        _ ≤ 2 * rawError mu theta sigma := by linarith
    rw [hEmit, hOut]
    dsimp [distance, error]
    linarith

/-- m=0 needs no separate protocol or excluded denominator. Every full catalyst
entry is the tensor-unit entry and the actual output is uncorrelated exactly. -/
theorem wholeAtom_zero {S T : Type} (rho : Mat S) (theta : Mat T) :
    wholeAtom rho theta 0 = (fun _ _ => 1) := by
  classical
  funext x y
  rcases x with ⟨j,x⟩
  rcases y with ⟨k,y⟩
  have h : j = k := (Fin.eq_zero j).trans (Fin.eq_zero k).symm
  subst k
  have hj : j = (0 : Fin (0 + 1)) := Fin.eq_zero j
  subst j
  simp [wholeAtom, diagonal, atom, power, tensor]

omit [TopologicalSpace Q] [CompactSpace Q] [OpensMeasurableSpace Q] in
theorem lawOmega_zero_factorization {S T : Type} (rho : Mat S) (theta : Q → Mat T) :
    lawOmega mu rho theta 0 = tensor (entrywiseIntegral mu theta) (lawTau mu rho theta 0) := by
  rw [lawOmega_eq_integral_whole, lawTau_eq_integral_whole]
  funext a b
  simp [entrywiseIntegral, tensor, wholeAtom_zero]

theorem actual_zero_factorization {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : tr rho = 1) (htheta : ∀ q, tr (theta q) = 1)
    (F : Mat (Basis S 1) →ₗ[ℂ] Mat (Basis T 1))
    (hLaw : F (power rho 1) = entrywiseIntegral mu (fun q => power (theta q) 1)) :
    let out := actualCyclicMap 0 F (tensor rho (lawTau mu rho theta 0))
    out = tensor (rightTrace out) (lawTau mu rho theta 0) := by
  dsimp only
  obtain ⟨hOut, _, hEmit⟩ := compact_continuous_law_realized_actual_endpoints
    mu rho theta hc hrho htheta 0 F hLaw
  rw [hEmit, hOut]
  exact lawOmega_zero_factorization mu rho theta

include normContinuous dualMax dualBound normTensor normPSD normAdd normNeg in
/-- Physicalness adds a genuine all-input Kraus representation and completeness.
These are not inferred from the linear-map type or one selected law equation. -/
theorem actual_cyclic_physical_bounds_of_norm_facts {S T R : Type}
    [Fintype S] [Fintype T] [Fintype R]
    (rho : Mat S) (theta : Q → Mat T) (sigma : Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (hsigma : Density (Matrix.of sigma)) (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hRep : Represents V F) (hComplete : Complete V)
    (hLaw : F (power rho (m + 1)) = entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    Complete (physicalKraus m V) ∧
      (∀ (W : Type) [Fintype W],
        ∀ (Z : Rect (W × (S × Cat S T m)) (W × (S × Cat S T m))),
          Density Z → Density (amplify
            (fun X => Matrix.of (actualCyclicMap m F (Matrix.of.symm X))) Z)) ∧
      (let out := actualCyclicMap m F (tensor rho (lawTau mu rho theta m))
       Density (Matrix.of out) ∧
         leftTrace out = lawTau mu rho theta m ∧
         rightTrace out = entrywiseIntegral mu theta ∧
         distance out (tensor sigma (lawTau mu rho theta m)) ≤ error mu theta sigma ∧
         distance out (tensor (rightTrace out) (lawTau mu rho theta m)) ≤
           2 * error mu theta sigma) := by
  obtain ⟨hOut, hReturn, hEmit, hE, h2E⟩ := actual_cyclic_bounds_of_norm_facts mu normContinuous
    dualMax dualBound normTensor normPSD normAdd normNeg
    rho theta sigma hc hrho htheta hsigma m F hLaw
  have hOmega := (compact_law_states mu rho theta hc hrho htheta m).2.1
  refine ⟨physicalKraus_complete m V hComplete, ?_, ?_⟩
  · intro W _ Z hZ
    exact actualCyclicMap_amplified_density m V F hRep hComplete Z hZ
  · dsimp only
    refine ⟨?_, hReturn, hEmit, hE, h2E⟩
    rw [hOut]
    exact hOmega

end CompactContinuous

section ActualNormEndpoints

variable {Q : Type} [MeasurableSpace Q] [TopologicalSpace Q] [CompactSpace Q]
  [OpensMeasurableSpace Q] (mu : Measure Q) [IsProbabilityMeasure mu]

/-- Public actual-norm e/2e endpoint. All seven analytic facts are concrete
proved-source applications in the body; none is a theorem premise. The only
conversion premise is the upstream n-copy common-law equation. -/
theorem actual_cyclic_bounds {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T) (sigma : Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (hsigma : Density (Matrix.of sigma)) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hLaw : F (power rho (m + 1)) =
      entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    let tau0 := lawTau mu rho theta m
    let out := actualCyclicMap m F (tensor rho tau0)
    out = lawOmega mu rho theta m ∧
      leftTrace out = tau0 ∧
      rightTrace out = entrywiseIntegral mu theta ∧
      distance out (tensor sigma tau0) ≤ error mu theta sigma ∧
      distance out (tensor (rightTrace out) tau0) ≤ 2 * error mu theta sigma := by
  exact actual_cyclic_bounds_of_norm_facts mu
    actual_normContinuous actual_dualMax actual_dualBound actual_normTensor actual_normPSD
    actual_normAdd actual_normNeg rho theta sigma hc hrho htheta hsigma m F hLaw

/-- Public physical-family endpoint, for genuine all-input Represents and Complete
upstream data. It uses the retained physical helper once, including its accepted
all-reference density theorem; no physical source theorem is reproved here. -/
theorem actual_cyclic_physical_bounds {S T R : Type} [Fintype S] [Fintype T] [Fintype R]
    (rho : Mat S) (theta : Q → Mat T) (sigma : Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (hsigma : Density (Matrix.of sigma)) (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hRep : Represents V F) (hComplete : Complete V)
    (hLaw : F (power rho (m + 1)) = entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    Complete (physicalKraus m V) ∧
      (∀ (W : Type) [Fintype W],
        ∀ (Z : Rect (W × (S × Cat S T m)) (W × (S × Cat S T m))),
          Density Z → Density (amplify
            (fun X => Matrix.of (actualCyclicMap m F (Matrix.of.symm X))) Z)) ∧
      (let out := actualCyclicMap m F (tensor rho (lawTau mu rho theta m))
       Density (Matrix.of out) ∧
         leftTrace out = lawTau mu rho theta m ∧
         rightTrace out = entrywiseIntegral mu theta ∧
         distance out (tensor sigma (lawTau mu rho theta m)) ≤ error mu theta sigma ∧
         distance out (tensor (rightTrace out) (lawTau mu rho theta m)) ≤
           2 * error mu theta sigma) := by
  exact actual_cyclic_physical_bounds_of_norm_facts mu
    actual_normContinuous actual_dualMax actual_dualBound actual_normTensor actual_normPSD
    actual_normAdd actual_normNeg rho theta sigma hc hrho htheta hsigma m V F hRep hComplete hLaw

end ActualNormEndpoints
end C126ContinuousCyclicCorrelation
