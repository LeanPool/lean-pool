/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126HaarChoiCoreDraft
public import LeanPool.CyclicCompressionKMS.C126TypedCyclicActualCovariance
public import Mathlib.Topology.Instances.Matrix

/-!
# Haar orbit data for the integrated Choi core

A finite POVM and continuous ordinary unitary representations supply
the effect and target inputs for the integrated Choi core.
-/

@[expose] public section

noncomputable section
namespace C126HaarOrbitDataDraft
open MeasureTheory C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousExpectationBridge C126ContinuousLawPhysicalStates
open C126TypedCyclicActualCovariance C126HaarChoiCoreDraft C126ChoiKrausRealization
open TopologicalSpace Measure
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {G : Type} [Group G] [TopologicalSpace G]
variable {A T Y : Type} [Fintype A] [Fintype T] [Fintype Y]
  [DecidableEq A] [DecidableEq T]

/-- Ordinary representation laws and actual unitarity. No projective law. -/
structure Rep (G A : Type) [Group G] [TopologicalSpace G]
    [Fintype A] [DecidableEq A] where
  /-- The matrix assigned to each group element in the unitary representation. -/
  matrix : G → Rect A A
  one : matrix 1 = 1
  mul : ∀ g k, matrix (g * k) = matrix g * matrix k
  unitary : ∀ g, (matrix g)ᴴ * matrix g = 1 ∧ matrix g * (matrix g)ᴴ = 1
  continuous : Continuous matrix

/-- Conjugation of a matrix by the given matrix and its adjoint. -/
def conjugate (U X : Rect A A) : Rect A A := U * X * Uᴴ

omit [DecidableEq A] in
theorem conjugate_mul (U V X : Rect A A) :
    conjugate (U * V) X = conjugate U (conjugate V X) := by
  simp only [conjugate, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conjugate_density (U X : Rect A A)
    (hU : Uᴴ * U = 1) (hX : Density X) : Density (conjugate U X) := by
  refine ⟨hX.1.mul_mul_conjTranspose_same U, ?_⟩
  change Matrix.trace (U * X * Uᴴ) = 1
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  exact hX.2

omit [DecidableEq A] in
theorem conjugate_pair (U E X : Rect A A) :
    pair (conjugate U E) X = pair E (conjugate Uᴴ X) := by
  simp only [pair_eq_trace, conjugate, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm U (E * (Uᴴ * X))]
  simp only [Matrix.mul_assoc]

theorem Rep.inverse (U : Rep G A) (g : G) : U.matrix g⁻¹ = (U.matrix g)ᴴ := by
  calc
    U.matrix g⁻¹ = U.matrix g⁻¹ * (U.matrix g * (U.matrix g)ᴴ) := by
      rw [(U.unitary g).2, Matrix.mul_one]
    _ = (U.matrix g⁻¹ * U.matrix g) * (U.matrix g)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (U.matrix g)ᴴ := by rw [← U.mul, inv_mul_cancel, U.one, Matrix.one_mul]

/-- The covariant measurement effect for one group element and outcome. -/
def effect (U : Rep G A) (E₀ : Y → Rect A A) (g : G) (z : Y) : Rect A A :=
  conjugate (U.matrix g) (E₀ z)

/-- The finite h_z are estimator choices, not a universal estimator premise. -/
def theta (V : Rep G T) (σ : Mat T) (h : Y → G) (g : G) (z : Y) : Mat T :=
  Matrix.of.symm (conjugate (V.matrix g) (conjugate (V.matrix (h z)) (Matrix.of σ)))

omit [Fintype Y] in
theorem theta_orbit (V : Rep G T) (σ : Mat T) (h : Y → G) (g : G) (z : Y) :
    Matrix.of (theta V σ h g z) = conjugate (V.matrix (g * h z)) (Matrix.of σ) := by
  change conjugate (V.matrix g) (conjugate (V.matrix (h z)) (Matrix.of σ)) = _
  rw [V.mul, conjugate_mul]

omit [Fintype Y] in
theorem effect_posSemidef (U : Rep G A) (E₀ : Y → Rect A A)
    (hE : ∀ z, (E₀ z).PosSemidef) (g : G) (z : Y) :
    (effect U E₀ g z).PosSemidef := (hE z).mul_mul_conjTranspose_same _

theorem effect_complete (U : Rep G A) (E₀ : Y → Rect A A)
    (hE : ∑ z, E₀ z = 1) (g : G) : ∑ z, effect U E₀ g z = 1 := by
  unfold effect conjugate
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hE, Matrix.mul_one, (U.unitary g).2]

omit [Fintype Y] in
theorem theta_density (V : Rep G T) (σ : Mat T) (h : Y → G)
    (hσ : Density (Matrix.of σ)) (g : G) (z : Y) :
    Density (Matrix.of (theta V σ h g z)) :=
  conjugate_density _ _ (V.unitary g).1
    (conjugate_density _ _ (V.unitary (h z)).1 hσ)

omit [Fintype Y] in
theorem effect_continuous (U : Rep G A) (E₀ : Y → Rect A A) (z : Y) :
    Continuous (fun g => effect U E₀ g z) :=
  (U.continuous.matrix_mul continuous_const).matrix_mul U.continuous.matrix_conjTranspose

omit [Fintype Y] in
theorem theta_continuous (V : Rep G T) (σ : Mat T) (h : Y → G) (z : Y) :
    Continuous (fun g => Matrix.of (theta V σ h g z)) :=
  (V.continuous.matrix_mul continuous_const).matrix_mul V.continuous.matrix_conjTranspose

/-- Every M uses the literal accepted recursive tensor power. -/
def targets (V : Rep G T) (σ : Mat T) (h : Y → G) (M : ℕ)
    (g : G) (z : Y) : Mat (Basis T M) := power (theta V σ h g z) M

omit [Fintype Y] in
theorem targets_density (V : Rep G T) (σ : Mat T) (h : Y → G)
    (hσ : Density (Matrix.of σ)) (M : ℕ) (g : G) (z : Y) :
    Density (Matrix.of (targets V σ h M g z)) :=
  power_density _ (theta_density V σ h hσ g z) M

omit [Fintype Y] in
theorem targets_continuous (V : Rep G T) (σ : Mat T) (h : Y → G)
    (M : ℕ) (z : Y) (a b : Basis T M) :
    Continuous (fun g => targets V σ h M g z a b) :=
  continuous_power_entry (fun g => theta V σ h g z)
    (fun i j => (theta_continuous V σ h z).matrix_elem i j) M a b

/-- The source A=Basis(S,N) is an actual tensor-power representation, with
the same ordinary group law and actual unitary identities, for symbolic N. -/
def Rep.tensorPower (U : Rep G A) (N : ℕ) : Rep G (Basis A N) where
  matrix g := Matrix.of (power (Matrix.of.symm (U.matrix g)) N)
  one := by
    rw [U.one]
    change Matrix.of (power (rawOne A) N) = 1
    rw [power_rawOne, matrix_rawOne]
  mul g k := by
    rw [U.mul]
    change Matrix.of (power (rawMul (Matrix.of.symm (U.matrix g))
      (Matrix.of.symm (U.matrix k))) N) = _
    rw [power_rawMul, matrix_rawMul]
  unitary g := power_unitary (Matrix.of.symm (U.matrix g)) (U.unitary g) N
  continuous := continuous_matrix (fun a b => continuous_power_entry
    (fun g => Matrix.of.symm (U.matrix g))
    (fun i j => U.continuous.matrix_elem i j) N a b)

section Compact
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- Haar normalization is actually chosen on the entire compact group. -/
def normalizedHaar : Measure G :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts G)

instance normalizedHaar_probability : IsProbabilityMeasure (normalizedHaar (G := G)) where
  measure_univ := Measure.haarMeasure_self

instance normalizedHaar_leftInvariant : IsMulLeftInvariant (normalizedHaar (G := G)) :=
  Measure.isMulLeftInvariant_haarMeasure _

/-- Constructed all-input channel for each M; its Kraus index is Basis(T,M)×A. -/
def haarChannel (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
    (σ : Mat T) (h : Y → G) (M : ℕ) : Mat A →ₗ[ℂ] Mat (Basis T M) :=
  channel normalizedHaar (effect U E₀) (targets V σ h M)

omit [T2Space G] in
theorem haarChannel_complete (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
    (σ : Mat T) (h : Y → G) (hE : ∀ z, (E₀ z).PosSemidef)
    (hSum : ∑ z, E₀ z = 1) (hσ : Density (Matrix.of σ)) (M : ℕ) :
    Complete (choiKraus (integratedChoi normalizedHaar (effect U E₀) (targets V σ h M))) := by
  exact channel_complete normalizedHaar (effect U E₀) (targets V σ h M)
    (fun z i j => (effect_continuous U E₀ z).matrix_elem i j)
    (targets_continuous V σ h M) (effect_posSemidef U E₀ hE)
    (effect_complete U E₀ hSum) (targets_density V σ h hσ M)

omit [T2Space G] in
theorem haarChannel_represents (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
    (σ : Mat T) (h : Y → G) (M : ℕ) :
    Represents (choiKraus (integratedChoi normalizedHaar (effect U E₀) (targets V σ h M)))
      (haarChannel U V E₀ σ h M) := channel_represents _ _ _

omit [T2Space G] in
/-- A genuinely integrated formula on EVERY complex matrix X. -/
theorem haarChannel_all_input (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
    (σ : Mat T) (h : Y → G) (hE : ∀ z, (E₀ z).PosSemidef)
    (hσ : Density (Matrix.of σ)) (M : ℕ) (X : Mat A) (b c : Basis T M) :
    haarChannel U V E₀ σ h M X b c =
      ∫ g, ∑ z, pair (effect U E₀ g z) (Matrix.of X) * targets V σ h M g z b c
        ∂normalizedHaar :=
  channel_all_input normalizedHaar (effect U E₀) (targets V σ h M)
    (fun z i j => (effect_continuous U E₀ z).matrix_elem i j)
    (targets_continuous V σ h M) (effect_posSemidef U E₀ hE)
    (targets_density V σ h hσ M) X b c

end Compact
end C126HaarOrbitDataDraft

-- Ordinary audits of every explicit owned declaration and representation field.
