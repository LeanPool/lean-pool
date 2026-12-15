/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualStationaryComplementCenter
public import LeanPool.CyclicCompressionKMS.C126MinimalActualCentralProjectionFamily

/-!
# Stationary corner states and complementary outputs

The construction derives normalized PSD stationary corner states and
complementary density outputs without a commutation assumption between
sigma and the projections. The final expansion assumes a span condition
that is discharged in C126ConstructedFamilyPhysicalOutput.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open Matrix

namespace C126PhysicalCentralCoefficientStates

open C126FaithfulSector C126PsdPurificationInterfaces
open C126FixedAlgebraKrausCommutant C126ActualFixedCoboundarySplitting
open C126StationaryComplementaryOutput C126ActualStationaryComplementCenter
open C126MinimalActualCentralProjectionFamily

variable {n e : Type*}
variable [Fintype n] [Fintype e] [DecidableEq n] [DecidableEq e]

/-- Initially a complex trace; positivity below proves it is positive real. -/
def sectorWeight (σ P : Op n) : ℂ := Matrix.trace (P * σ)

/-- Actual normalized corner. No sigma/P commutation is assumed. -/
noncomputable def sectorState (σ P : Op n) : Op n :=
  (sectorWeight σ P)⁻¹ • (P * σ * P)

omit [DecidableEq n] in
theorem sectorCorner_posSemidef (σ : Op n) (hσ : σ.PosSemidef)
    (P : Op n) (hP : OrthogonalProjection P) :
    (P * σ * P).PosSemidef := by
  simpa only [hP.1] using hσ.mul_mul_conjTranspose_same P

omit [DecidableEq n] in
theorem sectorCorner_trace (σ P : Op n) (hP : OrthogonalProjection P) :
    Matrix.trace (P * σ * P) = sectorWeight σ P := by
  calc
    Matrix.trace (P * σ * P) = Matrix.trace (P * P * σ) :=
      Matrix.trace_mul_cycle P σ P
    _ = sectorWeight σ P := by simp only [hP.2, sectorWeight]

omit [DecidableEq n] in
theorem sectorWeight_nonneg (σ : Op n) (hσ : σ.PosSemidef)
    (P : Op n) (hP : OrthogonalProjection P) :
    0 ≤ sectorWeight σ P := by
  rw [← sectorCorner_trace σ P hP]
  exact (sectorCorner_posSemidef σ hσ P hP).trace_nonneg

omit [DecidableEq n] in
/-- The ONLY nonzero-weight argument is actual faithful square-zero at D=P. -/
theorem sectorWeight_ne_zero (σ : Op n) (hσ : σ.PosDef)
    (P : Op n) (hP : OrthogonalProjection P) (hP0 : P ≠ 0) :
    sectorWeight σ P ≠ 0 := by
  intro hz
  apply hP0
  apply faithful_weighted_square_zero σ hσ P
  rw [hP.1, hP.2, Matrix.trace_mul_comm σ P]
  exact hz

omit [DecidableEq n] in
theorem sectorWeight_pos (σ : Op n) (hσ : σ.PosDef)
    (P : Op n) (hP : OrthogonalProjection P) (hP0 : P ≠ 0) :
    0 < sectorWeight σ P := by
  exact (lt_iff_le_and_ne).mpr
    ⟨sectorWeight_nonneg σ hσ.posSemidef P hP,
      Ne.symm (sectorWeight_ne_zero σ hσ P hP hP0)⟩

omit [DecidableEq n] in
/-- Explicit real positivity, in addition to positivity in ComplexOrder. -/
theorem sectorWeight_posReal (σ : Op n) (hσ : σ.PosDef)
    (P : Op n) (hP : OrthogonalProjection P) (hP0 : P ≠ 0) :
    0 < (sectorWeight σ P).re ∧ (sectorWeight σ P).im = 0 := by
  exact RCLike.pos_iff.mp (sectorWeight_pos σ hσ P hP hP0)

omit [DecidableEq n] in
theorem sectorState_density (σ : Op n) (hσ : σ.PosDef)
    (P : Op n) (hP : OrthogonalProjection P) (hP0 : P ≠ 0) :
    Density (sectorState σ P) := by
  refine ⟨?_, ?_⟩
  · exact (sectorCorner_posSemidef σ hσ.posSemidef P hP).smul
      (RCLike.inv_pos_of_pos (sectorWeight_pos σ hσ P hP hP0)).le
  · rw [sectorState, Matrix.trace_smul, sectorCorner_trace σ P hP,
      smul_eq_mul, inv_mul_cancel₀ (sectorWeight_ne_zero σ hσ P hP hP0)]

omit [DecidableEq n] in
/-- Four-factor cyclic trace, with no commutation assumption on sigma. -/
theorem sectorCorner_pairing (σ P Z : Op n) :
    Matrix.trace ((P * σ * P) * Z) = Matrix.trace (σ * (P * Z * P)) := by
  calc
    Matrix.trace ((P * σ * P) * Z) =
        Matrix.trace (P * (σ * (P * Z))) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((σ * (P * Z)) * P) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (σ * (P * Z * P)) := by
      simp only [Matrix.mul_assoc]

/-- Actual dual bimodularity yields actual trace stationarity of the corner. -/
theorem sectorCorner_stationary
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (P : Op n) (hfixed : dual W P = P) (Z : Op n) :
    Matrix.trace ((P * σ * P) * dual W Z) =
      Matrix.trace ((P * σ * P) * Z) := by
  have hmodule : dual W (P * Z * P) = P * dual W Z * P := by
    rw [actual_dual_right_module σ hσ W hW hstationary (P * Z) P hfixed,
      actual_dual_left_module σ hσ W hW hstationary P Z hfixed]
  calc
    Matrix.trace ((P * σ * P) * dual W Z) =
        Matrix.trace (σ * (P * dual W Z * P)) := sectorCorner_pairing σ P _
    _ = Matrix.trace (σ * dual W (P * Z * P)) := by rw [hmodule]
    _ = Matrix.trace (σ * (P * Z * P)) := hstationary _
    _ = Matrix.trace ((P * σ * P) * Z) := (sectorCorner_pairing σ P Z).symm

theorem sectorState_stationary
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (P : Op n) (hfixed : dual W P = P) :
    ∀ Z : Op n,
      Matrix.trace (sectorState σ P * dual W Z) =
        Matrix.trace (sectorState σ P * Z) := by
  intro Z
  simpa only [sectorState, Matrix.smul_mul, Matrix.trace_smul] using
    congrArg (fun z : ℂ => (sectorWeight σ P)⁻¹ • z)
      (sectorCorner_stationary σ hσ W hW hstationary P hfixed Z)

/-- The finite environment-output Kraus matrices obtained from ACTUAL W,
indexed by the discarded output system c. This is not an independent channel. -/
def environmentSlice (W : Matrix (n × e) n ℂ) (c : n) : Matrix e n ℂ :=
  fun α d => W (c, α) d

omit [Fintype e] [DecidableEq n] [DecidableEq e] in
theorem actualComplement_eq_environmentKrausSum
    (W : Matrix (n × e) n ℂ) (ρ : Op n) :
    actualComplement W ρ =
      ∑ c, environmentSlice W c * ρ * (environmentSlice W c)ᴴ := by
  apply Matrix.ext
  intro α β
  simp only [actualComplement, traceSystem, Matrix.of_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro c hc
  rfl

omit [Fintype e] [DecidableEq n] [DecidableEq e] in
/-- Positivity follows from the ACTUAL finite partial trace/Kraus sum. -/
theorem actualComplement_posSemidef
    (W : Matrix (n × e) n ℂ) (ρ : Op n) (hρ : ρ.PosSemidef) :
    (actualComplement W ρ).PosSemidef := by
  rw [actualComplement_eq_environmentKrausSum]
  exact Matrix.posSemidef_sum Finset.univ
    (fun c _ => hρ.mul_mul_conjTranspose_same (environmentSlice W c))

omit [DecidableEq n] [DecidableEq e] in
theorem trace_traceSystem (Z : Op (n × e)) :
    Matrix.trace (traceSystem Z) = Matrix.trace Z := by
  change (∑ α : e, ∑ c : n, Z (c, α) (c, α)) =
    ∑ p : n × e, Z p p
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq e] in
/-- Actual W isometry, not a coefficient-density premise, preserves trace. -/
theorem actualComplement_trace
    (W : Matrix (n × e) n ℂ) (hW : Isometry W) (ρ : Op n) :
    Matrix.trace (actualComplement W ρ) = Matrix.trace ρ := by
  rw [actualComplement, trace_traceSystem]
  calc
    Matrix.trace (W * ρ * Wᴴ) = Matrix.trace (Wᴴ * W * ρ) :=
      Matrix.trace_mul_cycle W ρ Wᴴ
    _ = Matrix.trace ρ := by rw [show Wᴴ * W = 1 from hW, Matrix.one_mul]

omit [DecidableEq e] in
theorem actualComplement_density
    (W : Matrix (n × e) n ℂ) (hW : Isometry W) (ρ : Op n) (hρ : Density ρ) :
    Density (actualComplement W ρ) := by
  exact ⟨actualComplement_posSemidef W ρ hρ.1,
    (actualComplement_trace W hW ρ).trans hρ.2⟩

omit [DecidableEq e] in
theorem actualSectorOutput_density
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (P : Op n) (hP : OrthogonalProjection P) (hP0 : P ≠ 0) :
    Density (actualComplement W (sectorState σ P)) := by
  exact actualComplement_density W hW (sectorState σ P)
    (sectorState_density σ hσ P hP hP0)

omit [DecidableEq n] in
theorem sectorState_left_support (σ P : Op n) (hP : OrthogonalProjection P) :
    P * sectorState σ P = sectorState σ P := by
  simp only [sectorState, Matrix.mul_smul, ← Matrix.mul_assoc, hP.2]

omit [DecidableEq n] in
theorem sectorState_zero_weight (σ P Q : Op n) (hQP : Q * P = 0) :
    Matrix.trace (Q * sectorState σ P) = 0 := by
  have hz : Q * (P * σ * P) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP,
      Matrix.zero_mul, Matrix.zero_mul]
  rw [sectorState, Matrix.mul_smul, hz, smul_zero, Matrix.trace_zero]

/-- Direct join to an ACCEPTED ACTUAL nonzero minimal central projection.
Its fixedness and projection fields are extracted, not separately postulated. -/
theorem actual_minimal_projection_physicalSector
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (P : Op n)
    (hP : IsMinimalCentralProjection
      (fixedStarSubalgebra σ hσ W hW hstationary) P) :
    0 < sectorWeight σ P ∧
      Density (sectorState σ P) ∧
      (∀ Z : Op n,
        Matrix.trace (sectorState σ P * dual W Z) =
          Matrix.trace (sectorState σ P * Z)) ∧
      Density (actualComplement W (sectorState σ P)) := by
  have hp := hP.toIsCentralProjection.orthogonalProjection
  have hfixed : dual W P = P :=
    (mem_fixedStarSubalgebra σ hσ W hW hstationary P).mp
      hP.toIsCentralProjection.mem
  exact ⟨sectorWeight_pos σ hσ P hp hP.nonzero,
    sectorState_density σ hσ P hp hP.nonzero,
    sectorState_stationary σ hσ W hW hstationary P hfixed,
    actualSectorOutput_density σ hσ W hW P hp hP.nonzero⟩

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq n] in
/-- Orthogonality gives the exact delta weights; completeness/centrality and
commutation of sigma with any projection are unnecessary for this identity. -/
theorem sectorState_delta
    (σ : Op n) (hσ : σ.PosDef) (P : ι → Op n)
    (hprojection : ∀ i, OrthogonalProjection (P i))
    (hnonzero : ∀ i, P i ≠ 0)
    (horthogonal : ∀ i j, i ≠ j → P i * P j = 0) (i j : ι) :
    Matrix.trace (P j * sectorState σ (P i)) = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl, sectorState_left_support σ (P i) (hprojection i)]
    exact (sectorState_density σ hσ (P i) (hprojection i) (hnonzero i)).2
  · rw [ite_eq_right hji]
    exact sectorState_zero_weight σ (P i) (P j) (horthogonal j i hji)

omit [DecidableEq ι] in
/-- Any COMMON stationary linear coefficients are uniquely the physical
actual outputs at the sector states. No positivity premise on B is present. -/
theorem coefficient_eq_actualSectorOutput
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (P : ι → Op n)
    (hprojection : ∀ i, OrthogonalProjection (P i))
    (hnonzero : ∀ i, P i ≠ 0)
    (hfixed : ∀ i, dual W (P i) = P i)
    (horthogonal : ∀ i j, i ≠ j → P i * P j = 0)
    (B : ι → Matrix e e ℂ)
    (hexpansion : ∀ ρ : Op n,
      (∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z)) →
      actualComplement W ρ = ∑ j, Matrix.trace (P j * ρ) • B j) (i : ι) :
    B i = actualComplement W (sectorState σ (P i)) := by
  classical
  have hi := hexpansion (sectorState σ (P i))
    (sectorState_stationary σ hσ W hW hstationary (P i) (hfixed i))
  have hsum : (∑ j, Matrix.trace (P j * sectorState σ (P i)) • B j) = B i := by
    calc
      (∑ j, Matrix.trace (P j * sectorState σ (P i)) • B j) =
          ∑ j, (if j = i then (1 : ℂ) else 0) • B j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [sectorState_delta σ hσ P hprojection hnonzero horthogonal i j]
      _ = B i := by simp
  exact (hi.trans hsum).symm

omit [DecidableEq ι] in
/-- The GIVEN-center-span linear expansion now has PHYSICAL coefficient
states. The center-span premise remains visible and is not discharged here.
All density claims were independently derived above from actual W. -/
theorem actual_stationary_physical_expansion_GIVEN_center_span
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (P : ι → Op n)
    (hprojection : ∀ i, OrthogonalProjection (P i))
    (hnonzero : ∀ i, P i ≠ 0)
    (hfixed : ∀ i, dual W (P i) = P i)
    (horthogonal : ∀ i j, i ≠ j → P i * P j = 0)
    (hspan : ∀ Z : Op n, ActualFixedCenter W Z →
      ∃ c : ι → ℂ, Z = ∑ i, c i • P i) :
    (∀ i, Density (actualComplement W (sectorState σ (P i)))) ∧
      ∀ ρ : Op n,
        (∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z)) →
        actualComplement W ρ =
          ∑ i, Matrix.trace (P i * ρ) • actualComplement W (sectorState σ (P i)) := by
  obtain ⟨B, hB⟩ := actual_stationary_complement_expansion_given_center_span
    σ hσ W hW hstationary P hspan
  have hBi : ∀ i, B i = actualComplement W (sectorState σ (P i)) :=
    coefficient_eq_actualSectorOutput σ hσ W hW hstationary P
      hprojection hnonzero hfixed horthogonal B hB
  refine ⟨fun i => actualSectorOutput_density σ hσ W hW (P i)
    (hprojection i) (hnonzero i), ?_⟩
  intro ρ hρ
  calc
    actualComplement W ρ = ∑ i, Matrix.trace (P i * ρ) • B i := hB ρ hρ
    _ = ∑ i, Matrix.trace (P i * ρ) • actualComplement W (sectorState σ (P i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hBi i]

end Family
end C126PhysicalCentralCoefficientStates
