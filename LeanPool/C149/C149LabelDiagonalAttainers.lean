/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralExactProfileLower
public import LeanPool.C149.C149CommutingPhysicalProfiles
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
Positive helper-block decompositions and exact rate-profile witnesses with diagonal
classical labels.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.LabelDiagonalAttainers
open C003B.QuantumEntropy C149.PhysicalHS
open C149.DRE41.PhysicalWitness C149.DRE41.InputUmegaki
open C149.DRE41.FixedOutputUmegaki C149.DRE41.ExactInputCalibration
open C149.DRE41.NoisyOutputOrder
open C149.DRE44.QubitPhysicalProfileLower C149.GeneralRateProfile
open C149.GeneralExactProfileLower C149.CommutingProductWitness
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Fintype H] [DecidableEq H] [Nonempty H] in
/-- A label-diagonal physical matrix is exactly a sum of its two positive
helper blocks tensored with the two orthogonal classical label projectors. -/
theorem classicalLabel_decomposition
    (P : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) (hP : LabelDiagonal P) :
    P=Matrix.kronecker (Matrix.single (0 : Fin 2) 0 (1 : ℂ)) (physicalLabelBlock P 0)+
      Matrix.kronecker (Matrix.single (1 : Fin 2) 1 (1 : ℂ)) (physicalLabelBlock P 1) := by
  ext ⟨b,i⟩ ⟨b',j⟩
  fin_cases b <;> fin_cases b'
  · simp [physicalLabelBlock]
  · simp [hP 0 1 i j (by decide)]
  · simp [hP 1 0 i j (by decide)]
  · simp [physicalLabelBlock]

omit [Fintype H] [DecidableEq H] [Nonempty H] in
/-- Every helper block in the classical-label decomposition is PSD whenever
the original physical matrix is PSD. No input-state commutator is imposed. -/
theorem classicalLabel_blocks_positive
    (P : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) (hP : P.PosSemidef) :
    (physicalLabelBlock P 0).PosSemidef ∧ (physicalLabelBlock P 1).PosSemidef :=
  ⟨hP.submatrix _,hP.submatrix _⟩

omit [Nonempty H] in
/-- Every finite nonnegative requested input has actual faithful commuting,
label-diagonal physical pairs. In particular, the zero-rate endpoint need
not rely on an empty-domain supremum. -/
theorem finite_commuting_labelDiagonal_nonempty
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (x : ℝ) (hx : 0 ≤ x) (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (faithful : Bool) :
    ∃ P∈C149.CommutingPhysicalProfiles.physicalPairs tau mode x faithful,
      LabelDiagonal P.comparison ∧ LabelDiagonal P.reference := by
  let r := C149.DRE44.FaithfulExactNonempty.exactParameter x
  obtain ⟨hr,_,hr1⟩ := C149.DRE44.FaithfulExactNonempty.exactParameter_bounds x hx
  have hR := C149.GeneralFaithfulNonempty.bernoulliProduct_faithful tau htau htauTrace
    (1/2) (by norm_num) (by norm_num)
  have hS := C149.GeneralFaithfulNonempty.bernoulliProduct_faithful tau htau htauTrace r hr hr1
  have he : quantumRelEntropy (C149.GeneralFaithfulNonempty.bernoulliProduct tau (1/2))
      (C149.GeneralFaithfulNonempty.bernoulliProduct tau r)=x :=
    (C149.GeneralFaithfulNonempty.bernoulliProduct_half_relativeEntropy
      tau htau htauTrace r hr hr1).trans
        (C149.DRE44.FaithfulExactNonempty.half_binary_entropy_exact x hx)
  obtain ⟨P,hP,hPA,hPB⟩ := C149.DRE44.FaithfulProfileDomain.faithful_exact_admissible
    tau mode _ _ hR hS x he
  have hcomm : C149.CommutingPhysicalUpper.HelperCommuting tau P.comparison P.reference := by
    rw [hPA,hPB]
    constructor
    · intro b
      fin_cases b
      · change Commute ((1/2:ℝ) • tau) tau
        exact (Commute.refl tau).smul_left (1/2:ℝ)
      · change Commute ((1-(1/2:ℝ)) • tau) tau
        exact (Commute.refl tau).smul_left (1-(1/2:ℝ))
    · intro b
      fin_cases b
      · change Commute (r • tau) tau
        exact (Commute.refl tau).smul_left r
      · change Commute ((1-r) • tau) tau
        exact (Commute.refl tau).smul_left (1-r)
  refine ⟨P,⟨hP.1,hcomm,fun _ => ⟨hP.2.1,hP.2.2⟩⟩,?_,?_⟩
  · rw [hPA]
    exact blockState_labelDiagonal _ _
  · rw [hPB]
    exact blockState_labelDiagonal _ _

/-- The unrestricted literal general-helper optimum has actual faithful,
exact-input, label-diagonal attaining paths. Both input matrices are exposed
in the original physical product coordinates; their output coefficient is
the original unrestricted profile, not a restricted substitute curve. -/
theorem exists_labelDiagonal_exact_profile_path
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 < xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) :
    ∃ R S : ℝ → Matrix (Fin 2 × H) (Fin 2 × H) ℂ,
      (∀ T, LabelDiagonal (R T) ∧ LabelDiagonal (S T)) ∧
      (∀ᶠ T : ℝ in atTop,
        (R T).PosDef ∧ (S T).PosDef ∧
        C003B.TracialBinaryCQ.helperMarginal (R T)=tau ∧
        C003B.TracialBinaryCQ.helperMarginal (S T)=tau ∧
        quantumRelEntropy (R T) (S T)=x T) ∧
      Tendsto (fun T => quantumRelEntropy
        (preparedOutput (sigma0 T) (sigma1 T)
          (physicalLabelBlock (R T) 0) (physicalLabelBlock (R T) 1))
        (preparedOutput (sigma0 T) (sigma1 T)
          (physicalLabelBlock (S T) 0) (physicalLabelBlock (S T) 1))/T)
        atTop (𝓝 (profile tau c alpha beta xi)) := by
  obtain ⟨I,J,C0,U0,U1,g0,g1,h,hraw,⟨hh,hev,hlim⟩,hlower⟩ :=
    positive_profile_path_and_liminf tau htau htauTrace alpha beta ha hab c hc hc1
      kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hx
  let R := fun T => toProfileMatrix (comparisonState tau C0 T)
  let S := fun T => toProfileMatrix (physicalState (CFC.sqrt tau) tau U0 U1
    (scaledRates (h T) g0) (scaledRates (h T) g1) T)
  refine ⟨R,S,?_,?_,?_⟩
  · intro T
    exact ⟨blockState_labelDiagonal _ _,blockState_labelDiagonal _ _⟩
  · filter_upwards [hev] with T hT
    refine ⟨toProfileMatrix_posDef hT.2.1.1,toProfileMatrix_posDef hT.2.2.1.1,?_,?_,?_⟩
    · exact (toProfileMatrix_marginal _).trans hT.2.1.2.2
    · exact (toProfileMatrix_marginal _).trans hT.2.2.1.2.2
    · exact (toProfileMatrix_entropy hT.2.1.1.isHermitian hT.2.2.1.1.isHermitian).trans hT.2.2.2
  · have hRout (T : ℝ) : preparedOutput (sigma0 T) (sigma1 T)
        (physicalLabelBlock (R T) 0) (physicalLabelBlock (R T) 1)=
        comparisonOutput tau C0 sigma0 sigma1 T := rfl
    have hSout (T : ℝ) : preparedOutput (sigma0 T) (sigma1 T)
        (physicalLabelBlock (S T) 0) (physicalLabelBlock (S T) 1)=
        physicalOutput (CFC.sqrt tau) tau U0 U1
          (scaledRates (h T) g0) (scaledRates (h T) g1) sigma0 sigma1 T := rfl
    simp only [hRout,hSout]
    exact hlim

end C149.LabelDiagonalAttainers
