/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143PhysicalHistory
public import LeanPool.BoseHubbardRootIdentification.C143DrivenCapMatrixEvolution
public import LeanPool.BoseHubbardRootIdentification.C143ReadoutOperators
public import LeanPool.BoseHubbardRootIdentification.C143ActualPositiveDurationJetsDraft

/-! # Exact finite C143 chronological observations

The lifted capped history acts in the literal total-number cap by the
accepted chronological matrix product, with duration J*t at physical
time t. The bounded root quadrature expectations are the corresponding
finite vacuum matrix entries. -/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix
open scoped Matrix.Norms.Operator

namespace AbPhLean.C143PhysicalHistory

open C143OccupationHilbert C143UncappedLadderCore C143DrivenDomain C143LiteralNumberSectors
  C143ActualFiniteFock C143ActualFiniteFockCutoff C143ActualFiniteFockJets
  C143ActualPermittedAdjointWords C143Readout

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

local notation "T[" Q "]" => Matrix.toEuclideanCLM (n := Occ V Q) (𝕜 := ℂ)
local notation "b[" Q "]" => EuclideanSpace.basisFun (Occ V Q) ℂ

private theorem history_cons (k : Setting) (w : Word) (t : Fin (k :: w).length → ℝ) :
    history (k :: w) t = (k, t 0) :: history w (fun i => t i.succ) := by
  simp only [history, List.ofFn_succ, List.get_cons_zero, List.get_cons_succ']

private theorem cappedState_cons (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (k : Setting × ℝ) (w : List (Setting × ℝ)) (x : Hilbert V) :
    cappedState G J U Q (k :: w) x =
      cappedState G J U Q w (cappedSettingPropagator G J U Q (amplitude J k.1) k.2 x) := by
  simp only [cappedState, List.reverse_cons, List.foldr_append, List.foldr]

/-- Every chronological lifted capped history acts on the finite occupation
coordinates by the accepted matrix word with times J*t. -/
theorem cappedState_capEmbed_history (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (w : Word) (t : Fin w.length → ℝ) (x : CapHilbert V Q) :
    cappedState G J U Q (history w t) (capEmbed Q x) =
      capEmbed Q (T[Q] (propagator (settingMatrix Q G J U) w (fun i => J * t i)) x) := by
  induction w generalizing x with
  | nil =>
    simp only [history, List.ofFn_zero, cappedState, List.reverse_nil, List.foldr_nil,
      propagator, map_one, one_apply_eq_self]
  | cons k w ih =>
    rw [history_cons, cappedState_cons]
    have ha : amplitude J k = settingAmplitude J k := by cases k <;> rfl
    rw [ha, cappedSettingPropagator_capEmbed_setting Q G J U hJ k, ih, propagator, map_mul]
    rfl

private theorem capEmbed_basis (Q : ℕ) (i : Occ V Q) :
    capEmbed Q (b[Q] i) = embedCore (Finsupp.single (occ i) 1) := by
  classical
  ext n
  by_cases hn : total n ≤ Q
  · let j := occupationToOcc Q n hn
    have hj : occ j = n := occ_occupationToOcc Q n hn
    rw [← hj, capEmbed_same, embedCore_apply, EuclideanSpace.basisFun_apply]
    change Pi.single (M := fun _ : Occ V Q => ℂ) i 1 j = (Finsupp.single (occ i) 1 : Core V) (occ j)
    by_cases h : j = i
    · rw [h, Pi.single_eq_same, Finsupp.single_eq_same]
    · have ho : occ j ≠ occ i := fun e => h (C143ActualFiniteFock.occ_injective Q e)
      rw [Pi.single_eq_of_ne h, Finsupp.single_eq_of_ne ho]
  · have ho : n ≠ occ i := by
      intro he
      apply hn
      rw [he]
      exact total_occ_le i
    rw [capEmbed_other _ _ _ hn, embedCore_apply, Finsupp.single_eq_of_ne ho]

private theorem capEmbed_vacuum (Q : ℕ) :
    capEmbed Q (b[Q] (vacIndex Q)) = (vacuum : Hilbert V) := by
  have he : occ (vacIndex (V := V) Q) = (0 : Occupation V) := by
    ext i
    rfl
  rw [capEmbed_basis, he, vacuum]

omit [Fintype V] in
private theorem occupationBasis_inner (n : Occupation V) (x : Hilbert V) :
    ⟪embedCore (Finsupp.single n 1), x⟫_ℂ = x n := by
  classical
  rw [lp.inner_eq_tsum, tsum_eq_single n]
  · simp
  · intro m hm
    rw [embedCore_apply, Finsupp.single_eq_of_ne hm, inner_zero_left]

private theorem matrix_inner_basis (Q : ℕ) (M : Mat V Q) (i j : Occ V Q) :
    ⟪b[Q] i, T[Q] M (b[Q] j)⟫_ℂ = M i j := by
  change ⟪b[Q] i, (LinearMap.toMatrixOrthonormal b[Q]).symm M (b[Q] j)⟫_ℂ = M i j
  rw [← LinearMap.toMatrixOrthonormal_apply_apply, StarAlgEquiv.apply_symm_apply]

/-- Compress a bounded occupation-space operator in the actual finite
occupation isometry. Its matrix agrees with the checked basis coefficients. -/
theorem matrixOf_toEuclideanCLM (Q : ℕ) (A : Hilbert V →L[ℂ] Hilbert V) :
    T[Q] (matrixOf Q A) =
      (capEmbed Q).toContinuousLinearMap.adjoint ∘L A ∘L (capEmbed Q).toContinuousLinearMap := by
  let e := (capEmbed (V := V) Q).toContinuousLinearMap
  let D := e.adjoint ∘L A ∘L e
  let T₀ := T[Q]
  change T₀ (matrixOf Q A) = D
  apply T₀.symm.injective
  change T₀.symm (T₀ (matrixOf Q A)) = T₀.symm D
  rw [T₀.symm_apply_apply]
  ext i j
  change matrixOf Q A i j = LinearMap.toMatrixOrthonormal b[Q] D.toLinearMap i j
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  change matrixOf Q A i j = ⟪b[Q] i, e.adjoint (A (e (b[Q] j)))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  change matrixOf Q A i j = ⟪capEmbed Q (b[Q] i), A (capEmbed Q (b[Q] j))⟫_ℂ
  rw [capEmbed_basis, capEmbed_basis, occupationBasis_inner]
  rfl

/-- The actual lifted capped vacuum expectation is exactly the finite
matrix signal of the compressed readout. -/
theorem cappedVacuumExpectation_eq_signal (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (w : Word) (t : Fin w.length → ℝ) (A : Hilbert V →L[ℂ] Hilbert V) :
    (let x := cappedState G J U Q (history w t) vacuum; ⟪x, A x⟫_ℂ) =
      signal Q G J U w (matrixOf Q A) (fun i => J * t i) := by
  let P := propagator (settingMatrix Q G J U) w (fun i => J * t i)
  let v := b[Q] (vacIndex Q)
  dsimp only
  rw [← capEmbed_vacuum Q, cappedState_capEmbed_history Q G J U hJ]
  change ⟪capEmbed Q (T[Q] P v), A (capEmbed Q (T[Q] P v))⟫_ℂ =
    (Pᴴ * matrixOf Q A * P) (vacIndex Q) (vacIndex Q)
  calc
    _ = ⟪T[Q] P v, T[Q] (matrixOf Q A) (T[Q] P v)⟫_ℂ := by
      rw [matrixOf_toEuclideanCLM]
      exact (ContinuousLinearMap.adjoint_inner_right (capEmbed Q).toContinuousLinearMap
        (T[Q] P v) (A (capEmbed Q (T[Q] P v)))).symm
    _ = ⟪v, T[Q] (Pᴴ * matrixOf Q A * P) v⟫_ℂ := by
      rw [← Matrix.star_eq_conjTranspose, map_mul, map_mul, map_star]
      exact (ContinuousLinearMap.adjoint_inner_right (T[Q] P) v
        (T[Q] (matrixOf Q A) (T[Q] P v))).symm
    _ = _ := matrix_inner_basis Q _ _ _

/-- Both bounded quadratures have exactly the accepted finite matrix
signals at physical times, for the literal initial vacuum. -/
theorem cappedVacuumQuadratures_eq_signals (Q B : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (w : Word) (t : Fin w.length → ℝ) :
    let x := cappedState G J U Q (history w t) vacuum
    ⟪x, qB B x⟫_ℂ = signal Q G J U w (qMatrix Q B) (fun i => J * t i) ∧
    ⟪x, pB B x⟫_ℂ = signal Q G J U w (pMatrix Q B) (fun i => J * t i) := by
  dsimp only
  constructor
  · rw [cappedVacuumExpectation_eq_signal Q G J U hJ w t (qB B)]
    rw [(matrixOf_quadratures (V := V) Q B).1]
  · rw [cappedVacuumExpectation_eq_signal Q G J U hJ w t (pB B)]
    rw [(matrixOf_quadratures (V := V) Q B).2]


end AbPhLean.C143PhysicalHistory
