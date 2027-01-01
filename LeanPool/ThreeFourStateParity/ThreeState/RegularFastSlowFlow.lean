/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowCoordinates

public import Mathlib.Analysis.SpecialFunctions.Exponential

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import Mathlib.Logic.Equiv.Fin.Basic

/-! # C.5: the literal physical semigroup solves the transformed ODE -/

@[expose] public section

noncomputable section
open Matrix Finset Filter
open scoped BigOperators Matrix.Norms.Operator Topology

namespace C153.RegularFastSlow
open C153.RegularTwoState C153.FiniteSampleCH C153.ThreeStateC1

/-- Original phase 0 is fast, phases 1 and 2 are in original order. -/
def phaseIndex : Phase ≃ Fin 3 :=
  (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin 2))).trans finSumFinEquiv

@[simp] theorem phaseIndex_fast (i : Unit) : phaseIndex (.inl i) = 0 := by cases i; rfl

@[simp] theorem phaseIndex_slow (i : Fin 2) : phaseIndex (.inr i) = i.succ := by
  apply Fin.ext
  exact Nat.add_comm 1 i.val

/-- The negative of the physical fast diagonal entry. -/
def actualD (m : PhysicalThree) (z : ℂ) : ℂ := -m.tilted z 0 0
/-- The physical generator column from the fast state into the slow states. -/
def actualU (m : PhysicalThree) (z : ℂ) : Vec := fun i => m.tilted z i.succ 0
/-- The physical generator row from the slow states into the fast state. -/
def actualV (m : PhysicalThree) (z : ℂ) : Vec := fun j => m.tilted z 0 j.succ
/-- The unadjusted physical two-by-two slow block. -/
def actualE (m : PhysicalThree) (z : ℂ) : Mat := fun i j => m.tilted z i.succ j.succ

/-- The true initial preparation split into fast scalar and slow vector. -/
def actualEntrance (m : PhysicalThree) : FullVec :=
  blockVector (m.preparation 0 : ℂ) (fun j => (m.preparation j.succ : ℂ))

/-- The extracted D is the printed exit-plus-marked-self Fourier entry. -/
theorem actual_D_formula (m : PhysicalThree) (z : ℂ) :
    actualD m z = ((∑ i ∈ (Finset.univ : Finset (Fin 3)).erase 0, unsignedRate m i 0) : ℂ) +
      (m.rates 0 0 1 : ℂ) * (1-z) + (m.rates 0 0 (-1) : ℂ) * (1-z⁻¹) := by
  have hm : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  have hf : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  norm_num [actualD, Model.tilted, Model.exitRate, Nat.cast_one, hm, hf, unsignedRate,
    Fin.sum_univ_three, Finset.sum_insert, _root_.zpow_neg, Complex.ofReal_add]
  ring

theorem actualEntrance_apply (m : PhysicalThree) (i : Phase) :
    actualEntrance m i = (m.preparation (phaseIndex i) : ℂ) := by
  cases i <;> simp [actualEntrance, blockVector]

/-- The matrix algebra equivalence putting the three rate indices into block order. -/
def reindexPhysical : MatThree ≃ₐ[ℂ] FullMat :=
  Matrix.reindexAlgEquiv ℂ ℂ phaseIndex.symm

theorem actual_blockGenerator (m : PhysicalThree) (z : ℂ) :
    blockGenerator (actualD m z) (actualE m z) (actualU m z) (actualV m z) =
      reindexPhysical (m.tilted z) := by
  ext i j
  cases i <;> cases j <;>
    simp [blockGenerator, Matrix.fromBlocks, reindexPhysical, Matrix.reindex, actualD,
      actualE, actualU, actualV]

theorem reindexPhysical_continuous : Continuous reindexPhysical :=
  continuous_matrix (fun i j => continuous_apply_apply (phaseIndex i) (phaseIndex j))

theorem reindexPhysical_exp (A : MatThree) :
    reindexPhysical (NormedSpace.exp A) = NormedSpace.exp (reindexPhysical A) :=
  NormedSpace.map_exp reindexPhysical reindexPhysical_continuous A

/-- The actual matrix exponential applied to the initial full state at time t. -/
def flow (A : FullMat) (q₀ : FullVec) (t : ℝ) : FullVec :=
  NormedSpace.exp (t • A) *ᵥ q₀

theorem flow_zero (A : FullMat) (q₀ : FullVec) : flow A q₀ 0 = q₀ := by
  simp [flow]

/-- Exact original endpoint in 1+2 block coordinates, with the unchanged
single physical preparation, for every nonnegative integer sample time. -/
theorem physical_endpoint_from_blockFlow (m : PhysicalThree) (z : ℂ) (n : ℕ) :
    m.endpoint z n = ∑ i : Phase,
      flow (blockGenerator (actualD m z) (actualE m z) (actualU m z) (actualV m z))
        (actualEntrance m) (n : ℝ) i := by
  rw [actual_blockGenerator]
  unfold flow
  have hmul : reindexPhysical ((n : ℝ) • m.tilted z) =
      (n : ℝ) • reindexPhysical (m.tilted z) := by
    rw [Nat.cast_smul_eq_nsmul ℝ, Nat.cast_smul_eq_nsmul ℝ, map_nsmul]
  rw [← hmul, ← reindexPhysical_exp, Nat.cast_smul_eq_nsmul ℝ]
  let E : MatThree := NormedSpace.exp (n • m.tilted z)
  have he : reindexPhysical E *ᵥ actualEntrance m =
      (E *ᵥ fun i => (m.preparation i : ℂ)) ∘ phaseIndex := by
    change E.submatrix phaseIndex phaseIndex *ᵥ actualEntrance m = _
    rw [Matrix.submatrix_mulVec_equiv]
    have hi : actualEntrance m ∘ phaseIndex.symm = fun i => (m.preparation i : ℂ) := by
      funext i
      simp [actualEntrance_apply]
    rw [hi]
  change visible E (fun i => (m.preparation i : ℂ)) =
    ∑ i : Phase, (reindexPhysical E *ᵥ actualEntrance m) i
  rw [he]
  simp only [Function.comp_def, visible, Matrix.mulVec_apply, dotProduct]
  exact (Equiv.sum_comp phaseIndex _).symm

private def fixedVecCLM (q : FullVec) : FullMat →L[ℝ] FullVec :=
  (((Matrix.mulVecBilin ℂ ℂ).flip q).toContinuousLinearMap).restrictScalars ℝ

@[simp] private theorem fixedVecCLM_apply (q : FullVec) (A : FullMat) :
    fixedVecCLM q A = A *ᵥ q := rfl

theorem flow_derivative (A : FullMat) (q₀ : FullVec) (t : ℝ) :
    HasDerivAt (flow A q₀) (A *ᵥ flow A q₀ t) t := by
  have hd := (fixedVecCLM q₀).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
  apply hasDerivAt_pi.mpr
  intro i
  have hi := hasDerivAt_pi.mp hd i
  change HasDerivAt (fun u => flow A q₀ u i)
    (((A * NormedSpace.exp (t • A)) *ᵥ q₀) i) t at hi
  rwa [← Matrix.mulVec_mulVec] at hi

private def transformCLM (U V : Vec) : FullVec →L[ℝ] FullVec :=
  (({ toFun := transform U V
      map_add' := by
        intro a b
        ext i
        cases i <;> simp [transform, blockVector, fast, slow, dotProduct,
          Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
      map_smul' := by
        intro a b
        ext i
        cases i <;> simp [transform, blockVector, fast, slow, dotProduct,
          Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] <;> ring
    } : FullVec →ₗ[ℂ] FullVec).toContinuousLinearMap).restrictScalars ℝ

@[simp] private theorem transformCLM_apply (U V : Vec) (q : FullVec) :
    transformCLM U V q = transform U V q := rfl

/-- The same exponential flow expressed in corrected fast-slow coordinates. -/
def transformedFlow (D : ℂ) (C : Mat) (U V : Vec) (q₀ : FullVec) (t : ℝ) : FullVec :=
  transform U V (flow (regularGenerator D C U V) q₀ t)

/-- The scalar fast component of the transformed flow. -/
def R (D : ℂ) (C : Mat) (U V : Vec) (q₀ : FullVec) (t : ℝ) : ℂ :=
  transformedFlow D C U V q₀ t (.inl ())

/-- The two-component slow part of the transformed flow. -/
def S (D : ℂ) (C : Mat) (U V : Vec) (q₀ : FullVec) (t : ℝ) : Vec :=
  fun j => transformedFlow D C U V q₀ t (.inr j)

theorem transformed_initial_slow (D : ℂ) (C : Mat) (U V : Vec) (hα : pivot U V ≠ 0)
    (π₁ : ℂ) (πS : Vec) :
    S D C U V (blockVector π₁ πS) 0 = (metric U V)⁻¹ *ᵥ (πS + π₁ • U) := by
  unfold S transformedFlow
  rw [flow_zero]
  exact initial_slow_readback U V π₁ πS hα

theorem transformed_flow_observation (D : ℂ) (C : Mat) (U V : Vec) (q₀ : FullVec) (t : ℝ) :
    (∑ i : Phase, flow (regularGenerator D C U V) q₀ t i) =
      observation V ⬝ᵥ S D C U V q₀ t +
        (1 - observation V ⬝ᵥ shear U V) * R D C U V q₀ t := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  exact observation_readback U V _ _

/-- The genuine transformed semigroup trajectories satisfy the two exact
differential equations. In particular the fast term has not been set to zero. -/
theorem actual_transformed_ODE (D : ℂ) (C : Mat) (U V : Vec) (q₀ : FullVec)
    (hα : pivot U V ≠ 0) (t : ℝ) :
    HasDerivAt (R D C U V q₀)
      (-(fastCoeff D C U V) * R D C U V q₀ t - V ⬝ᵥ (C *ᵥ S D C U V q₀ t)) t ∧
    HasDerivAt (S D C U V q₀)
      ((reduced C U V) *ᵥ S D C U V q₀ t -
        R D C U V q₀ t • ((reduced C U V) *ᵥ shear U V)) t := by
  let q := flow (regularGenerator D C U V) q₀ t
  have h := (transformCLM U V).hasFDerivAt.comp_hasDerivAt t
    (flow_derivative (regularGenerator D C U V) q₀ t)
  let x : ℂ := q (.inl ())
  let y : Vec := fun j => q (.inr j)
  have hq : blockVector x y = q := by funext i; cases i <;> rfl
  have heq := transformed_regular_action D C U V x y hα
  rw [hq] at heq
  have hd (i : Phase) : HasDerivAt (fun u => transformedFlow D C U V q₀ u i)
      (transform U V (regularGenerator D C U V *ᵥ q) i) t := by
    exact hasDerivAt_pi.mp h i
  refine ⟨?_, hasDerivAt_pi.mpr ?_⟩
  · have ha := hd (.inl ())
    rw [heq] at ha
    exact ha
  · intro j
    have ha := hd (.inr j)
    rw [heq] at ha
    exact ha

end C153.RegularFastSlow
