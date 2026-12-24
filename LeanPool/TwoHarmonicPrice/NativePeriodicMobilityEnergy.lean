/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGaussianEulerKernel
public import LeanPool.TwoHarmonicPrice.NativePeriodicLiftCoefficients
public import LeanPool.TwoHarmonicPrice.MidpointLiftedPaths
public import Mathlib.Topology.Instances.AddCircle.Real

/-! # Actual periodic inverse-mobility energy on the state torus -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal ENNReal

namespace C201.AppendixB.Path

/-- The squared current in the inverse mobility, without the time step. -/
noncomputable def nativeEulerMobilityEnergy {d I : Type*} [Fintype d] [DecidableEq d]
    [Fintype I] (v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ) (x : d → ℝ) : ℝ :=
  dotProduct (v x) (((σ x * (σ x).transpose)⁻¹).mulVec (v x))

theorem nativeEulerMobilityEnergy_nonneg {d I : Type*} [Fintype d] [DecidableEq d] [Fintype I]
    (v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ) (x : d → ℝ)
    (hM : (σ x * (σ x).transpose).PosDef) : 0 ≤ nativeEulerMobilityEnergy v σ x := by
  unfold nativeEulerMobilityEnergy
  rw [← (gaussianEuler_mobilityControl (σ x) (v x) hM).2]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem continuous_nativeEulerMobilityEnergy {d I : Type*} [Fintype d] [DecidableEq d]
    [Fintype I] (v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ)
    (hv : ∀ i, Continuous (fun x ↦ v x i)) (hσ : ∀ i j, Continuous (fun x ↦ σ x i j))
    (hM : ∀ x, (σ x * (σ x).transpose).PosDef) : Continuous (nativeEulerMobilityEnergy v σ) := by
  let M (x : d → ℝ) : Matrix d d ℝ := σ x * (σ x).transpose
  have hMc : Continuous M := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ fun k _ ↦ (hσ i k).mul (hσ j k)
  have hInv : Continuous (fun x ↦ (M x)⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hMc.matrix_det.inv₀ fun x ↦ (hM x).det_pos.ne').smul hMc.matrix_adjugate
  have hInvv (i : d) : Continuous (fun x ↦ ((M x)⁻¹).mulVec (v x) i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact
      continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp ((continuous_apply i).comp hInv)).mul (hv j)
  unfold nativeEulerMobilityEnergy dotProduct
  exact continuous_finsetSum _ fun i _ ↦ (hv i).mul (hInvv i)

theorem liftedPathTorusQuotient_isOpenQuotientMap {d : ℕ} (period : Fin d → ℝ) :
    IsOpenQuotientMap (liftedPathTorusQuotient period) := by
  exact
    IsOpenQuotientMap.piMap
      (fun i ↦
        show IsOpenQuotientMap (fun x : ℝ ↦ (x : AddCircle (period i))) from
          QuotientAddGroup.isOpenQuotientMap_mk)

private theorem nativeEulerMobilityEnergy_torus_fiber {d : ℕ} {I : Type*} [Fintype I]
    (period : Fin d → ℝ) (v : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) I ℝ)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) {x y : Fin d → ℝ}
    (h : liftedPathTorusQuotient period x = liftedPathTorusQuotient period y) :
    nativeEulerMobilityEnergy v σ x = nativeEulerMobilityEnergy v σ y := by
  have hshift (i : Fin d) : ∃ z : ℤ, z • period i = y i - x i := by
    have hi := congrFun h i
    change (x i : AddCircle (period i)) = (y i : AddCircle (period i)) at hi
    apply (AddCircle.coe_eq_zero_iff (period i)).1
    rw [AddCircle.coe_sub, hi, sub_self]
  choose z hz using hshift
  have hy : y = x + nativeRectPeriod period z := by
    funext i
    change y i = x i + period i * (z i : ℝ)
    have he := sub_eq_iff_eq_add.mp (hz i).symm
    simpa only [zsmul_eq_mul, add_comm, mul_comm] using he
  rw [hy]
  unfold nativeEulerMobilityEnergy
  rw [vp, sp]

/-- The periodic energy descends along the actual coordinatewise torus quotient. -/
noncomputable def nativeEulerTorusMobilityEnergy {d : ℕ} {I : Type*} [Fintype I]
    (period : Fin d → ℝ) (v : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) I ℝ)
    (q : LiftedPathTorus period) : ℝ :=
  nativeEulerMobilityEnergy v σ
    ((liftedPathTorusQuotient_isOpenQuotientMap period).surjective q).choose

theorem nativeEulerTorusMobilityEnergy_quotient {d : ℕ} {I : Type*} [Fintype I]
    (period : Fin d → ℝ) (v : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) I ℝ)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) (x : Fin d → ℝ) :
    nativeEulerTorusMobilityEnergy period v σ (liftedPathTorusQuotient period x) =
      nativeEulerMobilityEnergy v σ x :=
  nativeEulerMobilityEnergy_torus_fiber period v σ vp sp
    ((liftedPathTorusQuotient_isOpenQuotientMap period).surjective _).choose_spec

theorem continuous_nativeEulerTorusMobilityEnergy {d : ℕ} {I : Type*} [Fintype I]
    (period : Fin d → ℝ) (v : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) I ℝ)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x)
    (hE : Continuous (nativeEulerMobilityEnergy v σ)) :
    Continuous (nativeEulerTorusMobilityEnergy period v σ) := by
  apply (liftedPathTorusQuotient_isOpenQuotientMap period).continuous_comp_iff.1
  change
    Continuous
      (fun x ↦ nativeEulerTorusMobilityEnergy period v σ (liftedPathTorusQuotient period x))
  simpa only [nativeEulerTorusMobilityEnergy_quotient period v σ vp sp] using hE

theorem bounded_nativeEulerMobilityEnergy {d : ℕ} {I : Type*} [Fintype I] (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) (v : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) I ℝ)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x)
    (hE : Continuous (nativeEulerMobilityEnergy v σ)) :
    ∃ C : ℝ, ∀ x, ‖nativeEulerMobilityEnergy v σ x‖ ≤ C := by
  let _ (i : Fin d) : Fact (0 < period i) := ⟨pp i⟩
  have hc := (continuous_nativeEulerTorusMobilityEnergy period v σ vp sp hE).norm
  obtain ⟨C, hC⟩ := (isCompact_range hc).bddAbove
  refine ⟨C, fun x ↦ hC ?_⟩
  exact
    ⟨liftedPathTorusQuotient period x,
      congrArg norm (nativeEulerTorusMobilityEnergy_quotient period v σ vp sp x)⟩

end C201.AppendixB.Path
