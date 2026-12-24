/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import Mathlib.MeasureTheory.Measure.Count
import LeanPool.KPZDirectedLandscape.Fredholm.FiniteRank.Determinant
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fredholm series of finitely supported counting kernels

The support columns and the indicators of their singletons give a separated
representation. The matrix of cross integrals is the support matrix in the
chosen enumeration, so the finite-rank formula evaluates the series. This
also covers the empty support, using rank zero.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

private noncomputable def singletonIndicator {X 𝕜 : Type*} [RCLike 𝕜] (a : X) : X → 𝕜 :=
  Set.indicator {a} (fun _ => 1)

private theorem eq_finiteRankKernel_of_finite_support {X 𝕜 : Type*} [RCLike 𝕜]
    {s : Finset X} {r : ℕ} (e : Fin r ≃ ↥s) (K : X → X → 𝕜)
    (hK : ∀ x y, x ∉ s ∨ y ∉ s → K x y = 0) :
    K = finiteRankKernel (fun j x => K x (e j).val) (fun j => singletonIndicator (e j).val) := by
  classical
  funext x y
  unfold finiteRankKernel
  by_cases hy : y ∈ s
  · let j := e.symm ⟨y, hy⟩
    have hj : e j = ⟨y, hy⟩ := e.apply_symm_apply _
    rw [Finset.sum_eq_single j]
    · have hval : (e j).val = y := congrArg Subtype.val hj
      simp only [singletonIndicator, hval, Set.indicator_of_mem, Set.mem_singleton_iff, mul_one]
    · intro i _ hij
      have hiy : y ∉ ({(e i).val} : Set X) := by
        intro h
        have hval : y = (e i).val := Set.mem_singleton_iff.mp h
        exact hij (e.injective (Subtype.ext (hval.symm.trans (congrArg Subtype.val hj).symm)))
      simp only [singletonIndicator, Set.indicator_of_notMem hiy, mul_zero]
    · exact fun h => (h (Finset.mem_univ j)).elim
  · rw [hK x y (Or.inr hy)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : y ∉ ({(e j).val} : Set X) := by
      intro h
      exact hy ((Set.mem_singleton_iff.mp h).symm ▸ (e j).property)
    simp only [singletonIndicator, Set.indicator_of_notMem hj, mul_zero]

private theorem singletonIndicator_mul_count {X 𝕜 : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [RCLike 𝕜] (a : X) (f : X → 𝕜) :
    Integrable (fun x => singletonIndicator a x * f x) Measure.count ∧
      (∫ x, singletonIndicator a x * f x ∂Measure.count) = f a := by
  have h : (fun x => singletonIndicator a x * f x) =
      Set.indicator {a} (fun _ => f a) := by
    funext x
    by_cases hx : x ∈ ({a} : Set X)
    · rw [Set.mem_singleton_iff.mp hx]
      simp only [singletonIndicator, Set.indicator_of_mem (Set.mem_singleton a), one_mul]
    · simp only [singletonIndicator, Set.indicator_of_notMem hx, zero_mul]
  rw [h]
  refine ⟨(integrable_indicator_iff (measurableSet_singleton a)).2
    (integrableOn_const (by rw [Measure.count_singleton]; exact ENNReal.one_ne_top)), ?_⟩
  rw [integral_indicator (measurableSet_singleton a), setIntegral_const, count_real_singleton,
    one_smul]

/-- A kernel supported on a finite square is admissible for counting measure. -/
theorem isAdmissible_of_finite_support {X 𝕜 : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] [RCLike 𝕜]
    (s : Finset X) (K : X → X → 𝕜)
    (hK : ∀ x y, x ∉ s ∨ y ∉ s → K x y = 0) :
    IsAdmissible (Measure.count : Measure X) K := by
  let e := (Fintype.equivFin ↥s).symm
  have hrank := eq_finiteRankKernel_of_finite_support e K hK
  rw [hrank]
  exact isAdmissible_finiteRankKernel _ _
    (fun i j => (singletonIndicator_mul_count (e i).val (fun x => K x (e j).val)).1)

/-- For counting measure, the Fredholm determinant of a finitely supported
kernel is the determinant of the identity minus its support matrix. -/
theorem detOneSub_count_eq_det_of_finite_support {X 𝕜 : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [RCLike 𝕜]
    (s : Finset X) (K : X → X → 𝕜)
    (hK : ∀ x y, x ∉ s ∨ y ∉ s → K x y = 0) :
    detOneSub (⟨K, isAdmissible_of_finite_support s K hK⟩ :
      Kernel 𝕜 (Measure.count : Measure X)) =
      (1 - (Matrix.of fun i j : ↥s => K i.val j.val) : Matrix ↥s ↥s 𝕜).det := by
  let e := (Fintype.equivFin ↥s).symm
  let f (j : Fin (Fintype.card ↥s)) (x : X) := K x (e j).val
  let g (i : Fin (Fintype.card ↥s)) := singletonIndicator (𝕜 := 𝕜) (e i).val
  have hfg (i j) := singletonIndicator_mul_count (e i).val (f j)
  have hInt : ∀ i j, Integrable (fun x => g i x * f j x) Measure.count :=
    fun i j => (hfg i j).1
  have hKernel :
      (⟨K, isAdmissible_of_finite_support s K hK⟩ : Kernel 𝕜 (Measure.count : Measure X)) =
        ⟨finiteRankKernel f g, isAdmissible_finiteRankKernel f g hInt⟩ :=
    Subtype.ext (eq_finiteRankKernel_of_finite_support e K hK)
  let A : Matrix ↥s ↥s 𝕜 := 1 - Matrix.of (fun i j : ↥s => K i.val j.val)
  have hMatrix :
      (1 - (Matrix.of fun i j => ∫ x, g i x * f j x ∂Measure.count) :
        Matrix (Fin (Fintype.card ↥s)) (Fin (Fintype.card ↥s)) 𝕜) = A.submatrix e e := by
    ext i j
    simp only [A, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      e.injective.eq_iff]
    rw [(hfg i j).2]
  rw [hKernel, detOneSub_finiteRankKernel f g hInt, hMatrix, Matrix.det_submatrix_equiv_self]

end KPZDirectedLandscape.Fredholm
