/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Density of smooth tests in the zero-trace space

Every element of `zeroTraceSubspace D p` is a norm limit of graph classes of smooth tests
compactly supported in `D` (`PLaplace.exists_tendsto_smoothTest`). The set of graph classes of
such tests is closed under zero, sums and scalar multiples (`PLaplace.F2_span_testClasses_subset`),
so the span in the frozen definition adds nothing, and a sequence in the set converging to the
given element is extracted with `mem_closure_iff_seq_limit`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

section F2Helpers

/-- The graph classes of smooth tests compactly supported in `D`: the generating set of the
frozen `zeroTraceSubspace D p`. -/
def F2_testClasses {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)] :
    Set (SobolevSpace D p) :=
  {w : SobolevSpace D p | ∃ φ : (Fin n → ℝ) → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
    w.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ ∧
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)}

theorem F2_zero_mem {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)] :
    (0 : SobolevSpace D p) ∈ F2_testClasses D p := by
  refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
  · have h : (0 : SobolevSpace D p).value = 0 := rfl
    rw [h]
    exact Lp.coeFn_zero _ _ _
  · have h : (0 : SobolevSpace D p).grad = 0 := rfl
    rw [h]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (D : Set (Fin n → ℝ)))] with x hx
    rw [hx]
    funext i
    simp

theorem F2_add_mem {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    {a b : SobolevSpace D p} (ha : a ∈ F2_testClasses D p) (hb : b ∈ F2_testClasses D p) :
    a + b ∈ F2_testClasses D p := by
  obtain ⟨φ, hφ, hφc, hφs, hφv, hφg⟩ := ha
  obtain ⟨ψ, hψ, hψc, hψs, hψv, hψg⟩ := hb
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  refine ⟨φ + ψ, hφ.add hψ, hφc.add hψc,
    (tsupport_add φ ψ).trans (Set.union_subset hφs hψs), ?_, ?_⟩
  · have h : (a + b).value = a.value + b.value := rfl
    rw [h]
    filter_upwards [Lp.coeFn_add a.value b.value, hφv, hψv] with x h1 h2 h3
    rw [h1, Pi.add_apply, Pi.add_apply, h2, h3]
  · have h : (a + b).grad = a.grad + b.grad := rfl
    rw [h]
    filter_upwards [Lp.coeFn_add a.grad b.grad, hφg, hψg] with x h1 h2 h3
    have hd : fderiv ℝ (φ + ψ) x = fderiv ℝ φ x + fderiv ℝ ψ x :=
      ((hφd x).hasFDerivAt.add (hψd x).hasFDerivAt).fderiv
    rw [h1, Pi.add_apply, WithLp.ofLp_add, h2, h3, hd]
    funext i
    simp

theorem F2_smul_mem {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (c : ℝ) {a : SobolevSpace D p} (ha : a ∈ F2_testClasses D p) :
    c • a ∈ F2_testClasses D p := by
  obtain ⟨φ, hφ, hφc, hφs, hφv, hφg⟩ := ha
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  refine ⟨c • φ, hφ.const_smul c, hφc.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) φ).trans hφs, ?_, ?_⟩
  · have h : (c • a).value = c • a.value := rfl
    rw [h]
    filter_upwards [Lp.coeFn_smul c a.value, hφv] with x h1 h2
    rw [h1, Pi.smul_apply, Pi.smul_apply, h2]
  · have h : (c • a).grad = c • a.grad := rfl
    rw [h]
    filter_upwards [Lp.coeFn_smul c a.grad, hφg] with x h1 h2
    have hd : fderiv ℝ (c • φ) x = c • fderiv ℝ φ x :=
      ((hφd x).hasFDerivAt.const_smul c).fderiv
    rw [h1, Pi.smul_apply, WithLp.ofLp_smul, h2, hd]
    funext i
    simp

/-- The span of the test classes adds nothing: the set is already a linear subspace. -/
theorem F2_span_testClasses_subset {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] :
    (Submodule.span ℝ (F2_testClasses D p) : Set (SobolevSpace D p)) ⊆ F2_testClasses D p := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact F2_zero_mem D p
  | add y z _ _ hy hz => exact F2_add_mem D p hy hz
  | smul c y _ hy => exact F2_smul_mem D p c hy

theorem F2_mem_closure_testClasses {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (w : zeroTraceSubspace D p) :
    (w : SobolevSpace D p) ∈ closure (F2_testClasses D p) := by
  have hw : (w : SobolevSpace D p) ∈
      ((Submodule.span ℝ (F2_testClasses D p)).topologicalClosure : Set (SobolevSpace D p)) :=
    w.2
  rw [Submodule.topologicalClosure_coe] at hw
  exact closure_mono (F2_span_testClasses_subset D p) hw

theorem F2_testClasses_subset_zeroTraceSubspace {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] :
    F2_testClasses D p ⊆ (zeroTraceSubspace D p : Set (SobolevSpace D p)) := fun _ hx =>
  Submodule.le_topologicalClosure _ (Submodule.subset_span hx)

end F2Helpers

/-- Every element of `W^{1,p}_0(D)`, `D` open, is a norm limit of graph classes of smooth tests
compactly supported in `D`. -/
theorem exists_tendsto_smoothTest {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (w : zeroTraceSubspace D p) :
    ∃ (φ : ℕ → (Fin n → ℝ) → ℝ) (z : ℕ → zeroTraceSubspace D p),
      (∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ (D : Set (Fin n → ℝ)) ∧
        (z j : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ j ∧
        (fun x => WithLp.ofLp ((z j : SobolevSpace D p).grad x))
          =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
            (fun x i => fderiv ℝ (φ j) x (Pi.single i 1))) ∧
      Tendsto z atTop (𝓝 w) := by
  obtain ⟨x, hxS, hxw⟩ := mem_closure_iff_seq_limit.1 (F2_mem_closure_testClasses D p w)
  choose φ hφ using hxS
  refine ⟨φ, fun j => ⟨x j, F2_testClasses_subset_zeroTraceSubspace D p ⟨φ j, hφ j⟩⟩,
    fun j => hφ j, ?_⟩
  exact tendsto_subtype_rng.2 hxw

end PLaplace

end
