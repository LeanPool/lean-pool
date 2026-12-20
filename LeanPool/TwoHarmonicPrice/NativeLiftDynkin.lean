/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import LeanPool.TwoHarmonicPrice.NativeDynkinProducts
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Actual divergence-form operator in a lift, and the two polynomial readings. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

variable {d : ℕ}

/-- Computes the divergence of the density-weighted mobility divided by density. -/
def beta (ρ : State d → ℝ) (M : State d → Mat d) (x : State d) (j : Fin d) :=
  (ρ x)⁻¹ * ∑ i, partialAt i (fun y => ρ y * M y i j) x

/-- The twice continuously differentiable test functions with uniformly bounded Hessian
entries. -/
def Test (f : State d → ℝ) :=
  ContDiff ℝ 2 f ∧ ∃ K : ℝ, ∀ i j x, ‖partialAt i (partialAt j f) x‖ ≤ K

/-- The Dynkin formulation for the original lift, with bounded-Hessian tests.
No Brownian path, bracket, noise or stochastic integral occurs in this predicate. -/
def LiftDynkin (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : Field Ω (Fin d)) (ρ : State d → ℝ)
    (M : State d → Mat d) (v : State d → State d) (s : NativeCurrentSign) :=
  ∀ f,
    Test f →
      Martingale
        (fun t ω => f (X t ω) - ∫ u in (0 : ℝ)..(t : ℝ), generator ρ M v s f (X u.toNNReal ω))
        F P

theorem partial_linear (j k : Fin d) :
    partialAt j (fun x : State d => x k) = fun _ => if k = j then (1 : ℝ) else 0 := by
  funext x
  rw [partialAt, (hasFDerivAt_apply (𝕜 := ℝ) k x).fderiv]
  simp [Pi.single_apply]

theorem partial_prod (i : Fin d) {f g : State d → ℝ} {x : State d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialAt i (fun y => f y * g y) x = partialAt i f x * g x + f x * partialAt i g x := by
  unfold partialAt
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm, add_comm]

theorem partial_quad (j k l : Fin d) :
    partialAt j (fun x : State d => x k * x l) = fun x =>
      (if k = j then (1 : ℝ) else 0) * x l + x k * (if l = j then 1 else 0) := by
  funext x
  rw [partial_prod j (hasFDerivAt_apply k x).differentiableAt
      (hasFDerivAt_apply l x).differentiableAt,
    partial_linear, partial_linear]

theorem second_quad (i j k l : Fin d) (x : State d) :
    partialAt i (partialAt j (fun x : State d => x k * x l)) x =
      (if k = j then (1 : ℝ) else 0) * (if l = i then 1 else 0) +
        (if k = i then (1 : ℝ) else 0) * (if l = j then 1 else 0) := by
  rw [partial_quad]
  let a := if k = j then (1 : ℝ) else 0
  let b := if l = j then (1 : ℝ) else 0
  have ha := (hasFDerivAt_apply (𝕜 := ℝ) l x).const_mul a
  have hb := (hasFDerivAt_apply (𝕜 := ℝ) k x).mul_const b
  rw [partialAt,
    show fderiv ℝ (fun y : State d => a * y l + y k * b) x = _ from (ha.add hb).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Pi.single_apply, a, b]
  ring

theorem test_linear (k : Fin d) : Test (fun x : State d => x k) := by
  refine ⟨by fun_prop, 0, fun i j x => ?_⟩
  rw [partial_linear]
  simp [partialAt]

theorem test_quad (k l : Fin d) : Test (fun x : State d => x k * x l) := by
  refine ⟨by fun_prop, 2, fun i j x => ?_⟩
  rw [second_quad]
  split_ifs <;> norm_num

variable {ρ : State d → ℝ} {M : State d → Mat d} (v : State d → State d)
  (s : NativeCurrentSign)

theorem gen_expand (hp : ∀ x, 0 < ρ x) (rc : ContDiff ℝ 2 ρ)
    (mc : ∀ i j, ContDiff ℝ 2 fun x => M x i j) {f : State d → ℝ} (hf : ContDiff ℝ 2 f)
    (x : State d) :
    generator ρ M v s f x =
      (∑ j, nativeLiftSignedDrift s (beta ρ M) v x j * partialAt j f x) +
        ∑ j, ∑ i, M x i j * partialAt i (partialAt j f) x := by
  unfold generator
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have df : ContDiff ℝ 1 (partialAt j f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have e (i : Fin d) :
    partialAt i (fun y => (ρ y * M y i j) * partialAt j f y) x =
      partialAt i (fun y => ρ y * M y i j) x * partialAt j f x +
        ρ x * (M x i j * partialAt i (partialAt j f) x) := by
    rw [partial_prod i (((rc.mul (mc i j)).differentiable (by norm_num)) x)
        (df.differentiable one_ne_zero x),
      mul_assoc (ρ x)]
  simp only [e, sum_add_distrib, ← sum_mul, ← Finset.mul_sum, nativeLiftSignedDrift, beta]
  field_simp [(hp x).ne']
  ring

theorem gen_linear (hp : ∀ x, 0 < ρ x) (rc : ContDiff ℝ 2 ρ)
    (mc : ∀ i j, ContDiff ℝ 2 fun x => M x i j) (k : Fin d) (x : State d) :
    generator ρ M v s (fun y => y k) x = nativeLiftSignedDrift s (beta ρ M) v x k := by
  rw [gen_expand v s hp rc mc (test_linear k).1]
  simp only [partial_linear]
  simp [partialAt]

theorem gen_quad (hp : ∀ x, 0 < ρ x) (rc : ContDiff ℝ 2 ρ)
    (mc : ∀ i j, ContDiff ℝ 2 fun x => M x i j) (ms : ∀ x, (M x).PosDef) (k l : Fin d)
    (x : State d) :
    generator ρ M v s (fun y => y k * y l) x =
      nativeLiftSignedDrift s (beta ρ M) v x k * x l +
          nativeLiftSignedDrift s (beta ρ M) v x l * x k +
        2 * M x k l := by
  rw [gen_expand v s hp rc mc (test_quad k l).1]
  have symm : M x l k = M x k l := by
    simpa using congrArg (fun A => A k l) (ms x).isHermitian.eq
  simp only [second_quad]
  simp only [partial_quad]
  simp [mul_add, sum_add_distrib, ite_mul, mul_ite, symm]
  ring

end Bridge
end C201.AppendixB.Path
