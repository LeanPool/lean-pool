/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringCenteredGaussianSeat
public import LeanPool.C173.C173NativeSpringWickPolynomial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Measured Wick -/

public section
noncomputable section
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace C173.SpringBridge

instance : Fintype SpringWickLabel :=
  ⟨{.u, .v, .s, .t}, by intro x; cases x <;> simp⟩

/-- Actual original Gaussian samples give the exact repeated-coordinate
occurrence integral and its finite Wick readback, not an abstract
moment functional substituted for the observed measure. -/
theorem actual_spring_gaussian_occurrence
    {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I} {C : Matrix I I ℝ} (_hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P) (l : List I) :
    Integrable (fun w => C173.Call29.occurrenceProduct (fun i => X w i) l) P ∧
    (∫ w, C173.Call29.occurrenceProduct (fun i => X w i) l ∂P) =
      C173.gaussianOccurrenceMoment 0 C l := by
  let f (x : EuclideanSpace ℝ I) := C173.Call29.occurrenceProduct (fun i => x i) l
  have hi : Integrable f (multivariateGaussian 0 C) :=
    C173.gaussian_occurrence_integrable _ l
  exact ⟨hX.integrable_comp hi, hX.integral_comp hi.aestronglyMeasurable⟩

private theorem chooseOne_fst_mem {I : Type} (l : List I) (p : I × List I)
    (hp : p ∈ C173.Call17.chooseOne l) : p.1 ∈ l := by
  induction l generalizing p with
  | nil => simp [C173.Call17.chooseOne] at hp
  | cons i l ih =>
      simp only [C173.Call17.chooseOne, List.mem_cons, List.mem_map] at hp
      rcases hp with hp | ⟨q, hq, rfl⟩
      · rw [hp]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih q hq)

/-- Centering the square of one probe kills any whole finite cylinder
with zero cross-covariance into that probe, irrespective of its degree.
Used for the regular one-slot and endpoint-bulk terms. -/
theorem actual_spring_absent_probe_centered_square
    {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I} {C : Matrix I I ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P) (u : I) (l : List I)
    (hZ : ∀ j ∈ l, C u j = 0) :
    (∫ w, (X w u ^ 2-C u u) * C173.Call29.occurrenceProduct (fun i => X w i) l ∂P) = 0 := by
  let f (w : Ω) := C173.Call29.occurrenceProduct (fun i => X w i) l
  have m₀ := actual_spring_gaussian_occurrence hC hX l
  have m₂ := actual_spring_gaussian_occurrence hC hX (u::u::l)
  have m₂' : Integrable (fun w => X w u ^ 2 * f w) P ∧
      (∫ w, X w u ^ 2 * f w ∂P) = C173.gaussianOccurrenceMoment 0 C (u::u::l) := by
    simpa only [C173.Call29.occurrenceProduct, pow_two, mul_assoc, f] using m₂
  have hpair : C173.gaussianOccurrenceMoment 0 C (u::u::l) =
      C u u * C173.gaussianOccurrenceMoment 0 C l := by
    rw [C173.gaussian_occurrence_moment_recurrence 0 hC u (u::l)]
    simp only [PiLp.zero_apply, zero_mul, zero_add, C173.Call17.chooseOne, List.map_cons,
      List.sum_cons, List.map_map, add_eq_left]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    change C u p.1 * C173.gaussianOccurrenceMoment 0 C (u :: p.2) = 0
    rw [hZ p.1 (chooseOne_fst_mem l p hp), zero_mul]
  simp_rw [sub_mul]
  rw [integral_sub m₂'.1 (m₀.1.const_mul _), integral_const_mul, m₂'.2, m₀.2, hpair, sub_self]

/-- Exact measured C173 two-bridge contraction on the native centered
Gaussian quadruple. Covariance hypotheses are retained as its genuine
matrix, and disjointness enters exactly once to delete the crossed Wick
allocation, not any physical surviving term. -/
theorem actual_spring_two_bridge_square_pair
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ SpringWickLabel}
    (nu nv ss st tt us ut vs vt : ℝ)
    (hC : (Matrix.of (springPairCovariance nu nv ss st tt us ut vs vt)).PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0
      (Matrix.of (springPairCovariance nu nv ss st tt us ut vs vt))) P)
    (hS : us * vs = 0) :
    (∫ w, (X w .u ^ 2-nu) * (X w .v ^ 2-nv) * X w .s ^ 2 * X w .t ^ 2 ∂P) =
      4 * (us ^ 2 * vt ^ 2 + ut ^ 2 * vs ^ 2) := by
  let C := springPairCovariance nu nv ss st tt us ut vs vt
  let f (l : List SpringWickLabel) (w : Ω) := C173.Call29.occurrenceProduct (fun i => X w i) l
  have m (l) : Integrable (f l) P ∧ (∫ w, f l w ∂P) = springWick C l := by
    obtain ⟨hi, he⟩ := actual_spring_gaussian_occurrence hC hX l
    refine ⟨hi, he.trans ?_⟩
    rw [C173.gaussian_occurrence_moment_eq_wick _ hC]
    rfl
  let l₀ : List SpringWickLabel := [.u, .u, .v, .v, .s, .s, .t, .t]
  let l₁ : List SpringWickLabel := [.v, .v, .s, .s, .t, .t]
  let l₂ : List SpringWickLabel := [.u, .u, .s, .s, .t, .t]
  let l₃ : List SpringWickLabel := [.s, .s, .t, .t]
  have hEq (w : Ω) : (X w .u ^ 2-nu) * (X w .v ^ 2-nv) * X w .s ^ 2 * X w .t ^ 2 =
      f l₀ w-nu * f l₁ w-nv * f l₂ w + nu * nv * f l₃ w := by
    simp only [f, l₀, l₁, l₂, l₃, C173.Call29.occurrenceProduct, mul_one]
    ring
  simp_rw [hEq]
  let f₁ (w : Ω) := nu * f l₁ w
  let f₂ (w : Ω) := nv * f l₂ w
  let f₃ (w : Ω) := nu * nv * f l₃ w
  let f₀ := f l₀
  change (∫ w, (f₀-f₁-f₂ + f₃) w ∂P) = _
  have i₀ : Integrable f₀ P := (m l₀).1
  have i₁ : Integrable f₁ P := (m l₁).1.const_mul nu
  have i₂ : Integrable f₂ P := (m l₂).1.const_mul nv
  have i₃ : Integrable f₃ P := (m l₃).1.const_mul (nu * nv)
  have eA : (∫ w, (f₀-f₁-f₂ + f₃) w ∂P) =
      (∫ w, (f₀-f₁-f₂) w ∂P)+∫ w, f₃ w ∂P :=
    integral_add ((i₀.sub i₁).sub i₂) i₃
  have eB : (∫ w, (f₀-f₁-f₂) w ∂P) =
      (∫ w, (f₀-f₁) w ∂P)-∫ w, f₂ w ∂P :=
    integral_sub (i₀.sub i₁) i₂
  have eC : (∫ w, (f₀-f₁) w ∂P) = (∫ w, f₀ w ∂P)-∫ w, f₁ w ∂P :=
    integral_sub i₀ i₁
  rw [eA, eB, eC]
  simp_rw [f₀, f₁, f₂, f₃, integral_const_mul, (m _).2]
  exact spring_centered_bridge_wick_disjoint_pair nu nv ss st tt us ut vs vt hS

end C173.SpringBridge
