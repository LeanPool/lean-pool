/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringOneSlotWick
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Vanishing Remainders -/

public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

/-- Integration of the native centered bridge occurrence polynomial;
the four centered terms retain their literal composed labels. -/
theorem actual_spring_centered_pair_occurrence
    {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I} {C : Matrix I I ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P) (u v : I) (l : List I) :
    let f (w : Ω) := (X w u ^ 2-C u u) * (X w v ^ 2-C v v)*
      C173.Call29.occurrenceProduct (fun j => X w j) l
    let M (s : List I) := C173.gaussianOccurrenceMoment 0 C s
    Integrable f P ∧ (∫ w, f w ∂P) =
      M (u::u::v::v::l)-C u u * M (v::v::l)-C v v * M (u::u::l) + C u u * C v v * M l := by
  let F (s : List I) (w : Ω) := C173.Call29.occurrenceProduct (fun j => X w j) s
  let f (w : Ω) := (X w u ^ 2-C u u) * (X w v ^ 2-C v v) * F l w
  let f₀ := F (u::u::v::v::l)
  let f₁ (w : Ω) := C u u * F (v::v::l) w
  let f₂ (w : Ω) := C v v * F (u::u::l) w
  let f₃ (w : Ω) := (C u u * C v v) * F l w
  have h (w : Ω) : f w = (f₀-f₁-f₂ + f₃) w := by
    simp only [f, f₀, f₁, f₂, f₃, F, C173.Call29.occurrenceProduct, Pi.add_apply, Pi.sub_apply]
    ring
  have hM (s : List I) := actual_spring_gaussian_occurrence hC hX s
  have i₀ : Integrable f₀ P := (hM _).1
  have i₁ : Integrable f₁ P := (hM _).1.const_mul _
  have i₂ : Integrable f₂ P := (hM _).1.const_mul _
  have i₃ : Integrable f₃ P := (hM _).1.const_mul _
  have i : Integrable (f₀-f₁-f₂ + f₃) P := ((i₀.sub i₁).sub i₂).add i₃
  refine ⟨i.congr (Filter.Eventually.of_forall fun w => (h w).symm), ?_⟩
  have A : (∫ w, (f₀-f₁-f₂ + f₃) w ∂P) = (∫ w, (f₀-f₁-f₂) w ∂P)+∫ w, f₃ w ∂P :=
    integral_add ((i₀.sub i₁).sub i₂) i₃
  have B : (∫ w, (f₀-f₁-f₂) w ∂P) = (∫ w, (f₀-f₁) w ∂P)-∫ w, f₂ w ∂P :=
    integral_sub (i₀.sub i₁) i₂
  have D : (∫ w, (f₀-f₁) w ∂P) = (∫ w, f₀ w ∂P)-∫ w, f₁ w ∂P :=
    integral_sub i₀ i₁
  change (∫ w, f w ∂P) = _
  simp_rw [h]
  rw [A, B, D]
  simp only [f₀, f₁, f₂, f₃, integral_const_mul, F]
  rw [(hM (u::u::v::v::l)).2, (hM (v::v::l)).2, (hM (u::u::l)).2, (hM l).2]

/-- Two single-bright occurrences cannot absorb both centered bridge
squares. This is the genuine mixed (1,1) retained remainder; one-slot
powers are handled separately, no assumption on cross-time brightness
covariance is needed. -/
theorem actual_spring_linear_pair_zero
    {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I} {C : Matrix I I ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P) (u v s t : I)
    (huv : C u v = 0) (_hvu : C v u = 0) :
    (∫ w, (X w u ^ 2-C u u) * (X w v ^ 2-C v v) * (X w s * X w t) ∂P) = 0 := by
  have h := (actual_spring_centered_pair_occurrence hC hX u v [s, t]).2
  simp only [C173.Call29.occurrenceProduct, mul_one] at h
  rw [h]
  simp only [C173.gaussian_occurrence_moment_eq_wick 0 hC, List.length_cons, List.length_nil,
    Nat.reduceAdd, C173.Call17.wickFuel, C173.Call17.chooseOne, List.map_nil, List.map_cons,
    List.sum_nil, List.sum_cons, PiLp.zero_apply, huv, zero_mul, zero_add, add_zero, mul_one]
  ring

end C173.SpringBridge
