/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.CrudeBoundDefs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Continuity and norm formulas for the product Bessel function, kernel and amplitudes. H∩K
read as congruence subgroup fixing the mark; class sums as finite sums. -/

@[expose] public section

namespace GRH

namespace Filling

open Matrix

section

variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {side : Side} {γ}

@[fun_prop] lemma continuous_besselFn i : Continuous (S.besselFn (σ := side) · i) := by fun_prop
  [besselFn]

@[fun_prop] lemma continuous_besselKernel :
  Continuous (S.besselKernel (σ := side) γ) := by fun_prop [besselKernel]

lemma enorm_besselKernel y : ‖S.besselKernel (σ := side) γ y‖ₑ =
  (∏ v, ‖(S.besselSys v).W side (y v)‖ₑ) *
    ∏ v, ‖(S.besselSys v).W side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ := by
  simp only [eNorm_eq_nnNorm]
  norm_cast
  rw [← sq_eq_sq₀ zero_le zero_le]
  simp [EuclideanSpace.nnNorm_eq, besselKernel, besselFn, mul_pow, ← Finset.prod_pow,
    Fintype.sum_prod_type, Fintype.prod_sum, Fintype.sum_mul_sum]

lemma enorm_amplitude_le c c' : ‖S.amplitude (σ := side) c c' γ‖ₑ ≤ S.amplitudeAbs (σ := side) c
  c' γ := by grw [amplitude,
  MeasureTheory.eNorm_integral_le_lintegral_eNorm, enorm_toReal_smul_le, amplitudeAbs]

end

attribute [local simp] IsIntMatrix Matrix.diagonal Matrix.mul_apply middleBaseChange ite_mem

variable {E} [Field E] [CMType E] {𝔰} (S :
  Filling E 𝔰) {k}

lemma isIntMatrix_middleBaseChange_mul {m} {l : Matrix _ m _} : (IsIntMatrix (Ô E) (scaleAt
  S.piBar⁻¹.val 𝔰.k₀ * l) → IsIntMatrix (Ô E) (middleBaseChange 𝔰 S.piBar * l)) ∧ (IsIntMatrix (Ô E)
  (middleBaseChange 𝔰 S.piBar * l) ↔ IsIntMatrix (Ô E) l ∧ ∀ j, l 𝔰.k₀ j ∈ Ô E ∙ ↑S.piBar) := by
  simp [← mem_span_unit_iff, -mem_span_singleton_iff_exists_mul]
  grind [mul_mem, piBar_mem, star_mem_Ô, mem_span_singleton_iff_exists_mul (O := Ô E)]

private lemma inclHFin_sub_one_eq : (S.inclHFin k).val.val - 1 =
    fromBlocks 0 0 0 (fromBlocks (fromCols
      (middleBaseChange 𝔰 S.piBar * ((k.val.val - 1) * scaleAt (star S.piBar⁻¹.val) 𝔰.k₀)) 0) 0 0
      0) := by
  let B := S.latBasis
  have block : (toBesselH 𝔰 (S.N : 𝔸f E) k).val.val - 1 =
      fromBlocks 0 0 0 (fromBlocks (fromBlocks (k.val.val - 1) 0 0 0) 0 0 0) := by
    simp [toBesselH, ← Matrix.ext_iff, Matrix.one_apply]
  have conjugation : (S.inclHFin k).val.val - 1 =
      (B⁻¹).val * ((toBesselH 𝔰 (S.N : 𝔸f E) k).val.val - 1) * B.val := by
    simp [inclHFin, toLatBasis, B, mul_sub, sub_mul]
  rw [conjugation, block]
  have zeroColumn (A : Matrix 𝔰.κ 𝔰.κ (𝔸f E)) (C : Matrix Unit 𝔰.κ (𝔸f E)) :
      (fromRows A C).fromCols (0 : Matrix (𝔰.κ ⊕ Unit) Unit (𝔸f E)) =
        fromBlocks A 0 C 0 := by
    ext (i | i) (j | j) <;> simp
  simp [B, besselLatticeBasis, fromBlocks_multiply, Matrix.mul_assoc, zeroColumn]

lemma forall_inclHFin_sub_one_iff (P : _ → _) : P 0 →
    ((∀ a b, P (((S.inclHFin k).val.val - 1) a b)) ↔
  ∀ a b, P ((middleBaseChange 𝔰 S.piBar * ((k.val.val - 1) * scaleAt (star S.piBar⁻¹.val) 𝔰.k₀) :) a
  b)) := by
  intro zero
  rw [inclHFin_sub_one_eq]
  simp [zero]

attribute [-simp] Matrix.sub_apply in
/-- Let the finite idele p be a unit at w or wBar for each w, and k integral unitary with row o
congruent to that of 1 modulo pÔ. Then k − 1, with row o divided by p and column o by pBar, is
integral. -/
lemma isIntMatrix_scaleAt_sub_one {κ} [Fintype κ] (p : (𝔸f E)ˣ) o (hp : ∀ w, Valued.v (p.val w) =
    1 ∨
  Valued.v (p.val (star w)) = 1) {k : Gf E κ} (h : k.val ∈ congruenceGL (Ô E ∙ ↑p) fun () ↦ o) :
  IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * ((k.val.val - 1) * scaleAt (star p⁻¹.val) o)) := by
  let M := k.val.val - 1
  have integral : IsIntMatrix (Ô E) M := h.1.isIntMatrix.sub .one
  have row (j : κ) : p⁻¹.val * M o j ∈ Ô E := mem_span_unit_iff.1 (h.2 () j)
  have col (i : κ) : M i o * star p⁻¹.val ∈ Ô E := by
    have inverseEntry : p⁻¹.val * Mᴴ o i ∈ Ô E := by
      dsimp only [M]
      rw [conjTranspose_sub, conjTranspose_one, ← U.inv_val_eq_conjTranspose]
      exact mem_span_unit_iff.1 ((inv_mem h).2 () i)
    simpa [star_mul, ← Matrix.conjTranspose_apply] using star_mem_Ô inverseEntry
  have corner : p⁻¹.val * (M o o * star p⁻¹.val) ∈ Ô E := mem_Ô.2 fun w ↦ by
    obtain unit | unit := hp w
    · simpa [v_inv, unit] using mem_Ô.1 (col o) w
    · simpa [v_inv, unit] using mem_Ô.1 (row o) w
  intro i j
  by_cases hi : i = o <;> by_cases hj : j = o <;>
    simp [hi, hj, M, corner, row, col, integral i j]

lemma inclHFin_mem_latStabilizer : S.inclHFin k ∈ S.latStabilizer ↔ ↑k ∈ congruenceGL
  (Ô E ∙ ↑S.piBar) fun () ↦ 𝔰.k₀ := .trans ⟨(·.isIntMatrix.sub .one), by simp_all [latStabilizer,
  ← unitaryLevel_one, S.isUnimodular_latMiddle.splitGram.mem_unitaryLevel, -IsIntMatrix]⟩
  ((S.forall_inclHFin_sub_one_iff _ (by simp)).trans ⟨fun h ↦
  (S.isIntMatrix_middleBaseChange_mul.2.1 (by
    simpa +contextual [Matrix.mul_assoc, ← star_mul, -Matrix.diagonal, -IsIntMatrix] using
      IsIntMatrix.mul h (N := scaleAt (star S.piBar.val) 𝔰.k₀) (by
      simp [piBar_mem, star_mem_Ô]))).imp
  (mem_Kf.2 <| by simpa using ·.add .one) (by simp),
  S.isIntMatrix_middleBaseChange_mul.1 ∘ isIntMatrix_scaleAt_sub_one _ _ (by grind [N_split])⟩)

lemma reduction_inclHFin_eq_one_iff h i w : S.reduction ⟨_, h⟩ i w = 1 ↔
  Kf.reduceAt w ⟨k, (S.inclHFin_mem_latStabilizer.1 h).1⟩ = 1 := by
  repeat erw [intGL.map_eq_one]
  simp_rw [reduceAt_eq_zero]
  erw [S.forall_inclHFin_sub_one_iff fun x ↦ Valued.v (x w) < 1] <;> simp [S.chosenPlaces_q i,
    (N_split ..).resolve_right, v_inv, apply_ite, ite_apply, -Matrix.one_apply]; tauto

lemma classSum_eq_sum f : classSum stdRatPoints S.columnLevel f = (∑ c : S.Classes,
  f c.out : ℝ) := by simp [classSum, aut_columnLevel, ← finsum_eq_sum_of_fintype]; rfl

lemma card_resField_eq_levelPrime i (w : S.chosenPlaces i) : .card (ResField w.val) =
  S.levelPrime i := by grind [card_ResField, chosenPlaces_q]

end Filling

end GRH
