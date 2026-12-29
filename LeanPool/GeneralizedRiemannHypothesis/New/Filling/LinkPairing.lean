/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.BoxPartition

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Bordered determinant bounds the discriminant of the lattice of lifts of a link.
Discriminant gain for congruent terms with differing links, via lattices of lifts. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Fin Module Equiv Fintype MatMul Matrix Pointwise Submodule Sum

namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {c c' j} {γ :
  S.G E} {τ : Type}

section

attribute [local simp] paddedLeading forall_fin_succ' init is_le IsHermUnit.conjTranspose_eq
  Matrix.map_add mulVec Matrix.mul_apply
  Units.smul_def abs_norm_eq_prod_norm_sq dotProduct leadingMinor mul_pow

private lemma HasLevel.abs_norm_padded_frameDet (h : S.HasLevel j γ) :
    let A := (paddedLeading j (S.frameProducts γ⁻¹)).updateRow 𝔰.top
      (S.frameProducts γ⁻¹ 𝔰.top)
    |(Algebra.norm ℚ A.det : ℝ)| = S.N ^ (2 * numInfPlaces E) * S.minorNorm j γ := by
  intro A
  have gram : S.frameProducts γ⁻¹ = (S.frameProducts γ)ᴴ := by
    simpa only [← Matrix.coe_units_inv, ← InvMemClass.coe_inv] using
      (Filling.frameGram_inv (T := S.ratMiddle E) (γ := γ))
  cases j using lastCases with
  | last =>
    simp [show A = S.frameProducts γ⁻¹ by simp [A, ← ext_iff], minorNorm, gram, field]
  | cast j =>
    choose w e using h.inv.exists_shared_frame_vector j.le_last
    erw [← cramer_transpose_apply, ← det_smul_inv_vecMul_eq_cramer_transpose _ _
      (by simpa [↓det_paddedLeading] using h.inv.2.1),
      Pi.smul_apply, congr($det_paddedLeading • $(frameProducts_mulVec_of_frameImage_eq e) _)]
    obtain ⟨⟩ := (congr(‖Φ · $(star_mul_last_eq_of_frameImage_eq
      e)‖)), congr(diag $h.inv.paddedLeading_mul_inv 𝔰.top)
    simp_all [tsub_eq_zero_of_le, ← sq, minorNorm, ← conjTranspose_submatrix, j.le_last.not_gt]
    ring

private lemma frame_inverse_entries :
    (∀ a b : Fin 𝔰.ϱ, γ⁻¹.val.val (eStar a) (.inl b) = star (γ.val.val (eStar b) (.inl a))) ∧
    (∀ a : Fin 𝔰.ϱ, -(↑S.N * γ⁻¹.val.val 𝔰.z (inl a)) = star (γ.val.val (eStar a) 𝔰.z)) ∧
    (∀ a : Fin 𝔰.ϱ, γ⁻¹.val.val (eStar a) 𝔰.z = -(↑S.N * star (γ.val.val 𝔰.z (inl a)))) ∧
    ↑S.N * γ⁻¹.val.val 𝔰.z 𝔰.z = ↑S.N * star (γ.val.val 𝔰.z 𝔰.z) := by
  have gram : S.frameProducts γ⁻¹ = (S.frameProducts γ)ᴴ := by
    simpa only [← Matrix.coe_units_inv, ← InvMemClass.coe_inv] using
      (Filling.frameGram_inv (T := S.ratMiddle E) (γ := γ))
  have reverse (a b : Fin 𝔰.ϱ) :
      γ⁻¹.val.val (eStar a) (.inl b) = star (γ.val.val (eStar b) (.inl a)) := by
    simpa [frameGram, splitGram, hyperbolicGram, middleGram, entrywise] using
      congrFun₂ gram a.castSucc b.castSucc
  have zRow (a : Fin 𝔰.ϱ) :
      -(↑S.N * γ⁻¹.val.val 𝔰.z (inl a)) = star (γ.val.val (eStar a) 𝔰.z) := by
    simpa [frameGram, splitGram, hyperbolicGram, middleGram, entrywise] using
      congrFun₂ gram 𝔰.top a.castSucc
  have zCol (a : Fin 𝔰.ϱ) :
      γ⁻¹.val.val (eStar a) 𝔰.z = -(↑S.N * star (γ.val.val 𝔰.z (inl a))) := by
    simpa [frameGram, splitGram, hyperbolicGram, middleGram, entrywise] using
      congrFun₂ gram a.castSucc 𝔰.top
  have zDiagonal :
      ↑S.N * γ⁻¹.val.val 𝔰.z 𝔰.z = ↑S.N * star (γ.val.val 𝔰.z 𝔰.z) := by
    simpa [frameGram, splitGram, hyperbolicGram, middleGram, entrywise] using
      congrFun₂ gram 𝔰.top 𝔰.top
  exact ⟨reverse, zRow, zCol, zDiagonal⟩

private lemma frame_inverse_entry (a b : 𝔰.BesselIndex) :
    (γ.val.val : Matrix _ _ E)⁻¹ a b = γ⁻¹.val.val a b :=
  congrFun₂ (Matrix.coe_units_inv γ.val).symm a b

private lemma frame_last_row (a : Fin 𝔰.ϱ) :
    γ.val.val (eStar a) 𝔰.z = -(star (γ⁻¹.val.val 𝔰.z (inl a)) * ↑S.N) := by
  simpa only [star_mul, star_neg, star_natCast, star_star] using
    (congrArg star ((frame_inverse_entries (S := S) (γ := γ)).2.1 a)).symm

private lemma frame_last_column (a : Fin 𝔰.ϱ) :
    star (γ⁻¹.val.val (eStar a) 𝔰.z) = -(↑S.N * γ.val.val 𝔰.z (inl a)) := by
  simpa only [star_mul', star_neg, star_natCast, star_star] using
    congrArg star ((frame_inverse_entries (S := S) (γ := γ)).2.2.1 a)

private lemma frame_last_diagonal : γ.val.val 𝔰.z 𝔰.z = star (γ⁻¹.val.val 𝔰.z 𝔰.z) := by
  apply mul_left_cancel₀ (a := (S.N : E)) (by exact_mod_cast S.N_prime.ne_zero)
  simpa only [star_mul', star_natCast, star_star] using
    (congrArg star (frame_inverse_entries (S := S) (γ := γ)).2.2.2).symm

private abbrev BorderSide (j : Fin (𝔰.ϱ + 1 + 1)) :=
  ({a : Fin 𝔰.ϱ // a.val < j.val} ⊕ {a : Fin 𝔰.ϱ // ¬a.val < j.val}) ⊕ Unit

private noncomputable def borderedGramReordered (S : Filling E 𝔰)
    (j : Fin (𝔰.ϱ + 1 + 1)) (γ : S.G E) :
    Matrix (BorderSide j ⊕ BorderSide j) (BorderSide j ⊕ BorderSide j) E :=
  let r := sumCompl (@val _ · < j)
  let m := isotropicFramePair γ
  let f := Sum.map r (r ∘ inl)
  let s := (Matrix.diagonal 1).submatrix id (inr ∘ inr ∘ r ∘ inr)
  let p := (framePair γ).submatrix id (Sum.map (fun () ↦ 𝔰.top) fun () ↦ 𝔰.top)
  let P := (m.submatrix id f).fromCols (s.fromCols p)
  let M := Pᴴ * S.ratGram * P + fromBlocks 0 0 0 ((S.N : E) • 1)
  let reorder := (sumAssoc ..).symm.trans (((sumAssoc ..).sumCongr (.refl _)).trans
    (sumSumSumComm ..))
  ((reindex reorder reorder M).submatrix (sumComm ..) id)

private noncomputable def borderedBlock (S : Filling E 𝔰)
    (j : Fin (𝔰.ϱ + 1 + 1)) (γ : S.G E) :
    Matrix (BorderSide j) (BorderSide j) E :=
  let r := sumCompl (@val _ · < j)
  let g := finSuccEquivLast.trans (r.symm.optionCongr.trans (optionEquivSumPUnit _))
  reindex g g ((paddedLeading j (S.frameProducts γ⁻¹)).updateRow 𝔰.top
    (S.frameProducts γ⁻¹ 𝔰.top))

private lemma borderedGram_left_before_before
    (a : {a : Fin 𝔰.ϱ // a.val < j.val}) (b : {a : Fin 𝔰.ϱ // a.val < j.val}) :
    borderedGramReordered S j γ (inl (inl (inl a))) (inl (inl (inl b))) =
      borderedBlock S j γ (inl (inl a)) (inl (inl b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ), reverse,
      ite_eq_left]

private lemma borderedGram_left_before_after
    (a : {a : Fin 𝔰.ϱ // a.val < j.val}) (b : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) :
    borderedGramReordered S j γ (inl (inl (inl a))) (inl (inl (inr b))) =
      borderedBlock S j γ (inl (inl a)) (inl (inr b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ), reverse,
      ite_eq_left]

private lemma borderedGram_left_before_last
    (a : {a : Fin 𝔰.ϱ // a.val < j.val}) (b : Unit) :
    borderedGramReordered S j γ (inl (inl (inl a))) (inl (inr b)) =
      borderedBlock S j γ (inl (inl a)) (inr b) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ),
      zCol, mul_comm (↑S.N : E),
      ite_eq_left]

private lemma borderedGram_left_after_before
    (a : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) (b : {a : Fin 𝔰.ϱ // a.val < j.val}) :
    borderedGramReordered S j γ (inl (inl (inr a))) (inl (inl (inl b))) =
      borderedBlock S j γ (inl (inr a)) (inl (inl b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ), reverse,
      ite_eq_left]
  simp +contextual (disch := omega); grind

private lemma borderedGram_left_after_after
    (a : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) (b : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) :
    borderedGramReordered S j γ (inl (inl (inr a))) (inl (inl (inr b))) =
      borderedBlock S j γ (inl (inr a)) (inl (inr b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ), reverse,
      ite_eq_left]
  simp +contextual (disch := omega); grind

private lemma borderedGram_left_after_last
    (a : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) (b : Unit) :
    borderedGramReordered S j γ (inl (inl (inr a))) (inl (inr b)) =
      borderedBlock S j γ (inl (inr a)) (inr b) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ),
      zCol, mul_comm (↑S.N : E)]
  simp +contextual (disch := omega)

private lemma borderedGram_left_last_before
    (a : Unit) (b : {a : Fin 𝔰.ϱ // a.val < j.val}) :
    borderedGramReordered S j γ (inl (inr a)) (inl (inl (inl b))) =
      borderedBlock S j γ (inr a) (inl (inl b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ),
      frame_last_row (S := S) (γ := γ), mul_comm (↑S.N : E), eq_comm]
  simp +contextual (disch := omega) [star_mul, star_neg, star_natCast,
      mul_comm (S.N : E)]

private lemma borderedGram_left_last_after
    (a : Unit) (b : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) :
    borderedGramReordered S j γ (inl (inr a)) (inl (inl (inr b))) =
      borderedBlock S j γ (inr a) (inl (inr b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ),
      frame_last_row (S := S) (γ := γ), mul_comm (↑S.N : E), eq_comm]
  simp +contextual (disch := omega) [star_mul, star_neg, star_natCast,
      mul_comm (S.N : E)]

private lemma borderedGram_left_last_last
    (a : Unit) (b : Unit) :
    borderedGramReordered S j γ (inl (inr a)) (inl (inr b)) =
      borderedBlock S j γ (inr a) (inr b) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ), star_star,
      zDiagonal, frame_last_diagonal (S := S) (γ := γ), eq_comm]
  simp +contextual (disch := omega) [frame_last_diagonal (S := S) (γ := γ),
      mul_comm (S.N : E)]

private lemma borderedGram_left (a b : BorderSide j) :
    borderedGramReordered S j γ (inl a) (inl b) = borderedBlock S j γ a b := by
  rcases a with (a | a) | a <;> rcases b with (b | b) | b
  · exact borderedGram_left_before_before a b
  · exact borderedGram_left_before_after a b
  · exact borderedGram_left_before_last a b
  · exact borderedGram_left_after_before a b
  · exact borderedGram_left_after_after a b
  · exact borderedGram_left_after_last a b
  · exact borderedGram_left_last_before a b
  · exact borderedGram_left_last_after a b
  · exact borderedGram_left_last_last a b

private lemma borderedGram_zero :
    ∀ a b : BorderSide j, borderedGramReordered S j γ (inr a) (inl b) = 0 := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  rintro ((a | a) | a) ((b | b) | b)
  all_goals
    simp +zetaDelta [borderedGramReordered, splitGram, middleGram]

private lemma borderedGram_right_before_before
    (a : {a : Fin 𝔰.ϱ // a.val < j.val}) (b : {a : Fin 𝔰.ϱ // a.val < j.val}) :
    borderedGramReordered S j γ (inr (inl (inl a))) (inr (inl (inl b))) =
      (borderedBlock S j γ)ᴴ (inl (inl a)) (inl (inl b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ), reverse, star_star,
      eq_comm,
      ite_eq_left]

private lemma borderedGram_right_before_after
    (a : {a : Fin 𝔰.ϱ // a.val < j.val}) (b : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) :
    borderedGramReordered S j γ (inr (inl (inl a))) (inr (inl (inr b))) =
      (borderedBlock S j γ)ᴴ (inl (inl a)) (inl (inr b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ), reverse,
      eq_comm,
      ite_eq_right]
  simp +contextual (disch := omega)


private lemma borderedGram_right_before_last
    (a : {a : Fin 𝔰.ϱ // a.val < j.val}) (b : Unit) :
    borderedGramReordered S j γ (inr (inl (inl a))) (inr (inr b)) =
      (borderedBlock S j γ)ᴴ (inl (inl a)) (inr b) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ),
      frame_last_row (S := S) (γ := γ), mul_comm (↑S.N : E)]

private lemma borderedGram_right_after_before
    (a : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) (b : {a : Fin 𝔰.ϱ // a.val < j.val}) :
    borderedGramReordered S j γ (inr (inl (inr a))) (inr (inl (inl b))) =
      (borderedBlock S j γ)ᴴ (inl (inr a)) (inl (inl b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ), reverse, star_star,
      eq_comm,
      ite_eq_left]

private lemma borderedGram_right_after_after
    (a : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) (b : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) :
    borderedGramReordered S j γ (inr (inl (inr a))) (inr (inl (inr b))) =
      (borderedBlock S j γ)ᴴ (inl (inr a)) (inl (inr b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ), reverse,
      eq_comm,
      ite_eq_right]
  split <;> simp only [star_one, star_zero]

private lemma borderedGram_right_after_last
    (a : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) (b : Unit) :
    borderedGramReordered S j γ (inr (inl (inr a))) (inr (inr b)) =
      (borderedBlock S j γ)ᴴ (inl (inr a)) (inr b) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ),
      frame_last_row (S := S) (γ := γ), mul_comm (↑S.N : E)]

private lemma borderedGram_right_last_before
    (a : Unit) (b : {a : Fin 𝔰.ϱ // a.val < j.val}) :
    borderedGramReordered S j γ (inr (inr a)) (inr (inl (inl b))) =
      (borderedBlock S j γ)ᴴ (inr a) (inl (inl b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ),
      zCol, mul_comm (↑S.N : E),
      ite_eq_left]
  simp +contextual (disch := omega) [star_mul, star_neg, star_natCast,
      mul_comm (S.N : E)]

private lemma borderedGram_right_last_after
    (a : Unit) (b : {a : Fin 𝔰.ϱ // ¬a.val < j.val}) :
    borderedGramReordered S j γ (inr (inr a)) (inr (inl (inr b))) =
      (borderedBlock S j γ)ᴴ (inr a) (inl (inr b)) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ),
      zCol, mul_comm (↑S.N : E),
      ite_eq_right]
  simp +contextual (disch := omega)


private lemma borderedGram_right_last_last
    (a : Unit) (b : Unit) :
    borderedGramReordered S j γ (inr (inr a)) (inr (inr b)) =
      (borderedBlock S j γ)ᴴ (inr a) (inr b) := by
  obtain ⟨reverse, zRow, zCol, zDiagonal⟩ := frame_inverse_entries (S := S) (γ := γ)
  simp +zetaDelta [borderedGramReordered, borderedBlock, splitGram, middleGram, frameGram]
  simp +contextual (disch := omega) only [frame_inverse_entry (γ := γ),
      frame_last_diagonal (S := S) (γ := γ)]

private lemma borderedGram_right (a b : BorderSide j) :
    borderedGramReordered S j γ (inr a) (inr b) = (borderedBlock S j γ)ᴴ a b := by
  rcases a with (a | a) | a <;> rcases b with (b | b) | b
  · exact borderedGram_right_before_before a b
  · exact borderedGram_right_before_after a b
  · exact borderedGram_right_before_last a b
  · exact borderedGram_right_after_before a b
  · exact borderedGram_right_after_after a b
  · exact borderedGram_right_after_last a b
  · exact borderedGram_right_last_before a b
  · exact borderedGram_right_last_after a b
  · exact borderedGram_right_last_last a b

/-- Let γ have level j. The Gram matrix of (e_a for a ≤ ϱ; γe_a for a ≤ j; e*_a for a > j; z;
γz), with N added on the diagonal at the last three groups, has determinant of absolute norm
(N^(2f)·`Filling.minorNorm` j γ)². -/
lemma HasLevel.abs_norm_bordered_det (h :
  S.HasLevel j γ) : let r := sumCompl (@val _ · < j); let m := isotropicFramePair γ
    let f := .map r (r ∘ inl); let s := (diagonal 1).submatrix id (inr ∘ inr ∘ r ∘ inr)
      let p := (framePair γ).submatrix id (.map (fun () ↦ 𝔰.top) fun () ↦ 𝔰.top); let P :=
          ((m.submatrix id f).fromCols
          (s.fromCols p)); let M := Pᴴ * S.ratGram * P + fromBlocks 0 0 0 ((S.N : E) • 1)
          genIndex (finAdeleMat M).det = (S.N ^ (2 * numInfPlaces E) * S.minorNorm j γ) ^ 2 := by
  intro r _ _ _ _ P M; let A :=
    (paddedLeading j (S.frameProducts γ⁻¹)).updateRow 𝔰.top (S.frameProducts γ⁻¹ 𝔰.top)
  erw [← RingHom.map_det, ← h.abs_norm_padded_frameDet]
  let g := finSuccEquivLast.trans (r.symm.optionCongr.trans (optionEquivSumPUnit _))
  have d := M.det_reindex_self ((sumAssoc ..).symm.trans (((sumAssoc ..).sumCongr
    (.refl _)).trans (sumSumSumComm ..))) ▸ det_permute (sumComm ..) _
  let B : Matrix (BorderSide j) (BorderSide j) E :=
    fun a b ↦ borderedGramReordered S j γ (inl a) (inr b)
  have block : borderedGramReordered S j γ = fromBlocks (borderedBlock S j γ) B 0
      (borderedBlock S j γ)ᴴ := by
    ext (a | a) (b | b)
    · exact borderedGram_left a b
    · rfl
    · exact borderedGram_zero a b
    · exact borderedGram_right a b
  change (borderedGramReordered S j γ).det = _ at d
  let sign := Equiv.Perm.sign (sumComm (BorderSide j) (BorderSide j))
  change (borderedGramReordered S j γ).det = (↑(sign : ℤ) : E) * M.det at d
  have signAbs : |(Algebra.norm ℚ ((sign : ℤ) : E) : ℝ)| = 1 := by
    rw [← map_intCast (algebraMap ℚ E), Algebra.norm_algebraMap, Rat.cast_pow, Rat.cast_intCast,
      abs_pow, abs_unit_intCast, one_pow]
  have blockDet : (borderedBlock S j γ).det = A.det :=
    A.det_reindex_self g
  have normStar : Algebra.norm ℚ (star A.det) = Algebra.norm ℚ A.det :=
    Algebra.norm_eq_of_algEquiv starRingAut.toRatAlgEquiv A.det
  rw [genIndex_algebraMap]
  change |(Algebra.norm ℚ M.det : ℝ)| = |(Algebra.norm ℚ A.det : ℝ)| ^ 2
  have dn := congrArg (fun t : E ↦ |(Algebra.norm ℚ t : ℝ)|) d.symm
  simpa only [block, det_fromBlocks_zero₂₁', det_conjTranspose, blockDet, normStar,
    map_mul, Rat.cast_mul, abs_mul, signAbs, one_mul, sq] using dn

private lemma exists_isotropic_inter_vector (hj : S.HasLevel j γ) (d : Fin 𝔰.ϱ → E) :
    ∃ x y : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 ∧ y 𝔰.top = 0 ∧
      (∀ a : Fin 𝔰.ϱ, j.val ≤ a.val → x a.castSucc = d a) ∧
      γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y := by
  by_cases h : j.val ≤ 𝔰.ϱ
  · obtain ⟨y, x, hx, pair⟩ := exists_frameImage_eq_of_isNormalForm hj.1.inv (snoc d 0)
    have xzero : x 𝔰.top = 0 := (hx 𝔰.top h).trans (snoc_last ..)
    have yzero : y 𝔰.top = 0 := by
      simpa [xzero] using star_mul_last_eq_of_frameImage_eq pair
    refine ⟨x, y, xzero, yzero, fun a ha ↦ ?_,
      (frameImage_mulVec _ x).symm.trans pair.symm⟩
    simpa using hx a.castSucc ha
  · exact ⟨0, 0, rfl, rfl, fun a ha ↦ by omega, by simp⟩

private lemma exists_rational_frame_lifts [Fintype τ] (hj : S.HasLevel j γ)
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} (hL : colSpan v = link γ) :
    let r := sumCompl (@val _ · < j)
    let m := isotropicFramePair γ
    let s : Matrix 𝔰.BesselIndex {i : Fin 𝔰.ϱ // ¬i.val < j.val} E :=
      (diagonal 1).submatrix id (inr ∘ inr ∘ r ∘ inr)
    ∃ u : Matrix 𝔰.BesselIndex ({i : Fin 𝔰.ϱ // ¬i.val < j.val} ⊕ τ) E,
      (mᴴ * S.ratGram * u = 0 ∧ linkMatrix γ * u = fromCols 0 v) ∧
        sᴴ * S.ratGram * u = fromCols (diagonal 1) 0 := by
  classical
  intro r m s
  let B := {i : Fin 𝔰.ϱ // ¬i.val < j.val}
  let C := B ⊕ τ
  let rows := ((Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) ⊕ (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex)) ⊕ B
  let left : Matrix rows 𝔰.BesselIndex E :=
    ((mᴴ * S.ratGram).fromRows (linkMatrix γ)).fromRows (sᴴ * S.ratGram)
  let right : Matrix rows C E :=
    (fromRows 0 (fromCols 0 v)).fromRows (fromCols (diagonal 1) 0)
  have column (b : C) : right.col b ∈ colSpan left := by
    have hv : (fromCols (0 : Matrix _ B E) v).col b ∈ colSpan v := by
      rcases b with b | b
      · exact zero_mem _
      · exact ⟨Pi.single b 1, v.mulVec_single_one b⟩
    obtain ⟨t, ht, ht_link⟩ : ∃ t : 𝔰.BesselIndex → E,
        t ∈ (mᴴ * S.ratGram).mulVecLin.ker ∧
        linkMatrix γ *ᵥ t = (fromCols (0 : Matrix _ B E) v).col b :=
      mem_map.1 (hL.le hv)
    obtain ⟨firstZero, secondZero⟩ := isotropicFramePair_mulVec_eq_zero_iff.1 ht
    let target : Fin 𝔰.ϱ → E := fun a ↦
      fromRows (0 : Matrix {i : Fin 𝔰.ϱ // i.val < j.val} C E)
        (fromCols (1 : Matrix B B E) 0) (r.symm a) b
    obtain ⟨x, y, xzero, yzero, hx, hframe⟩ :=
      exists_isotropic_inter_vector hj (target - t ∘ inl)
    use t + frameImage 1 *ᵥ x
    have orthogonal : (mᴴ * S.ratGram) *ᵥ (t + frameImage 1 *ᵥ x) = 0 := by
      refine LinearMap.mem_ker.1 (isotropicFramePair_mulVec_eq_zero_iff.2 ?_)
      rw [mulVec_add, hframe]
      simp only [Pi.add_apply, frameImage_one_mulVec, eStar, Sum.elim_inr,
        firstZero, secondZero, add_zero, Pi.zero_apply, and_self]
      intro a
      trivial
    have linkZero : linkMatrix γ *ᵥ (frameImage 1 *ᵥ x) = 0 := by
      rw [linkMatrix_mulVec, hframe, frameImage_one_mulVec, frameImage_one_mulVec]
      funext i
      rcases i with i | i <;> cases i <;> simp [xzero, yzero]
    have dual : (sᴴ * S.ratGram) *ᵥ (t + frameImage 1 *ᵥ x) =
        (fromCols (diagonal 1) 0).col b := by
      funext a
      have sub := hx a.val (not_lt.1 a.property)
      simpa [s, r, target, frameImage_one_mulVec, init, mulVec, dotProduct,
        Matrix.mul_apply, Matrix.one_apply, eq_sub_iff_add_eq'] using sub
    change left.mulVecLin _ = right.col b
    dsimp only [left, right]
    rw [mulVecLin_apply, fromRows_mulVec, fromRows_mulVec, orthogonal,
      mulVec_add _ t _, linkZero, ht_link, add_zero, dual]
    ext ((a | a) | a) <;> rfl
  obtain ⟨u, hu⟩ : ∃ u : Matrix 𝔰.BesselIndex C E, left * u = right :=
    exists_mul_eq_of_col_mem_range column
  use u
  dsimp only [left, right] at hu
  erw [fromRows_mul, fromRows_mul, fromRows_ext_iff, fromRows_ext_iff] at hu
  exact hu

private lemma frameGram_isotropicPair (k : S.GFin) :
    (S.latMiddle (𝔸f E)).splitGram.submatrix 𝔰.besselFrame id * isotropicFramePair k =
      fromCols 0 (xRows ((S.latMiddle _).frameGram ↑k⁻¹))ᴴ := by
  have gram : (S.latMiddle (𝔸f E)).frameGram ↑k⁻¹ =
      ((S.latMiddle (𝔸f E)).frameGram ↑k)ᴴ := by
    simpa only [← Matrix.coe_units_inv, ← InvMemClass.coe_inv] using
      (Filling.frameGram_inv (T := S.latMiddle (𝔸f E)) (γ := k))
  rw [gram]
  simp [frameGram, ← ext_iff]

private lemma gram_fromCols_zero {R α β τ : Type} [CommRing R] [StarRing R]
    [Fintype α] (v : Matrix α β R) (A : Matrix α α R) :
    (fromCols (0 : Matrix α τ R) v)ᴴ * A * fromCols (0 : Matrix α τ R) v =
      fromBlocks 0 0 0 (vᴴ * A * v) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
  simp

private lemma mul_left_update_gram {R α β τ : Type} [CommRing R] [StarRing R]
    [Fintype α] [Fintype β] {J : Matrix α α R} (hJ : Jᴴ = J)
    (U : Matrix α τ R) (V : Matrix α β R) (a : R) :
    Uᴴ * (J + a • (J * V * Vᴴ * J)) * U =
      Uᴴ * J * U + a • ((Vᴴ * J * U)ᴴ * (Vᴴ * J * U)) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, hJ, Matrix.mul_assoc]

private lemma cancel_link_norm_scale {n l a e i m : ℝ} {rank places : ℕ}
    (hn : n ≠ 0)
    (h : (((n ^ rank) ^ 2) ^ places)⁻¹ * l * (a ^ 2 * e ^ 2) * i ^ 2 *
        ((n ^ places) ^ 2) ^ (rank + 2) = (n ^ (2 * places)) ^ 2 * m ^ 2) :
    l * e ^ 2 * (a * i) ^ 2 ≤ m ^ 2 := by
  let x := (n ^ places) ^ 2
  have hx : x ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hn)
  have firstFactor : ((n ^ rank) ^ 2) ^ places = x ^ rank := by
    simp only [x, ← pow_mul]
    congr 1
    ring
  have lastFactor : n ^ (2 * places) = x := by
    rw [mul_comm 2, pow_mul]
  rw [firstFactor, lastFactor, pow_add] at h
  apply le_of_eq
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  calc x ^ 2 * (l * e ^ 2 * (a * i) ^ 2)
      = (x ^ rank)⁻¹ * l * (a ^ 2 * e ^ 2) * i ^ 2 * (x ^ rank * x ^ 2) := by
        field_simp [pow_ne_zero _ hx]
    _ = x ^ 2 * m ^ 2 := h

private lemma rational_gram_fromBlocks {α : Type} [Fintype α]
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} {G : Matrix (α ⊕ τ) (α ⊕ τ) E}
    {Q : Matrix (α ⊕ (Unit ⊕ Unit)) (α ⊕ τ) E}
    (half : (fromCols (0 : Matrix _ α E) v)ᴴ *
      fromBlocks ((2⁻¹ : E) • S.ratMiddle E) 0 0 ((2⁻¹ : E) • S.ratMiddle E) *
        fromCols (0 : Matrix _ α E) v = G)
    (border : Q = fromBlocks 1 0 0 (zFormPair (S.ratMiddle E) * v)) :
    G + (S.N⁻¹ : E) • Qᴴ * Q = fromBlocks ((S.N⁻¹ : E) • 1) 0 0 (vᴴ * S.linkMetric * v) := by
  rw [← half, border, gram_fromCols_zero]
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_one,
    conjTranspose_zero, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, fromBlocks_smul, smul_zero, fromBlocks_add]
  congr 1
  simp only [linkMetric, fromBlocks_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, conjTranspose_mul, Matrix.mul_assoc, smul_zero]

private lemma classCoord_update_gram (c : S.Classes) {α β : Type} [Fintype β]
    (u : Matrix 𝔰.BesselIndex α E) (v : Matrix 𝔰.BesselIndex β E) :
    let U := S.classCoord c * finAdeleMat u
    let V := S.classCoord c * finAdeleMat v
    let J := (S.latMiddle (𝔸f E)).splitGram
    let scalar := ((principalIdele (Units.mk0 (S.N : E) (Nat.cast_ne_zero.2 S.N_prime.ne_zero)))⁻¹ :
      (𝔸f E)ˣ).val
    Uᴴ * (J + scalar • (J * V * Vᴴ * J)) * U =
      finAdeleMat (uᴴ * S.ratGram * u + (S.N : E)⁻¹ • (vᴴ * S.ratGram * u)ᴴ *
        (vᴴ * S.ratGram * u)) := by
  dsimp only
  rw [mul_left_update_gram IsHermUnit.conjTranspose_eq,
    classCoord_gram c u u, classCoord_gram c v u, ← finAdeleMat_conjTranspose, ← Matrix.map_mul]
  simp [finAdeleMat, Matrix.map_add, principalIdele]

/-- Let γ have level j, k = h_c⁻¹γh_c' ∈ K, and w = i(k)·i(k⁻¹)·`Filling.saturationIndex` k with i =
`Filling.xRowsIndex` j. Then w ≠ 0, and for each basis v of link γ some v·e satisfies
`Filling.HasIntegralLifts` with `Filling.linkDiscSq`(v,e)·w² ≤ (`Filling.minorNorm` j γ)². -/
lemma exists_lifts_linkDiscSq_le [StablyUnram E] [Fintype τ]
    {t} (hk : γ ∈ S.termsOver c t c') (hj : S.HasLevel j γ) {v :
  Matrix _ τ E} (hv : HasLeftInv v) (hL : colSpan v = link γ) : let k := S.termPosition c c' γ
  let w : ℝ := S.xRowsIndex j k * S.xRowsIndex j k⁻¹ * S.saturationIndex k
  ∃ e, HasIntegralLifts c γ (finAdeleMat v * e.val) ∧ S.linkDiscSq v e * w ^ 2 ≤
      S.minorNorm j γ ^ 2 ∧
    w ≠ 0 := by
  intro k; obtain ⟨hD, D, _, l, _⟩ := hj.abs_norm_bordered_det, hj.minorNorm_pos.ne',
    isIntMatrix_framePair (termsOver.isIntMatrix_termPosition hk), id hv
  extract_lets r m f s p P M at hD
  obtain ⟨u, ⟨h₇, h₈⟩, h₉⟩ := exists_rational_frame_lifts hj hL
  choose a e z hn using exists_isPrimitiveMatrix_mul_fromBlocks (S.classCoord c * finAdeleMat u)
    ⟨finAdeleMat ((sᴴ * S.ratGram).fromRows
    (l * linkMatrix γ)) * (classBasis c).val, by
      as_aux_lemma =>
        have cancel : (classBasis c).val *
            (((classBasis c)⁻¹).val * finAdeleMat u) = finAdeleMat u := by
          rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          exact Matrix.one_mul _
        rw [classCoord, Matrix.mul_assoc, cancel, ← Matrix.map_mul]
        have row := congrArg (fun z ↦ finAdeleMat z) h₉
        change finAdeleMat (sᴴ * S.ratGram * u) = _ at row
        simp only [fromRows_mul, Matrix.mul_assoc l, h₈, mul_fromCols, row, fromRows_map]
        rw [Matrix.mul_zero, (show l * v = 1 from ‹_›)]
        simp⟩
  use e, ⟨_, _, _, of _, h₇, (hn.1 · <| inr ·), by ext; simp [*]⟩
  have g := frameGram_isotropicPair (S := S) k
  have q := congr($(classCoord_gram c m u) * a.val.fromBlocks z 0 e.val)
  have o := xRows_conjTranspose_mul_eq (n := u.toCols₁) congr(toCols₁ $h₇)
    (by simpa using! congr(zFormPair (S.ratMiddle E) * toCols₁ $h₈))
  rw [Matrix.mul_assoc, h₇, classCoord_mul_isotropicFramePair] at q
  on_goal 1 => let F := (isotropicFramePair k).submatrix id f
  choose hs b using jacobi_perp_discriminant (F := F) (N :=
    finAdeleMat M) S.isUnimodular_latMiddle.splitGram (by tauto) hn (congr(submatrix $q f _).trans
    (by simp)) (by simp [← card_congr r, hL ▸ card_eq_finrank_colSpan hv, finrank_link]; lia)
    (S.classCoord c * finAdeleMat (s.fromCols p)) (principalIdele (.mk0 S.N (by simp))) (by
    unfold F; erw [← classCoord_mul_isotropicFramePair, ← mul_fromCols, ← fromCols_map,
      classCoord_gram c P P]; simp [M]) (by simp [*])
  have linkEq := h₈
  have dualEq := h₉
  let Q := (sᴴ * S.ratGram).fromRows (pᴴ * S.ratGram) * u
  have ratCross : (s.fromCols p)ᴴ * S.ratGram * u = Q := by
      dsimp only [Q]
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul]
  have adelicGram := classCoord_update_gram c u (s.fromCols p)
  dsimp only at adelicGram
  rw [ratCross] at adelicGram
  have rationalGram : uᴴ * S.ratGram * u + (S.N⁻¹ : E) • Qᴴ * Q =
      fromBlocks ((S.N⁻¹ : E) • 1) 0 0 (vᴴ * S.linkMetric * v) := by
    have half := gram_linkMatrix_mul h₇ h₇ 2⁻¹ (-2⁻¹)
    rw [neg_neg, mul_inv_cancel, OneMemClass.coe_one, Units.val_one, Matrix.one_mul,
      ← sub_smul, show (2⁻¹ - -2⁻¹ : E) = 1 by norm_num, one_smul, linkEq] at half
    have border :
        Q = fromBlocks 1 0 0 (zFormPair (S.ratMiddle E) * v) := by
      dsimp only [Q, p]
      rw [fromRows_mul, dualEq, framePair_last_eq_zFormPair_mul,
        Matrix.mul_assoc, linkEq, mul_fromCols, Matrix.mul_zero]
      exact fromRows_fromCols_eq_fromBlocks _ _ _ _
    exact rational_gram_fromBlocks half border
  rw [hD, gram_mul, genIndex_det_conj] at b
  simp only [Units.smul_def] at b
  rw [adelicGram, rationalGram] at b
  erw [← RingHom.map_det, genIndex_algebraMap] at b
  simp only [Matrix.mul_assoc, det_fromBlocks_zero₂₁', det_smul_of_tower, not_lt, inv_pow, det_one,
    smul_eq_mul, mul_one, map_mul, Rat.cast_mul, abs_mul, abs_norm_eq_prod_norm_sq, map_inv₀,
    map_pow, map_natCast, norm_inv, norm_pow, RCLike.norm_natCast, Finset.prod_inv_distrib,
    Finset.prod_const, Finset.card_univ, mul_pow, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    Units.val_mk0, MonoidHom.coe_ofClass, genIndex_natCast, card_sum, card_unique,
    Nat.reduceAdd] at b
  simp only [linkMatrix, OneMemClass.coe_one, Units.val_one, one_classical, InvMemClass.coe_inv,
    coe_units_inv, fromRows_mul, ← ext_iff, Sum.forall, fromCols_apply_inl, Matrix.zero_apply,
    fromCols_apply_inr, fromRows_apply_inl, Matrix.mul_apply, toRows₁_apply, toRows₂_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    fromRows_apply_inr, sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton,
    diagonal_one', conjTranspose_submatrix, conjTranspose_one, Matrix.mul_assoc, submatrix_apply,
    Function.comp_apply, sumCompl_apply_inr, id_eq, floorOf.eq_1, is_lt, or_true,
    splitGram_eq_ite_oppositeIndex, floorOf.eq_2, reduceCtorEq, oppositeIndex.eq_1,
    Finset.sum_const_zero, floorOf.eq_3, add_lt_iff_neg_left, _root_.not_lt_zero, or_false,
    inr.injEq, floorOf.eq_4, lt_self_iff_false, add_zero, zero_add, oppositeIndex.eq_2,
    inl.injEq] at h₈ h₉
  have I := submoduleIndex_colLattice_intVectors (M :=
    a) fun b d ↦ by simpa [classCoord_eq_fromBlocks, h₉] using hn.1 (inl b) (inl d)
  obtain ⟨d₁, h₄⟩ := @ne_zero_and_le_of_dvd (S.xRowsIndex j k) _ (mod_cast I ▸ (genIndex_pos
    a.det).ne') (submoduleIndex_dvd_of_le (mulVecBilin
    ℕ _ _ ∘ₗ mulVecBilin ℕ _ (-(finAdeleMat u).submatrix (inl ·.1) inl)) (colLattice_le (⟨_,
    fun _ ↦ by simpa [classCoord_eq_fromBlocks] using hn.1 (inl _) <| inl ·, rfl⟩)) (colLattice_le
    (r.surjective.forall.2 (Sum.rec (mem_sup_right <| col_mem_colLattice ·) fun b ↦ mem_sup_left ⟨_,
    single_mem_intVectors b, by simpa [k, r, *, funext_iff, frameGram_termPosition, ← r.sum_comp,
    add_eq_zero_iff_eq_neg'] using congr((finAdeleMat $o)ᵀ b)⟩)))),
    @ne_zero_and_le_of_dvd (S.xRowsIndex j k⁻¹ * S.saturationIndex k) (submoduleIndex
    (intVectors ..) (preimageLattice (Ô E) F)) (by simp [·, D] at b) (by
    grw [show xRowsIndex .. ∣ submoduleIndex (colLattice _ F) (colLattice _ (isotropicFramePair
      k)) from submoduleIndex_dvd_of_le (mulVecBilin ℕ _ _) (colLattice_le
      (congr($gᵀ _ ∈ colLattice ..).ge <| ·.rec (fun _ ↦
      zero_mem _) col_mem_colLattice)) (colLattice_le (mem_sup_left ⟨_, col_mem_colLattice <|
      inr ·, congr($gᵀ (inr _))⟩)), saturationIndex, AddSubgroup.relIndex_mul_relIndex]
    exacts [submoduleIndex_dvd_of_le _ (by tauto) fun x ⟨h, r, e⟩ ↦ mem_sup_left ((hs x (by
      simpa [← e] using congr($qᴴ *ᵥ r))).imp (by simp_all [preimageLattice])), colLattice_le
      (col_mem_colLattice <| f ·), le_inf (colLattice_le (by tauto)) LinearMap.map_le_range])
  have discBound :
      S.linkDiscSq v e * (genIndex a.val.det *
        (submoduleIndex (intVectors (Ô E) _) (preimageLattice (Ô E) F) : ℝ)) ^ 2 ≤
          S.minorNorm j γ ^ 2 := by
    rw [linkDiscSq, abs_norm_eq_prod_norm_sq, Matrix.mul_assoc vᴴ]
    have primeNe : (S.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
    exact cancel_link_norm_scale primeNe b
  refine ⟨?_, ?_⟩
  · have nonneg : 0 ≤ S.linkDiscSq v e := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    grw [mul_assoc, d₁.2, ← Nat.cast_mul, h₄.2, I]
    exact discBound
  · have indexNe : (↑(S.xRowsIndex j k * (S.xRowsIndex j k⁻¹ * S.saturationIndex k)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.mul_ne_zero d₁.1 h₄.1)
    simpa only [Nat.cast_mul, mul_assoc] using indexNe

end

attribute [-simp] fromBlocks_map

variable {S : Filling E 𝔰} {c : S.Classes} {γ : S.G E} {m}

lemma HasIntegralLifts.exists_isIntMatrix c' : HasIntegralLifts c γ
  m → let k := S.termPosition c c' γ; let T := S.latMiddle (𝔸f E); ∃ n : Matrix 𝔰.BesselIndex
      τ _, IsIntMatrix (Ô E) n ∧ zFormPair T * linkMatrix k * n = finAdeleMat (zFormPair
      (S.ratMiddle E)) * m ∧ (isotropicFramePair k)ᴴ * T.splitGram * n = 0 ∧ ∀ p, m.toRows₁ =
      fromRows p 0 → n.toRows₂.toRows₁ = S.classCoordX₀ c * p | ⟨_, _, _, w, a, i, e⟩ => ⟨_, i, by
  simp_rw [← framePair_last_eq_zFormPair_mul, isotropicFramePair, ← classCoord_mul_framePair,
    ← Matrix.mul_assoc _ _ w]; erw [classCoord_gram, framePair_last_eq_zFormPair_mul,
    classCoord_gram, a]
  simp +contextual [← e, ← ext_iff, classCoord_eq_fromBlocks, linkMatrix,
    zFormPair, Matrix.mul_apply, sum_sum_type]⟩

variable [StablyUnram E] [Fintype τ]

variable {c' : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 1 + 1)} {s x} {m : Matrix _ τ _} (hs :
  S.Agrees s)
  (h : γ ∈ S.termsOver c s c') (hc : S.HasLevel j γ) (hq : S.FixesNormAtLeast s x) {γ' : S.G E}

/-- Let m, y be rational with columns orthogonal for `Filling.linkMetric`, and let the columns of
(m | y)f be lifts of γ,
f invertible adelic. Then for some adelic z and invertible a, v, the columns of ma and mz + yv are
lifts, and the squared discriminants multiply: linkDiscSq(m,a)·linkDiscSq(y,v) = linkDiscSq((m | y),
f). -/
lemma HasIntegralLifts.exists_orthogonal_split {s} {y : Matrix _ (Fin s) E} {f} (o :
  mᴴ * S.linkMetric * y = 0) : HasIntegralLifts c γ (finAdeleMat (fromCols
  m y) * f.val) → ∃ a, ∃ v, ∃ (z : Matrix τ _ (𝔸f E)), HasIntegralLifts c γ (finAdeleMat m *
  a.val) ∧
  HasIntegralLifts c γ (finAdeleMat m * z + finAdeleMat y * v.val) ∧ S.linkDiscSq m a *
      S.linkDiscSq y
  v = S.linkDiscSq (fromCols m y) f := fun ⟨_, _, t, u, p, q, k⟩ ↦ by
  choose a v z h using exists_isPrimitiveMatrix_mul_fromBlocks _ ⟨_, f.val_inv⟩
  have T {ι} g : HasIntegralLifts (τ := ι) c γ _ := ⟨_, _, t, _, p, ((Matrix.mul_assoc _ u _ ▸ q.mul
    h.1) · <| g ·), congr(submatrix $(Matrix.mul_assoc ..) _ g).symm⟩
  have factor :
      finAdeleMat (linkMatrix γ * t) * u * (f.inv * fromBlocks a.val z 0 v.val) =
        fromCols (finAdeleMat m * a.val) (finAdeleMat m * z + finAdeleMat y * v.val) := by
    rw [← Matrix.mul_assoc, k]
    simp [finAdeleMat, fromCols_mul_fromBlocks]
  refine ⟨a, v, z, ?_, ?_, ?_⟩
  · have H := T (ι := τ) Sum.inl
    convert H using 1
    rw [factor]
    rfl
  · have H := T (ι := Fin s) Sum.inr
    convert H using 1
    rw [factor]
    rfl
  · exact (isPrimitiveMatrix_iff.1 h).elim fun V ⟨i, e⟩ ↦ by
      simp [linkDiscSq, o, field, by simpa [genIndex_det_eq_one _ _ i,
        IsAdelic.exists_topology] using congr(genIndex (f * $e).det)]

omit [StablyUnram E] in
/-- If γ has level j, its link contains a pair (a − z, yz) with a in X₀ and y in E such that
𝐠(γ) = D_j DBar_j(1 − yyBar), D_j the leading minor of Z(γ). -/
lemma HasLevel.exists_mem_link_termDisc_eq (h : S.HasLevel j γ) : ∃ a y,
  (a ⊕ᵥ -1 ⊕ᵥ (0 ⊕ᵥ y) : _ → E) ∈ link γ ∧ S.termDisc γ = leadingMinor
  (S.frameProducts γ) j * star (leadingMinor (S.frameProducts γ) j) * (1 - star (y ()) * y ()) := by
  refine .elim ?_ fun x (h : _ ∧ _) ↦ ⟨(frameImage γ *ᵥ x) ∘ 𝔰.indexX₀, _,
    mem_link.2 ⟨init x, by erw [← frameImage_one_mulVec, ← frameImage_mulVec]; use h.1⟩, h.2⟩
  cases j using lastCases with
  | last =>
    choose y e _ using exists_mulVec_eq_single_det (S.frameProducts γ)
    cases norm_sq_middle_part_eq e rfl
    use (S.N / (S.frameProducts γ).det) • y,
      by simp_all [HasLevel, funext_iff, leadingMinor]; grind
    simp_all [HasLevel, frameDisc, leadingMinor, field]
  | cast j =>
    choose y x hx e using exists_frameImage_eq_of_isNormalForm h.1.inv (-1)
    use y
    rw [frameImage_mulVec, star_mul_last_eq_of_frameImage_eq e, e, frameImage_mulVec]
    simpa [funext_iff, frameImage_one_mulVec, hx, is_le, ← not_le] using h.2.2

lemma one_le_xRowsIndex_and_saturationIndex (h : γ ∈ S.termsOver c s c') (hc : S.HasLevel j γ) : 1 ≤
  S.xRowsIndex j (S.termPosition c c' γ) ∧ 1 ≤ S.saturationIndex (S.termPosition c c' γ) ∧ 0 <
  S.classGauge j c c' γ := (exists_basis_matrix _).choose_spec.elim (exists_lifts_linkDiscSq_le h
  hc) |>.elim (by simp_all [classGauge, hc.minorNorm_pos, ← not_lt, _root_.pos_iff_ne_zero])

private noncomputable def linkVectorPairMatrix
    (a a' : 𝔰.κ → E) (u u' : Unit → E) :
    Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Unit ⊕ Unit) E :=
  (of ((fun () ↦ a ⊕ᵥ -1 ⊕ᵥ (0 ⊕ᵥ u)) ⊕ᵥ fun () ↦ 0 ⊕ᵥ u' ⊕ᵥ (a' ⊕ᵥ -1)))ᵀ

omit [StablyUnram E] in
private lemma linkVectorPairMatrix_mul_metric_left {σ : Type}
    (a a' : 𝔰.κ → E) (u u' : Unit → E)
    {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E}
    (zero : (linkVectorPairMatrix a a' u u')ᴴ * S.linkForm * w = 0) (col : σ) :
    ((linkVectorPairMatrix a a' u u')ᴴ * S.linkMetric * w) (.inl ()) col =
      (zFormPair (S.ratMiddle E) * w) (.inl ()) col := by
  have primeNe : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  have orth := congrFun₂ zero (.inl ()) col
  simp [linkVectorPairMatrix, Function.swap, zFormPair, Filling.linkForm, linkMetric,
    middleGram, Matrix.mul_apply] at orth ⊢
  field_simp [primeNe] at orth ⊢
  linear_combination (norm := (simp only [← Finset.sum_div]; ring)) orth

omit [StablyUnram E] in
private lemma linkVectorPairMatrix_mul_metric_right {σ : Type}
    (a a' : 𝔰.κ → E) (u u' : Unit → E)
    {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E}
    (zero : (linkVectorPairMatrix a a' u u')ᴴ * S.linkForm * w = 0) (col : σ) :
    ((linkVectorPairMatrix a a' u u')ᴴ * S.linkMetric * w) (.inr ()) col =
      (zFormPair (S.ratMiddle E) * w) (.inr ()) col := by
  have primeNe : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  have orth := congrFun₂ zero (.inr ()) col
  simp [linkVectorPairMatrix, Function.swap, zFormPair, Filling.linkForm, linkMetric,
    middleGram, Matrix.mul_apply] at orth ⊢
  field_simp [primeNe] at orth ⊢
  linear_combination (norm := (simp only [← Finset.sum_div]; ring)) -orth


omit [StablyUnram E] in
private lemma zFormPair_mul_linkVectorPairMatrix
    (a a' : 𝔰.κ → E) (u u' : Unit → E)
    (orth : (linkVectorPairMatrix a a' u u')ᴴ * S.linkForm * linkVectorPairMatrix a a' u u' = 0) :
    zFormPair (S.ratMiddle E) * linkVectorPairMatrix a a' u u' =
      (S.N : E) • fromBlocks 1 (-diagonal u)ᴴ (-diagonal u) 1 := by
  have orth := congrFun₂ orth (.inl ()) (.inr ())
  have entry : (S.N : E) * u' () + -(star (u ()) * S.N) = 0 := by
    simpa [linkVectorPairMatrix, Function.swap, Filling.linkForm, middleGram, Matrix.mul_apply]
      using orth
  have primeNe : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  have conjugate : u' () = star (u ()) := by
    apply mul_left_cancel₀ primeNe
    linear_combination entry
  ext (row | row) (col | col) <;> cases row <;> cases col <;>
    simp [linkVectorPairMatrix, Function.swap, zFormPair, middleGram, Matrix.mul_apply,
      conjugate, mul_comm]

include hs h hc hq

/-- Let γ have level j over (c, s, c'), s agreeing, `Filling.FixesNormAtLeast` s x;
y be r vectors of link γ
independent modulo X₀²; w satisfy `Filling.HasIntegralLifts` with w ≡ yv modulo X₀². Then r ≤ 1 +
(j−ϱ)₊ and (x'D)² ≤ `Filling.linkDiscSq`(y,v)·max(∏_v|𝐠(γ)|_v, N^fD)², D = `Filling.minorNorm` j γ;
x' = x if j > ϱ and the premise of hp (forcing r maximal) holds, else 1. -/
lemma minorNorm_sq_le_linkDiscSq_mul {r i w} (y : Matrix _ (Fin r) E) v (hp : i = 0 → finrank
  E ↥(link γ ⊓ (zFormPair (S.ratMiddle E)).mulVecLin.ker) + r = finrank E (link γ)) (hy : colSpan
  y ≤ link γ) (hi : HasLeftInv (zFormPair (S.ratMiddle E) * y)) (hl : HasIntegralLifts c γ w) (o :
  finAdeleMat (zFormPair (S.ratMiddle E)) * w = finAdeleMat (zFormPair (S.ratMiddle E) * y) *
  v.val) :
  r ≤ 1 + (j - 𝔰.ϱ) ∧ ite (𝔰.ϱ < j ∧ i = 0) x 1 ^ 2 * S.minorNorm j γ ^ 2 ≤
  S.linkDiscSq y v * (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) ^ 2 := by
  obtain ⟨⟨⟨_, K⟩, rfl, rfl⟩, ⟨n, I, e, q, -⟩, D, ⟨ρ, hρ⟩, C, ⟨a, u, f, l⟩, a', u', ⟨t⟩, -⟩ :=
    h, hl.exists_isIntMatrix c', hc.minorNorm_pos, not_forall.1 (minors_eq_zero_iff.1 ·
    (mulVec_injective_iff.1 hi.mulVec_injective)), hc.2,
    hc.exists_mem_link_termDisc_eq, hc.inv.exists_mem_link_termDisc_eq
  let ε := linkVectorPairMatrix a a' u u'
  have ε₁ : colSpan ε ≤ link γ := by
    change ε.mulVecLin.range ≤ link γ
    rw [range_mulVecLin]
    apply span_le.2
    rintro _ ⟨index, rfl⟩
    rcases index with ⟨⟩ | ⟨⟩
    · exact f
    · refine ⟨γ *ᵥ t, ?_, ?_⟩ <;>
        simp_all [ε, linkVectorPairMatrix, Function.swap, funext_iff, ↓SetLike.mem_coe]
  have ε₂ {σ : Type} [Fintype σ]
      {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E} (span : colSpan w ≤ link γ) :
      εᴴ * S.linkMetric * w = zFormPair (S.ratMiddle E) * w := by
    have zero := gram_linkForm_eq_zero_of_le_link ε₁ span
    ext (row | row) col
    · cases row
      exact linkVectorPairMatrix_mul_metric_left a a' u u' zero col
    · cases row
      exact linkVectorPairMatrix_mul_metric_right a a' u u' zero col
  have k : zFormPair (S.ratMiddle E) * ε = (S.N : E) • fromBlocks 1 (-diagonal u)ᴴ
      (-diagonal u) 1 :=
    zFormPair_mul_linkVectorPairMatrix a a' u u' (gram_linkForm_eq_zero_of_le_link ε₁ ε₁)
  have p : ρ.Injective := fun _ _ _ ↦ by_contra (hρ <| det_zero_of_row_eq · (by aesop))
  let g h := Equiv.ofBijective ρ (p.bijective_of_nat_card_le h)
  apply S.isUnimodular_latMiddle.splitGram.isIntMatrix.mul at I; simp_rw
    [← framePair_last_eq_zFormPair_mul, Matrix.mul_assoc, o, ← ε₂ hy] at e q
  have' L := liouville_gram linkMetric_posDef (ε.submatrix id ρ) y 1 v (ε₂ hy ▸ hρ) _ _
  · erw [submatrix_mul_equiv (εᴴ * S.linkMetric) ε ρ (.refl _)] at L
    nth_grw 1 [linkDiscSq, termDiscNorm, L]
    obtain _ | _ | r := r
    · grw [← le_max_right, ← S.N_prime.one_le]
      simp
    · grw [← le_max_right]
      cases h : ρ 0 <;> simp [*, abs_norm_eq_prod_norm_sq] <;> linear_combination
    · erw [det_submatrix_equiv_self (g (by simp))] at *
      grw [← le_max_left]
      simpa [*, minorNorm, j.is_le.antisymm (C.2.2 fun _ ↦ by simp_all [← not_lt]),
        abs_norm_eq_prod_norm_sq, field, Finset.prod_pow, pow_mul] using card_le_of_injective ρ p
  · positivity
  · erw [conjTranspose_one, one_mul, ← congr(det (submatrix $e ρ id))]
    split
    · choose _ _ _ a b _ using exists_basis_extend_ker (by rw [k]; simp_all) ε₁
      use (le_genIndex_det_of_fixesNormAtLeast hs I rfl q
        (g (by simp_all [← b ▸ card_eq_finrank_colSpan a]; omega)) · hq)
    · exact_mod_cast one_le_genIndex (IsIntMatrix.det_mem fun _ _ ↦
        (isIntMatrix_framePair K.isIntMatrix).isInt_conjTranspose.mul I _ _)

omit [StablyUnram E] hs h hc hq in
private lemma toRows₁_toRows₂_eq_zero_of_zFormPair {ι : Type}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) ι E}
    (zero : zFormPair (S.ratMiddle E) * m = 0) : m.toRows₁.toRows₂ = 0 := by
  ext row col
  have h := congrFun₂ zero (.inl row) col
  have value : -(S.N : E) * m (.inl (.inr row)) col = 0 := by
    simpa [zFormPair, middleGram, Matrix.mul_apply] using h
  exact (mul_eq_zero.mp value).resolve_left (neg_ne_zero.2 (Nat.cast_ne_zero.2 S.N_prime.ne_zero))

omit [StablyUnram E] hs h hc hq in
private lemma gram_linkMetric_of_zFormPair_eq_zero {ι : Type}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) ι E}
    (orth : mᴴ * S.linkForm * m = 0) (zero : zFormPair (S.ratMiddle E) * m = 0) :
    mᴴ * S.linkMetric * m = m.toRows₁.toRows₁ᴴ * m.toRows₁.toRows₁ := by
  let A := m.toRows₁
  let B := m.toRows₂
  let T := S.ratMiddle E
  have split : fromRows A B = m := fromRows_toRows m
  have equal : Aᴴ * (T * A) = Bᴴ * (T * B) := by
    have h : (fromRows A B)ᴴ * S.linkForm * fromRows A B = 0 := split.symm ▸ orth
    simpa [Filling.linkForm, ← sub_eq_add_neg, Matrix.mul_assoc, fromBlocks_mul_fromRows,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, T] using h
  have onlyLeft : T * A = fromRows A.toRows₁ 0 := by
    have h : A.toRows₂ = 0 := toRows₁_toRows₂_eq_zero_of_zFormPair (S := S) (m := m) zero
    rw [← fromRows_toRows A]
    simp [T, middleGram, fromBlocks_mul_fromRows, h]
  calc mᴴ * S.linkMetric * m =
      (2⁻¹ : E) • (Aᴴ * (T * A) + Bᴴ * (T * B)) := by
        rw [linkMetric, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc _ _ m,
          zero, Matrix.mul_zero, Matrix.mul_zero, smul_zero, add_zero]
        rw [← split]
        simp [T, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
          fromCols_mul_fromRows]
    _ = Aᴴ * (T * A) := by
      rw [← equal, ← two_smul E, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = A.toRows₁ᴴ * A.toRows₁ := by
      rw [onlyLeft]
      have identity : (fromRows A.toRows₁ A.toRows₂)ᴴ * fromRows A.toRows₁ 0 =
          A.toRows₁ᴴ * A.toRows₁ := by
        erw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
        simp
      exact (congrArg (fun C ↦ Cᴴ * fromRows A.toRows₁ 0)
        (fromRows_toRows A).symm).trans identity

/-- Let γ have level j over an agreeing s with `Filling.FixesNormAtLeast` s x. Then link γ ∩ link γ'
has codimension i in link γ, |κ| ≤ dim T° + i + (j−ϱ)₊ (T° = `commonLink` γ γ'),
and a lifting complement (y,v) has
(`Filling.pairInvariant`·x')²·`Filling.linkDiscSq`(y,v) ≤ `Filling.classGauge`²; x' = x if j > ϱ, i
= 0, else 1. -/
lemma exists_link_split_le_classGauge γ' : (0 < S.latticeDisc c (commonLink γ γ') ∧ 1 ≤
  S.frameValueIndex c (S.termPosition c c' γ) 1 (commonLink γ γ')) ∧
  ∃ i, ∃ ρ, ∃ _ : Fintype ρ, ∃ m : Matrix _ ρ E, ∃ y : Matrix _ (Fin i) E, ∃ v,
    ∃ z : Matrix ρ _ (𝔸f E), let L := link γ ⊓ link γ'; i =
    𝔰.k + 1 - finrank E L ∧ 𝔰.k ≤ finrank E (commonLink γ γ') + i + (j - 𝔰.ϱ) ∧ (i = 0 → L =
    link γ) ∧ colSpan m = L ∧ colSpan y ≤ link γ ∧ (∀ t, y *ᵥ t ∈ L → t = 0) ∧ colSpan (fromCols
  m y) = link γ ∧ HasIntegralLifts c γ (finAdeleMat m * z + finAdeleMat y * v.val) ∧
  (S.pairInvariant
    c c' γ γ' * ite (𝔰.ϱ < j ∧ i = 0) x 1) ^ 2 * S.linkDiscSq y v ≤ S.classGauge j c c' γ ^ 2 := by
  choose m b e using
    exists_basis_matrix (link γ ⊓ link γ' ⊓ (zFormPair (S.ratMiddle E)).mulVecLin.ker)
  choose i hl using (le_inf_iff.1 e.le).imp inf_le_left.trans' mul_eq_zero_of_range_le_ker
  let p := m.toRows₁.toRows₁
  have hQ : mᴴ * S.linkMetric * m = pᴴ * p :=
    gram_linkMetric_of_zFormPair_eq_zero (S := S) (m := m)
      (gram_linkForm_eq_zero_of_le_link i i) hl
  rw [pairInvariant, latticeDisc, frameValueIndex, one_smul,
    (by ext; simp [commonLink, ← e]; rfl : commonLink γ γ' = colSpan p)]
  choose r u _ i k l O o using
    exists_basis_extend_ker (det_gram_linkMetric_ne_zero b) (e ▸ inf_le_left)
  choose s y _ i' k' l' O' o' using
    exists_basis_extend_ker (det_gram_linkMetric_ne_zero i) (k ▸ inf_le_left)
  choose _ P q w using exists_lifts_linkDiscSq_le h hc i' k'
  choose _ v z P p₂ q₁ using P.exists_orthogonal_split O'
  choose a g _ p₃ p₄ q₂ using P.exists_orthogonal_split O
  obtain ⟨⟨_, hn, _, h₁, e'⟩, n, n₁, n₂, _⟩ := p₃.exists_isIntMatrix c', card_eq_finrank_colSpan
    (v := p) ⟨(pᴴ * p)⁻¹ * pᴴ, by simp [hQ ▸ det_gram_linkMetric_ne_zero b]⟩,
    k ▸ card_eq_finrank_colSpan i, k' ▸ card_eq_finrank_colSpan i', finrank_link γ
  have row : m.toRows₁ = fromRows p 0 := by
    rw [← fromRows_toRows m.toRows₁, toRows₁_toRows₂_eq_zero_of_zFormPair (S := S) (m := m) hl]
  specialize e' (finAdeleMat p * a.val) (by
    have matrixRows := congrArg (fun m ↦ finAdeleMat m * a.val) row
    have firstRows : (finAdeleMat m * a.val).toRows₁ = finAdeleMat m.toRows₁ * a.val :=
      rfl
    erw [firstRows, matrixRows]
    change ((fromRows p (0 : Matrix Unit _ E)).map (algebraMap E (𝔸f E))) * a.val =
      fromRows (finAdeleMat p * a.val) 0
    rw [fromRows_map, fromRows_mul, Matrix.map_zero, Matrix.zero_mul]
    exact map_zero _)
  simp only [card_fin, card_sum] at n n₁ n₂
  have L (z : s = 0) := eq_of_le_of_finrank_eq inf_le_left (n₁ ▸ z ▸ n₂)
  have ⟨B, G⟩ := minorNorm_sq_le_linkDiscSq_mul hs h hc hq u g (L · ▸ n₁) (by order) (.of_ker_le_bot
    fun t _ ↦ o t (by simp_all [l _])) p₄ (by simp [← Matrix.mul_assoc, ← Matrix.map_mul, hl])
  refine (sublatticeDisc_mul_index_sq_le _ _ _ n le_rfl a (D :=
    S.linkDiscSq m a) (by simp [← genIndex_algebraMap, RingHom.map_det, linkDiscSq,
    hQ]) (by simp [linkDiscSq, hQ ▸ det_gram_linkMetric_ne_zero b, hQ, genIndex.apply_ne_zero_iff])
    (e' ▸ by tauto) fun j ↦ e' ▸ ⟨_, fun _ ↦ hn.neg _ j, congr($(xRows_conjTranspose_mul_eq h₁
    (by simp [*, ← Matrix.mul_assoc, ← Matrix.map_mul]))ᵀ j)⟩
    ).elim fun X Y ↦ ⟨Y, s, _, _, _, y, v, z, by omega, by omega, L, k, l', k ▸ o', k', p₂, ?_⟩
  unfold linkDiscSq at *; grw [← mul_le_mul_iff_left₀ (pow_pos hc.minorNorm_pos 2), mul_pow,
    mul_right_comm (_ ^ 2), mul_assoc, G, ← q, ← q₁, ← q₂, mul_pow, X,
    classGauge]; apply le_of_eq; clear * - w; grind-linarith

omit [StablyUnram E] hs h hc hq in
private lemma linkMetric_diagonal_change :
    let Q := diagonal (S.linkForm.diag / S.linkMetric.diag)
    S.linkMetric * Q = S.linkForm ∧ Qᴴ * S.linkForm = (2 : E) ^ 2 • S.linkMetric := by
  dsimp only
  have gram :
      (zFormPair (S.ratMiddle E))ᴴ * zFormPair (S.ratMiddle E) =
        let B := (0 : Matrix 𝔰.κ 𝔰.κ E).fromBlocks 0 0 (of fun _ _ : Unit ↦ (S.N : E) ^ 2)
        B.fromBlocks 0 0 B := by
    rw [zFormPair, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1 <;> ext (i | i) (j | j) <;>
      simp [middleGram, Matrix.toRows₂, Matrix.mul_apply, pow_two]
  have metric : S.linkMetric.IsDiag := by
    rw [linkMetric, gram]
    simp [middleGram, IsDiag, Pairwise]
  have form : S.linkForm.IsDiag := by simp [Filling.linkForm, middleGram, IsDiag, Pairwise]
  have primeNe : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  have negOne_add_two : (-1 : E) + 2 = 1 := by ring
  have diagonalNonzero (i : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) :
      S.linkMetric.diag i ≠ 0 := by
    rw [diag_apply, linkMetric, gram]
    rcases i with ((i | i) | (i | i)) <;>
      simp only [middleGram, Matrix.add_apply, Matrix.smul_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₂₂, smul_eq_mul, of_apply, Matrix.one_apply_eq] <;>
      field_simp [primeNe] <;> ring_nf <;> norm_num [negOne_add_two]
  constructor
  · calc S.linkMetric * diagonal (S.linkForm.diag / S.linkMetric.diag)
        = diagonal S.linkMetric.diag * diagonal (S.linkForm.diag / S.linkMetric.diag) :=
          congrArg (· * diagonal (S.linkForm.diag / S.linkMetric.diag)) metric.diagonal_diag.symm
      _ = diagonal S.linkForm.diag := by
        rw [diagonal_mul_diagonal']
        congr 1
        funext i
        change S.linkMetric.diag i * (S.linkForm.diag i / S.linkMetric.diag i) = _
        exact mul_div_cancel₀ _ (diagonalNonzero i)
      _ = S.linkForm := form.diagonal_diag
  · rw [diagonal_conjTranspose, ← form.diagonal_diag, diagonal_mul_diagonal',
      ← metric.diagonal_diag, ← diagonal_smul]
    congr 1
    funext i
    simp only [diag_apply, linkMetric, gram]
    rcases i with ((i | i) | (i | i)) <;>
      simp [Filling.linkForm, middleGram] <;>
      field_simp [primeNe] <;> ring

omit [StablyUnram E] hs h hc hq in
private lemma abs_norm_det_smul {ι : Type} [Fintype ι] [DecidableEq ι] (a : E)
    (M : Matrix ι ι E) :
    |(Algebra.norm ℚ (a • M).det : ℝ)| =
      (∏ w : NumberField.InfinitePlace E, ‖Φ w a‖ ^ (Fintype.card ι * 2)) *
        |(Algebra.norm ℚ M.det : ℝ)| := by
  rw [Matrix.det_smul, abs_norm_eq_prod_norm_sq, abs_norm_eq_prod_norm_sq]
  simp only [map_mul, map_pow, norm_mul, norm_pow, mul_pow, ← pow_mul, Finset.prod_mul_distrib]

/-- For γ, γ' of level j over one agreeing s with `Filling.FixesNormAtLeast` s x, some i has
|κ| ≤ dim T° + i + (j−ϱ)₊ (T° = `commonLink` γ γ'), is 0
only for equal links, and P(γ,γ')P(γ',γ)x'² ≤ (2/g)^(2if)·G(γ)G(γ') (P = `Filling.pairInvariant`,
G = `Filling.classGauge` j c c'); x' = x if j > ϱ and i = 0, else 1. -/
lemma pairInvariant_mul_le (h' : γ' ∈ S.termsOver c s c') (hd : S.HasLevel j γ') : ∃ i, 𝔰.k ≤
  finrank E (commonLink γ γ') + i + (j - 𝔰.ϱ) ∧ (i = 0 → link γ = link γ') ∧
  S.pairInvariant c c' γ γ' * S.pairInvariant c c' γ' γ * (if 𝔰.ϱ < j ∧ i = 0 then x else 1) ^ 2 ≤
  (2 / S.g) ^ (2 * i * numInfPlaces E) * (S.classGauge j c c' γ * S.classGauge j c c' γ') := by
  obtain ⟨⟨-, _, _, _, _, y, v, z, rfl, r, _, e, e₆, -, e₇, ⟨_, _, _, w, a, i, k⟩, h₉⟩, -, _, _, _,
    _, y', v', _, rfl, -, _, _, y₂, h₇, -, ⟨_, _, _, u, b, l, k'⟩, h₉'⟩ :=
    exists_link_split_le_classGauge hs h hc hq γ',
    inf_comm (link γ) _ ▸ exists_link_split_le_classGauge hs h' hd hq γ
  exists _, r, by grind
  let Q := diagonal (S.linkForm.diag / S.linkMetric.diag)
  obtain ⟨metricQ, adjointQ⟩ := linkMetric_diagonal_change (S := S)
  change S.linkMetric * Q = S.linkForm at metricQ
  change Qᴴ * S.linkForm = (2 : E) ^ 2 • S.linkMetric at adjointQ
  let left := (S.g⁻¹ : E) • y
  have cross : leftᴴ * S.linkMetric * (Q * y') = leftᴴ * S.linkForm * y' := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc S.linkMetric Q, metricQ]
  have rightGram : (Q * y')ᴴ * S.linkMetric * (Q * y') =
      (2 : E) ^ 2 • (y'ᴴ * S.linkMetric * y') := by
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S.linkMetric Q,
      metricQ, ← Matrix.mul_assoc Qᴴ S.linkForm, adjointQ, Matrix.smul_mul, Matrix.mul_smul]
  have L (ne : (leftᴴ * S.linkForm * y').det ≠ 0)
      (integral : IsIntMatrix (Ô E) (vᴴ * (finAdeleMat (leftᴴ * S.linkForm * y') * v'.val))) :=
    liouville_gram S.linkMetric_posDef left (Q * y') v v'
      (cross.symm ▸ ne) zero_le_one
      (fun unit ↦ one_le_genIndex (IsIntMatrix.det_mem (cross.symm ▸ integral)) unit)
  have gNe : S.g ≠ 0 := Nat.mul_ne_zero (S.levelPrime_prime 0).1.ne_zero
    (S.levelPrime_prime 1).1.ne_zero
  have scaleNe : (S.g⁻¹ : E) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 gNe)
  have leftGram : leftᴴ * S.linkMetric * left =
      (S.g⁻¹ : E) ^ 2 • (yᴴ * S.linkMetric * y) := by
    dsimp only [left]
    simp only [conjTranspose_smul, star_inv₀, star_natCast, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pow_two]
  rw [leftGram, rightGram, abs_norm_det_smul, abs_norm_det_smul] at L
  simp only [map_pow, map_inv₀, map_natCast, map_ofNat, Complex.norm_natCast, norm_inv,
    norm_pow, Complex.norm_two, Finset.prod_const, Finset.card_univ, ← pow_mul] at L
  have scaleGram : leftᴴ * S.linkForm * y' = star (S.g⁻¹ : E) • (yᴴ * S.linkForm * y') := by
    dsimp only [left]
    simp only [conjTranspose_smul, Matrix.smul_mul]
  have crossNe : (leftᴴ * S.linkForm * y').det ≠ 0 := by
    intro detZero
    obtain ⟨t, ht, vanishes⟩ := exists_mulVec_eq_zero_iff.2 detZero
    rw [scaleGram, smul_mulVec] at vanishes
    have zero : (yᴴ * S.linkForm * y') *ᵥ t = 0 :=
      (smul_eq_zero.1 vanishes).resolve_left (star_ne_zero.2 scaleNe)
    exact ht (h₇ t ⟨mem_link_iff_orthogonal.2 (by
      simp [← e₇, star_mulVec_dotProduct, ← Matrix.mul_assoc, zero,
        gram_linkForm_eq_zero_of_le_link _ y₂, e]), y₂ ⟨t, rfl⟩⟩)
  have unitBound := L crossNe
    (by simpa [gram_linkForm_eq_zero_of_le_link e₆, gram_linkForm_eq_zero_of_le_link (γ := γ'),
    ← finAdeleMat_conjTranspose, ← Matrix.map_mul, *, ← (finAdeleMat _).mul_assoc, -Nat.cast_mul]
    using (congr($kᴴ * finAdeleMat ((S.g⁻¹ : E) • S.linkForm) * $k').subst (by
    convert ((i.isInt_conjTranspose.mul S.isUnimodular_latMiddle.splitGram.isIntMatrix).mul
      ((S.principalLevel_eq_unitaryLevel.le (mul_inv_cancel s ▸ termsOver.mul h
      (termsOver.inv h'))).2.mul l)).neg
    simpa [Matrix.map_sub, Units.smul_def, smul_sub, coe_termPosition, classCoord, gIdele,
      finAdeleMat_conjTranspose, -map_mul, map_splitGram_ratMiddle, ← classCoord_conj_splitGram c,
      fromBlocks_smul] using congr(wᴴ * finAdeleMat ($(gram_linkMatrix_mul a b ..)) * u))))
  rw [one_pow] at unitBound
  apply le_of_sq_le_sq
  · simp_rw [linkDiscSq, classGauge, termDiscNorm, abs_norm_eq_prod_norm_sq, mul_pow] at h₉ h₉' ⊢
    grw [← h₉, ← h₉', ← mul_one (_ ^ 2), unitBound]
    simp only [card_fin, abs_norm_eq_prod_norm_sq]
    ring_nf
    rfl
  · apply mul_nonneg (by positivity)
    apply mul_nonneg <;> unfold classGauge termDiscNorm minorNorm <;> positivity

end Filling

end GRH
