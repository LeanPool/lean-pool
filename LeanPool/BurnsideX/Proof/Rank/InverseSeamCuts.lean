/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryStageInterface
public import LeanPool.BurnsideX.ART.Word.PartialCancellation
public import LeanPool.BurnsideX.ART.Word.SeamFolding

/-! # Full cancellation locates the two inverse-product seam folds -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- For the actual inverse product can(A B) B⁻¹, the common-prefix fold
leaves the raw first side inside that inverse product's output side.
Full cancellation bounds both comparison cuts. -/
theorem exists_left_fold_in_inverse_seam {m n s : ℕ}
    (A B p q X M₁ M₂ M₃ C I J Y F₁ F₂ F₃ : FreeGroup (Fin m))
    (hseam : RankProductSeamHypotheses m n s A B p q X M₁ M₂ M₃)
    (hC : C = rankCanonicalForm n s (A * B))
    (hinverse : RankProductSeamHypotheses m n s C B⁻¹ I J Y F₁ F₂ F₃)
    (hreturn : rankCanonicalForm n s (C * B⁻¹) = A) :
    ∃ w d e : List (Fin m × Bool),
      M₁.toWord = w ++ d ∧ M₃.toWord = w ++ e ∧ d <:+: F₃.toWord := by
  have hCword : C.toWord = p.toWord ++ M₃.toWord ++ q.toWord := by
    rw [hC]
    exact hseam.output
  have hout : A.toWord = I.toWord ++ F₃.toWord ++ J.toWord := by
    simpa only [hreturn] using hinverse.output
  have hleft : A.toWord = (p.toWord ++ M₁.toWord) ++ X.toWord := hseam.left
  have hright : B.toWord = FreeGroup.invRev X.toWord ++ (M₂.toWord ++ q.toWord) := by
    simpa only [FreeGroup.toWord_inv, List.append_assoc] using hseam.right
  have hred : FreeGroup.IsReduced ((p.toWord ++ M₁.toWord) ++ (M₂.toWord ++ q.toWord)) := by
    simpa only [List.append_assoc] using hseam.reduced
  have hJA : J.toWord <:+ A.toWord := ⟨I.toWord ++ F₃.toWord, hout.symm⟩
  have hJB : J.toWord <:+ B⁻¹.toWord :=
    ⟨Y⁻¹.toWord ++ F₂.toWord, hinverse.right.symm⟩
  have hJinv : FreeGroup.invRev J.toWord <+: B.toWord := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_invRev] using invRev_isSuffix hJB
  have hJX := matching_suffix_isSuffix_full_cancellation A B
    (p.toWord ++ M₁.toWord) (M₂.toWord ++ q.toWord) X.toWord J.toWord
    hleft hright hred hJA hJinv
  have hqC : q.toWord <:+ C.toWord := ⟨p.toWord ++ M₃.toWord, hCword.symm⟩
  have hqB : q.toWord <:+ B.toWord :=
    ⟨X⁻¹.toWord ++ M₂.toWord, hseam.right.symm⟩
  have hqInv : FreeGroup.invRev q.toWord <+: B⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv] using invRev_isSuffix hqB
  have hqY := matching_suffix_isSuffix_full_cancellation C B⁻¹
    (I.toWord ++ F₁.toWord) (F₂.toWord ++ J.toWord) Y.toWord q.toWord
    hinverse.left
    (by simpa only [FreeGroup.toWord_inv, List.append_assoc] using hinverse.right)
    (by simpa only [List.append_assoc] using hinverse.reduced) hqC hqInv
  have hI : I.toWord <+: p.toWord ++ M₃.toWord ++ q.toWord :=
    ⟨F₁.toWord ++ Y.toWord, by
      simpa only [List.append_assoc] using hinverse.left.symm.trans hCword⟩
  have hIle : I.toWord.length ≤ p.toWord.length + M₃.toWord.length := by
    have hlen := congrArg List.length (hinverse.left.symm.trans hCword)
    have hqle := hqY.length_le
    simp only [List.length_append] at hlen
    omega
  exact exists_prefix_fold_in_comparison_middle p.toWord M₁.toWord X.toWord
    M₃.toWord q.toWord I.toWord F₃.toWord J.toWord
    (hseam.left.symm.trans hout) hI hIle hJX.length_le

/-- The actual product A⁻¹ can(A B) supplies the dual common-suffix fold.
The retained prefix is inside the old cancellation, and the comparison
suffix cannot enter the retained original prefix. -/
theorem exists_right_fold_in_inverse_seam {m n s : ℕ}
    (A B p q X M₁ M₂ M₃ C I J Y F₁ F₂ F₃ : FreeGroup (Fin m))
    (hseam : RankProductSeamHypotheses m n s A B p q X M₁ M₂ M₃)
    (hC : C = rankCanonicalForm n s (A * B))
    (hinverse : RankProductSeamHypotheses m n s A⁻¹ C I J Y F₁ F₂ F₃)
    (hreturn : rankCanonicalForm n s (A⁻¹ * C) = B) :
    ∃ w d e : List (Fin m × Bool),
      M₂.toWord = d ++ w ∧ M₃.toWord = e ++ w ∧ d <:+: F₃.toWord := by
  have hCword : C.toWord = p.toWord ++ M₃.toWord ++ q.toWord := by
    rw [hC]
    exact hseam.output
  have hout : B.toWord = I.toWord ++ F₃.toWord ++ J.toWord := by
    simpa only [hreturn] using hinverse.output
  have hleft : A.toWord = (p.toWord ++ M₁.toWord) ++ X.toWord := hseam.left
  have hright : B.toWord = FreeGroup.invRev X.toWord ++ (M₂.toWord ++ q.toWord) := by
    simpa only [FreeGroup.toWord_inv, List.append_assoc] using hseam.right
  have hred : FreeGroup.IsReduced ((p.toWord ++ M₁.toWord) ++ (M₂.toWord ++ q.toWord)) := by
    simpa only [List.append_assoc] using hseam.reduced
  have hIA : I.toWord <+: A⁻¹.toWord := ⟨F₁.toWord ++ Y.toWord, by
    simpa only [List.append_assoc] using hinverse.left.symm⟩
  have hIB : I.toWord <+: B.toWord := ⟨F₃.toWord ++ J.toWord, by
    simpa only [List.append_assoc] using hout.symm⟩
  have hIinv : FreeGroup.invRev I.toWord <:+ A.toWord := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_invRev] using invRev_isPrefix hIA
  have hIX := matching_suffix_isSuffix_full_cancellation A B
    (p.toWord ++ M₁.toWord) (M₂.toWord ++ q.toWord) X.toWord
    (FreeGroup.invRev I.toWord) hleft hright hred hIinv
    (by simpa only [FreeGroup.invRev_invRev] using hIB)
  have hpA : p.toWord <+: A.toWord := ⟨M₁.toWord ++ X.toWord, by
    simpa only [List.append_assoc] using hseam.left.symm⟩
  have hpC : p.toWord <+: C.toWord := ⟨M₃.toWord ++ q.toWord, by
    simpa only [List.append_assoc] using hCword.symm⟩
  have hpInv : FreeGroup.invRev p.toWord <:+ A⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv] using invRev_isPrefix hpA
  have hpY := matching_suffix_isSuffix_full_cancellation A⁻¹ C
    (I.toWord ++ F₁.toWord) (F₂.toWord ++ J.toWord) Y.toWord
    (FreeGroup.invRev p.toWord) hinverse.left
    (by simpa only [FreeGroup.toWord_inv, List.append_assoc] using hinverse.right)
    (by simpa only [List.append_assoc] using hinverse.reduced) hpInv
    (by simpa only [FreeGroup.invRev_invRev] using hpC)
  have hJ : J.toWord <:+ p.toWord ++ M₃.toWord ++ q.toWord :=
    ⟨Y⁻¹.toWord ++ F₂.toWord, hinverse.right.symm.trans hCword⟩
  have hJle : J.toWord.length ≤ M₃.toWord.length + q.toWord.length := by
    have hlen := congrArg List.length (hinverse.right.symm.trans hCword)
    have hple := hpY.length_le
    simp only [List.length_append, FreeGroup.toWord_inv, FreeGroup.invRev_length] at hlen hple
    omega
  have hIle : I.toWord.length ≤ X⁻¹.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hIX.length_le
  exact exists_suffix_fold_in_comparison_middle X⁻¹.toWord M₂.toWord q.toWord
    p.toWord M₃.toWord I.toWord F₃.toWord J.toWord
    (hseam.right.symm.trans hout) hJ hJle hIle

end BurnsideX.Proof
