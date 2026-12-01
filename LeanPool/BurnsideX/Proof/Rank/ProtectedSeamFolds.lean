/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryStageInterface
public import LeanPool.BurnsideX.ART.Rank.TriangleFolding

/-! # Protecting the selected old boundary in literal product folds -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A strict old prefix boundary truncates a full fold, keeping one extra
letter if necessary. The ordinary residual stays in its comparison word. -/
theorem exists_protected_left_seam_fold {m n s : ℕ}
    (A B p q X M₁ M₂ M₃ p₀ e₁ F : FreeGroup (Fin m))
    (hseam : RankProductSeamHypotheses m n s A B p q X M₁ M₂ M₃)
    (hold : A.toWord = p₀.toWord ++ e₁.toWord ++ X.toWord)
    (hp : p.toWord <+: p₀.toWord) (hpne : p ≠ p₀)
    (hfold : ∃ w d e : List (Fin m × Bool),
      M₁.toWord = w ++ d ∧ M₃.toWord = w ++ e ∧ d <:+: F.toWord) :
    ∃ P d N : FreeGroup (Fin m),
      A.toWord = P.toWord ++ d.toWord ++ X.toWord ∧
      FreeGroup.IsReduced (P.toWord ++ d.toWord ++ M₂.toWord ++ q.toWord) ∧
      (rankCanonicalForm n s (A * B)).toWord = P.toWord ++ N.toWord ++ q.toWord ∧
      N.toWord <:+: M₃.toWord ∧ P.toWord <+: p₀.toWord ∧ (P = p₀ → p = p₀) ∧
      (d.toWord <:+: F.toWord ∨ ∃ x : Fin m × Bool, d.toWord = x :: e₁.toWord) := by
  obtain ⟨U, hU⟩ := hp
  have hM₁ : M₁.toWord = U ++ e₁.toWord := by
    apply List.append_cancel_right (bs := X.toWord)
    apply List.append_cancel_left (as := p.toWord)
    simpa only [← hU, List.append_assoc] using hseam.left.symm.trans hold
  have hUne : U ≠ [] := by
    intro hu
    apply hpne
    apply FreeGroup.toWord_injective
    simpa only [hu, List.append_nil] using hU
  obtain ⟨w, d, e, hraw, hout, hdf⟩ := hfold
  obtain ⟨z, D, N, hzw, hD, hN, hNM, hlength, hcases⟩ :=
    TriangleFolding.exists_prefix_fold_preserving_boundary U e₁.toWord w M₃.toWord
      hUne ⟨d, hraw.symm.trans hM₁⟩ ⟨e, hout.symm⟩
  have hzlen : z.length < U.length := by
    have hlen := congrArg List.length hD
    simp only [List.length_append] at hlen
    omega
  have hzU : z <+: U := List.prefix_of_prefix_length_le
    ⟨D, hD.symm⟩ (List.prefix_append U e₁.toWord) hzlen.le
  have hAword : A.toWord = (p.toWord ++ z) ++ D ++ X.toWord := by
    rw [hseam.left, hM₁, hD]
    simp only [List.append_assoc]
  have hred : FreeGroup.IsReduced ((p.toWord ++ z) ++ D ++ X.toWord) := by
    rw [← hAword]
    exact FreeGroup.isReduced_toWord
  have hPword : (FreeGroup.mk (p.toWord ++ z)).toWord = p.toWord ++ z := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append.left_of_append]
  have hDword : (FreeGroup.mk D).toWord = D := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append.right_of_append]
  have hNred : FreeGroup.IsReduced (z ++ N) := by
    rw [← hN]
    exact FreeGroup.isReduced_toWord
  have hNword : (FreeGroup.mk N).toWord = N := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hNred.right_of_append]
  refine ⟨FreeGroup.mk (p.toWord ++ z), FreeGroup.mk D, FreeGroup.mk N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPword, hDword]
    exact hAword
  · rw [hPword, hDword]
    have h := hseam.reduced
    rw [hM₁, hD] at h
    simpa only [List.append_assoc] using h
  · rw [hPword, hNword, hseam.output, hN]
    simp only [List.append_assoc]
  · rw [hNword]
    exact hNM.isInfix
  · rw [hPword]
    obtain ⟨T, hT⟩ := hzU
    exact ⟨T, by rw [← hU, ← hT, List.append_assoc]⟩
  · intro heq
    have hlen := congrArg (fun t : FreeGroup (Fin m) => t.toWord.length) heq
    rw [hPword, ← hU] at hlen
    simp only [List.length_append] at hlen
    omega
  · rw [hDword]
    rcases hcases with hsame | ⟨x, hx⟩
    · subst z
      have hDd : D = d := List.append_cancel_left
        (hD.symm.trans (hM₁.symm.trans hraw))
      exact Or.inl (by rw [hDd]; exact hdf)
    · exact Or.inr ⟨x, hx⟩

/-- The suffix construction preserves the same old right boundary and
keeps the already-folded left side literally unchanged. -/
theorem exists_protected_right_seam_fold {m n s : ℕ}
    (A B p q X M₁ M₂ M₃ q₀ e₂ F : FreeGroup (Fin m))
    (hseam : RankProductSeamHypotheses m n s A B p q X M₁ M₂ M₃)
    (hold : B.toWord = X⁻¹.toWord ++ e₂.toWord ++ q₀.toWord)
    (hq : q.toWord <:+ q₀.toWord) (hqne : q ≠ q₀)
    (hfold : ∃ w d e : List (Fin m × Bool),
      M₂.toWord = d ++ w ∧ M₃.toWord = e ++ w ∧ d <:+: F.toWord) :
    ∃ Q d N : FreeGroup (Fin m),
      B.toWord = X⁻¹.toWord ++ d.toWord ++ Q.toWord ∧
      FreeGroup.IsReduced (p.toWord ++ M₁.toWord ++ d.toWord ++ Q.toWord) ∧
      (rankCanonicalForm n s (A * B)).toWord = p.toWord ++ N.toWord ++ Q.toWord ∧
      N.toWord <:+: M₃.toWord ∧ Q.toWord <:+ q₀.toWord ∧ (Q = q₀ → q = q₀) ∧
      (d.toWord <:+: F.toWord ∨ ∃ x : Fin m × Bool, d.toWord = e₂.toWord ++ [x]) := by
  obtain ⟨U, hU⟩ := hq
  have hM₂ : M₂.toWord = e₂.toWord ++ U := by
    apply List.append_cancel_left (as := X⁻¹.toWord)
    apply List.append_cancel_right (bs := q.toWord)
    simpa only [← hU, List.append_assoc] using hseam.right.symm.trans hold
  have hUne : U ≠ [] := by
    intro hu
    apply hqne
    apply FreeGroup.toWord_injective
    simpa only [hu, List.nil_append] using hU
  obtain ⟨w, d, e, hraw, hout, hdf⟩ := hfold
  obtain ⟨z, D, N, hzw, hD, hN, hNM, hlength, hcases⟩ :=
    TriangleFolding.exists_suffix_fold_preserving_boundary U e₂.toWord w M₃.toWord
      hUne ⟨d, hraw.symm.trans hM₂⟩ ⟨e, hout.symm⟩
  have hzlen : z.length < U.length := by
    have hlen := congrArg List.length hD
    simp only [List.length_append] at hlen
    omega
  have hzU : z <:+ U := List.suffix_of_suffix_length_le
    ⟨D, hD.symm⟩ (List.suffix_append e₂.toWord U) hzlen.le
  have hBword : B.toWord = X⁻¹.toWord ++ D ++ (z ++ q.toWord) := by
    rw [hseam.right, hM₂, hD]
    simp only [List.append_assoc]
  have hred : FreeGroup.IsReduced (X⁻¹.toWord ++ D ++ (z ++ q.toWord)) := by
    rw [← hBword]
    exact FreeGroup.isReduced_toWord
  have hQword : (FreeGroup.mk (z ++ q.toWord)).toWord = z ++ q.toWord := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.right_of_append]
  have hDword : (FreeGroup.mk D).toWord = D := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append.right_of_append]
  have hNred : FreeGroup.IsReduced (N ++ z) := by
    rw [← hN]
    exact FreeGroup.isReduced_toWord
  have hNword : (FreeGroup.mk N).toWord = N := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hNred.left_of_append]
  refine ⟨FreeGroup.mk (z ++ q.toWord), FreeGroup.mk D, FreeGroup.mk N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQword, hDword]
    exact hBword
  · rw [hQword, hDword]
    have h := hseam.reduced
    rw [hM₂, hD] at h
    simpa only [List.append_assoc] using h
  · rw [hQword, hNword, hseam.output, hN]
    simp only [List.append_assoc]
  · rw [hNword]
    exact hNM.isInfix
  · rw [hQword]
    obtain ⟨T, hT⟩ := hzU
    exact ⟨T, by rw [← hU, ← hT, List.append_assoc]⟩
  · intro heq
    have hlen := congrArg (fun t : FreeGroup (Fin m) => t.toWord.length) heq
    rw [hQword, ← hU] at hlen
    simp only [List.length_append] at hlen
    omega
  · rw [hDword]
    rcases hcases with hsame | ⟨x, hx⟩
    · subst z
      have hDd : D = d := List.append_cancel_right
        (hD.symm.trans (hM₂.symm.trans hraw))
      exact Or.inl (by rw [hDd]; exact hdf)
    · exact Or.inr ⟨x, hx⟩

end BurnsideX.Proof
