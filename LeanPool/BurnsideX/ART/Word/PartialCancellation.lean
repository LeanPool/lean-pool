/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Cancellation
public import LeanPool.BurnsideX.ART.Word.Inverse

/-!
# Partial matching cancellation inside full cancellation

A partial matching word extends to a full reduced cancellation, so uniqueness
places it inside every full cancellation. Aligned periodic tails and proper
right-context bounds follow without any rank-theoretic assumptions.
-/

@[expose] public section

namespace ART

/-- Every explicitly matching suffix is contained in the full cancellation.
Extend the matching cancellation to a reduced residual decomposition, then
use uniqueness of the full cancellation. -/
theorem matching_suffix_isSuffix_full_cancellation {α : Type*} [DecidableEq α]
    (A B : FreeGroup α) (P Q X Y : List (α × Bool))
    (hA : A.toWord = P ++ X) (hB : B.toWord = FreeGroup.invRev X ++ Q)
    (hred : FreeGroup.IsReduced (P ++ Q))
    (hY : Y <:+ A.toWord) (hYinv : FreeGroup.invRev Y <+: B.toWord) : Y <:+ X := by
  obtain ⟨S, hS⟩ := hY
  obtain ⟨T, hT⟩ := hYinv
  have hSred : FreeGroup.IsReduced S := by
    have hAred : FreeGroup.IsReduced A.toWord := FreeGroup.isReduced_toWord
    exact hAred.infix ⟨[], Y, by simpa only [List.nil_append] using hS⟩
  have hTred : FreeGroup.IsReduced T := by
    have hBred : FreeGroup.IsReduced B.toWord := FreeGroup.isReduced_toWord
    exact hBred.infix ⟨FreeGroup.invRev Y, [], by simpa only [List.append_nil] using hT⟩
  obtain ⟨P', Q', Z, hSZ, hTZ, hred'⟩ :=
    exists_reduced_mul_decomposition S T hSred hTred
  have hA' : A.toWord = P' ++ (Z ++ Y) := by
    simp only [← hS, hSZ, List.append_assoc]
  have hB' : B.toWord = FreeGroup.invRev (Z ++ Y) ++ Q' := by
    simp only [← hT, hTZ, FreeGroup.invRev_append, List.append_assoc]
  have hX := maximal_cancellation_unique A B P Q X P' Q' (Z ++ Y)
    hA hB hred hA' hB' hred'
  exact ⟨Z, hX.symm⟩

/-- Two nonempty suffixes of one word cannot meet without cancellation
when the second is inverted. This detects the free boundary needed when
selecting a maximal periodic prefix. -/
theorem not_isReduced_append_inv_of_common_suffix {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (M W : List (α × Bool))
    (hMne : M ≠ []) (hane : a ≠ 1) (hM : M <:+ W) (ha : a.toWord <:+ W) :
    ¬FreeGroup.IsReduced (M ++ a⁻¹.toWord) := by
  intro hred
  have hMword : (FreeGroup.mk M).toWord = M := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append]
  have hno (Z : List (α × Bool)) (hZM : Z <:+ M) (hZa : Z <:+ a.toWord) : Z = [] := by
    have hZword : Z <:+ (FreeGroup.mk M).toWord := by simpa only [hMword] using hZM
    have hZinv : FreeGroup.invRev Z <+: a⁻¹.toWord := by
      simpa only [FreeGroup.toWord_inv] using invRev_isSuffix hZa
    have hzero := matching_suffix_isSuffix_full_cancellation (FreeGroup.mk M) a⁻¹
      M a⁻¹.toWord [] Z (by simpa only [List.append_nil] using hMword)
        (by simp only [FreeGroup.invRev, List.map_nil, List.reverse_nil, List.nil_append])
        hred hZword hZinv
    exact List.length_eq_zero_iff.mp
      (by have h := hzero.length_le; simp only [List.length_nil] at h; omega)
  by_cases hlen : M.length ≤ a.toWord.length
  · exact hMne (hno M (List.suffix_refl _) (List.suffix_of_suffix_length_le hM ha hlen))
  · have hwordne : a.toWord ≠ [] := fun hz => hane (FreeGroup.toWord_eq_nil_iff.mp hz)
    exact hwordne (hno a.toWord (List.suffix_of_suffix_length_le ha hM (by omega))
      (List.suffix_refl _))

/-- Two aligned periodic tails guarantee cancellation of their entire
shorter common part, in addition to the displayed common cap. -/
theorem cancellation_length_ge_aligned_periodic_tails {α : Type*} [DecidableEq α]
    (A B : FreeGroup α) (L U Y V R a P Q X : List (α × Bool))
    (hleft : A.toWord = L ++ U ++ FreeGroup.invRev Y)
    (hright : B.toWord = Y ++ V ++ R)
    (J K : ℕ) (hU : FreeGroup.invRev U <+: (List.replicate J a).flatten)
    (hV : V <+: (List.replicate K a).flatten)
    (hA : A.toWord = P ++ X) (hB : B.toWord = FreeGroup.invRev X ++ Q)
    (hred : FreeGroup.IsReduced (P ++ Q)) :
    Y.length + min U.length V.length ≤ X.length := by
  have hUcommon := hU.trans (flatten_replicate_prefix a (show J ≤ J + K by omega))
  have hVcommon := hV.trans (flatten_replicate_prefix a (show K ≤ J + K by omega))
  have hcommon : ∃ C : List (α × Bool), C <+: FreeGroup.invRev U ∧ C <+: V ∧
      C.length = min U.length V.length := by
    by_cases hlen : U.length ≤ V.length
    · refine ⟨FreeGroup.invRev U, List.prefix_refl _, ?_, ?_⟩
      · apply List.prefix_of_prefix_length_le hUcommon hVcommon
        simpa only [FreeGroup.invRev_length] using hlen
      · simp only [FreeGroup.invRev_length, min_eq_left hlen]
    · refine ⟨V, ?_, List.prefix_refl _, ?_⟩
      · apply List.prefix_of_prefix_length_le hVcommon hUcommon
        simp only [FreeGroup.invRev_length]
        omega
      · exact (min_eq_right (by omega : V.length ≤ U.length)).symm
  obtain ⟨C, hCU, hCV, hClen⟩ := hcommon
  have hmarkerleft : FreeGroup.invRev C ++ FreeGroup.invRev Y <:+ A.toWord := by
    obtain ⟨D, hD⟩ := invRev_isPrefix hCU
    rw [FreeGroup.invRev_invRev] at hD
    refine ⟨L ++ D, ?_⟩
    calc
      (L ++ D) ++ (FreeGroup.invRev C ++ FreeGroup.invRev Y) =
          L ++ (D ++ FreeGroup.invRev C) ++ FreeGroup.invRev Y := by
        simp only [List.append_assoc]
      _ = A.toWord := by rw [hD]; exact hleft.symm
  have hmarkerright :
      FreeGroup.invRev (FreeGroup.invRev C ++ FreeGroup.invRev Y) <+: B.toWord := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev]
    obtain ⟨D, hD⟩ := hCV
    refine ⟨D ++ R, ?_⟩
    calc
      (Y ++ C) ++ (D ++ R) = Y ++ (C ++ D) ++ R := by
        simp only [List.append_assoc]
      _ = B.toWord := by rw [hD]; exact hright.symm
  have hmarker := matching_suffix_isSuffix_full_cancellation A B P Q X
    (FreeGroup.invRev C ++ FreeGroup.invRev Y) hA hB hred hmarkerleft hmarkerright
  have hlength := hmarker.length_le
  simpa only [List.length_append, FreeGroup.invRev_length, hClen, Nat.add_comm] using hlength

/-- A final right context is a proper suffix of any prescribed right tail
whose length exceeds the whole input after the full cancellation is removed.
The second triangle can only shorten this right context further. -/
theorem right_context_proper_suffix_of_cancellation_length {α : Type*} [DecidableEq α]
    (B : FreeGroup α) (X E R S : List (α × Bool))
    (hword : B.toWord = FreeGroup.invRev X ++ E ++ R) (hS : S <:+ B.toWord)
    (hshort : B.toWord.length < X.length + S.length) :
    R <:+ S ∧ R.length < S.length := by
  have hlength := congrArg List.length hword
  simp only [List.length_append, FreeGroup.invRev_length] at hlength
  have hRshort : R.length < S.length := by omega
  have hR : R <:+ B.toWord :=
    ⟨FreeGroup.invRev X ++ E, hword.symm⟩
  exact ⟨List.suffix_of_suffix_length_le hR hS (by omega), hRshort⟩

end ART
