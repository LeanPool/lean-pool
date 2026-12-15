/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Literal bookkeeping for protected triangle folds

These facts do not select triangles or assume canonical-form properties.
They isolate the one-letter margin and the subgroup equation
preserved by a fold. Applying this rule still requires the selected rank-one
side provenance and the geometric existence argument.
-/

@[expose] public section

namespace ART.TriangleFolding

/-- When a proposed common-prefix fold reaches an incoming side boundary,
it may instead stop one letter before that boundary. The new third side is
still a suffix of its old value. -/
theorem exists_protected_prefix_fold {α : Type*} (U E W M : List α)
    (hU : U ≠ []) (hW : W <+: U ++ E) (hWM : W <+: M)
    (hreach : U.length ≤ W.length) :
    ∃ P : List α, ∃ x : α, ∃ N : List α,
      U = P ++ [x] ∧ P <+: W ∧ M = P ++ N ∧
      U ++ E = P ++ (x :: E) ∧ N <:+ M ∧
      E.length < (x :: E).length := by
  have hUW : U <+: W :=
    List.prefix_of_prefix_length_le (List.prefix_append U E) hW hreach
  have hP : U.dropLast <+: U :=
    ⟨[U.getLast hU], List.dropLast_append_getLast hU⟩
  have hPW : U.dropLast <+: W := hP.trans hUW
  obtain ⟨N, hN⟩ := hPW.trans hWM
  refine ⟨U.dropLast, U.getLast hU, N,
    (List.dropLast_append_getLast hU).symm, hPW, hN.symm, ?_, ⟨U.dropLast, hN⟩, ?_⟩
  · have h := congrArg (fun L : List α => L ++ E)
      (List.dropLast_append_getLast hU).symm
    simpa only [List.append_assoc, List.singleton_append] using h
  · simp only [List.length_cons, Nat.lt_succ_self]

/-- If the preliminary boundary was strict, the complete fold is used when
it stops before the incoming boundary. At or past the boundary, the protected
fold is used. In either case the new first side remains strictly longer than
the incoming first side. -/
theorem exists_prefix_fold_preserving_boundary {α : Type*} (U E W M : List α)
    (hU : U ≠ []) (hW : W <+: U ++ E) (hWM : W <+: M) :
    ∃ P D N : List α,
      P <+: W ∧ U ++ E = P ++ D ∧ M = P ++ N ∧ N <:+ M ∧
      E.length < D.length ∧ (P = W ∨ ∃ x, D = x :: E) := by
  by_cases hshort : W.length < U.length
  · obtain ⟨D, hD⟩ := hW
    obtain ⟨N, hN⟩ := hWM
    refine ⟨W, D, N, List.prefix_refl _, hD.symm, hN.symm, ⟨W, hN⟩, ?_, Or.inl rfl⟩
    have hlen := congrArg List.length hD
    simp only [List.length_append] at hlen
    omega
  · obtain ⟨P, x, N, _, hPW, hMN, hsplit, hNM, hlen⟩ :=
      exists_protected_prefix_fold U E W M hU hW hWM (by omega)
    exact ⟨P, x :: E, N, hPW, hsplit, hMN, hNM, hlen, Or.inr ⟨x, rfl⟩⟩

/-- The dual strict-boundary rule, with both literal suffix cuts retained. -/
theorem exists_suffix_fold_preserving_boundary {α : Type*} (U E W M : List α)
    (hU : U ≠ []) (hW : W <:+ E ++ U) (hWM : W <:+ M) :
    ∃ P D N : List α,
      P <:+ W ∧ E ++ U = D ++ P ∧ M = N ++ P ∧ N <+: M ∧
      E.length < D.length ∧ (P = W ∨ ∃ x, D = E ++ [x]) := by
  have hUrev : U.reverse ≠ [] := by
    intro h
    exact hU (List.reverse_eq_nil_iff.mp h)
  obtain ⟨P, D, N, hPW, hraw, hout, hNM, hlength, hcases⟩ :=
    exists_prefix_fold_preserving_boundary U.reverse E.reverse W.reverse M.reverse hUrev
      (by simpa only [List.reverse_append] using List.reverse_prefix.mpr hW)
      (List.reverse_prefix.mpr hWM)
  refine ⟨P.reverse, D.reverse, N.reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.reverse_reverse] using List.reverse_suffix.mpr hPW
  · simpa only [List.reverse_append, List.reverse_reverse] using congrArg List.reverse hraw
  · simpa only [List.reverse_append, List.reverse_reverse] using congrArg List.reverse hout
  · simpa only [List.reverse_reverse] using List.reverse_prefix.mpr hNM
  · simpa only [List.length_reverse] using hlength
  · rcases hcases with hsame | ⟨x, hx⟩
    · exact Or.inl (by rw [hsame, List.reverse_reverse])
    · exact Or.inr ⟨x, by rw [hx, List.reverse_cons, List.reverse_reverse]⟩

/-- Removing a literal common left segment conjugates the triangle product.
Normality, rather than equality of generating relators, preserves membership. -/
theorem fold_left_mem_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (w a b c : G) :
    (w * a) * b * (w * c)⁻¹ ∈ N ↔ a * b * c⁻¹ ∈ N := by
  constructor
  · intro h
    have hc := (inferInstance : N.Normal).conj_mem _ h w⁻¹
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_inv,
      inv_mul_cancel, mul_one] using hc
  · intro h
    have hc := (inferInstance : N.Normal).conj_mem _ h w
    simpa only [mul_inv_rev, mul_assoc] using hc

end ART.TriangleFolding
