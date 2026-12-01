/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-! # The canonical-subword obstruction to excessive prolongation -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every nonempty literal subword of an earlier canonical word has nontrivial
image in that rank quotient. This is IH 9 with the reduction bridge explicit. -/
theorem RankCoreHypotheses.literal_infix_quotient_ne_one {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n i) (w : List (Fin m × Bool))
    (hw : w ≠ []) (hsub : w <:+: A.toWord) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (FreeGroup.mk w) ≠ 1 := by
  have hred : FreeGroup.IsReduced w := FreeGroup.isReduced_toWord.infix hsub
  have hword : (FreeGroup.mk w).toWord = w := by rw [FreeGroup.toWord_mk, hred.reduce_eq]
  have hne : FreeGroup.mk w ≠ 1 := by
    intro heq
    have hzero := congrArg FreeGroup.toWord heq
    rw [hword, FreeGroup.toWord_one] at hzero
    exact hw hzero
  intro htrivial
  exact hcore.subword_ne_one A hA (FreeGroup.mk w) hne (by rwa [hword])
    ((QuotientGroup.eq_one_iff _).mp htrivial)

/-- The two literal seam descriptions forced by an excessive extension would
produce a nonempty quotient-trivial subword of the original canonical word.
This is the algebraic contradiction in the prolongation bound. -/
theorem canonical_triangle_overlap_impossible {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n i) (d₁ d₂ d₃ : FreeGroup (Fin m))
    (htri : IsCanonicalTriangle n i d₁ d₂ d₃) (z z' : List (Fin m × Bool))
    (hz : z ≠ []) (hseam : z' ++ d₃.toWord = z ++ d₂.toWord)
    (hsub : z' ++ d₁.toWord ++ FreeGroup.invRev z <:+: A.toWord) : False := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators (m := m) n j))
  have htriangle : f (d₁ * d₂) = f d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using
      ((isCanonicalTriangle_iff n i d₁ d₂ d₃).mp htri).2.2.2
  have hseamgroup : f (FreeGroup.mk z') * f d₃ = f (FreeGroup.mk z) * f d₂ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, map_mul] using
      congrArg (fun w => f (FreeGroup.mk w)) hseam
  have hshort : f (FreeGroup.mk z') * f d₁ = f (FreeGroup.mk z) := by
    apply mul_right_cancel (b := f d₂)
    simpa only [← htriangle, map_mul, mul_assoc] using hseamgroup
  have hwne : z' ++ d₁.toWord ++ FreeGroup.invRev z ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    have hzpos := List.length_pos_iff.mpr hz
    simp only [List.length_append, FreeGroup.invRev_length, List.length_nil] at hlen
    omega
  apply hcore.literal_infix_quotient_ne_one A hA _ hwne hsub
  change f (FreeGroup.mk (z' ++ d₁.toWord ++ FreeGroup.invRev z)) = 1
  simp only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, ← FreeGroup.inv_mk,
    map_mul, map_inv, hshort, mul_inv_cancel]

/-- The word equations created when a prolongation crosses both incoming
triangle boundaries put the forbidden trivial subword inside the original
canonical word. The occurrence position is preserved throughout the argument. -/
theorem triangle_overlap_cannot_cross_original_context {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n i) (P u R : List (Fin m × Bool))
    (d₁ d₂ d₃ : FreeGroup (Fin m)) (htri : IsCanonicalTriangle n i d₁ d₂ d₃)
    (hword : A.toWord = P ++ d₁.toWord ++ u ++ R)
    (z z' : List (Fin m × Bool)) (hz : z ≠ [])
    (hzsuffix : z <:+ FreeGroup.invRev u)
    (hseam : z' ++ d₃.toWord = z ++ d₂.toWord)
    (hcontext : z ++ d₂.toWord <:+ P ++ d₃.toWord) : False := by
  obtain ⟨L, hL⟩ := hcontext
  have hP : P = L ++ z' := by
    apply List.append_cancel_right (bs := d₃.toWord)
    simpa only [← hseam, List.append_assoc] using hL.symm
  have hzinv : FreeGroup.invRev z <+: u := by
    simpa only [FreeGroup.invRev_invRev] using invRev_isSuffix hzsuffix
  obtain ⟨T, hT⟩ := hzinv
  apply canonical_triangle_overlap_impossible hcore A hA d₁ d₂ d₃ htri z z' hz hseam
  refine ⟨L, T ++ R, ?_⟩
  simp only [hword, hP, ← hT, List.append_assoc]

end BurnsideX.Proof
