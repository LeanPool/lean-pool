/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProductPreparation
public import LeanPool.BurnsideX.Proof.Rank.TriangleSymmetry

/-! # The opposite orientation of periodic product preparation -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- When the right periodic input is longer, reverse the whole product and
apply the proved forward preparation. Its actual left maximal occurrence
becomes the shorter right input. The returned sides have reversed orientation. -/
theorem exists_periodic_product_preparation_inverse (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a L R A : FreeGroup (Fin m)) (a₂ a₃ T : List (Fin m × Bool))
    (ha : a ^ n ∈ relators n r) (ha₂ : a₂ <:+ a.toWord) (ha₃ : a₃ <:+ a.toWord)
    (M K : ℕ)
    (hright : ∃ C ∈ canonicalWords n (r - 1),
      (R⁻¹).toWord ++ a₃ ++ (List.replicate K a.toWord).flatten <+: C.toWord)
    (hA : A ∈ canonicalWords n (r - 1))
    (hmax : IsMaximalRankOccurrence n r A L.toWord
      (a₂ ++ (List.replicate M a.toWord).flatten) T)
    (hlong : 30 * a.toWord.length ≤
      (a₂ ++ (List.replicate M a.toWord).flatten).length)
    (hgap : (a₂ ++ (List.replicate M a.toWord).flatten).length +
      15 * a.toWord.length ≤ (a₃ ++ (List.replicate K a.toWord).flatten).length) :
    ∃ p q d₁ d₂ d₃ : FreeGroup (Fin m), ∃ w₀ : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      L.toWord = p.toWord ++ d₁.toWord ∧
      q.toWord = FreeGroup.invRev w₀ ++ R.toWord ∧
      FreeGroup.invRev (a₂ ++ (List.replicate M a.toWord).flatten) ++
          d₂.toWord ++ q.toWord =
        FreeGroup.invRev (a₃ ++ (List.replicate K a.toWord).flatten) ++ R.toWord ∧
      (rankCanonicalForm n (r - 1)
        ((L * FreeGroup.mk a₂ * a ^ M) * (R⁻¹ * FreeGroup.mk a₃ * a ^ K)⁻¹)).toWord =
          p.toWord ++ d₃.toWord ++ q.toWord ∧
      w₀ <+: a₃ ++ (List.replicate K a.toWord).flatten ∧
      (a₃ ++ (List.replicate K a.toWord).flatten).length <
        w₀.length + (a₂ ++ (List.replicate M a.toWord).flatten).length +
          15 * a.toWord.length := by
  have hmax' : IsMaximalRankOccurrence n r A ((L⁻¹)⁻¹).toWord
      (a₂ ++ (List.replicate M a.toWord).flatten) T := by
    simpa only [inv_inv] using hmax
  obtain ⟨P, Q, e₁, e₂, e₃, w₀, htri, hP, hwhole, hQ, hprod, hw₀, hlen⟩ :=
    exists_periodic_product_preparation m n hm hn hbound r hr hprev
      a R⁻¹ L⁻¹ A a₃ a₂ T ha ha₃ ha₂ K M hright hA hmax' hlong hgap
  refine ⟨Q⁻¹, P⁻¹, e₂⁻¹, e₁⁻¹, e₃⁻¹, w₀, htri.reverse hprev, ?_, ?_, ?_, ?_, hw₀, hlen⟩
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev] using (congrArg FreeGroup.invRev hQ).symm
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hP
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc] using congrArg FreeGroup.invRev hwhole
  · let X := L * FreeGroup.mk a₂ * a ^ M
    let Y := R⁻¹ * FreeGroup.mk a₃ * a ^ K
    have hcanonical : (rankCanonicalForm n (r - 1) (X * Y⁻¹))⁻¹ =
        rankCanonicalForm n (r - 1) (Y * X⁻¹) := by
      rw [← (hprev (r - 1) le_rfl).inv]
      simp only [mul_inv_rev, inv_inv]
    have hword : (rankCanonicalForm n (r - 1) (X * Y⁻¹))⁻¹.toWord =
        P.toWord ++ e₃.toWord ++ Q.toWord := by
      rw [hcanonical]
      simpa only [X, Y, inv_inv] using hprod
    simpa only [X, Y, FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc] using congrArg FreeGroup.invRev hword

end BurnsideX.Proof
