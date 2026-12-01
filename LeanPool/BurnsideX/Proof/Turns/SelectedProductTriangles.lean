/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProductTriangles

/-! # The actual selected product tuple at a known cancellation seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Retain the identity of the selected triangle when its full cancellation
is already known. The cancellation component is the SAME group word made
from the literal seam, so additional properties of this selected tuple can
be used afterwards. No property of arbitrary admissible triangles is inferred. -/
theorem exists_selected_triangle_after_known_cancellation {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n i)
    (hB : B ∈ canonicalWords n i) (P Q X : List (Fin m × Bool))
    (hleft : A.toWord = P ++ X) (hright : B.toWord = FreeGroup.invRev X ++ Q)
    (hred : FreeGroup.IsReduced (P ++ Q)) :
    ∃ p q d₁ d₂ d₃ : FreeGroup (Fin m),
      triangles i A B = (p, q, FreeGroup.mk X, d₁, d₂, d₃) ∧
      IsCanonicalTriangle n i d₁ d₂ d₃ ∧
      p.toWord ++ d₁.toWord = P ∧ d₂.toWord ++ q.toWord = Q ∧
      (rankCanonicalForm n i (A * B)).toWord = p.toWord ++ d₃.toWord ++ q.toWord := by
  rcases hselected : triangles i A B with ⟨p, q, Y, d₁, d₂, d₃⟩
  have hreal := (hcore.triangle A hA B hB).1
  rw [hselected] at hreal
  obtain ⟨htri, hleft', hright', hred', hprod⟩ :=
    (triangleRealizes_iff n i A B p q Y d₁ d₂ d₃).mp hreal
  have hY : Y.toWord = X := by
    apply maximal_cancellation_unique A B (p.toWord ++ d₁.toWord)
      (d₂.toWord ++ q.toWord) Y.toWord P Q X hleft'
    · simpa only [FreeGroup.toWord_inv, List.append_assoc] using hright'
    · simpa only [List.append_assoc] using hred'
    · exact hleft
    · exact hright
    · exact hred
  have hYgroup : Y = FreeGroup.mk X := by
    rw [← hY, FreeGroup.mk_toWord]
  refine ⟨p, q, d₁, d₂, d₃, ?_, htri, ?_, ?_, hprod⟩
  · simp only [hYgroup]
  · apply List.append_cancel_right (bs := X)
    simpa only [hY] using hleft'.symm.trans hleft
  · apply List.append_cancel_left (as := FreeGroup.invRev X)
    simpa only [FreeGroup.toWord_inv, hY, List.append_assoc] using hright'.symm.trans hright

end BurnsideX.Proof
