/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core
public import LeanPool.BurnsideX.ART.Word.Cancellation

/-! # Applying a selected product triangle at a known cancellation seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- When an explicit seam removes the full free cancellation, the selected
product triangle splits exactly the two remaining inputs. This does not choose
a different triangle or assume its cancellation word matches by convention. -/
theorem exists_triangle_after_known_cancellation {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n i)
    (hB : B ∈ canonicalWords n i) (P Q X : List (Fin m × Bool))
    (hleft : A.toWord = P ++ X) (hright : B.toWord = FreeGroup.invRev X ++ Q)
    (hred : FreeGroup.IsReduced (P ++ Q)) :
    ∃ p q d₁ d₂ d₃ : FreeGroup (Fin m), IsCanonicalTriangle n i d₁ d₂ d₃ ∧
      p.toWord ++ d₁.toWord = P ∧ d₂.toWord ++ q.toWord = Q ∧
      (rankCanonicalForm n i (A * B)).toWord = p.toWord ++ d₃.toWord ++ q.toWord := by
  have hreal := (hcore.triangle A hA B hB).1
  generalize htuple : triangles i A B = t at hreal
  obtain ⟨p, q, Y, d₁, d₂, d₃⟩ := t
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
  refine ⟨p, q, d₁, d₂, d₃, htri, ?_, ?_, hprod⟩
  · apply List.append_cancel_right (bs := X)
    simpa only [hY] using hleft'.symm.trans hleft
  · apply List.append_cancel_left (as := FreeGroup.invRev X)
    simpa only [FreeGroup.toWord_inv, hY, List.append_assoc] using hright'.symm.trans hright

end BurnsideX.Proof
