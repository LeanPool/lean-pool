/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface
public import LeanPool.BurnsideX.ART.Group.Complements

/-! # Canonical recovery after reversing a retained complement -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The original canonical word is recovered after inserting the inverse
relator at the retained complement's cut. This is the formal replacement
calculation before proving that the maximal prolongation gives an actual turn. -/
theorem canonicalForm_inverse_complement_remainder {m : ℕ} (n i : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (A a v p q d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n i)
    (hD : IsCanonicalTriangle n i d₁ d₂ d₃)
    (hE : IsCanonicalTriangle n i e₁ e₂ e₃)
    (u v' : List (Fin m × Bool))
    (hwordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hvword : v.toWord = d₂.toWord ++ v' ++ e₁.toWord) :
    rankCanonicalForm n i
      (p * d₃ * (d₂⁻¹ * a ^ n * d₂) * FreeGroup.mk v' * e₃ * q) = A := by
  have hAeq := congrArg FreeGroup.mk hwordA
  have hAgroup : A = p * d₁ * FreeGroup.mk u * e₂ * q := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using hAeq
  have hveq := congrArg FreeGroup.mk hvword
  have hrem : v = d₂ * FreeGroup.mk v' * e₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using hveq
  have hquot := quotient_inverse_complement_context
    (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) p q d₁ d₂ d₃ e₁ e₂ e₃
      (a ^ n) (FreeGroup.mk u) v (FreeGroup.mk v')
      ((isCanonicalTriangle_iff n i d₁ d₂ d₃).mp hD).2.2.2
      ((isCanonicalTriangle_iff n i e₁ e₂ e₃).mp hE).2.2.2 hv hrem
  have hcan := (hcore.classify
    (p * d₃ * (d₂⁻¹ * a ^ n * d₂) * FreeGroup.mk v' * e₃ * q) A).mpr
      (by simpa only [← hAgroup] using hquot)
  exact hcan.trans (hcore.fixed A hA)

end BurnsideX.Proof
