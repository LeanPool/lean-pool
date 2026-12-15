/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneInterface

/-!
# Recognition of a rank-one product triangle

A supplied literal candidate is recognized using the independently proved
rank-one quotient classification. No selected-family existence is assumed.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A freely reduced balanced candidate with the triangle quotient relation is
the rank-one canonical product. -/
theorem triangleRealizes_one_of_bounded_candidate {m : ℕ} (n : ℕ) (hn : Odd n)
    (A B p q X d₁ d₂ d₃ : FreeGroup (Fin m))
    (htri : IsCanonicalTriangle n 1 d₁ d₂ d₃)
    (hleft : A.toWord = p.toWord ++ d₁.toWord ++ X.toWord)
    (hright : B.toWord = X⁻¹.toWord ++ d₂.toWord ++ q.toWord)
    (hinput : FreeGroup.IsReduced
      (p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord))
    (houtput : FreeGroup.IsReduced (p.toWord ++ d₃.toWord ++ q.toWord))
    (hbound : ∀ i b k, List.replicate k (i, b) <:+:
      p.toWord ++ d₃.toWord ++ q.toWord → k ≤ n / 2) :
    TriangleRealizes n 1 A B p q X d₁ d₂ d₃ := by
  let C := FreeGroup.mk (p.toWord ++ d₃.toWord ++ q.toWord)
  have hCword : C.toWord = p.toWord ++ d₃.toWord ++ q.toWord := by
    rw [FreeGroup.toWord_mk, houtput.reduce_eq]
  have hCcan : C ∈ canonicalWords n 1 := by
    apply (canonicalWords_one_iff n hn C).mpr
    rwa [hCword]
  have hA : A = p * d₁ * X := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hleft
  have hB : B = X⁻¹ * d₂ * q := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hright
  have hC : C = p * d₃ * q := by
    simp only [C, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
  have hAB : A * B = p * (d₁ * d₂) * q := by
    rw [hA, hB]
    simp only [mul_assoc, mul_inv_cancel_left]
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators (m := m) n i))
  have hd : f (d₁ * d₂) = f d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using ((isCanonicalTriangle_iff n 1 _ _ _).mp htri).2.2.2
  have hquot : f (A * B) = f C := by
    calc
      f (A * B) = f p * f (d₁ * d₂) * f q := by rw [hAB, map_mul, map_mul]
      _ = f p * f d₃ * f q := congrArg (fun z => f p * z * f q) hd
      _ = f C := by rw [hC, map_mul, map_mul]
  have hcan := (rankOne_classify n hn (A * B) C).mpr hquot
  rw [rankOne_fixed n hn C hCcan] at hcan
  apply (triangleRealizes_iff n 1 A B p q X d₁ d₂ d₃).mpr
  exact ⟨htri, hleft, hright, hinput, by rw [hcan, hCword]⟩

end BurnsideX.Proof
