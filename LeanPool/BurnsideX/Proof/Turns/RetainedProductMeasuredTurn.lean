/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProductRetainedTurn
public import LeanPool.BurnsideX.Proof.Turns.Measured

/-! # The actual measure of the retained product turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Retaining31 original periods in the selected product prefix gives
the SAME actual product turn at threshold31. It is not asserted to be140-high. -/
theorem isRankTurnAtLeast_product_of_retained_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A A' B p q X d₁ d₂ d₃ a : FreeGroup (Fin m))
    (hreal : TriangleRealizes n (r - 1) A B p q X d₁ d₂ d₃)
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hretained : 31 * a.toWord.length ≤ (u.take (p.toWord.length - L.length)).length)
    (hA' : A' = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    IsRankTurnAtLeast n r 31 (rankCanonicalForm n (r - 1) (A * B))
      (rankCanonicalForm n (r - 1) (A' * B)) := by
  have hwordA := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  obtain ⟨_htri, hLeft, _hRight, _hReduced, hProduct⟩ :=
    (triangleRealizes_iff n (r - 1) A B p q X d₁ d₂ d₃).mp hreal
  let x := u.take (p.toWord.length - L.length)
  let y := u.drop (p.toWord.length - L.length)
  have hxy : u = x ++ y := (List.take_append_drop _ u).symm
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hxlen : x.length = min (p.toWord.length - L.length) u.length := List.length_take
  have hLx : L ++ x <+: A.toWord := by
    rw [hwordA, hxy]
    exact ⟨y ++ R, by simp only [List.append_assoc]⟩
  have hp : p.toWord <+: A.toWord :=
    ⟨d₁.toWord ++ X.toWord, by simpa only [List.append_assoc] using hLeft.symm⟩
  obtain ⟨T, hT⟩ := List.prefix_of_prefix_length_le hLx hp (by
    simp only [List.length_append]
    change 31 * a.toWord.length ≤ x.length at hretained
    omega)
  let Z := rankCanonicalForm n (r - 1) (A * B)
  have hZword : Z.toWord = L ++ x ++ (T ++ d₃.toWord ++ q.toWord) := by
    simpa only [Z, ← hT, List.append_assoc] using hProduct
  obtain ⟨v, S, J, hmaxV, hv, hxv, _hTurn⟩ :=
    exists_product_turn_of_retained_long_prefix m n hm hn hbound r hr hprev
      A A' B Z a ha L x y R (T ++ d₃.toWord ++ q.toWord) K
      (by simpa only [← hxy] using hmax) (by simpa only [← hxy] using hu)
      (by change 31 * a.toWord.length ≤ x.length at hretained; omega)
      (by simpa only [← hxy] using hA') rfl hZword
  have hAg : A = FreeGroup.mk L * FreeGroup.mk u * FreeGroup.mk R := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hwordA
  have hZg : Z = FreeGroup.mk L * FreeGroup.mk v * FreeGroup.mk S := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r Z L v S).mp hmaxV).2.1
  have hFormula := canonicalForm_turn_mul_of_retained_left_context
    (hprev (r - 1) le_rfl) A A' B Z (FreeGroup.mk L) (FreeGroup.mk u)
    (FreeGroup.mk R) (FreeGroup.mk v) (FreeGroup.mk S) ((a ^ n)⁻¹) hAg rfl hZg hA'
  apply (isRankTurnAtLeast_iff n r 31 _ _).mpr
  refine ⟨rankCanonicalForm_mem (hprev (r - 1) le_rfl) (A * B),
    L, v, S, a, J, hmaxV, ha, hv, ?_, hFormula.symm⟩
  have hlong : 31 * a.toWord.length ≤ v.length := hretained.trans hxv.length_le
  exact_mod_cast hlong

end BurnsideX.Proof
