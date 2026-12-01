/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuffixMarkerExtension

/-! # Extending a periodic middle keeps its proved first correcting triangle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A canonical product whose periodic middle ends at the period boundary
can be extended using the same first triangle. IH 11 constructs the longer
canonical candidate; the triangle quotient equation identifies its normal form. -/
theorem periodic_triangle_extension (m n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a L Q p d₁ d₂ d₃ Z : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (htriangle : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (k l : ℕ) (hkl : k ≤ l) (w : List (Fin m × Bool))
    (hleft : L.toWord = p.toWord ++ d₁.toWord)
    (hraw : (List.replicate k a.toWord).flatten = d₂.toWord ++ w)
    (hZ : Z = rankCanonicalForm n (r - 1) (L * a ^ k * Q))
    (hword : Z.toWord = p.toWord ++ d₃.toWord ++ w ++ Q.toWord)
    (hlong : 15 * a.toWord.length ≤ w.length) :
    (rankCanonicalForm n (r - 1) (L * a ^ l * Q)).toWord =
        p.toWord ++ d₃.toWord ++ (w ++ (List.replicate (l - k) a.toWord).flatten) ++ Q.toWord ∧
      (List.replicate l a.toWord).flatten =
        d₂.toWord ++ w ++ (List.replicate (l - k) a.toWord).flatten := by
  have haprim := (root_properties_of_pow_mem_relators n r hn hr a ha).1
  have hnot := relator_not_mem_earlier_of_definition n r hn hr (a ^ n) ha
  have hZcan : Z ∈ canonicalWords n (r - 1) := by
    rw [hZ]
    exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) _
  have hwsuffix : w <:+ (List.replicate k a.toWord).flatten := ⟨d₂.toWord, hraw.symm⟩
  obtain ⟨D, hDcan, hDword⟩ := exists_canonical_suffix_period_extension
    (hprev (r - 1) le_rfl) a Z haprim hnot (p.toWord ++ d₃.toWord) w Q.toWord
      hZcan hword k hwsuffix hlong (l - k)
  have hsum : k + (l - k) = l := by omega
  have hrawLong : (List.replicate l a.toWord).flatten =
      d₂.toWord ++ w ++ (List.replicate (l - k) a.toWord).flatten := by
    conv_lhs => rw [← hsum, List.replicate_add, List.flatten_append]
    rw [hraw]
  have hLgroup : L = p * d₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hleft
  have hrawGroup : a ^ k = d₂ * FreeGroup.mk w := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hraw
  have hDgroup : D = p * d₃ * FreeGroup.mk w * a ^ (l - k) * Q := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, mul_assoc] using
      congrArg FreeGroup.mk hDword
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  have htri : f (d₁ * d₂) = f d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using
      ((isCanonicalTriangle_iff n (r - 1) d₁ d₂ d₃).mp htriangle).2.2.2
  have hprefix : f (p * d₃ * FreeGroup.mk w) = f (L * a ^ k) := by
    calc
      _ = f p * f d₃ * f (FreeGroup.mk w) := by simp only [map_mul]
      _ = f p * f (d₁ * d₂) * f (FreeGroup.mk w) := by rw [htri]
      _ = _ := by rw [hLgroup, hrawGroup]; simp only [map_mul, mul_assoc]
  have hcoset : f D = f (L * a ^ l * Q) := by
    calc
      _ = f (p * d₃ * FreeGroup.mk w) * f (a ^ (l - k)) * f Q := by
        rw [hDgroup]
        simp only [map_mul]
      _ = f (L * a ^ k) * f (a ^ (l - k)) * f Q := by rw [hprefix]
      _ = _ := by
        rw [← map_mul, ← map_mul]
        congr 1
        rw [mul_assoc L (a ^ k) (a ^ (l - k)), ← pow_add, hsum]
  have hclass := ((hprev (r - 1) le_rfl).classify D (L * a ^ l * Q)).mpr hcoset
  have hnormal : rankCanonicalForm n (r - 1) (L * a ^ l * Q) = D :=
    hclass.symm.trans ((hprev (r - 1) le_rfl).fixed D hDcan)
  exact ⟨by rw [hnormal, hDword], hrawLong⟩

end BurnsideX.Proof
