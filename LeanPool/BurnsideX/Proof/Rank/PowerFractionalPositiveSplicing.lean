/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerPositivePrefixSplicing

/-! # The remaining long positive fractional greedy splicing -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: the normalized remainder is beyond the elementary 169-bound
range. Construct its actual periodic family and paired-cut decrease, or
prove the SAME normalized word satisfies the existing fallback. All marked
source data and the positive-remainder inequality are retained. -/
theorem exists_long_positive_fractional_greedy_splicing_geometry (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (_hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B A : FreeGroup (Fin m)) (_hB : IsCyclicallyCanonical n r B)
    (_hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (_hlong : B.toWord.length < u.length)
    (k : ℕ) (D : FreeGroup (Fin m)) (_hDsource : D = FreeGroup.mk (B.toWord.rotate k))
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hperiod : D.toWord <+: (List.replicate J a.toWord).flatten)
    (_hlarge : ((n : ℚ) - 139) * (a.toWord.length : ℚ) < (D.toWord.length : ℚ))
    (U : FreeGroup (Fin m))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D))
    (hpositive : (n + 139) * a.toWord.length < D.toWord.length) :
    (∃ C : FreeGroup (Fin m),
      RankGreedySplicingHypotheses m n r (by omega) U C D) ∨
    ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord) ∨
      ¬HasLargeRankPower n (r + 1) 169 U) := by
  have hane : a.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega)
      a hmark.relator).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨q, tail, _htail, htailShort, hword⟩ :=
    PowerRemainder.exists_of_prefix_power a.toWord D.toWord hane J hperiod
  have hlength : D.toWord.length = q * a.toWord.length + tail.length := by
    rw [hword, List.length_append, PowerRemainder.length_flatten_replicate]
  have hq : n + 15 ≤ q := by
    by_contra hnot
    have hcount : q + 1 ≤ n + 139 := by omega
    have hmul := Nat.mul_le_mul_right a.toWord.length hcount
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  exact Or.inl (exists_splicing_of_long_positive_prefix m n hm hn hbound r hr
    (fun j hj => (hprev j hj).toRankCoreHypotheses)
    a D U hmark.relator hD hDnon tail q hq hword hU)

end BurnsideX.Proof
