/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PeriodCuts
public import LeanPool.BurnsideX.ART.Turns.ComplementLength

/-! # Reversing a complement diagram with its correctly phased period -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Inverting an occurrence and its complement rotates the inverse root at
the complement cut. The resulting period witnesses both the literal inverse
occurrence and the exact inverted complement formula. -/
theorem exists_inverse_complement_period (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a V : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (u : List (Fin m × Bool)) (hu : u <+: (List.replicate n a.toWord).flatten)
    (hV : V = (a ^ n)⁻¹ * FreeGroup.mk u) :
    ∃ c : FreeGroup (Fin m), c ^ n ∈ relators n r ∧ c.toWord.length = a.toWord.length ∧
      FreeGroup.invRev u <+: (List.replicate n c.toWord).flatten ∧
      V⁻¹ = (c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u) := by
  have hcyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  obtain ⟨w, hw, hVword⟩ := exists_complement_suffix a hcyc n u hu V hV
  have hconcat : V.toWord ++ FreeGroup.invRev u = (List.replicate n a⁻¹.toWord).flatten := by
    simpa only [hVword, FreeGroup.invRev_append, invRev_flatten_replicate, ← FreeGroup.toWord_inv]
      using congrArg FreeGroup.invRev hw
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  obtain ⟨c, hc, hclen, hperiod, hconj⟩ := exists_rank_period_at_cut m n hm hn hbound r hr hprev
    a⁻¹ hainv V.toWord (FreeGroup.invRev u) n ⟨[], by simpa only [List.append_nil] using hconcat⟩
  have hclen' : c.toWord.length = a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hclen
  have hcEq : c ^ n = V⁻¹ * (a ^ n)⁻¹ * V := by
    simpa only [FreeGroup.mk_toWord, inv_pow] using (hconj n).symm
  have hVU : a ^ n * V = FreeGroup.mk u := by rw [hV, mul_inv_cancel_left]
  refine ⟨c, hc, hclen', hperiod, ?_⟩
  symm
  calc
    _ = V⁻¹ * (a ^ n * V) * (FreeGroup.mk u)⁻¹ := by
      rw [hcEq, ← FreeGroup.inv_mk]
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = V⁻¹ := by rw [hVU]; simp only [mul_assoc, mul_inv_cancel, mul_one]

end BurnsideX.Proof
