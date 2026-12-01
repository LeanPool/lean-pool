/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InvertedComplement

/-! # The phased rank period at the right endpoint of a fractional word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A fractional prefix has a proper suffix-remainder expression using
the period at its right endpoint. The conjugation law holds for every power,
so padding the occurrence and its cancelled suffix uses one coherent phase. -/
theorem exists_rank_period_suffix_decomposition (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (u : List (Fin m × Bool)) (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten) :
    ∃ b : FreeGroup (Fin m), ∃ k : ℕ, ∃ t : List (Fin m × Bool),
      b ^ n ∈ relators n r ∧ b.toWord.length = a.toWord.length ∧
      t <:+ b.toWord ∧ t.length < b.toWord.length ∧ u = t ++ (List.replicate k b.toWord).flatten ∧
      (∀ N : ℕ, (FreeGroup.mk u)⁻¹ * a ^ N * FreeGroup.mk u = b ^ N) := by
  have hcyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  let V := (a ^ K)⁻¹ * FreeGroup.mk u
  obtain ⟨w, hw, hVword⟩ := exists_complement_suffix a hcyc K u hu V rfl
  have hconcat : V.toWord ++ FreeGroup.invRev u = (List.replicate K a⁻¹.toWord).flatten := by
    simpa only [hVword, FreeGroup.invRev_append, invRev_flatten_replicate, ← FreeGroup.toWord_inv]
      using congrArg FreeGroup.invRev hw
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  obtain ⟨c, hc, hclen, hprefix, hconj⟩ := exists_rank_period_at_cut m n hm hn hbound r hr hprev
    a⁻¹ hainv V.toWord (FreeGroup.invRev u) K ⟨[], by simpa only [List.append_nil] using hconcat⟩
  have hclen' : c.toWord.length = a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hclen
  have hb : c⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (c ^ n) hc
  have hcne : c.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨k, t, ht, htshort, hdecomp⟩ := PowerRemainder.exists_of_prefix_power c.toWord
    (FreeGroup.invRev u) hcne K hprefix
  have htsuffix : FreeGroup.invRev t <:+ (c⁻¹).toWord := by
    simpa only [FreeGroup.toWord_inv] using invRev_isPrefix ht
  have hword : u = FreeGroup.invRev t ++ (List.replicate k (c⁻¹).toWord).flatten := by
    simpa only [FreeGroup.invRev_invRev, FreeGroup.invRev_append, invRev_flatten_replicate,
        ← FreeGroup.toWord_inv]
      using congrArg FreeGroup.invRev hdecomp
  refine ⟨c⁻¹, k, FreeGroup.invRev t, hb, ?_, htsuffix, ?_, hword, ?_⟩
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hclen'
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using htshort
  · intro N
    have hpower : V⁻¹ * a ^ N * V = (FreeGroup.mk u)⁻¹ * a ^ N * FreeGroup.mk u := by
      have hp : a ^ K * a ^ N = a ^ N * a ^ K := by rw [← pow_add, Nat.add_comm K N, pow_add]
      calc
        _ = (FreeGroup.mk u)⁻¹ * (a ^ K * a ^ N) * (a ^ K)⁻¹ * FreeGroup.mk u := by
          simp only [V, mul_inv_rev, inv_inv, mul_assoc]
        _ = (FreeGroup.mk u)⁻¹ * (a ^ N * a ^ K) * (a ^ K)⁻¹ * FreeGroup.mk u := by rw [hp]
        _ = _ := by simp only [mul_assoc, mul_inv_cancel_left]
    have h := congrArg Inv.inv (hconj N)
    simp only [FreeGroup.mk_toWord, mul_inv_rev, inv_inv, inv_pow] at h
    have h' : V⁻¹ * a ^ N * V = c⁻¹ ^ N := by simpa only [mul_assoc, inv_pow] using h
    exact hpower.symm.trans h'

end BurnsideX.Proof
