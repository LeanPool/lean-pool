/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Global

/-!
# Stabilization

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The paper's `can_stabilization`: every word has an eventually constant rank
sequence. The proof uses free-group word induction and the repaired product lemma. -/
theorem rankCanonicalForm_stabilizes (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x : FreeGroup (Fin m)) :
    ∃ s, ∀ i, s ≤ i → rankCanonicalForm n i x = rankCanonicalForm n s x := by
  have h := rankCoreHypotheses m n hm hn hbound
  have hcf (z : FreeGroup (Fin m)) (hz : IsCubeFree z.toWord) :
      ∃ s, ∀ i, s ≤ i → rankCanonicalForm n i z = rankCanonicalForm n s z := by
    have hmem := IsCubeFree.mem_canonicalWords h hbound hz
    refine ⟨0, ?_⟩
    intro i hi
    rw [(h i).fixed z (hmem i), (h 0).fixed z (hmem 0)]
  refine FreeGroup.induction_on x ?_ ?_ ?_ ?_
  · apply hcf 1
    simpa only [FreeGroup.toWord_one] using (IsCubeFree.nil (α := Fin m × Bool))
  · intro a
    apply hcf (FreeGroup.of a)
    simpa only [FreeGroup.toWord_of] using IsCubeFree.singleton (a, true)
  · intro a ih
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, ?_⟩
    intro i hi
    rw [(h i).inv, (h s).inv, hs i hi]
  · intro x y hx hy
    exact rankCanonicalForm_mul_stabilizes h x y hx hy

/-- Equality at one finite rank propagates to the eventual canonical forms. -/
theorem canonicalForm_eq_of_rank_eq (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x y : FreeGroup (Fin m)) (r : ℕ)
    (hxy : rankCanonicalForm n r x = rankCanonicalForm n r y) :
    canonicalForm n x = canonicalForm n y := by
  obtain ⟨sx, hsx⟩ := rankCanonicalForm_stabilizes m n hm hn hbound x
  obtain ⟨sy, hsy⟩ := rankCanonicalForm_stabilizes m n hm hn hbound y
  let R := max r (max sx sy)
  have hr : r ≤ R := le_max_left _ _
  have hx : sx ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hy : sy ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hsxR : ∀ i, R ≤ i → rankCanonicalForm n i x = rankCanonicalForm n R x :=
    fun i hi => (hsx i (hx.trans hi)).trans (hsx R hx).symm
  have hsyR : ∀ i, R ≤ i → rankCanonicalForm n i y = rankCanonicalForm n R y :=
    fun i hi => (hsy i (hy.trans hi)).trans (hsy R hy).symm
  rw [canonicalForm_eq_rank_of_stable m n hm hn hbound x R hsxR,
    canonicalForm_eq_rank_of_stable m n hm hn hbound y R hsyR,
    ← rankCanonicalForm_comp_of_le (rankCoreHypotheses m n hm hn hbound) hr x,
    ← rankCanonicalForm_comp_of_le (rankCoreHypotheses m n hm hn hbound) hr y, hxy]

/-- Classification by all ranked relators follows from finite-rank
classification, stabilization, and the finite-rank support lemma. -/
theorem canonicalForm_eq_iff_relatorQuotient (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x y : FreeGroup (Fin m)) :
    canonicalForm n x = canonicalForm n y ↔
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) y := by
  constructor
  · intro hxy
    obtain ⟨sx, hsx⟩ := rankCanonicalForm_stabilizes m n hm hn hbound x
    obtain ⟨sy, hsy⟩ := rankCanonicalForm_stabilizes m n hm hn hbound y
    rw [canonicalForm_eq_rank_of_stable m n hm hn hbound x sx hsx,
      canonicalForm_eq_rank_of_stable m n hm hn hbound y sy hsy] at hxy
    have hqx := rankCanonicalForm_preserves_coset
      (rankCoreHypotheses m n hm hn hbound sx) x
    have hqy := rankCanonicalForm_preserves_coset
      (rankCoreHypotheses m n hm hn hbound sy) y
    have hxmem := (mem_normalClosure_iUnion_iff (relators n) _).mpr
      ⟨sx, QuotientGroup.eq_iff_div_mem.mp hqx⟩
    have hymem := (mem_normalClosure_iUnion_iff (relators n) _).mpr
      ⟨sy, QuotientGroup.eq_iff_div_mem.mp hqy⟩
    have hxq := QuotientGroup.eq_iff_div_mem.mpr hxmem
    have hyq := QuotientGroup.eq_iff_div_mem.mpr hymem
    rw [hxy] at hxq
    exact hxq.symm.trans hyq
  · intro hxy
    obtain ⟨r, hr⟩ := (mem_normalClosure_iUnion_iff (relators n) (x / y)).mp
      (QuotientGroup.eq_iff_div_mem.mp hxy)
    apply canonicalForm_eq_of_rank_eq m n hm hn hbound x y r
    exact ((rankCoreHypotheses m n hm hn hbound r).classify x y).mpr
      (QuotientGroup.eq_iff_div_mem.mpr hr)

/-- The stabilized form belongs to every rank of canonical words. -/
theorem canonicalForm_mem_canonicalWords (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x : FreeGroup (Fin m)) :
    ∀ i, canonicalForm n x ∈ canonicalWords n i := by
  obtain ⟨s, hs⟩ := rankCanonicalForm_stabilizes m n hm hn hbound x
  rw [canonicalForm_eq_rank_of_stable m n hm hn hbound x s hs]
  exact rankCanonicalForm_persistent_of_stable (rankCoreHypotheses m n hm hn hbound) x s hs

/-- Stabilization preserves the coset modulo all ranked relators. -/
theorem canonicalForm_preserves_coset (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x : FreeGroup (Fin m)) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) (canonicalForm n x) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) x := by
  obtain ⟨s, hs⟩ := rankCanonicalForm_stabilizes m n hm hn hbound x
  rw [canonicalForm_eq_rank_of_stable m n hm hn hbound x s hs]
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply (mem_normalClosure_iUnion_iff (relators n) _).mpr
  exact ⟨s, QuotientGroup.eq_iff_div_mem.mp
    (rankCanonicalForm_preserves_coset (rankCoreHypotheses m n hm hn hbound s) x)⟩

end BurnsideX.Proof
