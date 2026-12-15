/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.CyclicPeriodicPrefix
public import LeanPool.BurnsideX.Proof.Turns.TinyPeriodicOverlap

/-! # One cyclic marker phase with both endpoint extension exclusions -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Select a longest cyclic fractional marker of the supplied root. Its
two free boundaries give both tiny-occurrence exclusions, including an
empty remainder, before either endpoint relator fraction is chosen. -/
theorem exists_good_cyclic_marker_extensions (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i)) (hc : c ^ n ∈ relators n r)
    (d : ℕ) (hd : 15 ≤ d)
    (hmarker : ∃ phase : ℕ, (List.replicate d c.toWord).flatten <:+: a.toWord.rotate phase) :
    ∃ b e : FreeGroup (Fin m), ∃ block w T : List (Fin m × Bool), ∃ K : ℕ,
      b ^ n ∈ relators n r ∧ e ^ n ∈ relators n r ∧
      List.IsRotated b.toWord c.toWord ∧ List.IsRotated block a.toWord ∧
      block = w ++ T ∧ w <+: (List.replicate K b.toWord).flatten ∧
      d * b.toWord.length ≤ w.length ∧ e.toWord.length = b.toWord.length ∧
      (List.replicate 2 e.toWord).flatten <:+ w ∧
      ∀ B : FreeGroup (Fin m), B ^ n ∈ relators n r → ∀ J : ℕ,
        (¬block ++ (List.replicate 2 b.toWord).flatten <:+:
          (List.replicate J B.toWord).flatten) ∧
        (¬(List.replicate 2 e.toWord).flatten ++ T ++ w <:+:
          (List.replicate J B.toWord).flatten) := by
  have hcprop := root_properties_of_pow_mem_relators n r (by omega) hr c hc
  obtain ⟨block, period, w, T, K, hblockrot, hperiodrot, hblock, hlong, hw, hmax⟩ :=
    exists_longest_cyclic_periodic_prefix a.toWord c.toWord d hmarker
  obtain ⟨i, hi⟩ := hblockrot.symm
  obtain ⟨j, hj⟩ := hperiodrot.symm
  have hblockcyc : FreeGroup.IsCyclicallyReduced block := by
    rw [← hi]
    exact cyclicallyReduced_rotate a.toWord hacyc i
  have hperiodcyc : FreeGroup.IsCyclicallyReduced period := by
    rw [← hj]
    exact cyclicallyReduced_rotate c.toWord hcprop.2 j
  let b := FreeGroup.mk period
  let C := FreeGroup.mk block
  have hbword : b.toWord = period := by
    rw [FreeGroup.toWord_mk, hperiodcyc.isReduced.reduce_eq]
  have hCword : C.toWord = block := by
    rw [FreeGroup.toWord_mk, hblockcyc.isReduced.reduce_eq]
  have hb : b ^ n ∈ relators n r := by
    change (FreeGroup.mk period) ^ n ∈ relators n r
    rw [← hj, pow_mk_rotate_of_cyclicallyReduced c hcprop.2]
    exact relators_rotate_of_core m n hm hn hbound r hr hprev (c ^ n) hc j
  have hCprim : IsPrimitive C := by
    change IsPrimitive (FreeGroup.mk block)
    rw [← hi]
    exact ha.rotate i
  have hCcyc : FreeGroup.IsCyclicallyReduced C.toWord := by
    simpa only [hCword] using hblockcyc
  have hCnot : C ^ n ∉ (⋃ i ≤ r, relators n i) := by
    change (FreeGroup.mk block) ^ n ∉ _
    rw [← hi]
    exact rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound r hr hprev a hacyc hnot i
  have hbne : b.toWord ≠ [] := fun hz =>
    (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hw' : w <+: (List.replicate K b.toWord).flatten := by simpa only [hbword] using hw
  have hlong' : d * b.toWord.length ≤ w.length := by
    simpa only [hbword, hperiodrot.perm.length_eq] using hlong
  have hfifteen : 15 * b.toWord.length ≤ w.length :=
    (Nat.mul_le_mul_right b.toWord.length hd).trans hlong'
  have hleftfree : FreeGroup.IsReduced (T ++ b⁻¹.toWord) := by
    simpa only [FreeGroup.toWord_inv, hbword] using
      isReduced_left_boundary_of_longest_cyclic_periodic_prefix a.toWord c.toWord block period w T
        hacyc hcprop.2 hblockrot hperiodrot hblock K hw hmax
  have hrightfree : FreeGroup.IsReduced (FreeGroup.invRev (period.rotate w.length) ++ T) :=
    isReduced_right_boundary_of_longest_cyclic_periodic_prefix a.toWord c.toWord block period w T
      hacyc hcprop.2 (fun hz => hcprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
      hblockrot hperiodrot hblock K hw hmax
  obtain ⟨e, q, t, he, helen, ht, htshort, hwform, hconj⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev b hb w K hw'
  have heword : e.toWord = period.rotate w.length := by
    have hphase := conjugate_pow_by_periodic_prefix b hbne w K hw' 1
    have heq : e = FreeGroup.mk (b.toWord.rotate w.length) := by
      simpa only [pow_one] using (hconj 1).symm.trans hphase
    rw [heq, FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate b.toWord (root_properties_of_pow_mem_relators n r (by omega) hr b
          hb).2
        w.length).isReduced.reduce_eq, hbword]
  have hwinv : FreeGroup.invRev w <+: (List.replicate (q + 1) e⁻¹.toWord).flatten := by
    have hwsuffix : w <:+ (List.replicate (q + 1) e.toWord).flatten := by
      obtain ⟨D, hD⟩ := ht
      refine ⟨D, ?_⟩
      rw [hwform, List.replicate_succ, List.flatten_cons, ← List.append_assoc, hD]
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using invRev_isSuffix hwsuffix
  have heinv : e⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (e ^ n) he
  have htwo : (List.replicate 2 e.toWord).flatten <:+ w := by
    have hpre : (List.replicate 2 e⁻¹.toWord).flatten <+: FreeGroup.invRev w := by
      apply List.prefix_of_prefix_length_le
        (flatten_replicate_prefix e⁻¹.toWord (le_max_left 2 (q + 1)))
        (hwinv.trans (flatten_replicate_prefix e⁻¹.toWord (le_max_right 2 (q + 1))))
      simp only [PowerRemainder.length_flatten_replicate, FreeGroup.toWord_inv,
        FreeGroup.invRev_length, FreeGroup.invRev_length, helen]
      omega
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv, inv_inv,
      FreeGroup.invRev_invRev] using invRev_isPrefix hpre
  let D := FreeGroup.mk (C.toWord.rotate w.length)
  have hDword : D.toWord = T ++ w := by
    rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate C.toWord hCcyc w.length).isReduced.reduce_eq,
      hCword, hblock, List.rotate_append_length_eq]
  have hDcyc : FreeGroup.IsCyclicallyReduced D.toWord := by
    rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate C.toWord hCcyc w.length).isReduced.reduce_eq]
    exact cyclicallyReduced_rotate C.toWord hCcyc w.length
  have hDnot := rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound r hr
    hprev C hCcyc hCnot w.length
  have hDinvnot : D⁻¹ ^ n ∉ (⋃ i ≤ r, relators n i) := by
    intro hearly
    obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨hir, hmem⟩ := Set.mem_iUnion.mp hi'
    have hback : (D⁻¹ ^ n)⁻¹ ∈ relators n i := by
      by_cases hi0 : i = 0
      · subst i
        rw [relators_zero, Set.mem_singleton_iff] at hmem ⊢
        rw [hmem, inv_one]
      · exact relators_inv_of_core n i (by omega) (by omega)
          (fun j hj' => hprev j (by omega)) _ hmem
    exact hDnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hir, by
      simpa only [D, inv_pow, inv_inv] using hback⟩⟩)
  have hDinvword : D⁻¹.toWord = FreeGroup.invRev w ++ FreeGroup.invRev T := by
    simp only [FreeGroup.toWord_inv, hDword, FreeGroup.invRev_append]
  have hfreeinv : FreeGroup.IsReduced (FreeGroup.invRev T ++ e.toWord) := by
    have hred : FreeGroup.IsReduced (FreeGroup.invRev
        (FreeGroup.invRev (period.rotate w.length) ++ T)) := by
      apply FreeGroup.isReduced_iff_reduce_eq.mpr
      rw [FreeGroup.reduce_invRev, hrightfree.reduce_eq]
    simpa only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, heword] using hred
  refine ⟨b, e, block, w, T, K, hb, he, ?_, hblockrot, hblock, hw', hlong', helen, htwo, ?_⟩
  · simpa only [hbword] using hperiodrot
  · intro B hB J
    constructor
    · simpa only [hCword] using
        not_rank_fraction_infix_of_tiny_period_free_left_boundary m n hm hn hbound r hr
          hprev b C B hb hCprim hCcyc hCnot w T K hw' hfifteen
          (hCword.trans hblock) hleftfree hB J
    · intro hsub
      have hBinv : B⁻¹ ^ n ∈ relators n r := by
        simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (B ^ n) hB
      have hsubinv : D⁻¹.toWord ++ (List.replicate 2 e⁻¹.toWord).flatten <:+:
          (List.replicate J B⁻¹.toWord).flatten := by
        simpa only [FreeGroup.invRev_append, invRev_flatten_replicate,
          ← FreeGroup.toWord_inv, hDinvword, List.append_assoc] using invRev_isInfix hsub
      apply not_rank_fraction_infix_of_tiny_period_free_left_boundary m n hm hn hbound r hr
        hprev e⁻¹ D⁻¹ B⁻¹ heinv (hCprim.rotate w.length).inv
        (cyclicallyReduced_inv D hDcyc) hDinvnot (FreeGroup.invRev w) (FreeGroup.invRev T)
        (q + 1) hwinv _ hDinvword _ hBinv J hsubinv
      · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, helen] using hfifteen
      · simpa only [inv_inv] using hfreeinv

end BurnsideX.Proof
