/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.Contexts
public import LeanPool.BurnsideX.Proof.CyclicWords

/-!
# Finite-stage cyclic canonicality

Construction lemmas with explicit bounded rank hypotheses.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The power-closure statement `canc_properties` (3), using only an explicit
core hypothesis at the current rank. No global rank realization is used. -/
theorem IsCyclicallyCanonical.pow_of_core (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (i : ℕ) (hcore : RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m))
    (ha : IsCyclicallyCanonical n i a) (k : ℕ) (hk : 0 < k) :
    IsCyclicallyCanonical n i (a ^ k) := by
  by_cases hi : i = 0
  · subst i
    rw [isCyclicallyCanonical_zero_iff] at ha ⊢
    rw [word_pow_of_cyclicallyReduced a ha k]
    exact ha.flatten_replicate k
  · have hi : 0 < i := Nat.pos_of_ne_zero hi
    obtain ⟨hacyc, ⟨A, hA, hocc⟩, b, l, hb, hl, hroot, hnot⟩ :=
      (isCyclicallyCanonical_pos_iff n i hi a).mp ha
    have hbcyc : FreeGroup.IsCyclicallyReduced b.toWord :=
      cyclicallyReduced_of_pow b l hl (hroot ▸ hacyc)
    have hapowcyc : FreeGroup.IsCyclicallyReduced (a ^ k).toWord := by
      rw [word_pow_of_cyclicallyReduced a hacyc k]
      exact hacyc.flatten_replicate k
    have hareps : (List.replicate 15 a.toWord).flatten =
        (List.replicate (l * 15) b.toWord).flatten := by
      calc
        _ = (a ^ 15).toWord := (word_pow_of_cyclicallyReduced a hacyc 15).symm
        _ = (b ^ (l * 15)).toWord := by rw [hroot, pow_mul]
        _ = _ := word_pow_of_cyclicallyReduced b hbcyc (l * 15)
    have hbprefix := flatten_replicate_prefix b.toWord (show 15 ≤ l * 15 by omega)
    rw [← hareps] at hbprefix
    have hbase : ∃ B ∈ canonicalWords n i,
        (List.replicate 15 b.toWord).flatten <:+: B.toWord :=
      ⟨A, hA, hbprefix.isInfix.trans hocc⟩
    have hN : 15 ≤ l * k * 15 := by
      have hpos := Nat.mul_pos hl hk
      omega
    obtain ⟨B, hB, hBsub⟩ := exists_canonical_with_power m n hm hn hbound i
      hcore b hb hbcyc
      hnot hbase (l * k * 15) hN
    have hpowword : (List.replicate 15 (a ^ k).toWord).flatten =
        (List.replicate (l * k * 15) b.toWord).flatten := by
      calc
        _ = ((a ^ k) ^ 15).toWord :=
          (word_pow_of_cyclicallyReduced (a ^ k) hapowcyc 15).symm
        _ = (b ^ (l * k * 15)).toWord := by rw [hroot, pow_mul, pow_mul]
        _ = _ := word_pow_of_cyclicallyReduced b hbcyc (l * k * 15)
    apply (isCyclicallyCanonical_pos_iff n i hi (a ^ k)).mpr
    refine ⟨hapowcyc, ⟨B, hB, ?_⟩, b, l * k, hb, Nat.mul_pos hl hk, ?_, hnot⟩
    · rw [hpowword]
      exact hBsub
    · rw [hroot, pow_mul]

/-- Cyclic canonicality of a positive power gives cyclic canonicality of its
base. This uses the rank characterizations and positive primitive-root
uniqueness, without any rank-construction hypothesis. -/
theorem IsCyclicallyCanonical.of_pow {m n i N : ℕ} {a : FreeGroup (Fin m)}
    (ha : IsCyclicallyCanonical n i (a ^ N)) (hN : 0 < N) :
    IsCyclicallyCanonical n i a := by
  have hacyc := cyclicallyReduced_of_pow a N hN ha.cyclicallyReduced
  by_cases hi : i = 0
  · subst i
    exact (isCyclicallyCanonical_zero_iff n a).mpr hacyc
  · have hi : 0 < i := by omega
    obtain ⟨_, ⟨A, hA, hocc⟩, b, l, hb, hl, hpow, hnot⟩ :=
      (isCyclicallyCanonical_pos_iff n i hi (a ^ N)).mp ha
    have hanon : a ≠ 1 := by
      intro haone
      exact ha.ne_one hi (by rw [haone, one_pow])
    obtain ⟨c, k, hc, hk, hroot⟩ := exists_primitive_root a hanon
    have hroots : c ^ (k * N) = b ^ l := by
      rw [pow_mul, ← hroot]
      exact hpow
    have hcb : c = b := hc.eq_of_pow_eq_pow hb (Nat.mul_pos hk hN) hl hroots
    rw [hcb] at hroot
    have hword : (List.replicate 15 (a ^ N).toWord).flatten =
        (List.replicate (N * 15) a.toWord).flatten :=
      flatten_replicate_word_pow a hacyc N 15
    have hprefix := flatten_replicate_prefix a.toWord (show 15 ≤ N * 15 by omega)
    rw [← hword] at hprefix
    apply (isCyclicallyCanonical_pos_iff n i hi a).mpr
    exact ⟨hacyc, ⟨A, hA, hprefix.isInfix.trans hocc⟩, b, k, hb, hk, hroot, hnot⟩

/-- Cyclic canonicality decreases with the rank using only the finite prefix of
core hypotheses already available in the simultaneous construction. -/
theorem IsCyclicallyCanonical.mono_rank_of_core {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
    {a : FreeGroup (Fin m)} (ha : IsCyclicallyCanonical n r a) {i : ℕ} (hir : i ≤ r) :
    IsCyclicallyCanonical n i a := by
  by_cases hi : i = 0
  · subst i
    exact (isCyclicallyCanonical_zero_iff n a).mpr ha.cyclicallyReduced
  · have hi : 0 < i := by omega
    have hr : 0 < r := by omega
    obtain ⟨hcyc, ⟨A, hA, hocc⟩, b, k, hb, hk, hroot, hnot⟩ :=
      (isCyclicallyCanonical_pos_iff n r hr a).mp ha
    apply (isCyclicallyCanonical_pos_iff n i hi a).mpr
    refine ⟨hcyc, ⟨A, canonicalWords_antitone_upto hcore i r hir le_rfl hA, hocc⟩,
      b, k, hb, hk, hroot, ?_⟩
    intro hearly
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨hji, hbj⟩ := Set.mem_iUnion.mp hj
    exact hnot (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji.trans hir, hbj⟩⟩)

/-- Inversion preserves cyclic canonicality, using inverse compatibility at
the current rank and inverse stability of the earlier relator sets. -/
theorem IsCyclicallyCanonical.inv_of_core {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ i → RankCoreHypotheses m n j triangles)
    {a : FreeGroup (Fin m)} (ha : IsCyclicallyCanonical n i a) :
    IsCyclicallyCanonical n i a⁻¹ := by
  by_cases hi : i = 0
  · subst i
    exact (isCyclicallyCanonical_zero_iff n a⁻¹).mpr
      (cyclicallyReduced_inv a ha.cyclicallyReduced)
  · have hi : 0 < i := by omega
    obtain ⟨hacyc, ⟨A, hA, hocc⟩, b, k, hb, hk, hroot, hnot⟩ :=
      (isCyclicallyCanonical_pos_iff n i hi a).mp ha
    have hoccinv : (List.replicate 15 a⁻¹.toWord).flatten <:+: A⁻¹.toWord := by
      simpa only [invRev_flatten_replicate, FreeGroup.toWord_inv] using invRev_isInfix hocc
    apply (isCyclicallyCanonical_pos_iff n i hi a⁻¹).mpr
    refine ⟨cyclicallyReduced_inv a hacyc,
      ⟨A⁻¹, canonicalWords_inv (hcore i le_rfl) A hA, hoccinv⟩,
      b⁻¹, k, hb.inv, hk, ?_, inv_pow_not_mem_rankRelators_upto hcore b hnot⟩
    rw [hroot, inv_pow]

/-- Earlier-rank cyclic-shift stability preserves absence of a period's n-th
power. Rotate the alleged earlier relator back by the inverse list rotation. -/
theorem rotated_pow_not_mem_relators_upto {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ i → RankCoreHypotheses m n j triangles)
    (a : FreeGroup (Fin m)) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ j ≤ i, relators n j)) (k : ℕ) :
    (FreeGroup.mk (a.toWord.rotate k)) ^ n ∉ (⋃ j ≤ i, relators n j) := by
  let c := FreeGroup.mk (a.toWord.rotate k)
  let L := (a ^ n).toWord
  have hpowercyc : FreeGroup.IsCyclicallyReduced L := by
    change FreeGroup.IsCyclicallyReduced (a ^ n).toWord
    rw [word_pow_of_cyclicallyReduced a hacyc n]
    exact hacyc.flatten_replicate n
  have hword : (c ^ n).toWord = L.rotate k := by
    rw [pow_mk_rotate_of_cyclicallyReduced a hacyc n k, FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate L hpowercyc k).isReduced.reduce_eq]
  have hback : (L.rotate k).rotate (L.length - k % L.length) = L := by
    have h := (List.rotate_eq_iff (l := L) (l' := L.rotate k) (n := k)).mp rfl
    simpa only [List.length_rotate] using h.symm
  intro hearly
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hearly
  obtain ⟨hji, hcj⟩ := Set.mem_iUnion.mp hj
  have hreturn := (hcore j hji).rel_rotate (c ^ n) hcj (L.length - k % L.length)
  rw [hword, hback] at hreturn
  exact hnot (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji,
    by simpa only [L, FreeGroup.mk_toWord] using hreturn⟩⟩)

/-- Cyclic shifts preserve cyclic canonicality. Two blocks of an existing
canonical occurrence contain the rotated power; the primitive root rotates
along with the word, and earlier relator stability supplies its absence law. -/
theorem IsCyclicallyCanonical.rotate_of_core (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (i : ℕ)
    (hcore : ∀ j, j ≤ i → RankCoreHypotheses m n j triangles)
    {a : FreeGroup (Fin m)} (ha : IsCyclicallyCanonical n i a) (k : ℕ) :
    IsCyclicallyCanonical n i (FreeGroup.mk (a.toWord.rotate k)) := by
  have hacyc := ha.cyclicallyReduced
  have hrotcyc := cyclicallyReduced_rotate a.toWord hacyc k
  have hrotword : (FreeGroup.mk (a.toWord.rotate k)).toWord = a.toWord.rotate k := by
    rw [FreeGroup.toWord_mk, hrotcyc.isReduced.reduce_eq]
  by_cases hi : i = 0
  · subst i
    apply (isCyclicallyCanonical_zero_iff n _).mpr
    rw [hrotword]
    exact hrotcyc
  · have hi : 0 < i := by omega
    obtain ⟨_, _, b, l, hb, hl, hroot, hnot⟩ :=
      (isCyclicallyCanonical_pos_iff n i hi a).mp ha
    have hbcyc := cyclicallyReduced_of_pow b l hl (hroot ▸ hacyc)
    have hrotroot : FreeGroup.mk (a.toWord.rotate k) =
        (FreeGroup.mk (b.toWord.rotate k)) ^ l := by
      have h := pow_mk_rotate_of_cyclicallyReduced b hbcyc l k
      rw [← hroot] at h
      exact h.symm
    have ha₂ := IsCyclicallyCanonical.pow_of_core m n hm hn hbound i (hcore i le_rfl) a ha 2
        (by omega)
    obtain ⟨_, ⟨A, hA, hocc⟩, _⟩ := (isCyclicallyCanonical_pos_iff n i hi (a ^ 2)).mp ha₂
    rw [flatten_replicate_word_pow a hacyc 2 15] at hocc
    have hrotpower : (List.replicate 15 (a.toWord.rotate k)).flatten <:+:
        (List.replicate 30 a.toWord).flatten := by
      have h := rotate_isInfix_double (List.replicate 15 a.toWord).flatten k
      rw [rotate_flatten_replicate] at h
      have htwo : (List.replicate 15 a.toWord).flatten ++ (List.replicate 15 a.toWord).flatten =
          (List.replicate 30 a.toWord).flatten := by
        rw [← List.flatten_append, ← List.replicate_add]
      rw [htwo] at h
      exact h
    apply (isCyclicallyCanonical_pos_iff n i hi _).mpr
    refine ⟨by rw [hrotword]; exact hrotcyc,
      ⟨A, hA, ?_⟩, FreeGroup.mk (b.toWord.rotate k), l, hb.rotate k, hl, hrotroot,
      rotated_pow_not_mem_relators_upto hcore b hbcyc hnot k⟩
    rw [hrotword]
    exact hrotpower.trans hocc

end BurnsideX.Proof
