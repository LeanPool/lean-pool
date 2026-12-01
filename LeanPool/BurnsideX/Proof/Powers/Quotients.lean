/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.CyclicCutBounds

/-!
# Powers: Quotients

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Conjugacy in a quotient transports vanishing powers. This uses only the
existing quotient and conjugacy APIs, so no custom group instance is involved. -/
theorem pow_mem_of_quotient_isConj {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (a b : G) (n : ℕ)
    (hab : IsConj (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))
    (hb : b ^ n ∈ N) : a ^ n ∈ N := by
  have hbq : (QuotientGroup.mk' N b) ^ n = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hb
  have hconj := IsConj.pow n hab
  rw [hbq] at hconj
  have haq := isConj_one_left.mp hconj
  rw [← map_pow] at haq
  exact (QuotientGroup.eq_one_iff _).mp haq

/-- Commuting with a conjugate of a nonzero power of a primitive relator root
forces an n-th power to vanish in any normal subgroup containing that relator.
Conjugate the commuting pair, use the cyclic centralizer, and take integer powers. -/
theorem pow_mem_of_commute_conjugate_primitive_power {m : ℕ}
    (H : Subgroup (FreeGroup (Fin m))) [H.Normal] (n : ℕ)
    (x y c : FreeGroup (Fin m)) (hc : IsPrimitive c) (hcn : c ^ n ∈ H)
    (s : ℕ) (hs : s ≠ 0) (hconj : IsConj y (c ^ s)) (hxy : Commute x y) : x ^ n ∈ H := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  let x' := g * x * g⁻¹
  have hcomm : Commute x' (c ^ s) := by
    have h := hxy.map (MulAut.conj g)
    simpa only [MulAut.conj_apply, hg] using h
  have hxc := commute_of_commute_pow x' c s hs hcomm
  obtain ⟨u, hu⟩ := Subgroup.mem_zpowers_iff.mp
    ((commute_iff_mem_zpowers_of_isPrimitive x' c hc).mp hxc)
  have hmem : x' ^ n ∈ H := by
    rw [← hu]
    have heq : (c ^ u) ^ n = (c ^ n) ^ u := by
      calc
        _ = (c ^ u) ^ (n : ℤ) := (zpow_natCast _ n).symm
        _ = (c ^ (n : ℤ)) ^ u := zpow_comm c u (n : ℤ)
        _ = _ := by rw [zpow_natCast]
    rw [heq]
    exact H.zpow_mem hcn u
  have hxconj : IsConj x x' := isConj_iff.mpr ⟨g, rfl⟩
  exact pow_mem_of_quotient_isConj H x x' n ((QuotientGroup.mk' H).map_isConj hxconj) hmem

/-- If every finite b-power occurs in powers of v, and v is conjugate to a
positive power of a primitive relator root, then b's n-th power vanishes too.
One long occurrence aligns a cyclic cut of v with b; Fine--Wilf makes them
commute, so the centralizer argument applies. -/
theorem pow_mem_of_periodic_factor_transfer {m : ℕ}
    (H : Subgroup (FreeGroup (Fin m))) [H.Normal] (n : ℕ)
    (b v c : FreeGroup (Fin m)) (hb : b ≠ 1)
    (hbcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hvcyc : FreeGroup.IsCyclicallyReduced v.toWord)
    (hc : IsPrimitive c) (hcn : c ^ n ∈ H)
    (s : ℕ) (hs : s ≠ 0) (hconj : IsConj v (c ^ s))
    (htransfer : ∀ q : ℕ, ∃ N : ℕ, (List.replicate q b.toWord).flatten <:+:
      (List.replicate N v.toWord).flatten) : b ^ n ∈ H := by
  let q := b.toWord.length + v.toWord.length
  obtain ⟨N, hsub⟩ := htransfer q
  obtain ⟨P, Q, hv, hpre⟩ := exists_cyclic_cut_of_replicate_infix v.toWord
    (List.replicate q b.toWord).flatten N hsub
  let y : FreeGroup (Fin m) := FreeGroup.mk (Q ++ P)
  have hyrawcyc := cyclicallyReduced_append_comm P Q (by rw [← hv]; exact hvcyc)
  have hyword : y.toWord = Q ++ P := by rw [FreeGroup.toWord_mk, hyrawcyc.isReduced.reduce_eq]
  have hycyc : FreeGroup.IsCyclicallyReduced y.toWord := by rw [hyword]; exact hyrawcyc
  have hblen : 1 ≤ b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb (FreeGroup.toWord_eq_nil_iff.mp h))
  have hmul : q ≤ q * b.toWord.length := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hblen
  have hylen : y.toWord.length = v.toWord.length := by
    rw [hyword, hv, List.length_append, List.length_append, Nat.add_comm]
  let k := max q (N + 1)
  have hpreb : (List.replicate q b.toWord).flatten <+: (b ^ k).toWord := by
    rw [word_pow_of_cyclicallyReduced b hbcyc k]
    exact flatten_replicate_prefix _ (le_max_left _ _)
  have hprey : (List.replicate q b.toWord).flatten <+: (y ^ k).toWord := by
    rw [word_pow_of_cyclicallyReduced y hycyc k, hyword]
    exact hpre.trans (flatten_replicate_prefix _ (le_max_right _ _))
  have hlen : b.toWord.length + y.toWord.length - Nat.gcd b.toWord.length y.toWord.length ≤
      (List.replicate q b.toWord).flatten.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hylen]
    have hq : q = b.toWord.length + v.toWord.length := rfl
    omega
  have hcomm := commute_of_common_prefix_powers b y hbcyc hycyc k
    (by dsimp only [k]; omega) _ hpreb hprey hlen
  have hrot : v.toWord.rotate P.length = Q ++ P := by rw [hv, List.rotate_append_length_eq]
  have hvy : IsConj v y := by
    simpa only [hrot, FreeGroup.mk_toWord] using mk_rotate_isConj v.toWord P.length
  exact pow_mem_of_commute_conjugate_primitive_power H n b y c hc hcn s hs
    (hvy.symm.trans hconj) hcomm

/-- Excluding a 45-fold root power in three copies of a nonvanishing period
excludes 165 copies in every power. Any cyclic cut occurs in those three copies;
the merging/Fine--Wilf lemma otherwise forces a vanishing conjugate power. -/
theorem not_long_power_infix_of_three_power_free {m : ℕ}
    (H : Subgroup (FreeGroup (Fin m))) [H.Normal] (n : ℕ)
    (b c : FreeGroup (Fin m)) (hbcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hccyc : FreeGroup.IsCyclicallyReduced c.toWord) (hc : IsPrimitive c)
    (hcn : c ^ n ∈ H) (hbn : b ^ n ∉ H)
    (hfree : ¬(List.replicate 45 c.toWord).flatten <:+: (List.replicate 3 b.toWord).flatten)
    (N : ℕ) : ¬(List.replicate 165 c.toWord).flatten <:+: (List.replicate N b.toWord).flatten := by
  have hcuts : ∀ P Q : List (Fin m × Bool), b.toWord = P ++ Q →
      ¬(List.replicate 164 c.toWord).flatten <:+: Q ++ P := by
    intro P Q hcut hsub
    have hcutinfix : Q ++ P <:+: (List.replicate 3 b.toWord).flatten := by
      refine ⟨P, Q ++ b.toWord, ?_⟩
      simp only [hcut, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.append_assoc]
    exact hfree (((flatten_replicate_prefix c.toWord (show 45 ≤ 164 from Nat.le_add_right 45
        119)).isInfix.trans hsub).trans hcutinfix)
  intro hpower
  obtain ⟨s, hconj⟩ := isConj_pow_of_long_power_infix_of_cyclic_cut_bound b c hbcyc hccyc hc 164
      hcuts N hpower
  apply hbn
  apply pow_mem_of_quotient_isConj H b (c ^ s) n
    ((QuotientGroup.mk' H).map_isConj hconj)
  have heq : (c ^ s) ^ n = (c ^ n) ^ s := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm s n]
  rw [heq]
  exact H.pow_mem hcn s

/-- A quotient by a larger normal subgroup preserves conjugacy. -/
theorem quotient_isConj_mono {G : Type*} [Group G] {N M : Subgroup G}
    [N.Normal] [M.Normal] (hNM : N ≤ M) (x y : G)
    (hxy : IsConj (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) :
    IsConj (QuotientGroup.mk' M x) (QuotientGroup.mk' M y) := by
  exact (QuotientGroup.map N M (MonoidHom.id G) hNM).map_isConj hxy

end BurnsideX.Proof
