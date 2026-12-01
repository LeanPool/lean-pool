/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Rank.RankOnePowers
public import LeanPool.BurnsideX.Proof.Rank.RankOneInterface
public import LeanPool.BurnsideX.Proof.Powers.FixedContexts

/-!
# Rank-one eventual periodic shape from the explicit Core laws

The cyclic-coproduct argument supplies a period whose powers are balanced.
The existing fixed-context theorem then handles a lifted conjugator. This
uses no global rank-realization theorem or rank-one IH 13.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- IH 13 at rank one, proved after the rank-one Core laws are available. -/
theorem rankOne_powers_of_core (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ 1 → RankCoreHypotheses m n j triangles)
    (x : FreeGroup (Fin m))
    (hx : x ^ n ∉ Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) :
    ∃ K M₀ : ℕ, ∃ W Z b : FreeGroup (Fin m),
      (∀ M, M₀ ≤ M → (rankCanonicalForm n 1 (x ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) ∧
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) x)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) b) := by
  let N := Subgroup.normalClosure (⋃ i ≤ 1, relators (m := m) n i)
  let q := QuotientGroup.mk' N
  let φ : FreeGroup (Fin m) →* Monoid.CoprodI
      (fun _ : Fin m => Multiplicative (ZMod n)) :=
    FreeGroup.lift (fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
  have hφ : ∀ i : Fin m, φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1) :=
    fun _ => FreeGroup.lift_apply_of
  obtain ⟨e, he⟩ := RankOneQuotient.exists_rankOne_quotient_mulEquiv m n
  have heq (z : FreeGroup (Fin m)) : e (q z) = φ z := he z
  have hxn : q (x ^ n) ≠ 1 := by
    intro h
    exact hx ((QuotientGroup.eq_one_iff (x ^ n)).mp h)
  have hφxn : (φ x) ^ n ≠ 1 := by
    intro h
    apply hxn
    apply e.injective
    rw [heq, map_one, map_pow, h]
  obtain ⟨b, hconj, hbcyc, hfixed⟩ :=
    RankOnePowers.exists_balanced_period_with_fixed_powers n φ hφ (φ x) hφxn
  have hconjq : IsConj (q x) (q b) := by
    rw [← heq x, ← heq b] at hconj
    have h := e.symm.toMonoidHom.map_isConj hconj
    simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulEquiv.symm_apply_apply] using h
  have hbn : q (b ^ n) ≠ 1 := by
    intro hb
    have h := IsConj.pow n hconjq
    rw [← map_pow, ← map_pow, hb] at h
    exact hxn (isConj_one_left.mp h)
  have hbne : b ≠ 1 := by
    intro hb
    apply hbn
    rw [hb, one_pow, map_one]
  obtain ⟨a, k, ha, hk, hroot⟩ := exists_primitive_root b hbne
  have hacyc := cyclicallyReduced_of_pow a k hk (hroot ▸ hbcyc)
  have hnot : a ^ n ∉ (⋃ i ≤ 1, relators n i) := by
    intro h
    have han : q (a ^ n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure h)
    apply hbn
    have hp : b ^ n = (a ^ n) ^ k := by
      rw [hroot, ← pow_mul, ← pow_mul, Nat.mul_comm k n]
    rw [hp, map_pow, han, one_pow]
  have hb15 : b ^ 15 ∈ canonicalWords n 1 := by
    rw [rankOne_image m n hn]
    refine ⟨b ^ 15, ?_⟩
    rw [rankCanonicalForm_one n hn]
    exact hfixed 15
  have hocc : ∃ A ∈ canonicalWords n 1,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord := by
    refine ⟨b ^ 15, hb15, ?_⟩
    have hp : (b ^ 15).toWord = (List.replicate (k * 15) a.toWord).flatten := by
      rw [hroot, ← pow_mul, word_pow_of_cyclicallyReduced a hacyc]
    rw [hp]
    exact (flatten_replicate_prefix a.toWord (by omega : 15 ≤ k * 15)).isInfix
  obtain ⟨c, hc⟩ := isConj_iff.mp hconjq
  obtain ⟨L, hL⟩ := QuotientGroup.mk'_surjective N c⁻¹
  have hxgroup : q x = q L * q b * (q L)⁻¹ := by
    rw [hL, inv_inv, ← hc]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  have hquot (M : ℕ) (_hM : 0 ≤ M) :
      q (x ^ M) = q (L * b ^ (M - 0) * L⁻¹) := by
    rw [Nat.sub_zero, map_pow, hxgroup, conj_pow,
      map_mul, map_mul, map_pow, map_inv]
  obtain ⟨K, M₀, W, Z, hshape⟩ := periodic_shape_of_power_root
    m n hm hn hbound 1 hcore a b x L L⁻¹ ha hacyc k hk hroot hnot hocc 0 0 hquot
  exact ⟨K, M₀, W, Z, b, hshape, hconjq⟩

end BurnsideX.Proof
