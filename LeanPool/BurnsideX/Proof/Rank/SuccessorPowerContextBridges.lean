/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.FixedContexts
public import LeanPool.BurnsideX.Proof.Powers.CyclicCanonical
public import LeanPool.BurnsideX.Proof.Rank.ConstructionInterface

/-! # Bounded context bridges for the chosen power period -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The existing positive-rank cyclic-canonical characterization supplies a
primitive root with an actual fifteen-period canonical occurrence. -/
theorem primitive_context_data_of_cyclically_canonical {m : ℕ} (n s : ℕ) (hs : 0 < s)
    (b : FreeGroup (Fin m)) (hb : IsCyclicallyCanonical n s b) :
    ∃ a : FreeGroup (Fin m), ∃ k : ℕ, IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧ 0 < k ∧ b = a ^ k ∧
      a ^ n ∉ (⋃ i ≤ s, relators n i) ∧
      ∃ A ∈ canonicalWords n s, (List.replicate 15 a.toWord).flatten <:+: A.toWord := by
  obtain ⟨hcyc, ⟨A, hA, hocc⟩, a, k, ha, hk, hroot, hnot⟩ :=
    (isCyclicallyCanonical_pos_iff n s hs b).mp hb
  have hacyc := cyclicallyReduced_of_pow a k hk (hroot ▸ hcyc)
  have hrep : (List.replicate 15 b.toWord).flatten =
      (List.replicate (k * 15) a.toWord).flatten := by
    calc
      _ = (b ^ 15).toWord := (word_pow_of_cyclicallyReduced b hcyc 15).symm
      _ = (a ^ (k * 15)).toWord := by rw [hroot, pow_mul]
      _ = _ := word_pow_of_cyclicallyReduced a hacyc (k * 15)
  have hp := flatten_replicate_prefix a.toWord (show 15 ≤ k * 15 by omega)
  rw [← hrep] at hp
  exact ⟨a, k, ha, hacyc, hk, hroot, hnot, A, hA, hp.isInfix.trans hocc⟩

/-- A literal periodic description gives its exact power identity in the
finite-rank quotient. -/
theorem quotient_power_eq_of_rank_power_shape {m n s : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n s triangles) (C b W Z : FreeGroup (Fin m))
    (K M₀ : ℕ)
    (hshape : ∀ M, M₀ ≤ M → (rankCanonicalForm n s (C ^ M)).toWord =
      W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    ∀ M, M₀ ≤ M →
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) (C ^ M) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) (W * b ^ (M - K) * Z) := by
  intro M hM
  have hgroup : rankCanonicalForm n s (C ^ M) = W * b ^ (M - K) * Z := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk (hshape M hM)
  exact (rankCanonicalForm_preserves_coset hcore (C ^ M)).symm.trans
    (congrArg (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i))) hgroup)

/-- Sampling a primitive-input periodic normalization at affine exponents
regroups the output into the requested positive-power period. The bounded
residue is part of the fixed left cap; no primitivity is imposed on b. -/
theorem rank_power_shape_of_sampled_periodic_contexts {m n s : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n s triangles) (C a b L R W Z : FreeGroup (Fin m))
    (k δ γ N₀ Mbase : ℕ) (hk : 0 < k)
    (hquot : ∀ M, Mbase ≤ M →
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) (C ^ M) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) (L * a ^ (k * M - δ) * R))
    (hnormal : ∀ N, N₀ ≤ N → (rankCanonicalForm n s (L * a ^ N * R)).toWord =
      W.toWord ++ (List.replicate (N - γ) b.toWord).flatten ++ Z.toWord) :
    ∃ K M₀ : ℕ, ∃ W' Z' : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n s (C ^ M)).toWord =
        W'.toWord ++ (List.replicate (M - K) (b ^ k).toWord).flatten ++ Z'.toWord := by
  let K := δ + γ
  let M₀ := max Mbase (K + N₀ + 2)
  let d := k * K - K
  have hKK : K ≤ k * K := by
    simpa only [one_mul] using Nat.mul_le_mul_right K (show 1 ≤ k by omega)
  have hMlarge (M : ℕ) (hM : M₀ ≤ M) : K + N₀ + 2 ≤ M :=
    (le_max_right Mbase _).trans hM
  have hN (M : ℕ) (hM : M₀ ≤ M) : N₀ ≤ k * M - δ := by
    have hmul : M ≤ k * M := by
      simpa only [one_mul] using Nat.mul_le_mul_right M (show 1 ≤ k by omega)
    have hlarge := hMlarge M hM
    dsimp only [K] at hlarge
    omega
  have hexp (M : ℕ) (hM : M₀ ≤ M) : k * M - δ - γ = d + k * (M - K) := by
    have hlarge := hMlarge M hM
    have hsplit : M = K + (M - K) := by omega
    have hmul := congrArg (fun j : ℕ => k * j) hsplit
    rw [Nat.mul_add] at hmul
    rw [hmul]
    dsimp only [d, K] at *
    omega
  have hdesc (M : ℕ) (hM : M₀ ≤ M) : (rankCanonicalForm n s (C ^ M)).toWord =
      W.toWord ++ (List.replicate (k * M - δ - γ) b.toWord).flatten ++ Z.toWord := by
    rw [(hcore.classify _ _).mpr (hquot M ((le_max_left Mbase _).trans hM))]
    exact hnormal (k * M - δ) (hN M hM)
  have hcyc : FreeGroup.IsCyclicallyReduced b.toWord := by
    let N := max N₀ (γ + 2)
    have hlen : 2 ≤ N - γ := by have := le_max_right N₀ (γ + 2); omega
    have htwo := (flatten_replicate_prefix b.toWord hlen).isInfix
    have hsub : (List.replicate (N - γ) b.toWord).flatten <:+:
        (rankCanonicalForm n s (L * a ^ N * R)).toWord := by
      rw [hnormal N (le_max_left _ _)]
      exact ⟨W.toWord, Z.toWord, rfl⟩
    have hdoub : b.toWord ++ b.toWord <:+:
        (rankCanonicalForm n s (L * a ^ N * R)).toWord := by
      simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil] using htwo.trans hsub
    exact cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord hdoub
  have hfull : FreeGroup.IsReduced
      (((W.toWord ++ (List.replicate d b.toWord).flatten) ++
        (List.replicate (k * (M₀ - K)) b.toWord).flatten) ++ Z.toWord) := by
    have hw := hdesc M₀ le_rfl
    rw [hexp M₀ le_rfl, List.replicate_add, List.flatten_append] at hw
    have hred := FreeGroup.isReduced_toWord (x := rankCanonicalForm n s (C ^ M₀))
    rw [hw] at hred
    simpa only [List.append_assoc] using hred
  let W' := FreeGroup.mk (W.toWord ++ (List.replicate d b.toWord).flatten)
  have hW' : W'.toWord = W.toWord ++ (List.replicate d b.toWord).flatten := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hfull.left_of_append.left_of_append]
  refine ⟨K, M₀, W', Z, ?_⟩
  intro M hM
  rw [hdesc M hM, hexp M hM, List.replicate_add, List.flatten_append, hW',
    flatten_replicate_word_pow b hcyc k (M - K)]
  simp only [List.append_assoc]

end BurnsideX.Proof
