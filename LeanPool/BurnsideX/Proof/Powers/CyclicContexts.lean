/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorPowerContextBridges

/-! # Fixed contexts of an already cyclically canonical period

The period can be a proper positive power. The bounded residue is absorbed
into the fixed left cap; it is not discarded by division of exponents.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The old fixed-context theorem retains an arbitrary cyclically canonical
period, including its whole positive-power multiplicity. -/
theorem canonical_power_shape_in_context_of_cyclically_canonical (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    (hcore : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
    (b L R : FreeGroup (Fin m)) (hb : IsCyclicallyCanonical n r b) :
    ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (L * b ^ M * R)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
  obtain ⟨a, k, ha, hcyc, hk, hroot, hnot, hocc⟩ :=
    primitive_context_data_of_cyclically_canonical n r hr b hb
  obtain ⟨J, N₀, W, Z, hcontext⟩ := canonical_power_shape_in_context
    m n hm hn hbound r hcore a ha hcyc hnot hocc L R
  let M₀ := J + N₀ + 2
  let d := k * J - J
  have hkJ : J ≤ k * J := by
    simpa only [one_mul] using Nat.mul_le_mul_right J (show 1 ≤ k by omega)
  have hexp (M : ℕ) (hM : M₀ ≤ M) : k * M - J = d + k * (M - J) := by
    have hJM : J ≤ M := by dsimp only [M₀] at hM; omega
    have hsplit : M = J + (M - J) := by omega
    have hmul := congrArg (fun t : ℕ => k * t) hsplit
    rw [Nat.mul_add] at hmul
    dsimp only [d]
    omega
  have hdesc (M : ℕ) (hM : M₀ ≤ M) :
      (rankCanonicalForm n r (L * b ^ M * R)).toWord =
        W.toWord ++ (List.replicate (k * M - J) a.toWord).flatten ++ Z.toWord := by
    have hmul : M ≤ k * M := by
      simpa only [one_mul] using Nat.mul_le_mul_right M (show 1 ≤ k by omega)
    rw [hroot, ← pow_mul]
    apply hcontext
    dsimp only [M₀] at hM
    omega
  have hfull : FreeGroup.IsReduced
      (((W.toWord ++ (List.replicate d a.toWord).flatten) ++
        (List.replicate (k * (M₀ - J)) a.toWord).flatten) ++ Z.toWord) := by
    have hw := hdesc M₀ le_rfl
    rw [hexp M₀ le_rfl, List.replicate_add, List.flatten_append] at hw
    have hred := FreeGroup.isReduced_toWord
      (x := rankCanonicalForm n r (L * b ^ M₀ * R))
    rw [hw] at hred
    simpa only [List.append_assoc] using hred
  let W' := FreeGroup.mk (W.toWord ++ (List.replicate d a.toWord).flatten)
  have hW' : W'.toWord = W.toWord ++ (List.replicate d a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hfull.left_of_append.left_of_append]
  refine ⟨J, M₀, W', Z, ?_⟩
  intro M hM
  rw [hdesc M hM, hexp M hM, List.replicate_add, List.flatten_append, hW', hroot,
    flatten_replicate_word_pow a hcyc k (M - J)]
  simp only [List.append_assoc]

end BurnsideX.Proof
