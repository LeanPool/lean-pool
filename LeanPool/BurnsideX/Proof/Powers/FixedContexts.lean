/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.Contexts

/-!
# Powers: FixedContexts

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A fixed left context changes only the fixed end of a canonical periodic
family. One long protected block survives the selected product triangle; IH 11
then extends that one canonical word to every later exponent. -/
theorem canonical_periodic_left_context (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (_hm : 2 ≤ m) (_hn : Odd n)
    (_hbound : 491 ≤ n) (r : ℕ) (hcore : RankCoreHypotheses m n r triangles) (a : FreeGroup
        (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (A R Y Z : FreeGroup (Fin m)) (K Mbase t : ℕ)
    (hshape : ∀ M, Mbase ≤ M → (rankCanonicalForm n r (a ^ M * R)).toWord =
      Y.toWord ++ (List.replicate (M - K) a.toWord).flatten ++ Z.toWord)
    (hZ : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) Z =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (a ^ t * R)) :
    ∃ K' M₀ : ℕ, ∃ W : FreeGroup (Fin m), t ≤ K' ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) W =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (A * a ^ (K' - t)) ∧
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (A * a ^ M * R)).toWord =
        W.toWord ++ (List.replicate (M - K') a.toWord).flatten ++ Z.toWord := by
  let h := hcore
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  let A₀ := rankCanonicalForm n r A
  let M₀ := Mbase + K + t + A₀.toWord.length + 90
  let K' := M₀ - 15
  let B := rankCanonicalForm n r (a ^ M₀ * R)
  let U := Y.toWord ++ (List.replicate (M₀ - K - 30) a.toWord).flatten
  have hMbase : Mbase ≤ M₀ := by dsimp only [M₀]; omega
  have hMlarge : K + 30 + A₀.toWord.length ≤ M₀ := by dsimp only [M₀]; omega
  have hMt : t + 30 ≤ M₀ := by dsimp only [M₀]; omega
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hw => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hw))
  have hmul : M₀ - K - 30 ≤ (M₀ - K - 30) * a.toWord.length := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (M₀ - K - 30) (show 1 ≤ a.toWord.length by omega)
  have hshort : A₀.toWord.length ≤ U.length := by
    simp [U]
    omega
  have hBword : B.toWord = U ++ (List.replicate 15 a.toWord).flatten ++
      ((List.replicate 15 a.toWord).flatten ++ Z.toWord) := by
    rw [hshape M₀ hMbase]
    rw [show M₀ - K = (M₀ - K - 30) + 15 + 15 by omega]
    simp only [U, List.replicate_add, List.flatten_append, List.append_assoc]
  have htail := periodic_suffix_retained_in_product h A₀ B
    (rankCanonicalForm_mem h A) (rankCanonicalForm_mem h (a ^ M₀ * R)) a ha hnot U
      ((List.replicate 15 a.toWord).flatten ++ Z.toWord) hBword hshort
  obtain ⟨Wraw, hWraw⟩ := htail
  let C := rankCanonicalForm n r (A₀ * B)
  have hWred : FreeGroup.IsReduced Wraw := by
    have hc : FreeGroup.IsReduced
        (Wraw ++ ((List.replicate 15 a.toWord).flatten ++ Z.toWord)) := by
      rw [hWraw]
      exact FreeGroup.isReduced_toWord
    exact hc.left_of_append
  let W := FreeGroup.mk Wraw
  have hWword : W.toWord = Wraw := by rw [FreeGroup.toWord_mk, hWred.reduce_eq]
  have hCword : C.toWord = W.toWord ++ (List.replicate 15 a.toWord).flatten ++ Z.toWord := by
    rw [hWword, List.append_assoc]
    exact hWraw.symm
  have hCgroup : C = W * a ^ 15 * Z := by
    simpa only [← word_pow_of_cyclicallyReduced a hcyc 15, ← FreeGroup.mul_mk,
      FreeGroup.mk_toWord] using congrArg FreeGroup.mk hCword
  have hmem : W * a ^ 15 * Z ∈ canonicalWords n r := by
    rw [← hCgroup]
    exact rankCanonicalForm_mem h (A₀ * B)
  have hred : FreeGroup.IsReduced
      (W.toWord ++ (List.replicate 15 a.toWord).flatten ++ Z.toWord) := by
    rw [← hCword]
    exact FreeGroup.isReduced_toWord
  have hCquot : f C = f (A * a ^ M₀ * R) := by
    have hc := rankCanonicalForm_preserves_coset h (A₀ * B)
    have hA₀ := rankCanonicalForm_preserves_coset h A
    have hB := rankCanonicalForm_preserves_coset h (a ^ M₀ * R)
    change f C = f (A₀ * B) at hc
    change f A₀ = f A at hA₀
    change f B = f (a ^ M₀ * R) at hB
    rw [map_mul, hA₀, hB, ← map_mul] at hc
    simpa only [mul_assoc] using hc
  have hZ' : f Z = f (a ^ t * R) := hZ
  have hprod : f W * f a ^ (15 + t) = f A * f a ^ M₀ := by
    apply mul_right_cancel (b := f R)
    rw [hCgroup, map_mul, map_mul, hZ', map_mul] at hCquot
    simpa only [map_mul, map_pow, pow_add, mul_assoc] using hCquot
  have hK't : t ≤ K' := by dsimp only [K']; omega
  have hWquot : f W = f (A * a ^ (K' - t)) := by
    have hsplit : M₀ = (K' - t) + (15 + t) := by dsimp only [K']; omega
    have heq : f W * f a ^ (15 + t) = (f A * f a ^ (K' - t)) * f a ^ (15 + t) := by
      calc
        _ = f A * f a ^ M₀ := hprod
        _ = _ := by rw [hsplit, pow_add, mul_assoc]
    simpa only [map_mul, map_pow] using mul_right_cancel heq
  refine ⟨K', M₀, W, hK't, hWquot, ?_⟩
  intro M hM
  have hN : 15 ≤ M - K' := by dsimp only [K']; omega
  obtain ⟨hnew, hnewred⟩ := h.extend a ha hnot W Z W Z hred hred hmem hmem (M - K') hN
  have heq : f (W * a ^ (M - K') * Z) = f (A * a ^ M * R) := by
    rw [map_mul, map_mul, hWquot, hZ']
    simp only [map_mul, map_pow]
    calc
      f A * f a ^ (K' - t) * f a ^ (M - K') * (f a ^ t * f R) =
          (f A * (f a ^ (K' - t) * f a ^ (M - K') * f a ^ t)) * f R := by
        simp only [mul_assoc]
      _ = (f A * f a ^ (K' - t + (M - K') + t)) * f R := by rw [pow_add, pow_add]
      _ = _ := by rw [show K' - t + (M - K') + t = M by omega]
  have hcan : rankCanonicalForm n r (A * a ^ M * R) = W * a ^ (M - K') * Z :=
    ((h.classify _ _).mpr heq.symm).trans (h.fixed _ hnew)
  rw [hcan, FreeGroup.toWord_mul, FreeGroup.toWord_mul,
    word_pow_of_cyclicallyReduced a hcyc (M - K'),
    FreeGroup.IsReduced.reduce_eq hnewred.left_of_append, hnewred.reduce_eq]

/-- Fixed contexts on both sides preserve the eventual primitive period. -/
theorem canonical_power_shape_in_context (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hcore : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
        (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (L R : FreeGroup (Fin m)) :
    ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (L * a ^ M * R)).toWord =
        W.toWord ++ (List.replicate (M - K) a.toWord).flatten ++ Z.toWord := by
  let h := (hcore r le_rfl)
  have hnotInv := inv_pow_not_mem_rankRelators_upto (hcore) a hnot
  have hoccInv : ∃ A ∈ canonicalWords n r,
      (List.replicate 15 a⁻¹.toWord).flatten <:+: A.toWord := by
    obtain ⟨A, hA, hsub⟩ := hocc
    refine ⟨A⁻¹, canonicalWords_inv h A hA, ?_⟩
    simpa only [invRev_flatten_replicate, FreeGroup.toWord_inv] using invRev_isInfix hsub
  obtain ⟨Y₀, Z₀, _, hZ₀, _, _, hshape₀⟩ := canonical_power_shape_with_boundaries
    m n hm hn hbound r hcore a⁻¹ ha.inv (cyclicallyReduced_inv a hcyc) hnotInv hoccInv
  have hbase : ∀ M, 60 ≤ M → (rankCanonicalForm n r (a⁻¹ ^ M * 1)).toWord =
      Y₀.toWord ++ (List.replicate (M - 30) a⁻¹.toWord).flatten ++ Z₀.toWord := by
    intro M hM
    simpa only [mul_one] using hshape₀ M hM
  have hbaseZ :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) Z₀ =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (a⁻¹ ^ 15 * 1) := by
    simpa only [mul_one] using hZ₀
  obtain ⟨K₁, M₁, W₁, hK₁, hW₁, hshape₁⟩ := canonical_periodic_left_context
    m n hm hn hbound r (hcore r le_rfl) a⁻¹ ha.inv (cyclicallyReduced_inv a hcyc) hnotInv
      R⁻¹ 1 Y₀ Z₀ 30 60 15 hbase hbaseZ
  have hright : ∀ M, M₁ ≤ M → (rankCanonicalForm n r (a ^ M * R)).toWord =
      Z₀⁻¹.toWord ++ (List.replicate (M - K₁) a.toWord).flatten ++ W₁⁻¹.toWord := by
    intro M hM
    rw [show a ^ M * R = (R⁻¹ * a⁻¹ ^ M * 1)⁻¹ by
      simp only [mul_one, mul_inv_rev, inv_pow, inv_inv]]
    rw [h.inv, FreeGroup.toWord_inv, hshape₁ M hM]
    simp only [FreeGroup.invRev_append, invRev_flatten_replicate,
      FreeGroup.toWord_inv, FreeGroup.invRev_invRev, List.append_assoc]
  have hrightZ :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) W₁⁻¹ =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (a ^ (K₁ - 15) * R) := by
    rw [map_inv, hW₁, ← map_inv, mul_inv_rev, inv_pow, inv_inv, inv_inv]
  obtain ⟨K₂, M₂, W₂, _, _, hshape₂⟩ := canonical_periodic_left_context
    m n hm hn hbound r (hcore r le_rfl) a ha hcyc hnot L R Z₀⁻¹ W₁⁻¹ K₁ M₁ (K₁ - 15) hright hrightZ
  exact ⟨K₂, M₂, W₂, W₁⁻¹, hshape₂⟩

/-- Rebase a primitive-period description to a positive-power period. The
bounded residue is absorbed into the fixed beginning, preserving the requested
period without assuming that it is primitive. -/
theorem periodic_shape_of_power_root (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hcore : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
        (a b x L R : FreeGroup (Fin m))
    (ha : IsPrimitive a) (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (k : ℕ) (hk : 0 < k) (hroot : b = a ^ k)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (Kold Mbase : ℕ)
    (hquot : ∀ M, Mbase ≤ M →
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (x ^ M) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))
        (L * b ^ (M - Kold) * R)) :
    ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (x ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
  obtain ⟨J, N₀, W, Z, hcontext⟩ := canonical_power_shape_in_context
    m n hm hn hbound r hcore a ha hcyc hnot hocc L R
  let K := Kold + J
  let M₀ := max Mbase (Kold + J + N₀ + 60)
  let d := k * J - J
  have hkJ : J ≤ k * J := by
    simpa only [one_mul] using Nat.mul_le_mul_right J (show 1 ≤ k by omega)
  have hexp (M : ℕ) (hM : M₀ ≤ M) : k * (M - Kold) - J = d + k * (M - K) := by
    have hlarge : Kold + J ≤ M := (by
      have h := (le_max_right Mbase (Kold + J + N₀ + 60)).trans hM
      omega)
    have hsplit : M - Kold = J + (M - K) := by dsimp only [K]; omega
    rw [hsplit, Nat.mul_add]
    dsimp only [d]
    omega
  have hN (M : ℕ) (hM : M₀ ≤ M) : N₀ ≤ k * (M - Kold) := by
    have hlarge := (le_max_right Mbase (Kold + J + N₀ + 60)).trans hM
    have hmul : M - Kold ≤ k * (M - Kold) := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right (M - Kold) (show 1 ≤ k by omega)
    omega
  have hdesc (M : ℕ) (hM : M₀ ≤ M) : (rankCanonicalForm n r (x ^ M)).toWord =
      W.toWord ++ (List.replicate (k * (M - Kold) - J) a.toWord).flatten ++ Z.toWord := by
    have hcan := (((hcore r le_rfl)).classify _ _).mpr
      (hquot M ((le_max_left Mbase _).trans hM))
    rw [hcan, hroot, ← pow_mul]
    exact hcontext _ (hN M hM)
  have hfull : FreeGroup.IsReduced
      (((W.toWord ++ (List.replicate d a.toWord).flatten) ++
        (List.replicate (k * (M₀ - K)) a.toWord).flatten) ++ Z.toWord) := by
    have hw := hdesc M₀ le_rfl
    rw [hexp M₀ le_rfl, List.replicate_add, List.flatten_append] at hw
    have hr := FreeGroup.isReduced_toWord (x := rankCanonicalForm n r (x ^ M₀))
    rw [hw] at hr
    simpa only [List.append_assoc] using hr
  let W' := FreeGroup.mk (W.toWord ++ (List.replicate d a.toWord).flatten)
  have hW' : W'.toWord = W.toWord ++ (List.replicate d a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hfull.left_of_append.left_of_append]
  refine ⟨K, M₀, W', Z, ?_⟩
  intro M hM
  rw [hdesc M hM, hexp M hM, List.replicate_add, List.flatten_append, hW', hroot,
    flatten_replicate_word_pow a hcyc k (M - K)]
  simp only [List.append_assoc]

end BurnsideX.Proof
