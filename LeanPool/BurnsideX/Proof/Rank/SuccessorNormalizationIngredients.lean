/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.CanonicalSetInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.NormalizationIngredients
public import LeanPool.BurnsideX.Proof.Semicanonical.SharpExistence

/-! # The shared immediate ingredients of successor normalization

The canonical set is the paper's winner-output set. Its construction,
invariance and quotient correspondence are substantive proofs, not defining
equations for the opaque representative function. The three children are
developed with the geometry and eventual-power children in the same pass.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher obligation: canonical winner outputs are nested, contain the
immediately canonical words, are inverse closed, and obey the sharp bound.
The ≥78 policy and physical tie-frame consequences in `RepairImpact.md`
remain part of this construction; the conditional winner bound alone does
not prove this statement. -/
theorem rank_canonical_set_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles) :
    RankCanonicalSetHypotheses m n (r + 1) := by
  have hlaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  have hprevCore : ∀ i, i ≤ r + 1 - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hband : (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 123 := by
    have h : (491 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hbound
    linarith only [h]
  have hmu (A : FreeGroup (Fin m))
      (hsmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) A) :
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) A :=
    fun h => hsmall (h.mono_threshold hband)
  refine { nested := ?_, immediate := ?_, inv := ?_, bounded := ?_ }
  · intro B hB
    obtain ⟨A, hA, hsmall, hrun⟩ :=
      (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) B).mp hB
    exact (hlaws.output_properties A B hA (hmu A hsmall) hrun).1
  · intro A hA hsmall
    apply (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) A).mpr
    refine ⟨A, hA, ?_, hlaws.unchanged_small A hA hsmall⟩
    intro h
    exact hsmall (h.mono_threshold ((rankImmediateThreshold_le_half n).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℚ) 46))))
  · intro B hB
    obtain ⟨A, hA, hsmall, hrun⟩ :=
      (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) B).mp hB
    apply (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) B⁻¹).mpr
    refine ⟨A⁻¹, canonicalWords_inv (hprev r le_rfl).toRankCoreHypotheses A hA, ?_,
      hlaws.inv A B hA (hmu A hsmall) hrun⟩
    intro h
    have hback := h.inv_of_core n (r + 1) (by omega) (by omega) hprevCore
    exact hsmall (by simpa only [inv_inv] using hback)
  · intro B hB
    obtain ⟨A, hA, hsmall, hrun⟩ :=
      (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) B).mp hB
    exact (hlaws.output_properties A B hA (hmu A hsmall) hrun).2.1

/-- Higher obligation: every finite-rank quotient class has exactly one
paper-canonical word. The auxiliary group and winner invariance establish
this theorem; it is not assumed in a defining or choice characterization. -/
theorem exists_unique_rank_representative_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (_hset : RankCanonicalSetHypotheses m n (r + 1)) :
    ∀ x : FreeGroup (Fin m), ∃! y : FreeGroup (Fin m),
      y ∈ canonicalWords n (r + 1) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) x := by
  have hlaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  have hprevCore : ∀ i, i ≤ r + 1 - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  let q := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i))
  have hband : (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 123 := by
    have h : (491 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hbound
    linarith only [h]
  have hmu (A : FreeGroup (Fin m))
      (hsmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) A) :
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) A :=
    fun h => hsmall (h.mono_threshold hband)
  intro x
  let P := rankCanonicalForm n r x
  have hP : P ∈ canonicalWords n r := rankCanonicalForm_mem (hprev r le_rfl).toRankCoreHypotheses x
  obtain ⟨A, hA, hsmallA, _, hqAP⟩ :=
    exists_lambda_semicanonical_rankTurn_chain m n hm hn hbound (r + 1) (by omega) hprevCore P hP
  have hLambda : (n : ℚ) / 2 + 3 * 15 + 1 = (n : ℚ) / 2 + 46 := by ring
  rw [hLambda] at hsmallA
  have hqPx : q P = q x := by
    exact QuotientGroup.eq_iff_div_mem.mpr (rankNormalClosure_mono (Nat.le_succ r)
      (QuotientGroup.eq_iff_div_mem.mp
        (rankCanonicalForm_preserves_coset (hprev r le_rfl).toRankCoreHypotheses x)))
  obtain ⟨B, hrunAB⟩ := hlaws.exists_output A hA (hmu A hsmallA)
  have hBprops := hlaws.output_properties A B hA (hmu A hsmallA) hrunAB
  have hBCan : B ∈ canonicalWords n (r + 1) :=
    (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) B).mpr ⟨A, hA, hsmallA, hrunAB⟩
  have hqBx : q B = q x := hBprops.2.2.trans (hqAP.trans hqPx)
  refine ⟨B, ⟨hBCan, hqBx⟩, ?_⟩
  intro Y hY
  obtain ⟨D, hD, hsmallD, hrunDY⟩ :=
    (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) Y).mp hY.1
  have hYprops := hlaws.output_properties D Y hD (hmu D hsmallD) hrunDY
  have hqDA : q D = q A :=
    hYprops.2.2.symm.trans (hY.2.trans (hqBx.symm.trans hBprops.2.2))
  have heq := semicanonical_equivalent_of_quotient_eq_succ m n hm hn hbound r hr triangles hprev
    D A hD hA
    (fun h => hsmallD (h.mono_threshold (by linarith :
      (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + 46)))
    (fun h => hsmallA (h.mono_threshold (by linarith :
      (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + 46))) hqDA
  exact rank_winner_output_eq_of_equivalent_succ m n hm hn hbound r hr triangles hprev
    D A Y B hrunDY hrunAB heq

/-- Higher obligation: a nonempty literal subword of a current canonical
word survives in the new quotient. Its proof needs the actual canonical
output bound, earlier corrected prefix triangles and auxiliary no-collapse;
uniqueness of whole representatives alone would not imply this property. -/
theorem canonical_subword_ne_one_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hset : RankCanonicalSetHypotheses m n (r + 1))
    (_hex : ∀ x : FreeGroup (Fin m), ∃! y : FreeGroup (Fin m),
      y ∈ canonicalWords n (r + 1) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) x) :
    ∀ A ∈ canonicalWords (m := m) n (r + 1), ∀ b : FreeGroup (Fin m),
      b ≠ 1 → b.toWord <:+: A.toWord →
      b ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) := by
  intro A hA b hb hsub hvanish
  obtain ⟨U, hU, hsmallU, hUne, hqUb⟩ :=
    exists_nonempty_bounded_subword_representative_succ m n hm hn hbound r hr triangles hprev
      A b hA (hset.bounded A hA) hb hsub
  have hprevCore : ∀ i, i ≤ r + 1 - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hqU1 :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) U =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) (1 : FreeGroup
            (Fin m)) := by
    rw [hqUb, map_one]
    simpa only [QuotientGroup.mk'_apply] using (QuotientGroup.eq_one_iff b).mpr hvanish
  have heq := semicanonical_equivalent_of_quotient_eq_succ m n hm hn hbound r hr triangles hprev
    U 1 hU (one_mem_canonicalWords_of_core (hprev r le_rfl).toRankCoreHypotheses) hsmallU
    (not_hasLargeRankPower_one n (r + 1) _ (by positivity)) hqU1
  have hback := heq.symm m n hm hn hbound (r + 1) (by omega) hprevCore
  exact hUne (IsSemicanonicalTurnEquivalent.eq_one_of_left_one (by omega) hback)

end BurnsideX.Proof
