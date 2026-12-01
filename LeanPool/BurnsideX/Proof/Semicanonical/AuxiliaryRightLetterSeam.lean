/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RefinedProductEvaluation
public import LeanPool.BurnsideX.Proof.Semicanonical.RefinedLetterRepresentative
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryRefinement
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryLetterEndpointComparison
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # The two actual seam histories with a last signed letter -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: for two lambda-bounded representatives and one literal letter,
compare the actual prepared/refined seam histories. The operation's descent
packet is already available, but contains no associativity or Group law.
Track the inherited letter through every high seam turn and compare the
bounded terminal histories in the auxiliary relation, as in the paper's
first case of `associativity_in_scan`. -/
theorem rank_auxiliary_right_letter_assoc_of_lambda_representatives (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hmul : RankAuxiliaryMulRealizationHypotheses m n s (rankAuxiliaryMul n s))
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X})
    (hA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val)
    (hB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B.val)
    (x : Fin m × Bool)
    (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x])) :
    rankAuxiliaryMul n s
        (rankAuxiliaryMul n s (rankAuxiliaryClassOf n s A) (rankAuxiliaryClassOf n s B))
        (rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hx⟩) =
      rankAuxiliaryMul n s (rankAuxiliaryClassOf n s A)
        (rankAuxiliaryMul n s (rankAuxiliaryClassOf n s B)
          (rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hx⟩)) := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s
    ((Nat.succ_pos 1).trans_le hs) hcores ((n : ℚ) / 2 + 46) (auxiliary_half_add_le
        (Nat.le_add_right 46 31))
  -- Use the wide preparation to evaluate the product and the narrower one to transport the letter.
  obtain ⟨Dwide, pw, qw, Xw, Cw, Lw, Qw, Rw, Uw, Vw, hwide, hpathWide⟩ :=
    exists_rank_auxiliary_prepared_endpoint m n hm hn hbound s hs hcores A B
  obtain ⟨D, p, q, X, C, L, Q, R, U, V, hprepared, hpath⟩ :=
    exists_rank_auxiliary_prepared_endpoint_with_band m n hm hn hbound s hs hcores A B
      ((n : ℚ) / 2 + 47) (by linarith) (by linarith)
      (fun h => hA (h.mono_threshold (by linarith)))
      (fun h => hB (h.mono_threshold (by linarith)))
  obtain ⟨Z, hZ, hZmu, hZwide, hZnarrow⟩ :=
    exists_common_bounded_fork_of_product_preparations_with_bands hm hn hbound (by omega)
      hcores ((n : ℚ) / 2 + 46) (auxiliary_nat_le_half_add (a := 94) ((Nat.le_add_right 188
          303).trans hbound) 46)
      (auxiliary_half_add_le (Nat.le_add_right 46 31)) ((n : ℚ) / 2 + 77) ((n : ℚ) / 2 + 47)
      (auxiliary_half_add_le (Nat.le_add_right 46 31)) (auxiliary_half_add_le (Nat.le_succ 46))
          le_rfl
      (auxiliary_half_add_le (Nat.le_add_right 47 30)) hA hB hwide hprepared
  have hthreshold : (139 : ℚ) ≤ (n : ℚ) / 2 + 15 := auxiliary_nat_le_half_add (a := 139)
      ((Nat.le_add_right 278 213).trans hbound) 15
  have hWideNarrow : IsSemicanonicalTurnEquivalent n s Dwide.val D.val :=
    semicanonical_equivalent_of_two_high_turn_chains m n hm hn hbound s (by omega) hcores
      Z Dwide.val D.val hZ hZmu Dwide.property.2 D.property.2
      (hZwide.trans (Relation.ReflTransGen.mono (fun _ _ h => h.mono_threshold hthreshold) _ _
          hpathWide))
      (hZnarrow.trans (Relation.ReflTransGen.mono (fun _ _ h => h.mono_threshold hthreshold) _ _
          hpath))
  obtain ⟨D₀, hD₀, hsmallD₀, hDD₀, hrefineD₀⟩ := exists_lambda_representative_with_refinement
    m n hm hn hbound s (by omega) hcores D.val D.property.1 D.property.2
  let D' : {Y : FreeGroup (Fin m) // Y ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) Y} :=
    ⟨D₀, hD₀, fun h => hsmallD₀ (h.mono_threshold (auxiliary_half_add_le le_rfl))⟩
  have hclass : rankAuxiliaryClassOf n s Dwide = rankAuxiliaryClassOf n s D' :=
    ((rankAuxiliaryClassOf_eq_iff n s heq Dwide D).mpr hWideNarrow).trans
      ((rankAuxiliaryClassOf_eq_iff n s heq D D').mpr hDD₀)
  let Narrow := {Y : FreeGroup (Fin m) // Y ∈ canonicalWords n (s - 1) ∧
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) Y}
  let letter : Narrow := ⟨FreeGroup.mk [x], hx⟩
  have hpos : 0 < s := (Nat.succ_pos 1).trans_le hs
  have withinWide (Y : Narrow) : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) Y.val :=
    fun h => Y.property.2 (h.mono_threshold (add_le_add le_rfl
      (show (46 : ℚ) ≤ 77 from Nat.cast_le.mpr (Nat.le_add_right 46 31))))
  have hrefl (Y : Narrow) : IsSemicanonicalTurnEquivalent n s Y.val Y.val :=
    IsSemicanonicalTurnEquivalent.refl n s Y.val Y.property.1 (withinWide Y)
  have hsmallRaw (Y : Narrow) (hy : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) Y.val) :
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
        (rankCanonicalForm n (s - 1) (Y.val * letter.val)) := by
    have he : (46 : ℚ) + 15 = 61 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (congrArg (fun z : ℕ => (z : ℚ)) (show (46 : ℕ) + 15 = 61 from rfl))
    have hnonneg : (0 : ℚ) ≤ (n : ℚ) / 2 + 46 := add_nonneg (div_nonneg (Nat.cast_nonneg n)
        zero_le_two)
      (Nat.cast_nonneg 46 : (0 : ℚ) ≤ 46)
    simpa only [add_assoc, he] using not_hasLargeRankPower_normalized_mul_letter
      m n hm hn hbound s hpos hcores _ hnonneg Y.val Y.property.1 hy x hx.1
  obtain ⟨b, hb, hb46, hBb, hbpath⟩ := exists_refined_letter_representative
    m n hm hn hbound s hpos hcores B.val B.property.1 hB x hx.1
  obtain ⟨e, he, he46, _hDe, hepath⟩ := exists_refined_letter_representative
    m n hm hn hbound s hpos hcores D₀ hD₀ hsmallD₀ x hx.1
  let Bx : Narrow := ⟨b, hb, hb46⟩
  let E : Narrow := ⟨e, he, he46⟩
  have compute (Y T : Narrow) (hy : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) Y.val)
      (hpathT : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15))
        (rankCanonicalForm n (s - 1) (Y.val * letter.val)) T.val) :
      rankAuxiliaryMul n s (rankAuxiliaryClassOf n s Y) (rankAuxiliaryClassOf n s letter) =
        rankAuxiliaryClassOf n s T :=
    auxiliary_mul_eq_of_wide_representatives hm hn hbound hs hprev hmul Y letter T _ _
      (hrefl Y) (hrefl letter) (auxiliary_endpoint_of_normalized_refinement hm hn hbound hs hprev
        Y.property.1 hx.1 (withinWide Y) (withinWide letter) T.property.1 T.property.2 (hsmallRaw
            Y hy) hpathT)
  let raw := rankCanonicalForm n (s - 1) (B.val * letter.val)
  have hrawCan := rankCanonicalForm_mem (hcores (s - 1) le_rfl) (B.val * letter.val)
  have hrawWide : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) raw := fun h =>
    hsmallRaw B hB (h.mono_threshold (add_le_add le_rfl
      (show (61 : ℚ) ≤ 77 from Nat.cast_le.mpr (Nat.le_add_right 61 16))))
  obtain ⟨f, hf⟩ := exists_rank_auxiliary_wide_prepared_endpoint m n hm hn hbound s hs hcores
    A.val raw A.property.1 hrawCan (withinWide A) hrawWide
  let F : Narrow := ⟨f, hf.canonical, hf.bounded⟩
  have hvalF := auxiliary_mul_eq_of_wide_representatives hm hn hbound hs hprev hmul
    A Bx F A.val raw (hrefl A) (hBb.symm m n hm hn hbound s hpos hcores) hf
  obtain ⟨p', q', X', C', L', Q', R', U', V', hprepared', hpath'⟩ := hf.history
  rw [hmul.prepared_product A B Dwide pw qw Xw Cw Lw Qw Rw Uw Vw hwide hpathWide,
    hclass, compute D' E hsmallD₀ hepath, compute B Bx hB hbpath, hvalF]
  apply (rankAuxiliaryClassOf_eq_iff n s heq E F).mpr
  exact rank_auxiliary_right_letter_prepared_endpoints_equivalent m n hm hn hbound
    s hs triangles hprev A B D F hA hB x hx.1 D₀ hD₀ hsmallD₀ hrefineD₀
    p q X C L Q R U V p' q' X' C' L' Q' R' U' V' hprepared hpath hprepared' hpath'
    E.val E.property.2 (Relation.ReflTransGen.mono (fun _ _ ht => ht.mono_threshold hthreshold) _
        _ hepath)

end BurnsideX.Proof
