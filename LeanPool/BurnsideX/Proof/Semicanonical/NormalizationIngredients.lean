/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerStability
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryGroupModel
public import LeanPool.BurnsideX.Proof.Semicanonical.NonemptyRefinement
public import LeanPool.BurnsideX.Proof.Semicanonical.SubwordPreparation

/-! # The joint winner, auxiliary quotient and noncollapse ingredients

These four Higher obligations form the next common normalization layer.
They do not assume current-rank geometry or power laws.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: construct actual winner outputs and prove their quantitative,
quotient, small-word and inversion properties. The μ-domain extension used
by the supplied paper statements is included here as a proof obligation. -/
theorem rank_winner_output_laws_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles) :
    RankWinnerOutputHypotheses m n (r + 1) (IsRankWinnerOutput n (r + 1)) := by
  exact rank_winner_output_laws_of_runs m n hm hn hbound (r + 1) (by omega)
    triangles (fun i hi => hprev i (by omega))

/-- Higher: actual outputs agree for bounded-turn-equivalent inputs. This
includes determinism at one input, ≥78 inserted/deleted-label transport and
independence of the physical tie frame. All runs use the same fixed sequence. -/
theorem rank_winner_output_eq_of_equivalent_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (A B U V : FreeGroup (Fin m))
    (hAU : IsRankWinnerOutput n (r + 1) A U)
    (hBV : IsRankWinnerOutput n (r + 1) B V)
    (heq : IsSemicanonicalTurnEquivalent n (r + 1) A B) : U = V := by
  have hlaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  have hband : (n : ℚ) / 2 + 77 ≤ (n : ℚ) - 123 := by
    have hhalf : (200 : ℚ) ≤ (n : ℚ) / 2 := by
      apply (le_div_iff₀ (show (0 : ℚ) < 2 from zero_lt_two)).mpr
      have hcast : ((200 * 2 : ℕ) : ℚ) ≤ n :=
        Nat.cast_le.mpr ((Nat.le_add_right 400 91).trans hbound)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
    have hsum : (77 : ℚ) + 123 = 200 := by
      have hcast : ((77 + 123 : ℕ) : ℚ) = ((200 : ℕ) : ℚ) := rfl
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hcast
    apply (le_sub_iff_add_le).mpr
    calc
      (n : ℚ) / 2 + 77 + 123 = (n : ℚ) / 2 + 200 := by rw [add_assoc, hsum]
      _ ≤ (n : ℚ) / 2 + (n : ℚ) / 2 := add_le_add_right hhalf _
      _ = n := add_halves _
  obtain ⟨hA, _, hpath⟩ := (isSemicanonicalTurnEquivalent_iff n (r + 1) A B).mp heq
  have hAmu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) A :=
    fun h => hA.2 (h.mono_threshold hband)
  have hpath' : Relation.ReflTransGen (fun X Y =>
      (X ∈ canonicalWords n r ∧ ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) X) ∧
      (Y ∈ canonicalWords n r ∧ ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) Y) ∧
        IsRankTurnAtLeast n (r + 1) 15 X Y) A B := by
    apply Relation.ReflTransGen.mono (r := fun X Y =>
      (X ∈ canonicalWords n ((r + 1) - 1) ∧
        ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 77) X) ∧
      (Y ∈ canonicalWords n ((r + 1) - 1) ∧
        ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 77) Y) ∧
        IsRankTurnAtLeast n (r + 1) 15 X Y) ?_ A B hpath
    intro X Y hstep
    refine ⟨⟨?_, fun h => hstep.1.2 (h.mono_threshold hband)⟩,
      ⟨?_, fun h => hstep.2.1.2 (h.mono_threshold hband)⟩, hstep.2.2⟩
    · simpa only [Nat.add_sub_cancel] using hstep.1.1
    · simpa only [Nat.add_sub_cancel] using hstep.2.1.1
  exact rank_winner_output_eq_of_mu_chain_succ m n hm hn hbound r hr triangles hprev hlaws
    A B U V (by simpa only [Nat.add_sub_cancel] using hA.1) hAmu hpath' hAU hBV

/-- Higher: the auxiliary group identifies quotient equality with bounded
turn equivalence on its n/2+46 carrier. The converse already follows from
proved turn-coset preservation; this is the substantial missing implication. -/
theorem semicanonical_equivalent_of_quotient_eq_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n r) (hB : B ∈ canonicalWords n r)
    (hsmallA : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) A)
    (hsmallB : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) B)
    (heq : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) A =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) B) :
    IsSemicanonicalTurnEquivalent n (r + 1) A B := by
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  obtain ⟨A₁, hA₁, hsmallA₁, hAA₁⟩ := exists_lambda_representative_in_auxiliary_class
    m n hm hn hbound (r + 1) (by omega) hprevCore A
    (by simpa only [Nat.add_sub_cancel] using hA) hsmallA
  obtain ⟨B₁, hB₁, hsmallB₁, hBB₁⟩ := exists_lambda_representative_in_auxiliary_class
    m n hm hn hbound (r + 1) (by omega) hprevCore B
    (by simpa only [Nat.add_sub_cancel] using hB) hsmallB
  have heq₁ := (hAA₁.preserves_coset (hprevCore r (by omega))).symm.trans
    (heq.trans (hBB₁.preserves_coset (hprevCore r (by omega))))
  obtain ⟨G, inst, classOf, generators, hmodel⟩ :=
    exists_rank_auxiliary_group_model_succ m n hm hn hbound r hr triangles hprev
  let : Group G := inst
  let φ : FreeGroup (Fin m) →* G := FreeGroup.lift generators
  have hrel := rank_auxiliary_model_relators_vanish_succ m n hm hn hbound r hr
    triangles hprev G classOf generators hmodel
  have hker : Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i) ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    intro R hR
    obtain ⟨i, hR⟩ := Set.mem_iUnion.mp hR
    obtain ⟨hi, hR⟩ := Set.mem_iUnion.mp hR
    change φ R = 1
    exact hrel i hi R hR
  have hφ : φ A₁ = φ B₁ := by
    have h := congrArg
      (QuotientGroup.lift (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) φ hker) heq₁
    simpa only [QuotientGroup.mk'_apply, QuotientGroup.lift_mk'] using h
  have hcarrier : (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + 46 :=
    add_le_add_right (Nat.cast_le.mpr le_rfl) _
  let A' : {X : FreeGroup (Fin m) // X ∈ canonicalWords n ((r + 1) - 1) ∧
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) X} :=
    ⟨A₁, hA₁, fun h => hsmallA₁ (h.mono_threshold hcarrier)⟩
  let B' : {X : FreeGroup (Fin m) // X ∈ canonicalWords n ((r + 1) - 1) ∧
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) X} :=
    ⟨B₁, hB₁, fun h => hsmallB₁ (h.mono_threshold hcarrier)⟩
  have hA₁B₁ := (hmodel.class_eq_iff A' B').mp
    ((hmodel.collects A' hsmallA₁).symm.trans (hφ.trans (hmodel.collects B' hsmallB₁)))
  exact hAA₁.trans (hA₁B₁.trans
    (hBB₁.symm m n hm hn hbound (r + 1) (by omega) hprevCore))

/-- Higher: a nonempty canonical subword has a NONEMPTY representative in
the auxiliary band. Ordinary refinement gives a same-coset representative
but does not assert its nonemptiness; that additional argument is retained.
Only preceding-rank prefix/suffix geometry may be used here. -/
theorem exists_nonempty_bounded_subword_representative_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (A b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (hsmallA : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) A)
    (hb : b ≠ 1) (hsub : b.toWord <:+: A.toWord) :
    ∃ U : FreeGroup (Fin m), U ∈ canonicalWords n r ∧
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) U ∧ U ≠ 1 ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) U =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) b := by
  have hlaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  obtain ⟨A₀, hA₀, hsmall₀, hrun⟩ :=
    (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) A).mp hA
  have hAold : A ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using
      (hlaws.output_properties A₀ A hA₀
        (fun h => hsmall₀ (h.mono_threshold (by linarith only [hnQ]))) hrun).1
  have hcore := (hprev r le_rfl).toRankCoreHypotheses
  let D := rankCanonicalForm n r b
  have hD : D ∈ canonicalWords n r := rankCanonicalForm_mem hcore b
  have hDb := rankCanonicalForm_preserves_coset hcore b
  have hDne : D ≠ 1 := by
    intro he
    have hqb : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) b = 1 := by
      simpa only [show rankCanonicalForm n r b = 1 from he, map_one] using hDb.symm
    apply hcore.subword_ne_one A hAold b hb hsub
    apply (QuotientGroup.eq_one_iff _).mp
    simpa only [QuotientGroup.mk'_apply] using hqb
  have hDsmall := rank_normalized_subword_bound_succ m n hm hn hbound r hr
    triangles hprev A b hA hAold hsmallA hsub
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles := by
    intro i hi
    exact (hprev i (by omega)).toRankCoreHypotheses
  obtain ⟨U, hU, hsmallU, hUne, hUD⟩ := exists_nonempty_lambda_semicanonical_refinement
    m n hm hn hbound (r + 1) (by omega) hprevCore D
    (by simpa only [Nat.add_sub_cancel] using hD) hDne hDsmall
  have hDb' : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) D =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) b :=
    QuotientGroup.eq_iff_div_mem.mpr (rankNormalClosure_mono (Nat.le_succ r)
      (QuotientGroup.eq_iff_div_mem.mp hDb))
  have hcarrier : (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + 46 :=
    add_le_add_right (Nat.cast_le.mpr le_rfl) _
  exact ⟨U, by simpa only [Nat.add_sub_cancel] using hU,
    fun h => hsmallU (h.mono_threshold hcarrier), hUne, hUD.trans hDb'⟩

end BurnsideX.Proof
