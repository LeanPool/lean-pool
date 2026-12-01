/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerMaskBound
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunConstruction
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerComparisonBridges
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunInversion

/-! # The immediate ingredients and assembly of actual winner-output laws

Finite-run realization, compatibility of literal certified profiles with
irrelevant full-cover neighbours, the small-side rule and whole-word inversion
are the four next Higher ingredients. The actual output bound is assembled
from the already proved winner-mask theorem, and quotient preservation from
the actual finite cube faces. No current-rank normalization is assumed.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: construct an actual finite certified winner run. This includes
the essentially interacting scan witnesses and their full-cover compatibility,
actual admissible minima, the original physical complement cuts and the
six-word decision. It is not existence of an arbitrary bounded output. -/
theorem exists_rank_winner_run_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) :
    ∃ (N : ℕ) (lengths : Fin N → ℕ),
    ∃ cores : Fin N → List (Fin m × Bool), ∃ coreRoots : Fin N → FreeGroup (Fin m),
    ∃ words : Finset (Fin N) → FreeGroup (Fin m),
    ∃ familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideCores : Fin N → Bool → List (Fin m × Bool),
    ∃ sideCoreRoots : Fin N → Bool → FreeGroup (Fin m),
    ∃ cost : Fin N → Bool → Bool → Bool → ℚ,
    ∃ interacts : Fin N → Fin N → Prop,
    ∃ allowedLeft allowedRight : Fin N → Bool → Prop,
    ∃ minimum : Fin N → Bool → Bool × Bool,
    ∃ corners : Fin N → Bool → Finset (Fin N), ∃ choice : ℕ → Bool,
      RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice := by
  exact exists_rank_winner_run_from_setup m n hm hn hbound s hs triangles hprev A hA hsmall

/-- Higher: prove admissibility of final neighbouring winner choices for
the literal certified policies. At irrelevant existing neighbours the paper
uses the original side; full-cover comparison may vary that bit only after
proving it leaves the compared profiles unchanged. The SAME actual minima
therefore remain minima in the comparison policies. This is the bridge needed
to apply the checked conditional whole-word bound. -/
theorem exists_rank_winner_comparison_policies_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice) :
    ∃ compareLeft compareRight : Fin N → Bool → Prop,
      RankWinnerComparisonPolicyHypotheses N cost minimum compareLeft compareRight := by
  exact exists_rank_winner_comparison_from_bridges m n hm hn hbound s hs triangles hprev
    A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
        cost interacts allowedLeft allowedRight minimum corners choice hRun

/-- The actual finite run supplies the sharper natural-half endpoint.
This assertion concerns its chosen output and does not strengthen the
domain of arbitrary words accepted by the wider winner interface. -/
theorem rank_winner_output_natural_half_bound (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (houtput : IsRankWinnerOutput n s A B) :
    B ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) B := by
  classical
  obtain ⟨hA, hsmall, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft,
    signedRight, sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight,
    minimum, corners, choice, hRun, hB⟩ := (isRankWinnerOutput_iff n s A B).mp houtput
  obtain ⟨compareLeft, compareRight, hcompare⟩ :=
    exists_rank_winner_comparison_policies_succ m n hm hn hbound s hs triangles hprev
      A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice hRun
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hbounded := not_hasLargeRankPower_of_winner_mask hRun.family hRun.signed
    hm hn hbound ((Nat.le_succ 1).trans hs) hprevCore hRun.tables compareLeft compareRight
    hcompare.left hcompare.right hcompare.left_boundary hcompare.right_boundary
    minimum hcompare.minimum_le choice hRun.winner
  rw [hB]
  exact ⟨(hRun.family.stage _).canonical, hbounded⟩

/-- At the integral immediate threshold, every original profile is
strictly cheaper than every complementary profile. The bound on the
original profiles uses the coupled reserve from the same actual table. -/
theorem rank_certification_original_profile_lt_of_immediate_bound
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (h153 : 153 ≤ n) (j : Fin N) (hcost : cost j false false false ≤ (rankImmediateThreshold n : ℚ))
    (lFalse qFalse lTrue qTrue : Bool) :
    cost j lFalse false qFalse < cost j lTrue true qTrue := by
  have hsmallRow (l q : Bool) : cost j l false q < (rankImmediateThreshold n : ℚ) + 61 := by
    apply lt_of_not_ge
    intro hLarge
    exact (not_lt_of_ge hcost)
      (hTables.coupled_reserve j false l q false false (rankImmediateThreshold n) hLarge)
  have hlongRow (l q : Bool) :
      (rankImmediateThreshold n : ℚ) + 61 < cost j l true q := by
    apply lt_of_add_lt_add_left (a := (rankImmediateThreshold n : ℚ) + 61)
    exact (rankImmediateThreshold_complement_budget n h153).trans_lt
      ((hTables.complement_budget j l q).1.trans_le (add_le_add (hsmallRow l q).le le_rfl))
  exact (hsmallRow lFalse qFalse).trans (hlongRow lTrue qTrue)

/-- Higher: the paper's always-short-side comparison, applied to every
actual profile of a realized run. Every original occurrence of a sufficiently
small source wins, so the run's actual mask is empty. -/
theorem rank_winner_run_choice_false_of_small_succ (m n : ℕ) (_hm : 2 ≤ m) (_hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (_hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (_hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s (rankImmediateThreshold n : ℚ) A) (N : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice) :
    ∀ j : Fin N, choice j.val = false := by
  classical
  intro j
  have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.notMem_empty j⟩
  have hstage := hRun.family.stage ∅
  have hmark := ((hRun.signed.side ∅ j).unprocessed (Finset.notMem_empty j)).1
  have hrow := rank_certification_measure_of_choice hRun.tables (fun _ => false) j
  simp only [Bool.false_eq_true, Finset.filter_false, hmark] at hrow
  have hcost : cost j false false false ≤ (rankImmediateThreshold n : ℚ) := by
    by_contra hnot
    have hlarge : (rankImmediateThreshold n : ℚ) < cost j false false false :=
      lt_of_not_ge hnot
    rw [← hrow] at hlarge
    have hmax := hstage.maximal j hj
    rw [hRun.family.source] at hmax
    obtain ⟨K, hperiod⟩ := hstage.fractional j hj
    have hroot := root_properties_of_pow_mem_relators n s (by omega) (by omega)
      (familyRoots ∅ j) (hstage.relator j hj)
    have hlen := hstage.period_length j hj
    have hpositive : (0 : ℚ) < lengths j := Nat.cast_pos.mpr (hRun.tables.period_pos j)
    have hmeasure : (rankImmediateThreshold n : ℚ) *
        ((familyRoots ∅ j).toWord.length : ℚ) < ((familyOcc ∅ j).2.1.length : ℚ) := by
      rw [hlen]
      exact (lt_div_iff₀ hpositive).mp hlarge
    have hword := ((isMaximalRankOccurrence_iff n s A
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2).mp hmax).2.1
    apply hsmall
    exact (hasLargeRankPower_iff n s _ A).mpr
      ⟨familyRoots ∅ j, hroot.1, hroot.2, hstage.relator j hj, K,
        (familyOcc ∅ j).2.1, hperiod.isInfix,
        ⟨(familyOcc ∅ j).1, (familyOcc ∅ j).2.2, hword.symm⟩, hmeasure⟩
  have h153 : 153 ≤ n :=
    (Nat.le_add_right 153 338).trans hbound
  have hstrict := rank_certification_original_profile_lt_of_immediate_bound hRun.tables h153 j
    hcost (minimum j false).1 (minimum j false).2 (minimum j true).1 (minimum j true).2
  cases hc : choice j.val with
  | false => rfl
  | true =>
    have hwinner := hRun.winner j
    rw [hc] at hwinner
    simp only [Bool.not_true] at hwinner
    exact False.elim ((not_lt_of_ge hwinner) hstrict)

/-- Higher: invert the actual family, essential-interaction witnesses,
certification policies, minimizing corners and physical cuts of a run.
The six-word sets are unchanged by whole-word inversion. The conclusion is
an actual inverse run through the defining finite-run characterization. -/
theorem rank_winner_run_inv_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice) :
    IsRankWinnerOutput n s A⁻¹
      (words (Finset.univ.filter (fun i : Fin N => choice i.val = true)))⁻¹ := by
  exact rank_winner_inverse_output_from_reflection m n hm hn hbound s hs triangles hprev
    A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
        cost interacts allowedLeft allowedRight minimum corners choice hRun

/-- Assemble actual output existence, its sharp bound and coset law, the
small-word rule and inversion over the four named finite-run ingredients. -/
theorem rank_winner_output_laws_of_runs (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles) :
    RankWinnerOutputHypotheses m n s (IsRankWinnerOutput n s) := by
  classical
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  refine { exists_output := ?_, output_properties := ?_, unchanged_small := ?_, inv := ?_ }
  · intro A hA hsmall
    obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft, familyRight,
        sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight, sideCores,
        sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners, choice,
        hRun⟩ :=
      exists_rank_winner_run_succ m n hm hn hbound s hs triangles hprev A hA hsmall
    refine ⟨words (Finset.univ.filter (fun i : Fin N => choice i.val = true)), ?_⟩
    exact (isRankWinnerOutput_iff n s A _).mpr
      ⟨hA, hsmall, N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
          familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight,
          sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners,
          choice, hRun, rfl⟩
  · intro A B hA hsmall houtput
    obtain ⟨_, _, N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
        familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight,
        sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners,
        choice, hRun, hB⟩ :=
      (isRankWinnerOutput_iff n s A B).mp houtput
    obtain ⟨compareLeft, compareRight, hcompare⟩ :=
      exists_rank_winner_comparison_policies_succ m n hm hn hbound s hs triangles hprev
        A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
            sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
            cost interacts allowedLeft allowedRight minimum corners choice
        hRun
    have hboundOutput := not_hasLargeRankPower_of_winner_mask hRun.family hRun.signed
      hm hn hbound (by omega) hprevCore hRun.tables compareLeft compareRight
      hcompare.left hcompare.right hcompare.left_boundary hcompare.right_boundary
      minimum hcompare.minimum_le choice hRun.winner
    have hboundOutputWide : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
        (words (Finset.univ.filter (fun i : Fin N => choice i.val = true))) := by
      intro hlarge
      exact hboundOutput (hlarge.mono_threshold
        (add_le_add (natural_half_le_rational_half n) le_rfl))
    have hquot (T : Finset (Fin N)) :
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) (words T) =
          QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) A := by
      induction T using Finset.induction_on with
      | empty => rw [hRun.family.source]
      | @insert i T hi ih =>
        have hactive : i ∈ Finset.univ \ T :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        exact ((show IsRankTurn n s (words T) (words (insert i T)) from
          (hRun.family.face T i hactive).1).preserves_coset
          (hprevCore (s - 1) le_rfl)).trans ih
    rw [hB]
    exact ⟨(hRun.family.stage _).canonical, hboundOutputWide, hquot _⟩
  · intro A hA hsmall
    have hmu : ¬HasLargeRankPower n s ((n : ℚ) - 123) A := by
      intro h
      have h123 : (123 : ℚ) ≤ (n : ℚ) / 2 := by
        apply (le_div_iff₀ zero_lt_two).mpr
        have h246 : 246 ≤ n :=
          (Nat.le_add_right 246 245).trans hbound
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℚ)).mpr (show 123 * 2 ≤ n from h246)
      have hHalf : (n : ℚ) / 2 ≤ (n : ℚ) - 123 := by
        apply (le_sub_iff_add_le).mpr
        exact (add_le_add le_rfl h123).trans_eq (add_halves _)
      exact hsmall (h.mono_threshold ((rankImmediateThreshold_le_half n).trans hHalf))
    obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft, familyRight,
        sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight, sideCores,
        sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners, choice,
        hRun⟩ :=
      exists_rank_winner_run_succ m n hm hn hbound s hs triangles hprev A hA hmu
    have hfalse := rank_winner_run_choice_false_of_small_succ m n hm hn hbound s hs
      triangles hprev A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft
          familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores
          sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice
      hRun
    have hmask : Finset.univ.filter (fun i : Fin N => choice i.val = true) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hbit
      rw [hfalse i] at hbit
      cases hbit
    apply (isRankWinnerOutput_iff n s A A).mpr
    refine ⟨hA, hmu, N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
        familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight,
        sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners,
        choice, hRun, ?_⟩
    rw [hmask, hRun.family.source]
  · intro A B hA hsmall houtput
    obtain ⟨_, _, N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
        familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight,
        sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners,
        choice, hRun, hB⟩ :=
      (isRankWinnerOutput_iff n s A B).mp houtput
    rw [hB]
    exact rank_winner_run_inv_succ m n hm hn hbound s hs triangles hprev
      A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
          sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
          cost interacts allowedLeft allowedRight minimum corners choice
      hRun

end BurnsideX.Proof
