/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSetup
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileMinima
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerPolicySides
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversionTables

/-! # Realizing literal policies and physical profile decisions

The complete geometry and actual measure tables are already constructed.
Literal policies and positioned profile decisions are constructed below.
Finite minimization between these two stages uses mathlib's existing minimum
API. Source-change and reflection invariance are separate sibling proofs.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Choose actual minimizing neighbour configurations from nonempty literal
certified policies. No paper operation is implemented by this proof-level
finite choice. -/
theorem exists_rank_winner_minima {N : ℕ}
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hleft : ∀ j, ∃ b, allowedLeft j b) (hright : ∀ j, ∃ b, allowedRight j b) :
    ∃ minimum : Fin N → Bool → Bool × Bool,
      (∀ j own, allowedLeft j (minimum j own).1 ∧ allowedRight j (minimum j own).2) ∧
      ∀ j own (p : Bool × Bool), allowedLeft j p.1 ∧ allowedRight j p.2 →
        cost j (minimum j own).1 own (minimum j own).2 ≤ cost j p.1 own p.2 := by
  classical
  have hnonempty (j : Fin N) :
      (Finset.univ.filter (fun p : Bool × Bool => allowedLeft j p.1 ∧ allowedRight j
          p.2)).Nonempty := by
    obtain ⟨l, hl⟩ := hleft j
    obtain ⟨q, hq⟩ := hright j
    exact ⟨(l, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hq⟩⟩
  have hchoose (j : Fin N) := exists_two_side_profile_minima (cost j)
    (Finset.univ.filter (fun p : Bool × Bool => allowedLeft j p.1 ∧ allowedRight j p.2))
    (hnonempty j)
  choose minimum hmem hmin using hchoose
  refine ⟨minimum, ?_, ?_⟩
  · intro j own
    exact (Finset.mem_filter.mp (hmem j own)).2
  · intro j own p hp
    exact hmin j own p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

/-- Higher: realize the literal essential-interaction policies and prove that
each neighbouring comparison has at least one certified side. Full-cover scan
realization must be reconciled with every essential interaction in the paper
witness; its existence is not hidden in a defining equation. -/
theorem exists_rank_winner_certified_policies (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (_hA : A ∈ canonicalWords n (s - 1))
    (_hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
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
    (hCert : RankCertificationFamilyHypotheses m n s N A
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost) :
    ∃ (interacts : Fin N → Fin N → Prop) (allowedLeft allowedRight : Fin N → Bool → Prop),
      RankWinnerCertifiedPolicyHypotheses m n s N rankCertificationSequence lengths
        words signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight ∧
      (∀ j, ∃ b, allowedLeft j b) ∧ (∀ j, ∃ b, allowedRight j b) := by
  classical
  let interacts := fun i j : Fin N => i ≠ j ∧
    ∃ T : Finset (Fin N), T ⊆ {i, j} ∧
      (((signedLeft T j).length ≠
          (signedLeft (if i ∈ T then T.erase i else insert i T) j).length ∨
        (signedRight T j).length ≠
          (signedRight (if i ∈ T then T.erase i else insert i T) j).length) ∨
      ((signedLeft T i).length ≠
          (signedLeft (if j ∈ T then T.erase j else insert j T) i).length ∨
        (signedRight T i).length ≠
          (signedRight (if j ∈ T then T.erase j else insert j T) i).length))
  let threshold := fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0
  let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
    (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
  let inverseWords := fun T : Finset (Fin N) => (words (T.image Fin.rev))⁻¹
  let inverseMarks := fun (T : Finset (Fin N)) (k : Fin N) =>
    inverseOcc (signedOcc (T.image Fin.rev) k.rev)
  let inverseRoots := fun (T : Finset (Fin N)) (k : Fin N) =>
    (FreeGroup.mk (signedOcc (T.image Fin.rev) k.rev).2.1)⁻¹ *
      (signedRoots (T.image Fin.rev) k.rev)⁻¹ * FreeGroup.mk (signedOcc (T.image Fin.rev) k.rev).2.1
  let allowedRight := fun (j : Fin N) (own : Bool) =>
    (∀ i, ¬j ⋖ i) ∨ (own = false ∧ ∀ i, j ⋖ i → ¬interacts j i) ∨
    ∃ (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
      (hscan : RankCertificationScanWordHypotheses m n s N lengths words signedOcc signedRoots
        j.val t ha own threshold g mask W),
      (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
      ((signedOcc mask ⟨j.val + t, hscan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨j.val + t, hscan.end_bound⟩ : ℚ) ≤ threshold t
  let allowedLeft := fun (j : Fin N) (own : Bool) =>
    (∀ i, ¬i ⋖ j) ∨ (own = false ∧ ∀ i, i ⋖ j → ¬interacts i j) ∨
    ∃ (ha : j.rev.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
      (hscan : RankCertificationScanWordHypotheses m n s N (fun k => lengths k.rev)
        inverseWords inverseMarks inverseRoots j.rev.val t ha own threshold g mask W),
      (∀ i k : Fin N, i ⋖ k → j.rev.val ≤ i.val → k.val ≤ j.rev.val + t →
        interacts k.rev i.rev) ∧
      ((inverseMarks mask ⟨j.rev.val + t, hscan.end_bound⟩).2.1.length : ℚ) /
        (lengths (⟨j.rev.val + t, hscan.end_bound⟩ : Fin N).rev : ℚ) ≤ threshold t
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound (by omega : 0 < s)
    hprevCore hCert hSigned
  have hTablesInv := rank_certification_measure_tables_inv hTables
  have hcover (i j : Fin N) : i.rev ⋖ j.rev ↔ j ⋖ i := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    change N - (i.val + 1) + 1 = N - (j.val + 1) ↔ j.val + 1 = i.val
    have hi := i.isLt
    have hj := j.isLt
    omega
  refine ⟨interacts, allowedLeft, allowedRight,
    { interaction := fun _ _ => Iff.rfl, right := fun _ _ => Iff.rfl,
      left := fun _ _ => Iff.rfl }, ?_, ?_⟩
  · intro j
    obtain ⟨own, hside⟩ := exists_rank_literal_right_policy_side hSignedInv hTablesInv
      ((Nat.le_add_right 30 461).trans hbound)
      rankCertificationSequence (fun i k => interacts k.rev i.rev) j.rev
    refine ⟨own, ?_⟩
    rcases hside with hnone | ⟨hfalse, hno⟩ | hscan
    · exact Or.inl (fun i hij => hnone i.rev ((hcover j i).mpr hij))
    · refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
      intro i hij
      simpa only [Fin.rev_rev] using hno i.rev ((hcover j i).mpr hij)
    · exact Or.inr (Or.inr hscan)
  · intro j
    exact exists_rank_literal_right_policy_side hSigned hTables
      ((Nat.le_add_right 30 461).trans hbound) rankCertificationSequence interacts j

/-- Higher: actual minima determine actual positioned comparison frames and
one side at every label. In the tied case the physical complement diagram,
ambient prefix equation and exact six-word least-difference decision are all
retained. No scalar-only comparison supplies this conclusion. -/
theorem exists_rank_winner_profile_decisions (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (_hA : A ∈ canonicalWords n (s - 1))
    (_hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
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
    (hCert : RankCertificationFamilyHypotheses m n s N A
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (interacts : Fin N → Fin N → Prop) (allowedLeft allowedRight : Fin N → Bool → Prop)
    (_hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N rankCertificationSequence lengths
      words signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (minimum : Fin N → Bool → Bool × Bool)
    (hallowed : ∀ j own, allowedLeft j (minimum j own).1 ∧ allowedRight j (minimum j own).2)
    (hmin : ∀ j own (p : Bool × Bool), allowedLeft j p.1 ∧ allowedRight j p.2 →
      cost j (minimum j own).1 own (minimum j own).2 ≤ cost j p.1 own p.2)
    (corners : Fin N → Bool → Finset (Fin N))
    (hcorners : ∀ j own i, i ∈ corners j own ↔
      (i ⋖ j ∧ (minimum j own).1 = true) ∨ (j ⋖ i ∧ (minimum j own).2 = true)) :
    ∃ choice : ℕ → Bool, RankWinnerProfileDecisionHypotheses m n s N lengths words familyOcc
        familyRoots
        signedOcc signedRoots signedLeft cost minimum corners choice := by
  classical
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hsubset (j : Fin N) (own : Bool) : corners j own ⊆ Finset.univ.erase j := by
    intro i hi
    have hne : i ≠ j := by
      rcases (hcorners j own i).mp hi with ⟨hij, _⟩ | ⟨hji, _⟩
      · exact ne_of_lt hij.lt
      · exact ne_of_gt hji.lt
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
  have hleft (j : Fin N) (own : Bool) (i : Fin N) (hij : i ⋖ j) :
      i ∈ corners j own ↔ (minimum j own).1 = true := by
    rw [hcorners]
    constructor
    · rintro (⟨_, h⟩ | ⟨hji, _⟩)
      · exact h
      · exact False.elim (lt_asymm hij.lt hji.lt)
    · intro h
      exact Or.inl ⟨hij, h⟩
  have hright (j : Fin N) (own : Bool) (i : Fin N) (hji : j ⋖ i) :
      i ∈ corners j own ↔ (minimum j own).2 = true := by
    rw [hcorners]
    constructor
    · rintro (⟨hij, _⟩ | ⟨_, h⟩)
      · exact False.elim (lt_asymm hij.lt hji.lt)
      · exact h
    · intro h
      exact Or.inr ⟨hji, h⟩
  have hrow (j : Fin N) (own side : Bool) := hTables.represents j side (corners j own)
    (minimum j own).1 (minimum j own).2 (hsubset j own) (hleft j own) (hright j own)
  have hnot (j : Fin N) (own : Bool) : j ∉ corners j own := by
    intro h
    exact (Finset.mem_erase.mp (hsubset j own h)).1 rfl
  have hminimum (j : Fin N) :
      (signedOcc (corners j false) j).2.1.length ≤
        (signedOcc (corners j true) j).2.1.length := by
    have h := hmin j false (minimum j true) (hallowed j true)
    rw [← hrow j false false, ← hrow j true false] at h
    simp only [Bool.false_eq_true, ite_false] at h
    have h' := (div_le_div_iff_of_pos_right
      (Nat.cast_pos.mpr (hTables.period_pos j) : (0 : ℚ) < lengths j)).mp h
    exact_mod_cast h'
  have hlength (j : Fin N)
      (htie : cost j (minimum j false).1 false (minimum j false).2 =
        cost j (minimum j true).1 true (minimum j true).2) :
      (signedOcc (corners j false) j).2.1.length =
        (signedOcc (insert j (corners j true)) j).2.1.length := by
    rw [← hrow j false false, ← hrow j true true] at htie
    simp only [Bool.false_eq_true, ite_false, ite_true] at htie
    have h' := (div_left_inj₀
      (ne_of_gt (Nat.cast_pos.mpr (hTables.period_pos j) : (0 : ℚ) < lengths j))).mp htie
    exact_mod_cast h'
  have hframes (j : Fin N)
      (htie : cost j (minimum j false).1 false (minimum j false).2 =
        cost j (minimum j true).1 true (minimum j true).2) :=
    exists_winner_profile_midpoint_frame m n hm hn hbound s (by omega) hprevCore
      hCert hSigned (corners j false) (corners j true) j
      (hnot j false) (hnot j true) (hminimum j) (hlength j htie)
  choose removedLeft removedRight capLeft capRight middle cycles Iu Iv Fu Fv shifted
    u₀ v₀ c d p d₁ d₂ d₃ e tail hdiagram hremovedLeft hremovedRight hprefix
    hraw hnegative hmiddleLong hremovedLeftShort hremovedRightShort hcapLeftShort
    hcapRightShort hcutU hcutV hframe using hframes
  let leftWords := fun j htie =>
    ({u₀ j htie, FreeGroup.invRev (u₀ j htie), c j htie ++ u₀ j htie,
      u₀ j htie ++ d j htie, FreeGroup.invRev (u₀ j htie) ++ FreeGroup.invRev (c j htie),
      FreeGroup.invRev (d j htie) ++ FreeGroup.invRev (u₀ j htie)} :
      Finset (List (Fin m × Bool)))
  let rightWords := fun j htie =>
    ({v₀ j htie, FreeGroup.invRev (v₀ j htie), FreeGroup.invRev (c j htie) ++ v₀ j htie,
      v₀ j htie ++ FreeGroup.invRev (d j htie), FreeGroup.invRev (v₀ j htie) ++ c j htie,
      d j htie ++ FreeGroup.invRev (v₀ j htie)} : Finset (List (Fin m × Bool)))
  let wordKey := fun w : List (Fin m × Bool) =>
    (toLex (w.length, w.map toLex) : ℕ ×ₗ List (Fin m ×ₗ Bool))
  have hkeyinj : Function.Injective wordKey := by
    intro u v h
    have hmap := congrArg (fun k : ℕ ×ₗ List (Fin m ×ₗ Bool) => (ofLex k).2) h
    have hback := congrArg (List.map ofLex) hmap
    simpa only [wordKey, ofLex_toLex, List.map_map, Function.comp_def, List.map_id'] using hback
  let leftKeys := fun j htie => (leftWords j htie).image wordKey
  let rightKeys := fun j htie => (rightWords j htie).image wordKey
  have hkeys (j : Fin N) (htie) : leftKeys j htie ≠ rightKeys j htie := by
    intro h
    have hwords : leftWords j htie = rightWords j htie :=
      (Finset.image_inj hkeyinj).mp h
    exact (hframe j htie).side_word_sets_ne hn (by omega) hs hwords
  have hleast (j : Fin N) (htie) :=
    (exists_unique_least_symmDiff (leftKeys j htie) (rightKeys j htie) (hkeys j htie)).exists
  choose key hkey using hleast
  let bits : Fin N → Bool := fun j =>
    if htie : cost j (minimum j false).1 false (minimum j false).2 =
        cost j (minimum j true).1 true (minimum j true).2 then
      if key j htie ∈ leftKeys j htie then false else true
    else if cost j (minimum j false).1 false (minimum j false).2 ≤
        cost j (minimum j true).1 true (minimum j true).2 then false else true
  let choice : ℕ → Bool := fun k => if hk : k < N then bits ⟨k, hk⟩ else false
  have hchoice (j : Fin N) : choice j.val = bits j := by
    simp only [choice, dite_eq_left j.isLt]
  refine ⟨choice, { winner := ?_, tie := ?_ }⟩
  · intro j
    rw [hchoice]
    by_cases htie : cost j (minimum j false).1 false (minimum j false).2 =
        cost j (minimum j true).1 true (minimum j true).2
    · cases hb : bits j
      · simpa only [hb, Bool.not_false] using htie.le
      · simpa only [hb, Bool.not_true] using htie.symm.le
    · by_cases hle : cost j (minimum j false).1 false (minimum j false).2 ≤
          cost j (minimum j true).1 true (minimum j true).2
      · simpa only [bits, dite_eq_right htie, ite_eq_left hle, Bool.not_false] using hle
      · simpa only [bits, dite_eq_right htie, ite_eq_right hle, Bool.not_true] using (le_of_not_ge
          hle)
  · intro j htie
    refine ⟨removedLeft j htie, removedRight j htie, capLeft j htie, capRight j htie,
      middle j htie, cycles j htie, Iu j htie, Iv j htie, Fu j htie, Fv j htie,
      shifted j htie, u₀ j htie, v₀ j htie, c j htie, d j htie,
      p j htie, d₁ j htie, d₂ j htie, d₃ j htie, e j htie, tail j htie,
      hdiagram j htie, hremovedLeft j htie, hremovedRight j htie, hprefix j htie,
      hraw j htie, hnegative j htie, hmiddleLong j htie, hremovedLeftShort j htie,
      hremovedRightShort j htie, hcapLeftShort j htie, hcapRightShort j htie,
      hcutU j htie, hcutV j htie, hframe j htie, key j htie, ?_, ?_⟩
    · simpa only [leftKeys, rightKeys, leftWords, rightWords, wordKey,
        Finset.coe_symmDiff, Finset.coe_image, Finset.coe_insert,
        Finset.coe_singleton] using hkey j htie
    · change choice j.val = false ↔ key j htie ∈ leftKeys j htie
      rw [hchoice]
      simp only [bits, dite_eq_left htie]
      split_ifs with hmem
      · exact iff_of_true rfl hmem
      · exact iff_of_false (by intro h; cases h) hmem

/-- The complete run is assembled from the already constructed source cube,
literal policies, finite minima and actual physical decisions. -/
theorem exists_rank_winner_run_from_setup (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
  classical
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hwide : ¬HasLargeRankPower n s ((n : ℚ) - 122) A :=
    not_hasLargeRankPower_preparation_of_winner_bound hsmall
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, hCert, hSigned, hTables⟩ :=
    exists_rank_certification_setup m n hm hn hbound s
      ((Nat.succ_pos 1).trans_le hs) hprevCore A hA hwide
  have hNarrow : ∀ j : Fin N, (familyOcc ∅ j).2.1.length ≤ (n - 123) * lengths j :=
    hCert.original_length_le_of_source_bound ((Nat.succ_pos 490).trans_le hbound)
      ((Nat.succ_pos 1).trans_le hs) ((Nat.le_add_right 123 368).trans hbound) hsmall
  obtain ⟨interacts, allowedLeft, allowedRight, hPolicy, hleft, hright⟩ :=
    exists_rank_winner_certified_policies m n hm hn hbound s hs triangles hprev A hA hsmall
      N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc
          sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost
          hCert hSigned hTables
  obtain ⟨minimum, hallowed, hmin⟩ :=
    exists_rank_winner_minima cost allowedLeft allowedRight hleft hright
  let corners : Fin N → Bool → Finset (Fin N) := fun j own => Finset.univ.filter
    (fun i => (i ⋖ j ∧ (minimum j own).1 = true) ∨ (j ⋖ i ∧ (minimum j own).2 = true))
  have hcorners : ∀ j own i, i ∈ corners j own ↔
      (i ⋖ j ∧ (minimum j own).1 = true) ∨ (j ⋖ i ∧ (minimum j own).2 = true) := by
    intro j own i
    simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨choice, hdecision⟩ :=
    exists_rank_winner_profile_decisions m n hm hn hbound s hs triangles hprev A hA hsmall
      N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc
          sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost
          hCert hSigned hTables interacts allowedLeft allowedRight hPolicy
      minimum hallowed hmin corners hcorners
  refine ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft, familyRight,
      sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight, sideCores,
      sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners, choice, ?_⟩
  exact { toRankWinnerProfileDecisionHypotheses := hdecision
          toRankWinnerComparisonDataHypotheses := {
            family := hCert
            original_upper := hNarrow
            signed := hSigned
            tables := hTables
            policy := hPolicy
            minimum_allowed := hallowed
            minimum_le := hmin
            corner := hcorners } }

end BurnsideX.Proof
