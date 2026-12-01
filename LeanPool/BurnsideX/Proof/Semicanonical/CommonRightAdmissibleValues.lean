/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonRightScanTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CommonCubeChangedAdjacency
public import LeanPool.BurnsideX.Proof.Semicanonical.CommonFaceReferenceGivenRow
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerIrrelevantRows
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerMarginalPolicy

/-! # Admissible right-row values across the actual common cube -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- A remote toggle preserves the actual marked body. -/
theorem rank_certification_signed_body_locality
    {m n r N : ℕ} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots) :
    ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (signedOcc (if i ∈ S then S.erase i else insert i S) j).2.1.length =
        (signedOcc S j).2.1.length := by
  classical
  intro S i j hne hnot
  by_cases hi : i ∈ S
  · have h := congrArg List.length
      (((hSigned.face (S.erase i) i (Finset.notMem_erase i S) j hne.symm).noninteracting hnot).1)
    simpa only [Finset.insert_erase hi, ite_eq_left hi] using h.symm
  · simpa only [ite_eq_right hi] using congrArg List.length
      (((hSigned.face S i hi j hne.symm).noninteracting hnot).1)

/-- Every admissible old right choice has an admissible new choice with the
same value at the actual opposite reference bit. This also treats missing,
inserted and deleted marginal neighbours and a constant row axis. -/
theorem exists_rank_common_right_admissible_row_value (m n s N M : ℕ)
    (hbound : 491 ≤ n) (A B : FreeGroup (Fin m))
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool}
    {corners : Fin N → Bool → Finset (Fin N)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool}
    {otherCorners : Fin M → Bool → Finset (Fin M)}
    {hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners}
    {hOtherData : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners}
    {K : ℕ} {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)}
    {hComparison : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc
        otherSignedOcc signedRoots otherSignedRoots
      lengths otherLengths cost otherCost oldIndex newIndex baseNew}
    {j : Fin K}
    {reference : Bool × Bool}
    {hreferenceLeft : ∀ i, i ⋖ newIndex j → (i ∈ baseNew ↔ reference.1 = true)}
    {hreferenceRight : ∀ i, newIndex j ⋖ i → (i ∈ baseNew ↔ reference.2 = true)}
    (own q : Bool) (hallowed : allowedRight (oldIndex j) q) :
    ∃ q' : Bool, otherAllowedRight (newIndex j) q' ∧
      otherCost (newIndex j) reference.1
        (if newIndex j ∈ baseNew then !own else own) q' =
        cost (oldIndex j) false own q := by
  classical
  have hrows := rank_winner_certified_irrelevant_rows hData.signed hData.tables hData.policy
  have hOtherRows := rank_winner_certified_irrelevant_rows
    hOtherData.signed hOtherData.tables hOtherData.policy
  have hlocal := rank_certification_signed_body_locality hData.signed
  have hotherLocal := rank_certification_signed_body_locality hOtherData.signed
  let own' := if newIndex j ∈ baseNew then !own else own
  let pick := (otherMinimum (newIndex j) own').2
  have hpick : otherAllowedRight (newIndex j) pick :=
    (hOtherData.minimum_allowed (newIndex j) own').2
  have hmarks : ∀ b : Bool, signedOcc (if b then {oldIndex j} else ∅) (oldIndex j) =
      otherSignedOcc (baseNew ∆ (if b then {newIndex j} else ∅)) (newIndex j) := by
    intro b
    have h := hComparison.marks (if b then {j} else ∅) j
    cases b <;> simpa only [Bool.false_eq_true, ite_false, ite_true,
      Finset.image_empty, Finset.image_singleton] using h
  have href := rank_common_reference_value_at_row hData.tables hOtherData.tables
    (oldIndex j) (newIndex j) baseNew (hComparison.periods j) hmarks
    reference hreferenceLeft hreferenceRight own
  by_cases hpair : ∃ i, oldIndex j ⋖ oldIndex i ∧ newIndex j ⋖ newIndex i
  · obtain ⟨i, hold, hnew⟩ := hpair
    let flip := fun q : Bool => if newIndex i ∈ baseNew then !q else q
    have hflip (q : Bool) : flip (flip q) = q := by
      by_cases h : newIndex i ∈ baseNew <;> simp only [flip, h, ite_true, ite_false, Bool.not_not]
    have hrow (q : Bool) : otherCost (newIndex j) reference.1 own' (flip q) =
        cost (oldIndex j) false own q :=
      rank_common_adjacent_pair_right_measure_rows hData.tables hOtherData.tables
        oldIndex newIndex hComparison.old_order.injective hComparison.new_order.injective
        baseNew j i hold hnew (hComparison.periods j)
        (fun T => congrArg (fun o => o.2.1) (hComparison.marks T j))
        reference.1 hreferenceLeft own q
    rcases (hData.policy.right (oldIndex j) q).mp hallowed with hnone | ⟨_hq, hnone⟩ |
        ⟨ha, t, g, mask, W, hscan, _hedges, hlow⟩
    · exact False.elim (hnone (oldIndex i) hold)
    · have hconst := hrows.2 (oldIndex j)
        (fun k hk => by
          have heq : k = oldIndex i := hk.unique_right hold
          simpa only [heq] using hnone (oldIndex i) hold)
      refine ⟨pick, hpick, ?_⟩
      calc
        _ = cost (oldIndex j) false own (flip pick) := by
          simpa only [hflip] using hrow (flip pick)
        _ = cost (oldIndex j) false own false := hconst false own (flip pick)
        _ = cost (oldIndex j) false own q := (hconst false own q).symm
    · by_cases he : otherInteracts (newIndex j) (newIndex i)
      · have hcert := rank_winner_common_adjacent_right_scan_allowed
          hComparison hData.tables hOtherData.tables hlocal hOtherData.signed
          hOtherData.policy
          (fun x y hxy hne => hOtherRows.2 x
            (fun k hk => by
              have heq : k = y := hk.unique_right hxy
              simpa only [heq] using hne))
          hbound j i hold hnew he hscan hlow
        exact ⟨flip q, hcert, hrow q⟩
      · have hconst := hOtherRows.2 (newIndex j)
          (fun k hk => by
            have heq : k = newIndex i := hk.unique_right hnew
            simpa only [heq] using he)
        refine ⟨pick, hpick, ?_⟩
        exact (hconst reference.1 own' pick).trans
          ((hconst reference.1 own' (flip q)).symm.trans (hrow q))
  · have holdFlat : cost (oldIndex j) false own q = cost (oldIndex j) false own false := by
      by_cases hnext : ∃ i, oldIndex j ⋖ i
      · obtain ⟨i, hji⟩ := hnext
        by_cases hcommon : ∃ k, oldIndex k = i
        · obtain ⟨k, hk⟩ := hcommon
          have hcover : oldIndex j ⋖ oldIndex k := by simpa only [hk] using hji
          obtain ⟨baseOld, hBack, _hbase⟩ := hComparison.symm
          have hnot : ¬((newIndex k).val + 1 = (newIndex j).val ∨
              (newIndex j).val + 1 = (newIndex k).val) := by
            intro hadj
            rcases hadj with hreverse | hforward
            · have hjk : j < k := by
                by_contra hn
                have hh := hComparison.old_order.monotone (le_of_not_gt hn)
                exact (not_le_of_gt hcover.lt) hh
              have hh := hComparison.new_order hjk
              have hh' : (newIndex j).val < (newIndex k).val := hh
              omega
            · apply hpair
              exact ⟨k, hcover, Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hforward)⟩
          exact rank_common_right_axis_constant_of_old_nonadjacent
            hBack hData.tables hotherLocal k j hcover hnot false own q
        · obtain ⟨l, right, hsmall⟩ := hComparison.old_marginal i
            (fun k hk => hcommon ⟨k, hk⟩)
          have hq := rank_winner_right_policy_false_of_marginal_neighbor
            hData.tables hData.policy hbound (oldIndex j) i hji l right hsmall q hallowed
          rw [hq]
      · cases q with
        | false => rfl
        | true => exact (hData.tables.right_boundary (oldIndex j)
            (fun i hi => hnext ⟨i, hi⟩) false own).symm
    have hnewFlat : otherCost (newIndex j) reference.1 own' pick =
        otherCost (newIndex j) reference.1 own' reference.2 := by
      by_cases hnext : ∃ i, newIndex j ⋖ i
      · obtain ⟨i, hji⟩ := hnext
        by_cases hcommon : ∃ k, newIndex k = i
        · obtain ⟨k, hk⟩ := hcommon
          have hcover : newIndex j ⋖ newIndex k := by simpa only [hk] using hji
          have hnot : ¬((oldIndex k).val + 1 = (oldIndex j).val ∨
              (oldIndex j).val + 1 = (oldIndex k).val) := by
            intro hadj
            rcases hadj with hreverse | hforward
            · have hjk : j < k := by
                by_contra hn
                have hh := hComparison.new_order.monotone (le_of_not_gt hn)
                exact (not_le_of_gt hcover.lt) hh
              have hh := hComparison.old_order hjk
              have hh' : (oldIndex j).val < (oldIndex k).val := hh
              omega
            · apply hpair
              exact ⟨k, Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hforward), hcover⟩
          have hconst := rank_common_right_axis_constant_of_old_nonadjacent
            hComparison hOtherData.tables hlocal k j hcover hnot
          exact (hconst reference.1 own' pick).trans (hconst reference.1 own' reference.2).symm
        · obtain ⟨l, right, hsmall⟩ := hComparison.new_marginal i
            (fun k hk => hcommon ⟨k, hk⟩)
          have hp := rank_winner_right_policy_false_of_marginal_neighbor
            hOtherData.tables hOtherData.policy hbound (newIndex j) i hji l right hsmall pick hpick
          have hnotbase : i ∉ baseNew := by
            rcases hComparison.base_face with hempty | ⟨k, hk⟩
            · simp only [hempty, Finset.notMem_empty, not_false_eq_true]
            · rw [hk, Finset.mem_singleton]
              exact fun heq => hcommon ⟨k, heq.symm⟩
          have hrf : reference.2 = false := by
            cases hr : reference.2
            · rfl
            · exact False.elim (hnotbase ((hreferenceRight i hji).mpr hr))
          rw [hp, hrf]
      · have hb := hOtherData.tables.right_boundary (newIndex j)
          (fun i hi => hnext ⟨i, hi⟩) reference.1 own'
        cases pick <;> cases reference.2 <;> first | rfl | exact hb | exact hb.symm
    exact ⟨pick, hpick, hnewFlat.trans (href.trans holdFlat.symm)⟩

end BurnsideX.Proof
