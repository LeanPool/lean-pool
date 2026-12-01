/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationShortScan
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.IntegralMeasureTables

/-! # Certification by one-neighbour comparisons and matching right columns -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If both orientations had a corner at or above the displayed threshold,
compare them at the first of these corners and transport only the second.
Neither attainment of extrema nor finiteness of the corner set is necessary. -/
theorem exists_uniformly_short_side {ι : Type*} (cost : Bool → ι → ℚ)
    (n slack diameter : ℚ)
    (hbudget : ∀ i, cost false i + cost true i < n + slack)
    (hdiam : ∀ i j, cost true i < cost true j + diameter) :
    ∃ own : Bool, ∀ i, cost own i < (n + slack + diameter) / 2 := by
  by_cases h : ∀ i, cost false i < (n + slack + diameter) / 2
  · exact ⟨false, h⟩
  · push Not at h
    obtain ⟨j, hj⟩ := h
    refine ⟨true, fun i => ?_⟩
    linarith only [hj, hbudget j, hdiam i j]

/-- Upstream's actual cost tables give the uniform short-side conclusion at
`n / 2 + 46`, improving the `n / 2 + 77` in `CertificationShortSides`. -/
theorem exists_uniformly_short_rank_side
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (j : Fin N) : ∃ own : Bool, ∀ l q, cost j l own q < (n : ℚ) / 2 + 46 := by
  obtain ⟨own, hshort⟩ := exists_uniformly_short_side
    (fun own (p : Bool × Bool) => cost j p.1 own p.2) (n : ℚ) 30 62
    (fun p => (hTables.complement_budget j p.1 p.2).2)
    (fun p q => (hTables.diameter j true p.1 p.2 q.1 q.2).1)
  refine ⟨own, fun l q => ?_⟩
  have h := hshort (l, q)
  change cost j l own q < ((n : ℚ) + 30 + 62) / 2 at h
  linarith only [h]

/-- One orientation yields an actual two-label witness under the sharper
short-side threshold. This uses the same geometric inputs and witness predicate
as upstream `exists_rank_certification_short_scan_word`. -/
theorem exists_short_scan_word {m n r N : ℕ}
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (a : ℕ) (ha : a + 1 < N) (threshold : ℕ → ℚ)
    (hthreshold : (n : ℚ) / 2 + 46 ≤ threshold 1) :
    ∃ own : Bool, ∃ g : ℕ → Bool, ∃ mask : Finset (Fin N), ∃ W : FreeGroup (Fin m),
      RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        a 1 ha own threshold g mask W ∧
      ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) / (lengths ⟨a + 1, ha⟩ : ℚ) < threshold 1 := by
  obtain ⟨own, hshort⟩ := exists_uniformly_short_rank_side hTables ⟨a + 1, ha⟩
  obtain ⟨t, g, mask, W, hScan⟩ := exists_rank_certification_scan_word hSigned hTables a ha own
      threshold
  obtain ⟨hend, hmeasure⟩ := rank_certification_scan_word_end_eq_one_of_uniformly_short hTables
      hScan
    (fun l q => (hshort l q).trans_le hthreshold)
  exact ⟨own, g, mask, W, by simpa only [hend] using hScan, hmeasure⟩

section PeriodicWindow

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {own : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}

include hSigned hTables in
/-- Changing only the right neighbour changes the cost by less than 31 periods.
At the right boundary the corresponding two costs coincide. -/
theorem cost_lt_other_right_add_thirty_one (j : Fin N) (hj : 0 < j.val)
    (l side z w : Bool) : cost j l side z < cost j l side w + 31 := by
  by_cases heq : z = w
  · rw [heq]; linarith
  have hw : (!z) = w := by cases z <;> cases w <;> simp_all
  by_cases hk : j.val + 1 < N
  · let k : Fin N := ⟨j.val + 1, hk⟩
    let f (p : ℕ) := if p = j.val then side else if p = j.val - 1 then l else z
    let T := Finset.univ.filter (fun i : Fin N => f i.val = true)
    have h := (rank_certification_signed_toggle_measure_bounds hSigned hTables T k j
      (by intro e; have := congrArg Fin.val e; dsimp [k] at this; omega)).1
    have hcur := rank_certification_measure_of_choice hTables f j
    have hflip := rank_certification_measure_after_next_choice_toggle hTables f j k rfl
    change ((signedOcc T j).2.1.length : ℚ) / lengths j = _ at hcur
    change ((signedOcc (if k ∈ T then T.erase k else insert k T) j).2.1.length : ℚ) / lengths j =
        _ at hflip
    rw [hcur, hflip] at h
    have hfLeft : f (j.val - 1) = l := by unfold f; split_ifs <;> first | rfl | omega
    have hfSide : f j.val = side := by simp [f]
    have hfRight : f (j.val + 1) = z := by unfold f; split_ifs <;> first | rfl | omega
    rw [hfLeft, hfSide, hfRight, hw] at h
    exact h
  · have hnone (k : Fin N) : ¬j ⋖ k := by
      intro h
      have hv := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp h)
      have := k.isLt
      omega
    have h := hTables.right_boundary j hnone l side
    cases z <;> cases w <;> simp_all

private theorem initial_rectangle_minimum_at_all_columns (cost : Bool → Bool → ℚ)
    (hrect : cost false false + cost true true = cost true false + cost false true)
    (b sample : Bool) (h : cost b sample ≤ cost (!b) sample) (right : Bool) :
    cost b right ≤ cost (!b) right := by
  cases b <;> cases sample <;> cases right <;> simp_all <;> linarith

include hTables in
/-- A high terminal scan has a column where both possible left choices put
its initial orientation above threshold. Initial left minimization propagates
across right columns by the rectangle identity. -/
theorem high_scan_has_high_initial_column
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (hhigh : threshold t < ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
      lengths ⟨a + t, hScan.end_bound⟩) :
    ∃ z, ∀ l, threshold 1 < cost ⟨a + 1, ha⟩ l own z := by
  let j : Fin N := ⟨a + 1, ha⟩
  have hcur := rank_certification_measure_of_choice hTables g j
  have hleft := rank_certification_measure_after_previous_choice_toggle hTables g
    ⟨a, by omega⟩ j rfl
  rw [← hScan.mask_eq] at hcur hleft
  have hmin := hScan.initial.1
  rw [hcur, hleft] at hmin
  change cost j (g (a + 1 - 1)) (g (a + 1)) (g (a + 2)) ≤
    cost j (!(g (a + 1 - 1))) (g (a + 1)) (g (a + 2)) at hmin
  simp only [Nat.add_sub_cancel, hScan.first] at hmin
  have hex : ∃ z, threshold 1 < cost j (g a) own z := by
    by_cases ht : t = 1
    · refine ⟨g (a + 2), ?_⟩
      subst t
      rw [hcur] at hhigh
      simpa only [j, Nat.add_sub_cancel, hScan.first] using hhigh
    · have ht' : 1 < t := by have := hScan.end_pos; omega
      have hc := (hScan.rows 1 (by omega) ht').2
      have hnext := rank_certification_measure_after_next_choice_toggle hTables g j
        ⟨a + 1 + 1, by have := hScan.end_bound; omega⟩ rfl
      rw [← hScan.mask_eq] at hnext
      refine ⟨!(g (a + 2)), ?_⟩
      simpa only [j, Nat.add_sub_cancel, hScan.first] using hc.trans_eq hnext
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, fun l => ?_⟩
  by_cases h : l = g a
  · simpa only [h] using hz
  · have hbit : l = !(g a) := by cases l <;> cases e : g a <;> simp_all
    rw [hbit]
    exact hz.trans_le (initial_rectangle_minimum_at_all_columns
      (fun l z => cost j l own z) (hTables.rectangle j own) (g a) (g (a + 2)) hmin z)

include hSigned hTables in
/-- A high terminal outcome forces uniform strict domination at the improved
`n / 2 + 46` floor. The argument uses the actual scan's minimizing initial
left choice, a condition absent from the single-high-corner counterexample. -/
theorem high_scan_side_uniformly_dominates
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (hlo : (n : ℚ) / 2 + 46 ≤ threshold 1)
    (hhigh : threshold t < ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
      lengths ⟨a + t, hScan.end_bound⟩)
    (l q l' q' : Bool) : cost ⟨a + 1, ha⟩ l' (!own) q' < cost ⟨a + 1, ha⟩ l own q := by
  let j : Fin N := ⟨a + 1, ha⟩
  obtain ⟨z, hz⟩ := high_scan_has_high_initial_column hTables hScan hhigh
  have hsum : cost j l' own z + cost j l' (!own) z < (n : ℚ) + 30 := by
    cases own <;> simpa only [Bool.not_false, Bool.not_true, add_comm] using
        (hTables.complement_budget j l' z).2
  have hown := cost_lt_other_right_add_thirty_one hSigned hTables j (by dsimp [j]; omega) l own z q
  have hopp := cost_lt_other_right_add_thirty_one hSigned hTables j (by dsimp [j]; omega) l'
      (!own) q' z
  change ∀ l, threshold 1 < cost j l own z at hz
  change cost j l' (!own) q' < cost j l own q
  linarith only [hlo, hz l, hz l', hsum, hown, hopp]


include hSigned hTables in
/-- Changing only the left neighbour of a positive label changes the cost by
less than 31 periods. -/
theorem cost_lt_other_left_add_thirty_one (j : Fin N) (hj : 0 < j.val)
    (l w side z : Bool) : cost j l side z < cost j w side z + 31 := by
  by_cases heq : l = w
  · rw [heq]; linarith
  have hw : (!l) = w := by cases l <;> cases w <;> simp_all
  let k : Fin N := ⟨j.val - 1, by have := j.isLt; omega⟩
  let f (p : ℕ) := if p = j.val then side else if p = j.val - 1 then l else z
  let T := Finset.univ.filter (fun i : Fin N => f i.val = true)
  have h := (rank_certification_signed_toggle_measure_bounds hSigned hTables T k j
    (by intro e; have := congrArg Fin.val e; dsimp [k] at this; omega)).1
  have hcur := rank_certification_measure_of_choice hTables f j
  have hflip := rank_certification_measure_after_previous_choice_toggle hTables f k j (by
    dsimp only [k]
    omega)
  change ((signedOcc T j).2.1.length : ℚ) / lengths j = _ at hcur
  change ((signedOcc (if k ∈ T then T.erase k else insert k T) j).2.1.length : ℚ) / lengths j =
      _ at hflip
  rw [hcur, hflip] at h
  have hfLeft : f (j.val - 1) = l := by unfold f; split_ifs <;> first | rfl | omega
  have hfSide : f j.val = side := by simp [f]
  have hfRight : f (j.val + 1) = z := by unfold f; split_ifs <;> first | rfl | omega
  simpa only [k, hfLeft, hfSide, hfRight, hw] using h

/-- Both ordinary scan thresholds lie above the integral short-side floor. -/
theorem scan_threshold_ge_forty_six (n : ℕ) (bit : Bool) :
    ((n / 2 : ℕ) : ℚ) + 46 ≤ ((n / 2 : ℕ) : ℚ) + 46 + if bit then 31 else 0 :=
  integral_scan_floor n (fun _ => bit) 0

include hTables in
/-- Matching full tables transport the unique possible high orientation. -/
theorem high_rows_own_eq_of_matching_tables
    (i j : Fin N) (l o z l' o' z' : Bool)
    (hmatch : ∀ x b y, cost i x b y = cost j x b y)
    (hi : (n : ℚ) / 2 + 46 < cost i l o z)
    (hj : (n : ℚ) / 2 + 46 < cost j l' o' z') : o = o' := by
  obtain ⟨short, hshort⟩ := exists_uniformly_short_rank_side hTables j
  rw [hmatch] at hi
  have hi' : o ≠ short := fun h => (not_lt_of_ge (hshort l z).le) (h ▸ hi)
  have hj' : o' ≠ short := fun h => (not_lt_of_ge (hshort l' z').le) (h ▸ hj)
  exact (Bool.eq_not_of_ne hi').trans (Bool.eq_not_of_ne hj').symm

include hSigned hTables in
/-- If the high corners use the same right bit, comparing the unprocessed
costs crosses just two left edges through their common right column. -/
theorem high_rows_own_eq_at_same_right_bit
    (i j : Fin N) (hi : 0 < i.val) (hj : 0 < j.val)
    (l o l' o' z : Bool)
    (hmatch : cost i false false z = cost j false false z)
    (hHigh : (n : ℚ) / 2 + 46 < cost i l o z)
    (hHigh' : (n : ℚ) / 2 + 46 < cost j l' o' z) : o = o' := by
  have addNat (x y z : ℕ) (h : x + y = z) : (x : ℚ) + y = z :=
    (Nat.cast_add x y).symm.trans (congrArg (fun k : ℕ => (k : ℚ)) h)
  have h31 : (31 : ℚ) + 31 = 62 := by simpa only [Nat.cast_ofNat] using addNat 31 31 62 rfl
  have h30 : (30 : ℚ) + 62 = 92 := by simpa only [Nat.cast_ofNat] using addNat 30 62 92 rfl
  have h46 : (46 : ℚ) + 46 = 92 := by simpa only [Nat.cast_ofNat] using addNat 46 46 92 rfl
  have excludes (u v : Fin N) (hu : 0 < u.val) (hv : 0 < v.val)
      (x y : Bool) (hm : cost u false false z = cost v false false z)
      (hF : (n : ℚ) / 2 + 46 < cost u x false z)
      (hT : (n : ℚ) / 2 + 46 < cost v y true z) : False := by
    have hleft := cost_lt_other_left_add_thirty_one hSigned hTables u hu x false false z
    rw [hm] at hleft
    have hother := cost_lt_other_left_add_thirty_one hSigned hTables v hv false y false z
    have hmove : cost u x false z < cost v y false z + 62 := calc
      _ < cost v false false z + 31 := hleft
      _ < (cost v y false z + 31) + 31 := add_lt_add_of_lt_of_le hother le_rfl
      _ = _ := by rw [add_assoc, h31]
    have hcap := (hTables.complement_budget v y z).2
    have hUpper : cost u x false z + cost v y true z < (n : ℚ) + 92 := calc
      _ < (cost v y false z + 62) + cost v y true z := add_lt_add_of_lt_of_le hmove le_rfl
      _ = (cost v y false z + cost v y true z) + 62 := add_right_comm _ _ _
      _ < ((n : ℚ) + 30) + 62 := add_lt_add_of_lt_of_le hcap le_rfl
      _ = _ := by rw [add_assoc, h30]
    have hfloor : ((n : ℚ) / 2 + 46) + ((n : ℚ) / 2 + 46) = (n : ℚ) + 92 := by
      rw [add_add_add_comm, add_halves, h46]
    have hLower := add_lt_add hF hT
    rw [hfloor] at hLower
    exact (not_lt_of_ge hLower.le) hUpper
  cases o <;> cases o'
  · rfl
  · exact (excludes i j hi hj l l' hmatch hHigh hHigh').elim
  · exact (excludes j i hj hi l' l hmatch.symm hHigh' hHigh).elim
  · rfl

include hSigned hTables in
/-- In a continuing periodic window, the fully matching successor rows fix
the high right bit at the initial pair of labels. Only one unprocessed column
of the initial pair is then needed. -/
theorem scan_own_eq_of_matching_successor_tables
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (base period : ℕ) (hbase : a < base) (hp : 1 ≤ period)
    (hinside : base + 3 * period < a + t)
    (hfloor : ∀ s, (n : ℚ) / 2 + 46 ≤ threshold s)
    (hmatch : ∀ (i j : Fin N), i.val = base → j.val = base + period →
      ∀ z, cost i false false z = cost j false false z)
    (hnext : ∀ (i j : Fin N), i.val = base + 1 → j.val = base + period + 1 →
      ∀ l o z, cost i l o z = cost j l o z) : g base = g (base + period) := by
  have hspan : period + 1 ≤ 3 * period := calc
    _ ≤ period + period := Nat.add_le_add_left hp _
    _ = 2 * period := (Nat.two_mul _).symm
    _ ≤ 3 * period := Nat.mul_le_mul_right _ (Nat.le_succ 2)
  have hlast : base + period + 1 < a + t := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left hspan base).trans_lt hinside
  have hbaseEnd := (Nat.le_add_right base period).trans_lt ((Nat.lt_succ_self _).trans hlast)
  have hmidEnd := (Nat.lt_succ_self _).trans hlast
  have hfirstEnd := (Nat.add_le_add_right (Nat.le_add_right base period) 1).trans_lt hlast
  let index (k : ℕ) (hk : k < a+t) : Fin N := ⟨k, hk.trans hScan.end_bound⟩
  have high (k : ℕ) (hk : a < k) (ht : k < a+t) :
      (n : ℚ) / 2 + 46 < cost (index k ht) (g (k-1)) (g k) (!(g (k+1))) := by
    have hsum := Nat.add_sub_of_le hk.le
    have hkt : k - a < t := Nat.lt_of_add_lt_add_left (show a + (k-a) < a+t from hsum.le.trans_lt
        ht)
    have hcross := (hScan.rows (k-a) (Nat.sub_pos_of_lt hk) hkt).2
    have htoggle := rank_certification_measure_after_next_choice_toggle hTables g
      (index (a+(k-a)) (hsum.le.trans_lt ht))
      ⟨a+(k-a)+1, (Nat.succ_le_of_lt (hsum.le.trans_lt ht)).trans_lt hScan.end_bound⟩ rfl
    rw [← hScan.mask_eq] at htoggle
    have result := (hfloor (k-a)).trans_lt (hcross.trans_eq htoggle)
    simpa only [index, hsum] using result
  have hnextOwn := high_rows_own_eq_of_matching_tables hTables
    (index (base+1) hfirstEnd) (index (base+period+1) hlast) _ _ _ _ _ _
    (hnext _ _ rfl rfl)
    (high _ (hbase.trans (Nat.lt_succ_self _)) hfirstEnd)
    (high _ (hbase.trans_le ((Nat.le_add_right base period).trans (Nat.le_succ _))) hlast)
  have hi := high base hbase hbaseEnd
  rw [hnextOwn] at hi
  exact high_rows_own_eq_at_same_right_bit hSigned hTables
    (index base hbaseEnd) (index (base+period) hmidEnd)
    ((Nat.zero_le a).trans_lt hbase) (((Nat.zero_le a).trans_lt hbase).trans_le (Nat.le_add_right
        base period))
    _ _ _ _ _ (hmatch _ _ rfl rfl _) hi (high _ (hbase.trans_le (Nat.le_add_right base period))
        hmidEnd)

include hSigned hTables in
/-- Matched unprocessed costs with the left bit clear at both choices of the
right neighbour force agreement of interior orientations at the lower floor. -/
theorem high_rows_own_eq_of_matching_right_columns
    (i j : Fin N) (hi : 0 < i.val) (hj : 0 < j.val)
    (l o z l' o' z' : Bool)
    (hmatch : ∀ q, cost i false false q = cost j false false q)
    (hHigh : (n : ℚ) / 2 + 123 / 2 < cost i l o z)
    (hHigh' : (n : ℚ) / 2 + 123 / 2 < cost j l' o' z') : o = o' := by
  have htransport (u v : Fin N) (hu : 0 < u.val) (hv : 0 < v.val)
      (matchRow : ∀ q, cost u false false q = cost v false false q)
      (x y x' y' : Bool) : cost u x false y < cost v x' false y' + 93 := by
    have h₁ := cost_lt_other_left_add_thirty_one hSigned hTables u hu x false false y
    have h₂ := cost_lt_other_left_add_thirty_one hSigned hTables v hv false x' false y
    have h₃ := cost_lt_other_right_add_thirty_one hSigned hTables v hv x' false y y'
    rw [matchRow] at h₁
    linarith only [h₁, h₂, h₃]
  cases o <;> cases o'
  · rfl
  · have h := htransport i j hi hj hmatch l z l' z'
    linarith only [hHigh, hHigh', h, (hTables.complement_budget j l' z').2]
  · have h := htransport j i hj hi (fun q => (hmatch q).symm) l' z' l z
    linarith only [hHigh, hHigh', h, (hTables.complement_budget i l z).2]
  · rfl

include hSigned hTables in
theorem scan_own_eq_of_matching_right_columns
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (q q' : ℕ) (hq : 1 ≤ q) (hqt : q < t) (hq' : 1 ≤ q') (hqt' : q' < t)
    (hmatch : ∀ z, cost ⟨a + q, by have := hScan.end_bound; omega⟩ false false z =
      cost ⟨a + q', by have := hScan.end_bound; omega⟩ false false z)
    (hlo : (n : ℚ) / 2 + 123 / 2 ≤ threshold q) (hlo' : (n : ℚ) / 2 + 123 / 2 ≤ threshold q') :
    g (a + q) = g (a + q') := by
  let index (s : ℕ) (hs : s < t) : Fin N := ⟨a + s, by have := hScan.end_bound; omega⟩
  have high (s : ℕ) (hs : 1 ≤ s) (hst : s < t) : threshold s <
      cost (index s hst) (g (a + s - 1)) (g (a + s)) (!(g (a + s + 1))) := by
    have hcross := (hScan.rows s hs hst).2
    have hturned := rank_certification_measure_after_next_choice_toggle hTables g
      (index s hst) ⟨a + s + 1, by have := hScan.end_bound; omega⟩ rfl
    rw [← hScan.mask_eq] at hturned
    exact hcross.trans_eq hturned
  exact high_rows_own_eq_of_matching_right_columns hSigned hTables (index q hqt) (index q' hqt')
    (by dsimp [index]; omega) (by dsimp [index]; omega) _ _ _ _ _ _ hmatch
    (hlo.trans_lt (high q hq hqt)) (hlo'.trans_lt (high q' hq' hqt'))

end PeriodicWindow

end BurnsideX.Proof
