/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.TwoEndedShrink

/-! # Integral length reserves for any two rows of one signed orientation -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem row_reserve_of_rectangle {d initial target left right k : ℕ}
    (hd : 0 < d) (hFloor : (k + 61) * d ≤ initial)
    (hRectangle : initial + target = left + right)
    (hLeft : initial < left + 31 * d) (hRight : initial < right + 31 * d)
    (hJoint : left + 30 * d < initial → right + 30 * d < initial →
      ∃ tL tR : ℕ, initial < left + (30 * d + tL) ∧ initial < right + (30 * d + tR) ∧
        tL + tR ≤ d + initial % d) :
    k * d < target := by
  let allowance := 61 * d + initial % d
  have addCharges {l r : ℕ} (h : l + r ≤ allowance)
      (hL : initial ≤ left + l) (hR : initial < right + r) :
      initial < target + allowance := by
    apply Nat.lt_of_add_lt_add_left (n := initial)
    calc
      initial + initial < (left + l) + (right + r) := Nat.add_lt_add_of_le_of_lt hL hR
      _ = (left + right) + (l + r) := by
        rw [← Nat.add_assoc (left + l), Nat.add_right_comm left l right, Nat.add_assoc]
      _ ≤ initial + (target + allowance) := by
        rw [← hRectangle, Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.add_le_add_left h _) _
  have hLoss : initial < target + allowance := by
    by_cases hL : initial ≤ left + 30 * d
    · apply addCharges ?_ hL hRight
      rw [← Nat.add_mul]
      exact Nat.le_add_right _ _
    by_cases hR : initial ≤ right + 30 * d
    · have hSum : initial + initial < (left + 31 * d) + (right + 30 * d) :=
        Nat.add_lt_add_of_lt_of_le hLeft hR
      have hMove : (left + 31 * d) + (right + 30 * d) = initial + target + 61 * d := by
        rw [← Nat.add_assoc (left + 31 * d), Nat.add_right_comm left (31 * d) right,
          Nat.add_assoc, ← Nat.add_mul, ← hRectangle]
      rw [hMove, Nat.add_assoc] at hSum
      exact (Nat.lt_of_add_lt_add_left hSum).trans_le
        (Nat.add_le_add_left (Nat.le_add_right _ _) target)
    obtain ⟨tL, tR, hLport, hRport, hExcess⟩ := hJoint (lt_of_not_ge hL) (lt_of_not_ge hR)
    apply addCharges ?_ hLport.le hRport
    calc
      (30 * d + tL) + (30 * d + tR) = (30 * d + 30 * d) + (tL + tR) := by
        rw [← Nat.add_assoc (30 * d + tL), Nat.add_right_comm (30 * d) tL (30 * d),
          Nat.add_assoc]
      _ ≤ (30 * d + 30 * d) + (d + initial % d) := Nat.add_le_add_left hExcess _
      _ = allowance := by
        rw [← Nat.add_assoc, ← Nat.add_mul, ← Nat.succ_mul]
  have hQuotient := (Nat.le_div_iff_mul_le hd).mpr hFloor
  apply Nat.lt_of_add_lt_add_right (n := allowance)
  calc
    k * d + allowance = (k + 61) * d + initial % d := by
      rw [Nat.add_mul, Nat.add_assoc]
    _ ≤ (initial / d) * d + initial % d :=
      Nat.add_le_add_right (Nat.mul_le_mul_right d hQuotient) _
    _ = initial := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    _ < target + allowance := hLoss

private theorem bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : Bool.not a = b := by
  cases a <;> cases b
  · exact (h rfl).elim
  · rfl
  · rfl
  · exact (h rfl).elim

private theorem bool_constant_of_eq {α : Type*} (f : Bool → α)
    (h : f false = f true) (a b : Bool) : f a = f b := by
  cases a <;> cases b
  · rfl
  · exact h
  · exact h.symm
  · rfl

private theorem mem_toggle_of_ne {N : ℕ} (T : Finset (Fin N)) (i j : Fin N) (h : j ≠ i) :
    j ∈ (if i ∈ T then T.erase i else insert i T) ↔ j ∈ T := by
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi, Finset.mem_erase, and_iff_right h]
  · simp only [ite_eq_right hi, Finset.mem_insert, h, false_or]

private theorem mem_toggle_self {N : ℕ} (T : Finset (Fin N)) (i : Fin N) :
    i ∈ (if i ∈ T then T.erase i else insert i T) ↔ i ∉ T := by
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi]
    exact ⟨fun h => (Finset.notMem_erase _ _ h).elim, fun h => (h hi).elim⟩
  · rw [ite_eq_right hi]
    exact ⟨fun _ => hi, fun _ => Finset.mem_insert_self _ _⟩

private theorem exists_row_corner {N : ℕ} (j : Fin N) (l own q : Bool) :
    ∃ T : Finset (Fin N), (j ∈ T ↔ own = true) ∧
      (∀ i, i ⋖ j → (i ∈ T ↔ l = true)) ∧ (∀ i, j ⋖ i → (i ∈ T ↔ q = true)) := by
  obtain ⟨T, hT, hLeft, hRight⟩ := exists_cover_neighbour_mask j l q
  cases own
  · refine ⟨T, ?_, hLeft, hRight⟩
    exact ⟨fun h => (Finset.notMem_erase _ _ (hT h)).elim, fun h => (Bool.false_ne_true h).elim⟩
  · refine ⟨insert j T, ⟨fun _ => rfl, fun _ => Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · intro i hi
      simpa only [Finset.mem_insert, hi.ne, false_or] using hLeft i hi
    · intro i hi
      simpa only [Finset.mem_insert, hi.ne.symm, false_or] using hRight i hi

section

variable {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
  {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
  {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  {cost : Fin N → Bool → Bool → Bool → ℚ}
  (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
  (hTables : RankCertificationMeasureRows m N lengths signedOcc cost)

include hSigned hTables in
omit [DecidableRel E] in
private theorem left_row_corner (T : Finset (Fin N)) (j : Fin N) (l own q l' : Bool)
    (hOwn : j ∈ T ↔ own = true) (hLeft : ∀ i, i ⋖ j → (i ∈ T ↔ l = true))
    (hRight : ∀ i, j ⋖ i → (i ∈ T ↔ q = true)) :
    ∃ body : ℕ, (body : ℚ) / lengths j = cost j l' own q ∧
      (signedOcc T j).2.1.length < body + 31 * lengths j ∧
      (body + 30 * lengths j < (signedOcc T j).2.1.length →
        ∃ i, i ⋖ j ∧ body = (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length)
            := by
  have hBase := rank_certification_row_measure_of_mask hTables T j l own q hOwn hLeft hRight
  have hStay (h : cost j l own q = cost j l' own q) :
      ∃ body : ℕ, (body : ℚ) / lengths j = cost j l' own q ∧
        (signedOcc T j).2.1.length < body + 31 * lengths j ∧
        (body + 30 * lengths j < (signedOcc T j).2.1.length →
          ∃ i, i ⋖ j ∧ body = (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length)
              := by
    refine ⟨(signedOcc T j).2.1.length, hBase.trans h, ?_, ?_⟩
    · exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 30) (hTables.period_pos j))
    · intro hBad
      exact (hBad.not_ge (Nat.le_add_right _ _)).elim
  by_cases hl : l = l'
  · exact hStay (congrArg (fun bit => cost j bit own q) hl)
  by_cases hHas : ∃ i, i ⋖ j
  · obtain ⟨i, hi⟩ := hHas
    let S := if i ∈ T then T.erase i else insert i T
    have hNewOwn := (mem_toggle_of_ne T i j hi.ne.symm).trans hOwn
    have hNewLeft (p : Fin N) (hp : p ⋖ j) : (p ∈ S ↔ l' = true) := by
      rw [hp.unique_left hi]
      cases l
      · have hbit : l' = true := (bool_not_eq_of_ne hl).symm
        rw [hbit]
        exact (mem_toggle_self T i).trans
          ⟨fun _ => rfl, fun _ h => Bool.false_ne_true ((hLeft i hi).mp h)⟩
      · have hbit : l' = false := (bool_not_eq_of_ne hl).symm
        rw [hbit]
        exact (mem_toggle_self T i).trans
          ⟨fun h => (h ((hLeft i hi).mpr rfl)).elim, fun h => (Bool.false_ne_true h).elim⟩
    have hNewRight (p : Fin N) (hp : j ⋖ p) : (p ∈ S ↔ q = true) :=
      (mem_toggle_of_ne T i p (ne_of_gt (hi.lt.trans hp.lt))).trans (hRight p hp)
    exact ⟨(signedOcc S j).2.1.length,
      rank_certification_row_measure_of_mask hTables S j l' own q hNewOwn hNewLeft hNewRight,
      (rank_certification_signed_toggle_length_bounds hSigned T i j hi.ne).1,
      fun _ => ⟨i, hi, rfl⟩⟩
  · exact hStay (bool_constant_of_eq (fun bit => cost j bit own q)
      (hTables.left_boundary j (fun i hi => hHas ⟨i, hi⟩) own q) l l')

include hSigned hTables in
omit [DecidableRel E] in
private theorem right_row_corner (T : Finset (Fin N)) (j : Fin N) (l own q q' : Bool)
    (hOwn : j ∈ T ↔ own = true) (hLeft : ∀ i, i ⋖ j → (i ∈ T ↔ l = true))
    (hRight : ∀ i, j ⋖ i → (i ∈ T ↔ q = true)) :
    ∃ body : ℕ, (body : ℚ) / lengths j = cost j l own q' ∧
      (signedOcc T j).2.1.length < body + 31 * lengths j ∧
      (body + 30 * lengths j < (signedOcc T j).2.1.length →
        ∃ i, j ⋖ i ∧ body = (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length)
            := by
  have hBase := rank_certification_row_measure_of_mask hTables T j l own q hOwn hLeft hRight
  have hStay (h : cost j l own q = cost j l own q') :
      ∃ body : ℕ, (body : ℚ) / lengths j = cost j l own q' ∧
        (signedOcc T j).2.1.length < body + 31 * lengths j ∧
        (body + 30 * lengths j < (signedOcc T j).2.1.length →
          ∃ i, j ⋖ i ∧ body = (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length)
              := by
    refine ⟨(signedOcc T j).2.1.length, hBase.trans h, ?_, ?_⟩
    · exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 30) (hTables.period_pos j))
    · intro hBad
      exact (hBad.not_ge (Nat.le_add_right _ _)).elim
  by_cases hq : q = q'
  · exact hStay (congrArg (cost j l own) hq)
  by_cases hHas : ∃ i, j ⋖ i
  · obtain ⟨i, hi⟩ := hHas
    let S := if i ∈ T then T.erase i else insert i T
    have hNewOwn := (mem_toggle_of_ne T i j hi.ne).trans hOwn
    have hNewLeft (p : Fin N) (hp : p ⋖ j) : (p ∈ S ↔ l = true) :=
      (mem_toggle_of_ne T i p (ne_of_lt (hp.lt.trans hi.lt))).trans (hLeft p hp)
    have hNewRight (p : Fin N) (hp : j ⋖ p) : (p ∈ S ↔ q' = true) := by
      rw [hp.unique_right hi]
      cases q
      · have hbit : q' = true := (bool_not_eq_of_ne hq).symm
        rw [hbit]
        exact (mem_toggle_self T i).trans
          ⟨fun _ => rfl, fun _ h => Bool.false_ne_true ((hRight i hi).mp h)⟩
      · have hbit : q' = false := (bool_not_eq_of_ne hq).symm
        rw [hbit]
        exact (mem_toggle_self T i).trans
          ⟨fun h => (h ((hRight i hi).mpr rfl)).elim, fun h => (Bool.false_ne_true h).elim⟩
    exact ⟨(signedOcc S j).2.1.length,
      rank_certification_row_measure_of_mask hTables S j l own q' hNewOwn hNewLeft hNewRight,
      (rank_certification_signed_toggle_length_bounds hSigned T i j hi.ne.symm).1,
      fun _ => ⟨i, hi, rfl⟩⟩
  · exact hStay (bool_constant_of_eq (cost j l own)
      (hTables.right_boundary j (fun i hi => hHas ⟨i, hi⟩) l own) q q')

include hTables in
private theorem row_rectangle (j : Fin N) (own l q l' q' : Bool) :
    cost j l own q + cost j l' own q' = cost j l' own q + cost j l own q' := by
  by_cases hl : l = l'
  · rw [hl]
  by_cases hq : q = q'
  · rw [hq, add_comm]
  have hSwapL : l' = Bool.not l := (bool_not_eq_of_ne hl).symm
  have hSwapR : q' = Bool.not q := (bool_not_eq_of_ne hq).symm
  rw [hSwapL, hSwapR]
  have h := hTables.rectangle j own
  cases l <;> cases q
  · exact h
  · exact (add_comm _ _).trans (h.symm.trans (add_comm _ _))
  · exact h.symm
  · exact (add_comm _ _).trans (h.trans (add_comm _ _))

include hm hn hbound hr hprev hFamily hSigned hTables in
/-- A same-orientation row of at least k+61 full periods leaves strictly more
than k periods in every other row. Both losses are read from the same corner. -/
theorem rank_certification_coupled_row_reserve
    (j : Fin N) (own l q l' q' : Bool) (k : ℕ)
    (hInitial : (k : ℚ) + 61 ≤ cost j l own q) :
    (k : ℚ) < cost j l' own q' := by
  obtain ⟨T, hTOwn, hTLeft, hTRight⟩ := exists_row_corner j l own q
  obtain ⟨U, hUOwn, hULeft, hURight⟩ := exists_row_corner j l' own q'
  obtain ⟨left, hLeft, hLmove, hLtoggle⟩ := left_row_corner hSigned hTables T j l own q l'
    hTOwn hTLeft hTRight
  obtain ⟨right, hRight, hRmove, hRtoggle⟩ := right_row_corner hSigned hTables T j l own q q'
    hTOwn hTLeft hTRight
  let d := lengths j
  let initial := (signedOcc T j).2.1.length
  let target := (signedOcc U j).2.1.length
  have hd : 0 < d := hTables.period_pos j
  have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hI : (initial : ℚ) / d = cost j l own q :=
    rank_certification_row_measure_of_mask hTables T j l own q hTOwn hTLeft hTRight
  have hF : (target : ℚ) / d = cost j l' own q' :=
    rank_certification_row_measure_of_mask hTables U j l' own q' hUOwn hULeft hURight
  have hRectangle : initial + target = left + right := by
    have hMass : ((initial : ℚ) + target) / d = ((left : ℚ) + right) / d := by
      rw [add_div, add_div, hI, hF]
      change _ = (left : ℚ) / lengths j + (right : ℚ) / lengths j
      rw [hLeft, hRight]
      exact row_rectangle hTables j own l q l' q'
    apply (Nat.cast_inj (R := ℚ)).mp
    rw [Nat.cast_add, Nat.cast_add]
    exact ((div_mul_cancel₀ _ hdQ.ne').symm.trans (congrArg (fun x : ℚ => x * d) hMass)).trans
      (div_mul_cancel₀ _ hdQ.ne')
  have hNat : (k + 61) * d ≤ initial := by
    rw [← hI] at hInitial
    have h := (le_div_iff₀ hdQ).mp hInitial
    exact (Nat.cast_le (α := ℚ)).mp (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        using h)
  have hTarget := row_reserve_of_rectangle hd hNat hRectangle hLmove hRmove (by
    intro hL hR
    obtain ⟨iL, hCoverL, hEqL⟩ := hLtoggle hL
    obtain ⟨iR, hCoverR, hEqR⟩ := hRtoggle hR
    rw [hEqL] at hL
    rw [hEqR] at hR
    rw [hEqL, hEqR]
    exact rank_certification_twoEnded_shrink_overlap_excesses hm hn hbound hr hprev hFamily hSigned
      T iL j iR hCoverL.lt hCoverR.lt hL hR)
  rw [← hF]
  apply (lt_div_iff₀ hdQ).mpr
  simpa only [Nat.cast_mul] using (Nat.cast_lt (α := ℚ)).mpr hTarget

private theorem normalized_lt_add_thirty_one {a b d : ℕ} (hd : 0 < d)
    (h : a < b + 31 * d) : (a : ℚ) / d < (b : ℚ) / d + 31 := by
  have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  apply (div_lt_iff₀ hdQ).mpr
  rw [add_mul, div_mul_cancel₀ _ hdQ.ne']
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr h

include hSigned hTables in
omit [DecidableRel E] in
/-- At the first or last mark, the only real neighbour changes a displayed
orientation by strictly fewer than 31 periods, even when both bits differ. -/
theorem rank_certification_boundary_row_lt (j : Fin N) (own l q : Bool)
    (hEnd : (∀ i, ¬ i ⋖ j) ∨ (∀ i, ¬ j ⋖ i)) :
    cost j l own q < cost j false own false + 31 := by
  obtain ⟨T, hOwn, hLeft, hRight⟩ := exists_row_corner j l own q
  have hInitial := rank_certification_row_measure_of_mask hTables T j l own q hOwn hLeft hRight
  rcases hEnd with hFirst | hLast
  · obtain ⟨b, hb, hmove, _⟩ :=
      right_row_corner hSigned hTables T j l own q false hOwn hLeft hRight
    have hFlat := bool_constant_of_eq (fun bit => cost j bit own false)
      (hTables.left_boundary j hFirst own false) l false
    rw [← hInitial, ← hFlat, ← hb]
    exact normalized_lt_add_thirty_one (hTables.period_pos j) hmove
  · obtain ⟨b, hb, hmove, _⟩ :=
      left_row_corner hSigned hTables T j l own q false hOwn hLeft hRight
    have hFlat := bool_constant_of_eq (cost j false own)
      (hTables.right_boundary j hLast false own) q false
    rw [← hInitial, ← hFlat, ← hb]
    exact normalized_lt_add_thirty_one (hTables.period_pos j) hmove

end

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop}
  {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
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

include hSigned hTables in
/-- A boundary mark pays one neighbour change. An interior mark pays
the coupled reserve for both ends at its integral threshold. -/
theorem rank_certification_original_profile_lt_of_boundary_budget (k : ℕ)
    (hEdge : (180 : ℚ) + 31 ≤ (k : ℚ) + 61)
    (hSum : ((k : ℚ) + 61) + ((k : ℚ) + 61) ≤ (n : ℚ) - 30) (j : Fin N)
    (hsmall : cost j false false false ≤ (k : ℚ) ∨
      ((∀ i, ¬ i ⋖ j) ∨ (∀ i, ¬ j ⋖ i)) ∧ cost j false false false ≤ 180)
    (l q l' q' : Bool) : cost j l false q < cost j l' true q' := by
  have hLow (a b : Bool) : cost j a false b < (k : ℚ) + 61 := by
    rcases hsmall with hInterior | ⟨hEnd, h180⟩
    · apply lt_of_not_ge
      intro hLarge
      exact (not_lt_of_ge hInterior) (hTables.coupled_reserve j false a b false false k hLarge)
    · have h := rank_certification_boundary_row_lt hSigned hTables.toRankCertificationMeasureRows
        j false a b hEnd
      exact h.trans_le ((add_le_add h180 le_rfl).trans hEdge)
  have hHigh : (k : ℚ) + 61 < cost j l' true q' := by
    apply lt_of_add_lt_add_left (a := (k : ℚ) + 61)
    exact hSum.trans_lt ((hTables.complement_budget j l' q').1.trans_le
      (add_le_add (hLow l' q').le le_rfl))
  exact (hLow l q).trans hHigh

end

end BurnsideX.Proof
