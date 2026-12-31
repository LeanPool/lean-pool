/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankTwoNoMarkerPrefixAgreement
public import LeanPool.BurnsideX.Proof.Rank.RankTwoPreparedMiddle
public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerCount
public import LeanPool.BurnsideX.Proof.Rank.RankTwoMissingHeldEndpoints
public import LeanPool.BurnsideX.Proof.Semicanonical.RankTwoComplementEligibility
public import LeanPool.BurnsideX.ART.Word.CyclicPeriodicPrefix

/-! # The actual rank-two product bound without a current cyclic marker -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two phase-aligned constant markers cannot both meet the same literal
constant run: their intervening remainder would make the entire period
constant. The strict inequalities mean nonempty intersection. -/
private theorem no_marker_product_constant_run_meets_at_most_one
    {α : Type*} (block H word L R P S : List α) (letter c : α)
    (N K : ℕ) (hblock : block = List.replicate 15 c ++ H)
    (hNonconstant : block ≠ List.replicate block.length c)
    (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hRun : word = P ++ List.replicate K letter ++ S) :
    ((Finset.range N).filter (fun i =>
      L.length + i * block.length < P.length + K ∧
        P.length < L.length + i * block.length + 15)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this j hj i hi (Ne.symm hne) (by omega)
  have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hjN := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hiHit := (Finset.mem_filter.mp hi).2
  have hjHit := (Finset.mem_filter.mp hj).2
  have hSpacing := Nat.mul_le_mul_right block.length (show i + 1 ≤ j by omega)
  rw [Nat.add_mul, Nat.one_mul] at hSpacing
  have hBlockLength : block.length = 15 + H.length := by
    simp only [hblock, List.length_append, List.length_replicate]
  let B := L ++ (List.replicate i block).flatten
  let T := H ++ (List.replicate (N - i - 1) block).flatten ++ R
  have hMarker : word = B ++ List.replicate 15 c ++ T := by
    rw [hword]
    simpa only [B, T, List.replicate_zero, List.flatten_nil, List.nil_append,
      Nat.sub_zero, Nat.add_zero] using
      repeated_marker_cut block (List.replicate 15 c) H L R hblock N i 0 (by omega)
  have hB : B.length = L.length + i * block.length := by
    simp only [B, List.length_append, PowerRemainder.length_flatten_replicate]
  let start := max P.length B.length
  have hStart : start < B.length + 15 := by
    dsimp only [start]
    rw [hB]
    omega
  have hEndWord : B.length + 15 ≤ word.length := by
    have hLength := congrArg List.length hMarker
    simp only [List.length_append, List.length_replicate] at hLength
    omega
  obtain ⟨X, u, Y, hUWord, hX, huLength⟩ :=
    exists_literal_interval_decomposition word start (B.length + 15)
      (by omega) hEndWord
  have huNonempty : u ≠ [] := by
    intro hNil
    simp only [hNil, List.length_nil] at huLength
    omega
  have hUMarker : u <:+: List.replicate 15 c :=
    isInfix_of_literal_interval_containment word X u Y B (List.replicate 15 c) T
      hUWord hMarker (by rw [hX]; exact le_max_right _ _) (by
        simp only [List.length_replicate]
        rw [hX, huLength]
        omega)
  have hURun : u <:+: List.replicate K letter :=
    isInfix_of_literal_interval_containment word X u Y P (List.replicate K letter) S
      hUWord hRun (by rw [hX]; exact le_max_left _ _) (by
        simp only [List.length_replicate]
        rw [hX, huLength, hB]
        omega)
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil u huNonempty
  have hc : letter = c :=
    (List.mem_replicate.mp (hURun.subset hx)).2.symm.trans
      (List.mem_replicate.mp (hUMarker.subset hx)).2
  have hRemainderWord : word = (B ++ List.replicate 15 c) ++ H ++
      ((List.replicate (N - i - 1) block).flatten ++ R) := by
    simpa only [T, List.append_assoc] using hMarker
  have hHRun : H <:+: List.replicate K letter :=
    isInfix_of_literal_interval_containment word (B ++ List.replicate 15 c) H
      ((List.replicate (N - i - 1) block).flatten ++ R)
      P (List.replicate K letter) S hRemainderWord hRun
      (by simp only [List.length_append, List.length_replicate]; rw [hB]; omega)
      (by simp only [List.length_append, List.length_replicate]; rw [hB]; omega)
  apply hNonconstant
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, ?_⟩
  intro x hx
  rw [hblock, List.mem_append] at hx
  rcases hx with hx | hx
  · exact (List.mem_replicate.mp hx).2
  · exact (List.mem_replicate.mp (hHRun.subset hx)).2.trans hc

/-- Only the four actual constant runs can meet a full marker in the
prepared middle. Markers crossing a cap cut are charged to a run they meet,
so there is no extra boundary charge. -/
private theorem no_marker_product_prepared_middle_count_le_four
    {α : Type*} (block H word L R P z S : List α) (c d₁ d₂ e₁ e₂ : α)
    (N D₁ D₂ E₁ E₂ : ℕ)
    (hblock : block = List.replicate 15 c ++ H)
    (hNonconstant : block ≠ List.replicate block.length c)
    (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hPrepared : word = P ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++
      z ++ List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ S)
    (hZFree : ¬List.replicate 15 c <:+: z) :
    ((Finset.range N).filter (fun k =>
      P.length ≤ L.length + k * block.length ∧
      L.length + k * block.length + 15 ≤ P.length + D₁ + D₂ + z.length + E₁ + E₂)).card ≤ 4 := by
  classical
  let F := (Finset.range N).filter (fun k =>
    P.length ≤ L.length + k * block.length ∧
    L.length + k * block.length + 15 ≤ P.length + D₁ + D₂ + z.length + E₁ + E₂)
  let A := (Finset.range N).filter (fun k =>
    L.length + k * block.length < P.length + D₁ ∧
      P.length < L.length + k * block.length + 15)
  let B := (Finset.range N).filter (fun k =>
    L.length + k * block.length < P.length + D₁ + D₂ ∧
      P.length + D₁ < L.length + k * block.length + 15)
  let C := (Finset.range N).filter (fun k =>
    L.length + k * block.length < P.length + D₁ + D₂ + z.length + E₁ ∧
      P.length + D₁ + D₂ + z.length < L.length + k * block.length + 15)
  let D := (Finset.range N).filter (fun k =>
    L.length + k * block.length < P.length + D₁ + D₂ + z.length + E₁ + E₂ ∧
      P.length + D₁ + D₂ + z.length + E₁ < L.length + k * block.length + 15)
  have hA : A.card ≤ 1 := by
    exact no_marker_product_constant_run_meets_at_most_one block H word L R P
      (List.replicate D₂ d₂ ++ z ++ List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ S)
      d₁ c N D₁ hblock hNonconstant hword
      (by simpa only [List.append_assoc] using hPrepared)
  have hB : B.card ≤ 1 := by
    have h := no_marker_product_constant_run_meets_at_most_one block H word L R
      (P ++ List.replicate D₁ d₁)
      (z ++ List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ S)
      d₂ c N D₂ hblock hNonconstant hword
      (by simpa only [List.append_assoc] using hPrepared)
    simpa only [B, List.length_append, List.length_replicate] using h
  have hC : C.card ≤ 1 := by
    have h := no_marker_product_constant_run_meets_at_most_one block H word L R
      (P ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++ z)
      (List.replicate E₂ e₂ ++ S) e₁ c N E₁ hblock hNonconstant hword
      (by simpa only [List.append_assoc] using hPrepared)
    simpa only [C, List.length_append, List.length_replicate] using h
  have hD : D.card ≤ 1 := by
    have h := no_marker_product_constant_run_meets_at_most_one block H word L R
      (P ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++ z ++ List.replicate E₁ e₁)
      S e₂ c N E₂ hblock hNonconstant hword
      (by simpa only [List.append_assoc] using hPrepared)
    simpa only [D, List.length_append, List.length_replicate] using h
  have hSub : F ⊆ ((A ∪ B) ∪ C) ∪ D := by
    intro k hk
    have hkF := (Finset.mem_filter.mp hk).2
    have hkN := (Finset.mem_filter.mp hk).1
    by_cases hka : k ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hka))
    by_cases hkb : k ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hkb))
    by_cases hkc : k ∈ C
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hkc)
    by_cases hkd : k ∈ D
    · exact Finset.mem_union_right _ hkd
    have ha : ¬(L.length + k * block.length < P.length + D₁ ∧
        P.length < L.length + k * block.length + 15) :=
      fun h => hka (Finset.mem_filter.mpr ⟨hkN, h⟩)
    have hb : ¬(L.length + k * block.length < P.length + D₁ + D₂ ∧
        P.length + D₁ < L.length + k * block.length + 15) :=
      fun h => hkb (Finset.mem_filter.mpr ⟨hkN, h⟩)
    have hc : ¬(L.length + k * block.length < P.length + D₁ + D₂ + z.length + E₁ ∧
        P.length + D₁ + D₂ + z.length < L.length + k * block.length + 15) :=
      fun h => hkc (Finset.mem_filter.mpr ⟨hkN, h⟩)
    have hd : ¬(L.length + k * block.length < P.length + D₁ + D₂ + z.length + E₁ + E₂ ∧
        P.length + D₁ + D₂ + z.length + E₁ < L.length + k * block.length + 15) :=
      fun h => hkd (Finset.mem_filter.mpr ⟨hkN, h⟩)
    have hMarkerWord : word = (L ++ (List.replicate k block).flatten) ++
        List.replicate 15 c ++ (H ++ (List.replicate (N - k - 1) block).flatten ++ R) := by
      rw [hword]
      simpa only [List.replicate_zero, List.flatten_nil, List.nil_append,
        Nat.sub_zero, Nat.add_zero] using
        repeated_marker_cut block (List.replicate 15 c) H L R hblock N k 0
          (by have := Finset.mem_range.mp hkN; omega)
    have hZWord : word = (P ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂) ++
        z ++ (List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ S) := by
      simpa only [List.append_assoc] using hPrepared
    exact False.elim (hZFree (isInfix_of_literal_interval_containment word
      (L ++ (List.replicate k block).flatten) (List.replicate 15 c)
      (H ++ (List.replicate (N - k - 1) block).flatten ++ R)
      (P ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂) z
      (List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ S) hMarkerWord hZWord
      (by simp only [List.length_append, List.length_replicate,
            PowerRemainder.length_flatten_replicate]; omega)
      (by simp only [List.length_append, List.length_replicate,
            PowerRemainder.length_flatten_replicate]; omega)))
  change F.card ≤ 4
  have hCard := Finset.card_le_card hSub
  have hab := Finset.card_union_le A B
  have habc := Finset.card_union_le (A ∪ B) C
  have habcd := Finset.card_union_le ((A ∪ B) ∪ C) D
  omega

private theorem no_marker_product_card_le_three_of_no_far_indices
    (F : Finset ℕ) (hFar : ∀ i ∈ F, ∀ j ∈ F, i + 3 ≤ j → False) :
    F.card ≤ 3 := by
  classical
  by_cases hEmpty : F = ∅
  · simp only [hEmpty, Finset.card_empty]; omega
  obtain ⟨i, hi, hmin⟩ := F.exists_min_image (fun k : ℕ => k)
    (Finset.ne_empty_iff_nonempty.mp hEmpty)
  have hSub : F ⊆ (Finset.range 3).image (fun k => i + k) := by
    intro j hj
    have hLower := hmin j hj
    have hUpper : j < i + 3 := by
      by_contra hNot
      exact hFar i hi j hj (by omega)
    exact Finset.mem_image.mpr ⟨j - i, Finset.mem_range.mpr (by omega), by omega⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),
    Finset.card_range] at hCard
  exact hCard

/-- Four marker starts before the source left cut would retain three whole
periods after the actual processed owner's start in that common prefix. -/
private theorem no_marker_product_left_source_marker_count_le_three
    {α : Type*} (block marker H word L R : List α)
    (hblock : block = marker ++ H) (N owner cut : ℕ)
    (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hOwner : owner ≤ L.length)
    (hNoThree : ∀ P S : List α,
      word = P ++ (List.replicate 3 block).flatten ++ S →
      owner ≤ P.length → P.length + 3 * block.length ≤ cut → False) :
    ((Finset.range N).filter (fun k => L.length + k * block.length < cut)).card ≤ 3 := by
  classical
  apply no_marker_product_card_le_three_of_no_far_indices
  intro i hi j hj hij
  have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hjN := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hjCut := (Finset.mem_filter.mp hj).2
  have hSpacing := Nat.mul_le_mul_right block.length hij
  rw [Nat.add_mul] at hSpacing
  have hSpan : word = (L ++ (List.replicate i block).flatten) ++
      (List.replicate 3 block).flatten ++
        (marker ++ H ++ (List.replicate (N - i - 3 - 1) block).flatten ++ R) := by
    rw [hword]
    simpa only [List.append_assoc] using
      repeated_marker_cut block marker H L R hblock N i 3 (by omega)
  exact hNoThree _ _ hSpan
    (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
    (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)

/-- For the right source cut, use marker ends. The interval between two
such ends is made of the SAME rotated period `H ++ marker`. -/
private theorem no_marker_product_right_source_marker_count_le_three
    {α : Type*} (block marker H word L R : List α)
    (hblock : block = marker ++ H) (N cut owner : ℕ)
    (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hOwner : L.length + N * block.length ≤ owner)
    (hNoThree : ∀ P S : List α,
      word = P ++ (List.replicate 3 (H ++ marker)).flatten ++ S →
      cut ≤ P.length → P.length + 3 * block.length ≤ owner → False) :
    ((Finset.range N).filter (fun k =>
      cut < L.length + k * block.length + marker.length)).card ≤ 3 := by
  classical
  apply no_marker_product_card_le_three_of_no_far_indices
  intro i hi j hj hij
  have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hjN := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hiCut := (Finset.mem_filter.mp hi).2
  have hSpan : word = (L ++ (List.replicate i block).flatten ++ marker) ++
      (List.replicate 3 (H ++ marker)).flatten ++
        (H ++ (List.replicate (N - i - 3 - 1) block).flatten ++ R) := by
    rw [hword]
    have hCut := repeated_marker_cut block marker H L R hblock N i 3 (by omega)
    have hSwap : (List.replicate 3 block).flatten ++ marker =
        marker ++ (List.replicate 3 (H ++ marker)).flatten := by
      rw [hblock]
      exact (append_flatten_replicate_swap H marker 3).symm
    rw [hSwap] at hCut
    simpa only [List.append_assoc] using hCut
  have hSpacing := Nat.mul_le_mul_right block.length (show i + 3 + 1 ≤ N by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hSpacing
  have hMarkerLength : marker.length ≤ block.length := by
    simp only [hblock, List.length_append]; omega
  exact hNoThree _ _ hSpan
    (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
    (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)

/-- Count in the SAME source gap: three markers before the common left
frontier, four meeting the prepared caps, and three beyond the right
frontier. The source endpoint exclusions are the actual winner-agreement
consequences, and the middle fraction avoids the literal earlier marker. -/
private theorem no_marker_product_source_gap_power_le_ten
    {α : Type*} (block H word L R P z S : List α) (c d₁ d₂ e₁ e₂ : α)
    (N D₁ D₂ E₁ E₂ leftOwner rightOwner : ℕ)
    (hblock : block = List.replicate 15 c ++ H)
    (hNonconstant : block ≠ List.replicate block.length c)
    (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hPrepared : word = P ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++
      z ++ List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ S)
    (hZFree : ¬List.replicate 15 c <:+: z)
    (hLeftOwner : leftOwner ≤ L.length)
    (hRightOwner : L.length + N * block.length ≤ rightOwner)
    (hLeftForbidden : ∀ X Y : List α,
      word = X ++ (List.replicate 3 block).flatten ++ Y →
      leftOwner ≤ X.length → X.length + 3 * block.length ≤ P.length → False)
    (hRightForbidden : ∀ X Y : List α,
      word = X ++ (List.replicate 3 (H ++ List.replicate 15 c)).flatten ++ Y →
      P.length + D₁ + D₂ + z.length + E₁ + E₂ ≤ X.length →
      X.length + 3 * block.length ≤ rightOwner → False) : N ≤ 10 := by
  classical
  let A := (Finset.range N).filter (fun k => L.length + k * block.length < P.length)
  let B := (Finset.range N).filter (fun k =>
    P.length ≤ L.length + k * block.length ∧
      L.length + k * block.length + 15 ≤ P.length + D₁ + D₂ + z.length + E₁ + E₂)
  let C := (Finset.range N).filter (fun k =>
    P.length + D₁ + D₂ + z.length + E₁ + E₂ <
      L.length + k * block.length + 15)
  have hA : A.card ≤ 3 := no_marker_product_left_source_marker_count_le_three
    block (List.replicate 15 c) H word L R hblock N leftOwner P.length
      hword hLeftOwner hLeftForbidden
  have hB : B.card ≤ 4 := no_marker_product_prepared_middle_count_le_four
    block H word L R P z S c d₁ d₂ e₁ e₂ N D₁ D₂ E₁ E₂
      hblock hNonconstant hword hPrepared hZFree
  have hC : C.card ≤ 3 := by
    simpa only [C, List.length_replicate] using
      no_marker_product_right_source_marker_count_le_three
        block (List.replicate 15 c) H word L R hblock N
        (P.length + D₁ + D₂ + z.length + E₁ + E₂) rightOwner
        hword hRightOwner hRightForbidden
  have hCover : Finset.range N ⊆ (A ∪ B) ∪ C := by
    intro k hk
    by_cases hLeft : L.length + k * block.length < P.length
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hk, hLeft⟩))
    by_cases hRight : P.length + D₁ + D₂ + z.length + E₁ + E₂ <
        L.length + k * block.length + 15
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hRight⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hk, by omega, by omega⟩))
  have hCard := Finset.card_le_card hCover
  have hab := Finset.card_union_le A B
  have habc := Finset.card_union_le (A ∪ B) C
  rw [Finset.card_range] at hCard
  omega

/-- Both output endpoint losses include markers crossing the cut. Each lost
marker must meet its actual one-run cap, because the adjacent current
fraction avoids the earlier marker. Fourteen output copies therefore retain
eleven whole copies in the SAME literal source crop. -/
private theorem no_marker_product_eleven_periods_in_actual_crop
    {α : Type*} (block H word X Y before F Z G after : List α)
    (c leftLetter rightLetter : α) (leftCount rightCount : ℕ)
    (hblock : block = List.replicate 15 c ++ H)
    (hNonconstant : block ≠ List.replicate block.length c)
    (hPower : word = X ++ (List.replicate 14 block).flatten ++ Y)
    (hSpan : word = before ++ F ++ List.replicate leftCount leftLetter ++
      Z ++ List.replicate rightCount rightLetter ++ G ++ after)
    (hStart : before.length ≤ X.length)
    (hEnd : X.length + 14 * block.length ≤
      before.length + F.length + leftCount + Z.length + rightCount + G.length)
    (hF : ¬List.replicate 15 c <:+: F)
    (hG : ¬List.replicate 15 c <:+: G) :
    (List.replicate 11 block).flatten <:+: Z := by
  classical
  let low := before.length + F.length + leftCount
  let high := low + Z.length
  let A := (Finset.range 14).filter (fun k => X.length + k * block.length < low)
  let B := (Finset.range 14).filter (fun k =>
    low ≤ X.length + k * block.length ∧ X.length + k * block.length + 15 ≤ high)
  let C := (Finset.range 14).filter (fun k => high < X.length + k * block.length + 15)
  have hBlockLength : 15 ≤ block.length := by
    simp only [hblock, List.length_append, List.length_replicate]; omega
  have hMarkerWord (k : ℕ) (hk : k < 14) : word =
      (X ++ (List.replicate k block).flatten) ++ List.replicate 15 c ++
        (H ++ (List.replicate (14 - k - 1) block).flatten ++ Y) := by
    rw [hPower]
    simpa only [List.replicate_zero, List.flatten_nil, List.nil_append,
      Nat.sub_zero, Nat.add_zero] using
      repeated_marker_cut block (List.replicate 15 c) H X Y hblock 14 k 0 (by omega)
  have hMarkerEnd (k : ℕ) (hk : k < 14) :
      X.length + k * block.length + 15 ≤ X.length + 14 * block.length := by
    have h := Nat.mul_le_mul_right block.length (show k + 1 ≤ 14 by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  have hLeftCard := no_marker_product_constant_run_meets_at_most_one block H word X Y
    (before ++ F) (Z ++ List.replicate rightCount rightLetter ++ G ++ after)
    leftLetter c 14 leftCount hblock hNonconstant hPower
    (by simpa only [List.append_assoc] using hSpan)
  have hRightCard := no_marker_product_constant_run_meets_at_most_one block H word X Y
    (before ++ F ++ List.replicate leftCount leftLetter ++ Z)
    (G ++ after) rightLetter c 14 rightCount hblock hNonconstant hPower
    (by simpa only [List.append_assoc] using hSpan)
  have hA : A.card ≤ 1 := by
    apply (Finset.card_le_card (show A ⊆ (Finset.range 14).filter (fun k =>
      X.length + k * block.length < (before ++ F).length + leftCount ∧
        (before ++ F).length < X.length + k * block.length + 15) from ?_)).trans hLeftCard
    intro k hk
    have hkN := (Finset.mem_filter.mp hk).1
    have hkLow := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨hkN, ?_, ?_⟩
    · simpa only [low, List.length_append] using hkLow
    · by_contra hNot
      have hMarker := hMarkerWord k (Finset.mem_range.mp hkN)
      have hFWord : word = before ++ F ++
          (List.replicate leftCount leftLetter ++ Z ++
            List.replicate rightCount rightLetter ++ G ++ after) := by
        simpa only [List.append_assoc] using hSpan
      exact hF (isInfix_of_literal_interval_containment word
        (X ++ (List.replicate k block).flatten) (List.replicate 15 c)
        (H ++ (List.replicate (14 - k - 1) block).flatten ++ Y)
        before F (List.replicate leftCount leftLetter ++ Z ++
          List.replicate rightCount rightLetter ++ G ++ after) hMarker hFWord
        (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
        (by simp only [List.length_append, List.length_replicate,
            PowerRemainder.length_flatten_replicate] at hNot ⊢; omega))
  have hC : C.card ≤ 1 := by
    apply (Finset.card_le_card (show C ⊆ (Finset.range 14).filter (fun k =>
      X.length + k * block.length <
          (before ++ F ++ List.replicate leftCount leftLetter ++ Z).length + rightCount ∧
        (before ++ F ++ List.replicate leftCount leftLetter ++ Z).length <
          X.length + k * block.length + 15) from ?_)).trans hRightCard
    intro k hk
    have hkN := (Finset.mem_filter.mp hk).1
    have hkHigh := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨hkN, ?_, ?_⟩
    · by_contra hNot
      have hMarker := hMarkerWord k (Finset.mem_range.mp hkN)
      have hGWord : word =
          (before ++ F ++ List.replicate leftCount leftLetter ++ Z ++
            List.replicate rightCount rightLetter) ++ G ++ after := by
        simpa only [List.append_assoc] using hSpan
      have hkEnd := hMarkerEnd k (Finset.mem_range.mp hkN)
      exact hG (isInfix_of_literal_interval_containment word
        (X ++ (List.replicate k block).flatten) (List.replicate 15 c)
        (H ++ (List.replicate (14 - k - 1) block).flatten ++ Y)
        (before ++ F ++ List.replicate leftCount leftLetter ++ Z ++
          List.replicate rightCount rightLetter) G after hMarker hGWord
        (by simp only [List.length_append, List.length_replicate,
            PowerRemainder.length_flatten_replicate] at hNot ⊢; omega)
        (by simp only [List.length_append, List.length_replicate,
            PowerRemainder.length_flatten_replicate]; omega))
    · simpa only [high, low, List.length_append, List.length_replicate] using hkHigh
  have hCover : Finset.range 14 ⊆ (A ∪ B) ∪ C := by
    intro k hk
    by_cases hLeft : X.length + k * block.length < low
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hk, hLeft⟩))
    by_cases hRight : high < X.length + k * block.length + 15
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hRight⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hk, by omega, by omega⟩))
  have hCard := Finset.card_le_card hCover
  have hab := Finset.card_union_le A B
  have habc := Finset.card_union_le (A ∪ B) C
  rw [Finset.card_range] at hCard
  have hTwelve : 12 ≤ B.card := by omega
  have hLongSpan : (List.replicate 11 block).flatten ++ List.replicate 15 c <:+: Z := by
    by_contra hNo
    have hZWord : word = (before ++ F ++ List.replicate leftCount leftLetter) ++
        Z ++ (List.replicate rightCount rightLetter ++ G ++ after) := by
      simpa only [List.append_assoc] using hSpan
    have hBound := periodic_marker_count_le_of_forbidden_span block
      (List.replicate 15 c) H word X Y
      (before ++ F ++ List.replicate leftCount leftLetter) Z
      (List.replicate rightCount rightLetter ++ G ++ after)
      hblock 14 11 hPower hZWord hNo
    have hB : B.card ≤ 11 := by
      simpa only [B, low, high, List.length_append, List.length_replicate,
        Nat.add_assoc] using hBound
    omega
  exact List.infix_append_left.trans hLongSpan

/-- The two actual constant runs cover every marker lost from a specified
literal crop. This also applies when both runs are at the same endpoint. -/
private theorem no_marker_product_actual_crop_of_two_run_cover
    {α : Type*} (block H word X Y Zbefore Z Zafter P₁ S₁ P₂ S₂ : List α)
    (c d₁ d₂ : α) (K₁ K₂ : ℕ)
    (hblock : block = List.replicate 15 c ++ H)
    (hNonconstant : block ≠ List.replicate block.length c)
    (hPower : word = X ++ (List.replicate 14 block).flatten ++ Y)
    (hZWord : word = Zbefore ++ Z ++ Zafter)
    (hRun₁ : word = P₁ ++ List.replicate K₁ d₁ ++ S₁)
    (hRun₂ : word = P₂ ++ List.replicate K₂ d₂ ++ S₂)
    (hCover : ∀ k, k < 14 →
      (Zbefore.length ≤ X.length + k * block.length ∧
        X.length + k * block.length + 15 ≤ Zbefore.length + Z.length) ∨
      (X.length + k * block.length < P₁.length + K₁ ∧
        P₁.length < X.length + k * block.length + 15) ∨
      (X.length + k * block.length < P₂.length + K₂ ∧
        P₂.length < X.length + k * block.length + 15)) :
    (List.replicate 11 block).flatten <:+: Z := by
  classical
  let F := (Finset.range 14).filter (fun k =>
    Zbefore.length ≤ X.length + k * block.length ∧
      X.length + k * block.length + 15 ≤ Zbefore.length + Z.length)
  let A := (Finset.range 14).filter (fun k =>
    X.length + k * block.length < P₁.length + K₁ ∧
      P₁.length < X.length + k * block.length + 15)
  let B := (Finset.range 14).filter (fun k =>
    X.length + k * block.length < P₂.length + K₂ ∧
      P₂.length < X.length + k * block.length + 15)
  have hA : A.card ≤ 1 := no_marker_product_constant_run_meets_at_most_one
    block H word X Y P₁ S₁ d₁ c 14 K₁ hblock hNonconstant hPower hRun₁
  have hB : B.card ≤ 1 := no_marker_product_constant_run_meets_at_most_one
    block H word X Y P₂ S₂ d₂ c 14 K₂ hblock hNonconstant hPower hRun₂
  have hSub : Finset.range 14 ⊆ (F ∪ A) ∪ B := by
    intro k hk
    rcases hCover k (Finset.mem_range.mp hk) with hF | hA | hB
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hk, hF⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hk, hA⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hB⟩)
  have hCard := Finset.card_le_card hSub
  have hfa := Finset.card_union_le F A
  have hfab := Finset.card_union_le (F ∪ A) B
  rw [Finset.card_range] at hCard
  have hTwelve : 12 ≤ F.card := by omega
  have hSpan : (List.replicate 11 block).flatten ++ List.replicate 15 c <:+: Z := by
    by_contra hNo
    have hCount := periodic_marker_count_le_of_forbidden_span block
      (List.replicate 15 c) H word X Y Zbefore Z Zafter hblock 14 11 hPower hZWord hNo
    have hCountF : F.card ≤ 11 := by simpa only [F, List.length_replicate] using hCount
    omega
  exact List.infix_append_left.trans hSpan

section

variable {m n Ns : ℕ} {C : FreeGroup (Fin m)}
    {lengths : Fin Ns → ℕ}
    {cores : Fin Ns → List (Fin m × Bool)} {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    {cost : Fin Ns → Bool → Bool → Bool → ℚ}
    {interacts : Fin Ns → Fin Ns → Prop}
    {allowedLeft allowedRight : Fin Ns → Bool → Prop}
    {minimum : Fin Ns → Bool → Bool × Bool}
    {corners : Fin Ns → Bool → Finset (Fin Ns)} {choice : ℕ → Bool}
    (hRun : RankWinnerRunHypotheses m n 2 Ns C lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)

include hRun in
private theorem no_marker_product_three_periods_cannot_follow_processed_owner_in_common_prefix
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (A a : FreeGroup (Fin m)) (hCanonical : A ∈ canonicalWords n 2)
    (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (c : Fin m × Bool) (hMarker : List.replicate 15 c <:+: a.toWord)
    (common tailC tailA : List (Fin m × Bool))
    (hCommonC : C.toWord = common ++ tailC)
    (hCommonA : A.toWord = common ++ tailA)
    (i : Fin Ns) (hProcessed : choice i.val = true)
    (P S : List (Fin m × Bool))
    (hPower : C.toWord = P ++ (List.replicate 3 a.toWord).flatten ++ S)
    (hBefore : (familyOcc ∅ i).1.length ≤ P.length)
    (hEnd : P.length + 3 * a.toWord.length ≤ common.length) : False := by
  have hPeriodAvoids (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n 2) (J : ℕ) :=
    rank_two_power_avoids_period_containing_constant_fifteen (by omega : 0 < n)
      a b hb c hMarker J
  have hPowerPrefix : P ++ (List.replicate 3 a.toWord).flatten <+: C.toWord :=
    ⟨S, hPower.symm⟩
  have hCommonPrefix : common <+: C.toWord := ⟨tailC, hCommonC.symm⟩
  obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hPowerPrefix hCommonPrefix
    (by simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using hEnd)
  have hOtherPower : A.toWord = P ++ (List.replicate 3 a.toWord).flatten ++
      (rest ++ tailA) := by
    rw [hCommonA, ← hRest]
    simp only [List.append_assoc]
  have hFalse := rank_two_winner_choice_false_before_common_three_periods_without_current_marker
    (hRun := hRun) hm hn hbound hprev hCanonical a ha hcan hnot hNoMarker hPeriodAvoids
      P S (rest ++ tailA) hPower hOtherPower i hBefore
  cases hProcessed.symm.trans hFalse

include hRun in
private theorem no_marker_product_actual_source_gap_power_le_ten
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) - 123) C)
    (A B a : FreeGroup (Fin m))
    (hCanonicalA : A ∈ canonicalWords n 2) (hCanonicalB : B ∈ canonicalWords n 2)
    (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (H : List (Fin m × Bool)) (c d₁ d₂ e₁ e₂ : Fin m × Bool)
    (hblock : a.toWord = List.replicate 15 c ++ H)
    (commonLeft z commonRight tailA headB : List (Fin m × Bool))
    (D₁ D₂ E₁ E₂ : ℕ)
    (hPrepared : C.toWord = commonLeft ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++
      z ++ List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ commonRight)
    (hCommonA : A.toWord = commonLeft ++ tailA)
    (hCommonB : B.toWord = headB ++ commonRight)
    (hZFree : ¬List.replicate 15 c <:+: z)
    (i j : Fin Ns) (hi : choice i.val = true) (hj : choice j.val = true)
    (N : ℕ) (L R : List (Fin m × Bool))
    (hPower : C.toWord = L ++ (List.replicate N a.toWord).flatten ++ R)
    (hStart : (familyOcc ∅ i).1.length ≤ L.length ∨ commonLeft.length ≤ L.length)
    (hEnd : L.length + N * a.toWord.length ≤
      (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length ∨
      L.length + N * a.toWord.length ≤
        commonLeft.length + D₁ + D₂ + z.length + E₁ + E₂) : N ≤ 10 := by
  have hCore : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hNotOne : a ^ n ∉ (⋃ k ≤ 1, relators n k) := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    obtain ⟨hk1, hRel⟩ := Set.mem_iUnion.mp hk
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨by omega, hRel⟩⟩)
  have hNonconstant := primitive_word_not_constant_of_pow_absent n 1 le_rfl a ha hNotOne
  have hPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hMarker : List.replicate 15 c <:+: a.toWord := by
    rw [hblock]; exact List.infix_append_left
  let rotated := FreeGroup.mk (a.toWord.rotate 15)
  have hRotation : a.toWord.rotate 15 = H ++ List.replicate 15 c := by
    rw [hblock]
    simpa only [List.length_replicate] using
      List.rotate_append_length_eq (List.replicate 15 c) H
  have hRotWord : rotated.toWord = H ++ List.replicate 15 c := by
    rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate a.toWord hcan.cyclicallyReduced
        15).isReduced.reduce_eq,
      hRotation]
  have hRotLength : rotated.toWord.length = a.toWord.length := by
    rw [hRotWord, hblock]
    simp only [List.length_append, List.length_replicate, Nat.add_comm]
  have hRotPrimitive : IsPrimitive rotated := ha.rotate 15
  have hRotCanonical : IsCyclicallyCanonical n 1 rotated :=
    hcan.rotate_of_core m n hm hn hbound 1 hCore 15
  have hRotNot : rotated ^ n ∉ (⋃ k ≤ 2, relators n k) :=
    rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound 2 (by omega)
      hCore a hcan.cyclicallyReduced hnot 15
  have hRotNoMarker (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n 2) :
      ¬IsCyclicPowerSubword b rotated :=
    fun h => hNoMarker b hb (h.of_rotate_ambient hcan.cyclicallyReduced 15)
  have hRotMarker : List.replicate 15 c <:+: rotated.toWord := by
    rw [hRotWord]; exact List.infix_append_right
  have hRotAvoids (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n 2) (J : ℕ) :=
    rank_two_power_avoids_period_containing_constant_fifteen (by omega : 0 < n)
      rotated b hb c hRotMarker J
  apply no_marker_product_source_gap_power_le_ten a.toWord H C.toWord L R commonLeft z commonRight
    c d₁ d₂ e₁ e₂ N D₁ D₂ E₁ E₂
    (min (familyOcc ∅ i).1.length L.length)
    (max ((familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length)
      (L.length + N * a.toWord.length))
    hblock (hNonconstant c) hPower hPrepared hZFree (Nat.min_le_right _ _) (Nat.le_max_right _ _)
  · intro P S hWord hBefore hInside
    by_cases hOwnerBefore : (familyOcc ∅ i).1.length ≤ L.length
    · rw [Nat.min_eq_left hOwnerBefore] at hBefore
      exact no_marker_product_three_periods_cannot_follow_processed_owner_in_common_prefix
        (hRun := hRun) hm hn hbound hprev A a hCanonicalA ha hcan hnot hNoMarker c hMarker
        commonLeft (List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++ z ++
          List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ commonRight) tailA
        (by simpa only [List.append_assoc] using hPrepared) hCommonA i hi P S hWord hBefore hInside
    have hSourceStart := hStart.resolve_left hOwnerBefore
    rw [Nat.min_eq_right (by omega : L.length ≤ (familyOcc ∅ i).1.length)] at hBefore
    omega
  · intro P S hWord hInside hBefore
    by_cases hOwnerAfter : L.length + N * a.toWord.length ≤
        (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length
    swap
    · have hSourceEnd := hEnd.resolve_left hOwnerAfter
      rw [Nat.max_eq_right (by omega : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length ≤
        L.length + N * a.toWord.length)] at hBefore
      omega
    rw [Nat.max_eq_left hOwnerAfter] at hBefore
    have hRotPower : C.toWord = P ++ (List.replicate 3 rotated.toWord).flatten ++ S := by
      simpa only [hRotWord] using hWord
    have hSourceSuffix : (List.replicate 3 rotated.toWord).flatten ++ S <:+ C.toWord :=
      ⟨P, by simpa only [List.append_assoc] using hRotPower.symm⟩
    have hCommonSuffix : commonRight <:+ C.toWord :=
      ⟨commonLeft ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++ z ++
        List.replicate E₁ e₁ ++ List.replicate E₂ e₂,
        by simpa only [List.append_assoc] using hPrepared.symm⟩
    have hTotal := congrArg List.length hRotPower
    have hPreparedLength := congrArg List.length hPrepared
    simp only [List.length_append, List.length_replicate,
      PowerRemainder.length_flatten_replicate] at hTotal hPreparedLength
    obtain ⟨rest, hRest⟩ := List.suffix_of_suffix_length_le hSourceSuffix hCommonSuffix
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
    have hOtherPower : B.toWord = (headB ++ rest) ++
        (List.replicate 3 rotated.toWord).flatten ++ S := by
      rw [hCommonB, ← hRest]
      simp only [List.append_assoc]
    have hJWord := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp
      ((hRun.family.stage ∅).maximal j (by simp))).2.1
    rw [hRun.family.source] at hJWord
    have hJLength := congrArg List.length hJWord
    simp only [List.length_append] at hJLength
    have hFalse := rank_two_winner_choice_false_after_common_three_periods_without_current_marker
      (hRun := hRun) hm hn hbound hprev hSmall hCanonicalB rotated hRotPrimitive hRotCanonical
        hRotNot hRotNoMarker hRotAvoids S P (headB ++ rest) hRotPower hOtherPower j
        (by rw [hRotLength] at hTotal; omega)
    cases hj.symm.trans hFalse

include hRun in
private theorem no_marker_product_power_cannot_cross_two_processed_boundaries
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) C)
    (A B a : FreeGroup (Fin m))
    (hCanonicalA : A ∈ canonicalWords n 2) (hCanonicalB : B ∈ canonicalWords n 2)
    (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (H : List (Fin m × Bool)) (c d₁ d₂ e₁ e₂ : Fin m × Bool)
    (hblock : a.toWord = List.replicate 15 c ++ H)
    (commonLeft z commonRight tailA headB : List (Fin m × Bool))
    (D₁ D₂ E₁ E₂ : ℕ)
    (hPrepared : C.toWord = commonLeft ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++
      z ++ List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ commonRight)
    (hCommonA : A.toWord = commonLeft ++ tailA)
    (hCommonB : B.toWord = headB ++ commonRight)
    (hZFree : ¬List.replicate 15 c <:+: z)
    (T : Finset (Fin Ns)) (i j : Fin Ns) (hij : i < j)
    (hi : choice i.val = true) (hj : choice j.val = true)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hStart : (signedOcc T i).1.length ≤ P.length)
    (hEnd : P.length + 14 * a.toWord.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length) : False := by
  classical
  have hPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hNotOne : a ^ n ∉ (⋃ k ≤ 1, relators n k) := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    obtain ⟨hk1, hRel⟩ := Set.mem_iUnion.mp hk
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨by omega, hRel⟩⟩)
  have hNonconstant := primitive_word_not_constant_of_pow_absent n 1 le_rfl a ha hNotOne
  have hFree (k : Fin Ns) : ¬List.replicate 15 c <:+: (signedOcc T k).2.1 := by
    obtain ⟨J, hPeriod⟩ := (hRun.signed.side T k).fractional
    exact fun h => rank_two_power_avoids_constant_fifteen (by omega : 0 < n)
      (signedRoots T k) (hRun.signed.side T k).relator c J (h.trans hPeriod.isInfix)
  have hI := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  have hJ := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp
    (hRun.signed.side T j).maximal).2.1
  have hGapData : ∃ F G : List (Fin m × Bool),
      (words T).toWord = (signedOcc T i).1 ++ F ++ G ++
        (signedOcc T j).2.1 ++ (signedOcc T j).2.2 ∧
      F <:+: (signedOcc T i).2.1 ∧
      (G = [] ∨ (signedOcc T j).1 =
        (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G) := by
    by_cases hGap : ∃ G : List (Fin m × Bool), (signedOcc T j).1 =
        (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G
    · obtain ⟨G, hG⟩ := hGap
      exact ⟨(signedOcc T i).2.1, G,
        by simpa only [hG, List.append_assoc] using hJ,
        List.infix_refl _, Or.inr hG⟩
    have hStartOrder := hRun.signed.ordered T hij
    have hEndOrder := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side T
        i).maximal).end_lt_of_start_lt (words T)
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
      (hRun.signed.side T j).maximal hStartOrder
    have hOverlap : (signedOcc T j).1.length ≤
        (signedOcc T i).1.length + (signedOcc T i).2.1.length := by
      by_contra hNot
      have hIPrefix : (signedOcc T i).1 ++ (signedOcc T i).2.1 <+: (words T).toWord :=
        ⟨(signedOcc T i).2.2, hI.symm⟩
      have hJPrefix : (signedOcc T j).1 <+: (words T).toWord :=
        ⟨(signedOcc T j).2.1 ++ (signedOcc T j).2.2, by
          simpa only [List.append_assoc] using hJ.symm⟩
      obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le hIPrefix hJPrefix
        (by simp only [List.length_append]; omega)
      exact hGap ⟨G, hG.symm⟩
    obtain ⟨F, common, tail, hLeft, hBody, _hRightBody, _hRight⟩ :=
      exists_pieces_of_crossing_literal_intervals (words T).toWord
        (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
        (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
        hI hJ hStartOrder.le hEndOrder.le hOverlap
    exact ⟨F, [], by simpa only [hLeft, List.append_nil, List.append_assoc] using hJ,
      (show F <+: (signedOcc T i).2.1 from ⟨common, hBody.symm⟩).isInfix, Or.inl rfl⟩
  obtain ⟨F, G, hSpan, hF, hGap⟩ := hGapData
  have hNoElevenNil (hLong : (List.replicate 11 a.toWord).flatten <:+: ([] : List (Fin m × Bool)))
      : False := by
    have hLength := hLong.length_le
    simp only [PowerRemainder.length_flatten_replicate, List.length_nil] at hLength
    omega
  rcases hGap with hEmpty | hGap
  · subst G
    apply hNoElevenNil
    exact no_marker_product_eleven_periods_in_actual_crop a.toWord H (words T).toWord P S
      (signedOcc T i).1 F [] (signedOcc T j).2.1 (signedOcc T j).2.2
      c c c 0 0 hblock (hNonconstant c) hPower
      (by simpa only [List.replicate_zero, List.nil_append, List.append_nil] using hSpan)
      hStart (by
        have hLen := congrArg List.length hSpan
        have hJLen := congrArg List.length hJ
        simp only [List.length_append, List.length_nil] at hLen hJLen ⊢
        omega)
      (fun h => hFree i (h.trans hF)) (hFree j)
  have hSourceGapCases : ∃ G₀ : List (Fin m × Bool),
      (∀ G' : List (Fin m × Bool),
        (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ G' →
        ∃ P' Z S' : List (Fin m × Bool), G' = P' ++ Z ++ S' ∧
          (∃ letter : Fin m × Bool, P' = List.replicate P'.length letter) ∧
          Z <:+: G₀ ∧ (∃ letter : Fin m × Bool, S' = List.replicate S'.length letter)) ∧
      (G₀ = [] ∨ (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ G₀) := by
    by_cases hOriginal : ∃ G₀ : List (Fin m × Bool),
        (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ G₀
    · obtain ⟨G₀, hG₀⟩ := hOriginal
      refine ⟨G₀, ?_, Or.inr hG₀⟩
      intro G' hG'
      have hEqual : G' = G₀ := List.append_cancel_left (hG'.symm.trans hG₀)
      exact ⟨[], G', [], by simp, ⟨c, rfl⟩, by rw [hEqual], ⟨c, rfl⟩⟩
    exact ⟨[], fun G' hG' => False.elim (hOriginal ⟨G', hG'⟩), Or.inl rfl⟩
  obtain ⟨G₀, hSourceGaps, hSourceGap⟩ := hSourceGapCases
  obtain ⟨left, Z, right, hG, ⟨leftLetter, hLeft⟩, hZ, ⟨rightLetter, hRight⟩⟩ :=
    rank_two_cropped_middle_gap_of_no_processed_internal_label (hRun := hRun)
      (hm := hm) (hn := hn) (hbound := hbound) (hprev := hprev) (hSmall := hSmall)
      (T := T) (i := i) (j := j) (hij := hij) (hNoInterior := hNoInterior)
      (Q := G₀) (hSourceGaps := hSourceGaps) (G := G) (hGap := hGap)
  have hEleven : (List.replicate 11 a.toWord).flatten <:+: Z :=
    no_marker_product_eleven_periods_in_actual_crop a.toWord H (words T).toWord P S
      (signedOcc T i).1 F Z (signedOcc T j).2.1 (signedOcc T j).2.2
      c leftLetter rightLetter left.length right.length hblock (hNonconstant c) hPower
      (by
        have hDisplayed := hSpan
        rw [hG, hLeft, hRight] at hDisplayed
        simpa only [List.append_assoc] using hDisplayed)
      hStart (by
        have hLen := congrArg List.length hSpan
        have hJLen := congrArg List.length hJ
        have hGLen := congrArg List.length hG
        simp only [List.length_append] at hLen hJLen hGLen ⊢
        omega)
      (fun h => hFree i (h.trans hF)) (hFree j)
  have hSourceEleven := hEleven.trans hZ
  rcases hSourceGap with hEmpty | hSourceGap
  · exact hNoElevenNil (by simpa only [hEmpty] using hSourceEleven)
  obtain ⟨before, after, hCrop⟩ := hSourceEleven
  have hOriginalJ := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp
    (hRun.signed.side ∅ j).maximal).2.1
  have hOriginalWord : C.toWord =
      ((signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ before) ++
      (List.replicate 11 a.toWord).flatten ++
        (after ++ (signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2) := by
    simpa only [hRun.family.source, hSourceGap, ← hCrop, List.append_assoc] using hOriginalJ
  have hSourceI := ((hRun.signed.side ∅ i).unprocessed (by simp)).1
  have hSourceJ := ((hRun.signed.side ∅ j).unprocessed (by simp)).1
  have hSmallN : ¬HasLargeRankPower n 2 ((n : ℚ) - 123) C := by
    intro h
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    exact hSmall (h.mono_threshold (by linarith))
  have hBound := no_marker_product_actual_source_gap_power_le_ten (hRun := hRun)
    hm hn hbound hprev hSmallN A B a hCanonicalA hCanonicalB ha hcan hnot hNoMarker H
    c d₁ d₂ e₁ e₂ hblock commonLeft z commonRight tailA headB D₁ D₂ E₁ E₂
    hPrepared hCommonA hCommonB hZFree i j hi hj 11
    ((signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ before)
    (after ++ (signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2) hOriginalWord
    (Or.inl (by simp only [hSourceI, List.length_append]; omega))
    (Or.inl (by
      have hGapLength := congrArg List.length hSourceGap
      have hCropLength := congrArg List.length hCrop
      simp only [hSourceI, hSourceJ, List.length_append,
        PowerRemainder.length_flatten_replicate] at hGapLength hCropLength ⊢
      omega))
  omega

include hRun in
private theorem no_marker_product_power_before_first_processed_boundary
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) C)
    (A B a : FreeGroup (Fin m))
    (hCanonicalA : A ∈ canonicalWords n 2) (hCanonicalB : B ∈ canonicalWords n 2)
    (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (H : List (Fin m × Bool)) (c d₁ d₂ e₁ e₂ : Fin m × Bool)
    (hblock : a.toWord = List.replicate 15 c ++ H)
    (commonLeft z commonRight tailA headB : List (Fin m × Bool))
    (D₁ D₂ E₁ E₂ : ℕ)
    (hPrepared : C.toWord = commonLeft ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++
      z ++ List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ commonRight)
    (hCommonA : A.toWord = commonLeft ++ tailA)
    (hCommonB : B.toWord = headB ++ commonRight)
    (hZFree : ¬List.replicate 15 c <:+: z)
    (T : Finset (Fin Ns)) (i : Fin Ns) (hi : choice i.val = true)
    (common cap tailC : List (Fin m × Bool)) (chosenLength : ℕ)
    (hCommonSource : C.toWord = common ++ tailC)
    (hCommonOutput : (words T).toWord = common ++ cap ++
      (signedOcc T i).2.1 ++ (signedOcc T i).2.2)
    (hCap : ∃ c d : Fin m × Bool, ∃ K L : ℕ, cap = List.replicate K c ++ List.replicate L d)
    (hSourceBound : common.length ≤ (familyOcc ∅ i).1.length)
    (hChosenBound : common.length ≤ chosenLength)
    (X Y : List (Fin m × Bool))
    (hPower : (words T).toWord = X ++ (List.replicate 14 a.toWord).flatten ++ Y)
    (hOuter : commonLeft.length ≤ X.length ∨ chosenLength ≤ X.length)
    (hEnd : X.length + 14 * a.toWord.length ≤
      (signedOcc T i).1.length + (signedOcc T i).2.1.length) : False := by
  classical
  have hPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hNotOne : a ^ n ∉ (⋃ k ≤ 1, relators n k) := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    obtain ⟨hk1, hRel⟩ := Set.mem_iUnion.mp hk
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨by omega, hRel⟩⟩)
  have hNonconstant := primitive_word_not_constant_of_pow_absent n 1 le_rfl a ha hNotOne
  obtain ⟨J, hPeriod⟩ := (hRun.signed.side T i).fractional
  have hFree : ¬List.replicate 15 c <:+: (signedOcc T i).2.1 :=
    fun h => rank_two_power_avoids_constant_fifteen (by omega : 0 < n)
      (signedRoots T i) (hRun.signed.side T i).relator c J (h.trans hPeriod.isInfix)
  obtain ⟨letter₁, letter₂, K₁, K₂, hCap⟩ := hCap
  let cut := min X.length common.length
  let crop := common.drop cut
  let before := common.take cut
  have hCut : common = before ++ crop := (List.take_append_drop cut common).symm
  have hBeforeLength : before.length = cut := by
    have hCutLe : cut ≤ common.length := Nat.min_le_right _ _
    simp only [before, List.length_take, Nat.min_eq_left hCutLe]
  have hCropLength : before.length + crop.length = common.length := by
    have h := congrArg List.length hCut
    simpa only [List.length_append] using h.symm
  have hCapWord : (words T).toWord = common ++ List.replicate K₁ letter₁ ++
      List.replicate K₂ letter₂ ++ (signedOcc T i).2.1 ++ (signedOcc T i).2.2 := by
    rw [hCap] at hCommonOutput
    simpa only [List.append_assoc] using hCommonOutput
  have hSideWord := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  have hSideLength := congrArg List.length (hCapWord.symm.trans hSideWord)
  simp only [List.length_append, List.length_replicate] at hSideLength
  have hBlockLength : 15 ≤ a.toWord.length := by
    simp only [hblock, List.length_append, List.length_replicate]; omega
  have hEleven : (List.replicate 11 a.toWord).flatten <:+: crop := by
    apply no_marker_product_actual_crop_of_two_run_cover a.toWord H (words T).toWord X Y
      before crop (List.replicate K₁ letter₁ ++ List.replicate K₂ letter₂ ++
        (signedOcc T i).2.1 ++ (signedOcc T i).2.2)
      common (List.replicate K₂ letter₂ ++ (signedOcc T i).2.1 ++ (signedOcc T i).2.2)
      (common ++ List.replicate K₁ letter₁) ((signedOcc T i).2.1 ++ (signedOcc T i).2.2)
      c letter₁ letter₂ K₁ K₂ hblock (hNonconstant c) hPower
      (by simpa only [hCut, List.append_assoc] using hCapWord)
      (by simpa only [List.append_assoc] using hCapWord)
      (by simpa only [List.append_assoc] using hCapWord)
    intro k hk
    by_cases hInside : X.length + k * a.toWord.length + 15 ≤ common.length
    · exact Or.inl ⟨by rw [hBeforeLength]; dsimp only [cut]; omega, by omega⟩
    by_cases hFirst : X.length + k * a.toWord.length < common.length + K₁ ∧
        common.length < X.length + k * a.toWord.length + 15
    · exact Or.inr (Or.inl hFirst)
    by_cases hSecond : X.length + k * a.toWord.length < common.length + K₁ + K₂ ∧
        common.length + K₁ < X.length + k * a.toWord.length + 15
    · exact Or.inr (Or.inr (by simpa only [List.length_append, List.length_replicate] using
        hSecond))
    have hStartBody : (signedOcc T i).1.length ≤ X.length + k * a.toWord.length := by omega
    have hSpacing := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ 14 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hSpacing
    have hMarkerWord : (words T).toWord = (X ++ (List.replicate k a.toWord).flatten) ++
        List.replicate 15 c ++ (H ++ (List.replicate (14 - k - 1) a.toWord).flatten ++ Y) := by
      rw [hPower]
      simpa only [List.replicate_zero, List.flatten_nil, List.nil_append,
        Nat.sub_zero, Nat.add_zero] using
        repeated_marker_cut a.toWord (List.replicate 15 c) H X Y hblock 14 k 0 (by omega)
    exact False.elim (hFree (isInfix_of_literal_interval_containment (words T).toWord
      (X ++ (List.replicate k a.toWord).flatten) (List.replicate 15 c)
      (H ++ (List.replicate (14 - k - 1) a.toWord).flatten ++ Y)
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2 hMarkerWord hSideWord
      (by simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using hStartBody)
      (by simp only [List.length_append, List.length_replicate,
          PowerRemainder.length_flatten_replicate]; omega)))
  have hCropPositive : 0 < crop.length := by
    have h := hEleven.length_le
    simp only [PowerRemainder.length_flatten_replicate] at h
    omega
  have hXCommon : X.length < common.length := by
    have hLength : crop.length = common.length - cut := by simp only [crop, List.length_drop]
    dsimp only [cut] at hLength
    omega
  have hBeforeX : before.length = X.length := by
    rw [hBeforeLength]
    exact Nat.min_eq_left (by omega)
  have hLeftSource : commonLeft.length ≤ X.length := hOuter.resolve_right (by omega)
  obtain ⟨left, right, hCrop⟩ := hEleven
  have hSourcePower : C.toWord = (before ++ left) ++ (List.replicate 11 a.toWord).flatten ++
      (right ++ tailC) := by
    rw [hCommonSource, hCut, ← hCrop]
    simp only [List.append_assoc]
  have hSmallN : ¬HasLargeRankPower n 2 ((n : ℚ) - 123) C := by
    intro h
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    exact hSmall (h.mono_threshold (by linarith))
  have hBound := no_marker_product_actual_source_gap_power_le_ten (hRun := hRun)
    hm hn hbound hprev hSmallN A B a hCanonicalA hCanonicalB ha hcan hnot hNoMarker H
    c d₁ d₂ e₁ e₂ hblock commonLeft z commonRight tailA headB D₁ D₂ E₁ E₂
    hPrepared hCommonA hCommonB hZFree i i hi hi 11 (before ++ left) (right ++ tailC) hSourcePower
    (Or.inr (by simp only [List.length_append, hBeforeX]; omega))
    (Or.inl (by
      have hCropSize := congrArg List.length hCrop
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hCropSize ⊢
      omega))
  omega

include hRun in
private theorem no_marker_product_power_after_last_processed_boundary
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) C)
    (A B a : FreeGroup (Fin m))
    (hCanonicalA : A ∈ canonicalWords n 2) (hCanonicalB : B ∈ canonicalWords n 2)
    (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (H : List (Fin m × Bool)) (c d₁ d₂ e₁ e₂ : Fin m × Bool)
    (hblock : a.toWord = List.replicate 15 c ++ H)
    (commonLeft z commonRight tailA headB : List (Fin m × Bool))
    (D₁ D₂ E₁ E₂ : ℕ)
    (hPrepared : C.toWord = commonLeft ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++
      z ++ List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ commonRight)
    (hCommonA : A.toWord = commonLeft ++ tailA)
    (hCommonB : B.toWord = headB ++ commonRight)
    (hZFree : ¬List.replicate 15 c <:+: z)
    (T : Finset (Fin Ns)) (i : Fin Ns) (hi : choice i.val = true)
    (common cap headC : List (Fin m × Bool)) (chosenLength : ℕ)
    (hCommonSource : C.toWord = headC ++ common)
    (hCommonOutput : (words T).toWord = (signedOcc T i).1 ++
      (signedOcc T i).2.1 ++ cap ++ common)
    (hCap : ∃ c d : Fin m × Bool, ∃ K L : ℕ, cap = List.replicate K c ++ List.replicate L d)
    (hSourceBound : common.length ≤ (familyOcc ∅ i).2.2.length)
    (hChosenBound : common.length ≤ chosenLength)
    (X Y : List (Fin m × Bool))
    (hPower : (words T).toWord = X ++ (List.replicate 14 a.toWord).flatten ++ Y)
    (hOuter : commonRight.length ≤ Y.length ∨ chosenLength ≤ Y.length)
    (hStart : (signedOcc T i).1.length ≤ X.length) : False  := by
  classical
  have hPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hNotOne : a ^ n ∉ (⋃ k ≤ 1, relators n k) := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    obtain ⟨hk1, hRel⟩ := Set.mem_iUnion.mp hk
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨by omega, hRel⟩⟩)
  have hNonconstant := primitive_word_not_constant_of_pow_absent n 1 le_rfl a ha hNotOne
  obtain ⟨J, hPeriod⟩ := (hRun.signed.side T i).fractional
  have hFree : ¬List.replicate 15 c <:+: (signedOcc T i).2.1 :=
    fun h => rank_two_power_avoids_constant_fifteen (by omega : 0 < n)
      (signedRoots T i) (hRun.signed.side T i).relator c J (h.trans hPeriod.isInfix)
  obtain ⟨letter₁, letter₂, K₁, K₂, hCap⟩ := hCap
  let cut := common.length - min Y.length common.length
  let crop := common.take cut
  let after := common.drop cut
  have hCut : common = crop ++ after := (List.take_append_drop cut common).symm
  have hCutBound : cut ≤ common.length := by dsimp only [cut]; omega
  have hCropLength : crop.length = cut := by
    simp only [crop, List.length_take, Nat.min_eq_left hCutBound]
  have hAfterLength : after.length = min Y.length common.length := by
    simp only [after, List.length_drop]
    dsimp only [cut]
    omega
  have hCommonLength : crop.length + after.length = common.length := by
    simpa only [List.length_append] using (congrArg List.length hCut).symm
  have hCapWord : (words T).toWord = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
      List.replicate K₁ letter₁ ++ List.replicate K₂ letter₂ ++ common := by
    rw [hCap] at hCommonOutput
    simpa only [List.append_assoc] using hCommonOutput
  have hSideWord := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  have hPowerLength := congrArg List.length (hCapWord.symm.trans hPower)
  simp only [List.length_append, List.length_replicate,
    PowerRemainder.length_flatten_replicate] at hPowerLength
  have hBlockLength : 15 ≤ a.toWord.length := by
    simp only [hblock, List.length_append, List.length_replicate]; omega
  have hEleven : (List.replicate 11 a.toWord).flatten <:+: crop := by
    apply no_marker_product_actual_crop_of_two_run_cover a.toWord H (words T).toWord X Y
      ((signedOcc T i).1 ++ (signedOcc T i).2.1 ++
        List.replicate K₁ letter₁ ++ List.replicate K₂ letter₂) crop after
      ((signedOcc T i).1 ++ (signedOcc T i).2.1)
        (List.replicate K₂ letter₂ ++ common)
      ((signedOcc T i).1 ++ (signedOcc T i).2.1 ++ List.replicate K₁ letter₁) common
      c letter₁ letter₂ K₁ K₂ hblock (hNonconstant c) hPower
      (by simpa only [hCut, List.append_assoc] using hCapWord)
      (by simpa only [List.append_assoc] using hCapWord)
      (by simpa only [List.append_assoc] using hCapWord)
    intro k hk
    simp only [List.length_append, List.length_replicate]
    have hSpacing := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ 14 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hSpacing
    have hMarkerEnd : X.length + k * a.toWord.length + 15 ≤
        (signedOcc T i).1.length + (signedOcc T i).2.1.length + K₁ + K₂ + crop.length := by
      have hAfterBound : after.length ≤ Y.length := by rw [hAfterLength]; exact Nat.min_le_left _ _
      omega
    by_cases hInside : (signedOcc T i).1.length + (signedOcc T i).2.1.length + K₁ + K₂ ≤
        X.length + k * a.toWord.length
    · exact Or.inl ⟨hInside, hMarkerEnd⟩
    by_cases hFirst : X.length + k * a.toWord.length <
          (signedOcc T i).1.length + (signedOcc T i).2.1.length + K₁ ∧
        (signedOcc T i).1.length + (signedOcc T i).2.1.length <
          X.length + k * a.toWord.length + 15
    · exact Or.inr (Or.inl hFirst)
    by_cases hSecond : X.length + k * a.toWord.length <
          (signedOcc T i).1.length + (signedOcc T i).2.1.length + K₁ + K₂ ∧
        (signedOcc T i).1.length + (signedOcc T i).2.1.length + K₁ <
          X.length + k * a.toWord.length + 15
    · exact Or.inr (Or.inr hSecond)
    have hEndBody : X.length + k * a.toWord.length + 15 ≤
        (signedOcc T i).1.length + (signedOcc T i).2.1.length := by omega
    have hMarkerWord : (words T).toWord = (X ++ (List.replicate k a.toWord).flatten) ++
        List.replicate 15 c ++ (H ++ (List.replicate (14 - k - 1) a.toWord).flatten ++ Y) := by
      rw [hPower]
      simpa only [List.replicate_zero, List.flatten_nil, List.nil_append,
        Nat.sub_zero, Nat.add_zero] using
        repeated_marker_cut a.toWord (List.replicate 15 c) H X Y hblock 14 k 0 (by omega)
    exact False.elim (hFree (isInfix_of_literal_interval_containment (words T).toWord
      (X ++ (List.replicate k a.toWord).flatten) (List.replicate 15 c)
      (H ++ (List.replicate (14 - k - 1) a.toWord).flatten ++ Y)
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2 hMarkerWord hSideWord
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
      (by simpa only [List.length_append, List.length_replicate,
          PowerRemainder.length_flatten_replicate] using hEndBody)))
  have hCropPositive : 0 < crop.length := by
    have h := hEleven.length_le
    simp only [PowerRemainder.length_flatten_replicate] at h
    omega
  have hYCommon : Y.length < common.length := by
    dsimp only [cut] at hCropLength
    omega
  have hAfterY : after.length = Y.length := by
    rw [hAfterLength]
    exact Nat.min_eq_left (by omega)
  have hRightSource : commonRight.length ≤ Y.length := hOuter.resolve_right (by omega)
  obtain ⟨left, right, hCrop⟩ := hEleven
  have hSourcePower : C.toWord = (headC ++ left) ++ (List.replicate 11 a.toWord).flatten ++
      (right ++ after) := by
    rw [hCommonSource, hCut, ← hCrop]
    simp only [List.append_assoc]
  have hOriginalWord : C.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++
      (familyOcc ∅ i).2.2 := by
    simpa only [hRun.family.source] using
      ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp
        ((hRun.family.stage ∅).maximal i (by simp))).2.1
  have hOriginalLength := congrArg List.length (hOriginalWord.symm.trans hCommonSource)
  have hSourceLength := congrArg List.length (hSourcePower.symm.trans hPrepared)
  simp only [List.length_append, List.length_replicate,
    PowerRemainder.length_flatten_replicate] at hOriginalLength hSourceLength
  have hSmallN : ¬HasLargeRankPower n 2 ((n : ℚ) - 123) C := by
    intro h
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    exact hSmall (h.mono_threshold (by linarith))
  have hBound := no_marker_product_actual_source_gap_power_le_ten (hRun := hRun)
    hm hn hbound hprev hSmallN A B a hCanonicalA hCanonicalB ha hcan hnot hNoMarker H
    c d₁ d₂ e₁ e₂ hblock commonLeft z commonRight tailA headB D₁ D₂ E₁ E₂
    hPrepared hCommonA hCommonB hZFree i i hi hi 11 (headC ++ left) (right ++ after) hSourcePower
    (Or.inl (by simp only [List.length_append]; omega))
    (Or.inr (by simp only [List.length_append]; omega))
  omega

end

section

variable
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n 2) (hB : B ∈ canonicalWords n 2)
    (hprepared : RankPreparedProductHypotheses m n 2 ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hframe : RankAffectedProductFrameHypotheses (triangles := triangles)
      m n 2 A B p₀ q₀ X C L R W p q M₁ M₂ M₃)
    (D₀ z E₀ : List (Fin m × Bool)) (hQ : RankTwoMiddleShapeHypotheses m n Q D₀ z E₀)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (H : List (Fin m × Bool)) (c : Fin m × Bool)
    (hblock : a.toWord = List.replicate 15 c ++ H)
    (hPower : (List.replicate 14 a.toWord).flatten <:+: M₃.toWord)

include hm hn hbound hprev A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hframe D₀ z E₀
    hQ a ha hcan hnot hNoMarker H c hblock hPower in
theorem rank_two_product_power_impossible_of_literal_earlier_marker : False := by
  classical
  have hCore : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  obtain ⟨d₁, d₂, D₁, D₂, hD⟩ := hQ.left
  obtain ⟨e₁, e₂, E₁, E₂, hE⟩ := hQ.right
  have hPrepared : C.toWord = L.toWord ++ List.replicate D₁ d₁ ++ List.replicate D₂ d₂ ++
      z ++ List.replicate E₁ e₁ ++ List.replicate E₂ e₂ ++ R.toWord := by
    rw [hprepared.word, hQ.word, hD, hE]
    simp only [List.append_assoc]
  have hZFree : ¬List.replicate 15 c <:+: z := by
    rcases hQ.periodic with hEmpty | ⟨b, J, hb, hPeriod⟩
    · intro h
      have hLen := h.length_le
      simp only [hEmpty, List.length_replicate, List.length_nil] at hLen
      omega
    · exact fun h => rank_two_power_avoids_constant_fifteen (by omega : 0 < n) b hb c J
        (h.trans hPeriod.isInfix)
  have hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) C := by
    simpa only [add_assoc, show (46 : ℚ) + 46 = 92 from
      (Nat.cast_add (R := ℚ) 46 46).symm] using hprepared.bounded
  obtain ⟨Ns, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, hRun, hOutput, hRegion⟩ :=
      hframe.affected.run
  let mask := Finset.univ.filter (fun k : Fin Ns => choice k.val = true)
  have hSourceWide : ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 92) (words ∅) := by
    rw [hRun.family.source]
    exact hSmall
  have hSourceCost (k : Fin Ns) : cost k false false false ≤ (n : ℚ) / 2 + 92 := by
    have hLength := (hRun.signed.side ∅ k).length_le_of_no_large_rank_power
      (by omega) (by omega) ((n : ℚ) / 2 + 92) hSourceWide
    have hRow : ((signedOcc ∅ k).2.1.length : ℚ) / (lengths k : ℚ) = cost k false false false := by
      simpa using rank_certification_measure_of_choice hRun.tables (fun _ => false) k
    rw [← hRow]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos k))).mpr hLength
  have hUpper (T : Finset (Fin Ns)) (k : Fin Ns) (hk : k ∉ T) :
      (familyOcc T k).2.1.length ≤ (n - 46) * (familyRoots T k).toWord.length :=
    (hRun.family.stage T).upper_le_n_sub_fortysix
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
  have hHalf : (234 : ℚ) ≤ (n : ℚ) / 2 := by
    apply (le_div_iff₀ zero_lt_two).mpr
    have hN : 234 * 2 ≤ n := (Nat.le_add_right 468 23).trans hbound
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hN
  have hBudget : ((n : ℚ) / 2 + 92 + 62) + 78 ≤ (n : ℚ) - 2 := by
    apply (le_sub_iff_add_le).mpr
    calc
      _ = (n : ℚ) / 2 + 234 := by
        simp only [add_assoc, show (92 : ℚ) + (62 + (78 + 2)) = 234 from by
          simpa only [Nat.cast_add, Nat.cast_ofNat] using
            congrArg (fun k : ℕ => (k : ℚ)) (show 92 + (62 + (78 + 2)) = 234 from rfl)]
      _ ≤ (n : ℚ) / 2 + (n : ℚ) / 2 := add_le_add le_rfl hHalf
      _ = _ := add_halves _
  have hProcessedLong (T : Finset (Fin Ns)) (k : Fin Ns) (hk : k ∈ T) :
      78 * lengths k ≤ (signedOcc T k).2.1.length := by
    have h := rank_two_processed_sides_eligible_of_prepared_baseline hRun.signed hRun.tables
      hm hn hbound hCore hUpper ((n : ℚ) / 2 + 92) 62 78 hBudget hSourceCost
      (fun i l q => ((hRun.tables.diameter i false l q false false).1).le) T k hk
    exact_mod_cast h
  have hPowerSaved := hPower
  obtain ⟨pre, post, hObserved⟩ := hPower
  let outsideLeft := p.toWord ++ pre
  let outsideRight := post ++ q.toWord
  let power := (List.replicate 14 a.toWord).flatten
  have hWord : (words mask).toWord = outsideLeft ++ power ++ outsideRight := by
    rw [← hOutput]
    simpa only [outsideLeft, outsideRight, power, ← hObserved, List.append_assoc] using hframe.word
  have hPowerLength : power.length = 14 * a.toWord.length := by
    simp only [power, PowerRemainder.length_flatten_replicate]
  have hMarks (k : Fin Ns) (hk : k ∈ mask) :
      IsMaximalRankOccurrence n 2 (words mask) (signedOcc mask k).1
        (signedOcc mask k).2.1 (signedOcc mask k).2.2 ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n 2 ∧
        (signedOcc mask k).2.1 <+: (List.replicate J b.toWord).flatten ∧
          78 * b.toWord.length ≤ (signedOcc mask k).2.1.length := by
    obtain ⟨J, hPeriod⟩ := (hRun.signed.side mask k).fractional
    exact ⟨(hRun.signed.side mask k).maximal, signedRoots mask k, J,
      (hRun.signed.side mask k).relator, hPeriod,
      by simpa only [(hRun.signed.side mask k).period_length] using hProcessedLong mask k hk⟩
  have hNoLongBody (u : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (J : ℕ)
      (hb : b ^ n ∈ relators n 2) (hPeriod : u <+: (List.replicate J b.toWord).flatten)
      (hLong : 16 * b.toWord.length ≤ u.length) (hSub : u <:+: power) : False := by
    have hPrefix : (List.replicate 16 b.toWord).flatten <+: u :=
      List.prefix_of_prefix_length_le (flatten_replicate_prefix b.toWord (Nat.le_max_left 16 J))
        (hPeriod.trans (flatten_replicate_prefix _ (Nat.le_max_right 16 J)))
        (by simpa only [PowerRemainder.length_flatten_replicate] using hLong)
    exact hNoMarker b hb (isCyclicPowerSubword_of_sixteen_current_periods
      hm hn hbound (by omega : 0 < 2) hCore a b ha hcan.cyclicallyReduced hnot hb 14
        (hPrefix.isInfix.trans hSub))
  have hSmallPower : ¬(∃ L' u R' : List (Fin m × Bool), L' ≠ [] ∧ R' ≠ [] ∧
      IsMaximalRankOccurrence n 2 (FreeGroup.mk power) L' u R' ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n 2 ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length) := by
    rintro ⟨L', u, R', _hL, _hR, hMax, b, J, hb, hPeriod, hLong⟩
    have hReduced : FreeGroup.IsReduced power := (hcan.cyclicallyReduced.flatten_replicate
        14).isReduced
    have hPowerWord : (FreeGroup.mk power).toWord = power := by
      rw [FreeGroup.toWord_mk, hReduced.reduce_eq]
    have hMaxWord := ((isMaximalRankOccurrence_iff n 2 _ _ _ _).mp hMax).2.1
    apply hNoLongBody u b J hb hPeriod
      ((Nat.mul_le_mul_right b.toWord.length (by omega : 16 ≤ 78)).trans hLong)
    exact ⟨L', R', by simpa only [hPowerWord] using hMaxWord.symm⟩
  have hFree (k : Fin Ns) : ¬List.replicate 15 c <:+: (signedOcc mask k).2.1 := by
    obtain ⟨J, hPeriod⟩ := (hRun.signed.side mask k).fractional
    exact fun h => rank_two_power_avoids_constant_fifteen (by omega : 0 < n)
      (signedRoots mask k) (hRun.signed.side mask k).relator c J (h.trans hPeriod.isInfix)
  have hMarkerPower : List.replicate 15 c <:+: power := by
    have hAPower : a.toWord <+: power := by
      simpa only [power, List.replicate_one, List.flatten_singleton] using
        flatten_replicate_prefix a.toWord (by omega : 1 ≤ 14)
    exact (show List.replicate 15 c <+: a.toWord from ⟨H, hblock.symm⟩).isInfix.trans
        hAPower.isInfix
  rcases hRegion with ⟨hEmpty, hp, hq⟩ |
      ⟨first, last, PF, QF, PG, QG, hFirst, hLast, hMaskBounds, hChosenFirst, hChosenLast,
        _hPrefixPersistent, _hSuffixPersistent, _hpL, _hpPF, hpCases, _hqR, _hqQG, hqCases⟩
  · have hWC : W = C := hOutput.trans (by rw [hEmpty, hRun.family.source])
    have hQWord : M₃.toWord = Q.toWord := by
      apply List.append_cancel_left (as := L.toWord)
      apply List.append_cancel_right (bs := R.toWord)
      have hFrameWord := hframe.word
      rw [hWC, hp, hq] at hFrameWord
      exact hFrameWord.symm.trans hprepared.word
    have hBound := hQ.power_exponent_lt_six hm hn hbound hCore a ha hcan hnot 14
      (by simpa only [hQWord] using hPowerSaved)
    omega
  · have hSelection := rank_prepared_factor_held_boundary_alternative hm hn hbound hCore
      (words mask) outsideLeft power outsideRight hWord mask (signedOcc mask)
      (fun _ _ h => hRun.signed.ordered mask h) hMarks hSmallPower
    rcases hSelection with hContained | hEmpty | hOnlyLeft | hOnlyRight | hBoth
    · obtain ⟨i, _hi, hBody⟩ := hContained
      exact hFree i (hMarkerPower.trans hBody)
    · have hFirstMask : first ∈ mask := hFirst
      rw [hEmpty] at hFirstMask
      exact (Finset.notMem_empty first) hFirstMask
    · obtain ⟨i, hi, hStart, _hEnd, hAll⟩ := hOnlyLeft
      have hILast : i = last := le_antisymm (hMaskBounds i hi).2 (hAll last hLast)
      subst i
      obtain ⟨common, cap, headC, hCommonC, hCommonOutput, hCap, hSourceBound, hChosenBound⟩ :=
        rank_two_last_processed_suffix_before_chosen_cap (hRun := hRun)
          hm hn hbound hprev mask last hLast (fun k hk => (hMaskBounds k hk).2)
          PG QG hChosenLast
      exact no_marker_product_power_after_last_processed_boundary (hRun := hRun)
        hm hn hbound hprev hSmall A B a hA hB ha hcan hnot hNoMarker H c d₁ d₂ e₁ e₂ hblock
        L.toWord z R.toWord (U.toWord ++ X.toWord) (X⁻¹.toWord ++ V.toWord) D₁ D₂ E₁ E₂
        hPrepared (by simpa only [List.append_assoc] using hprepared.left)
        (by simpa only [List.append_assoc] using hprepared.right) hZFree mask last
        (Finset.mem_filter.mp hLast).2 common cap headC QG.toWord.length hCommonC hCommonOutput
        hCap hSourceBound hChosenBound outsideLeft outsideRight hWord
        (by
          rcases hqCases with hq | hq
          · left; simp only [outsideRight, hq, List.length_append]; omega
          · right; simp only [outsideRight, hq, List.length_append]; omega)
        hStart
    · obtain ⟨i, hi, _hStart, hEnd, hAll⟩ := hOnlyRight
      have hIFirst : i = first := le_antisymm (hAll first hFirst) (hMaskBounds i hi).1
      subst i
      obtain ⟨common, cap, tailC, hCommonC, hCommonOutput, hCap, hSourceBound, hChosenBound⟩ :=
        rank_two_first_processed_prefix_before_chosen_cap (hRun := hRun)
          hm hn hbound hprev mask first hFirst (fun k hk => (hMaskBounds k hk).1)
          PF QF hChosenFirst
      exact no_marker_product_power_before_first_processed_boundary (hRun := hRun)
        hm hn hbound hprev hSmall A B a hA hB ha hcan hnot hNoMarker H c d₁ d₂ e₁ e₂ hblock
        L.toWord z R.toWord (U.toWord ++ X.toWord) (X⁻¹.toWord ++ V.toWord) D₁ D₂ E₁ E₂
        hPrepared (by simpa only [List.append_assoc] using hprepared.left)
        (by simpa only [List.append_assoc] using hprepared.right) hZFree mask first
        (Finset.mem_filter.mp hFirst).2 common cap tailC PF.toWord.length hCommonC hCommonOutput
        hCap hSourceBound hChosenBound outsideLeft outsideRight hWord
        (by
          rcases hpCases with hp | hp
          · left; simp only [outsideLeft, hp, List.length_append]; omega
          · right; simp only [outsideLeft, hp, List.length_append]; omega)
        (by simpa only [hPowerLength] using hEnd)
    · obtain ⟨i, j, hi, hj, hij, hStart, _hIEnd, _hJStart, hEnd, hOutside⟩ := hBoth
      exact no_marker_product_power_cannot_cross_two_processed_boundaries (hRun := hRun)
        hm hn hbound hprev hSmall A B a hA hB ha hcan hnot hNoMarker H c d₁ d₂ e₁ e₂ hblock
        L.toWord z R.toWord (U.toWord ++ X.toWord) (X⁻¹.toWord ++ V.toWord) D₁ D₂ E₁ E₂
        hPrepared (by simpa only [List.append_assoc] using hprepared.left)
        (by simpa only [List.append_assoc] using hprepared.right) hZFree mask i j hij
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        (by
          intro k hk
          by_cases hki : k = i
          · exact Or.inl hki.le
          by_cases hkj : k = j
          · exact Or.inr hkj.ge
          rcases hOutside k hk hki hkj with h | h
          · exact Or.inl h.le
          · exact Or.inr h.le)
        outsideLeft outsideRight hWord hStart (by simpa only [hPowerLength] using hEnd)

end

/-- The actual exceptional product bound when the tested primitive period
contains no current cyclic relator marker. The earlier nesting marker is
kept at a literal cyclic cut, leaving fourteen whole periods in the SAME
observed word. -/
theorem rank_two_product_power_bound_without_current_cyclic_marker
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hnormal : RankNormalizationHypotheses m n 2)
    (A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n 2) (hB : B ∈ canonicalWords n 2)
    (hprepared : RankPreparedProductHypotheses m n 2 ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hframe : RankAffectedProductFrameHypotheses (triangles := triangles)
      m n 2 A B p₀ q₀ X C L R W p q M₁ M₂ M₃)
    (hselected : ∃ e₁ e₂ e₃ : FreeGroup (Fin m), triangles 1 A B = (p₀, q₀, X, e₁, e₂, e₃))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (N : ℕ) (hN : 15 ≤ N)
    (hPower : (List.replicate N a.toWord).flatten <:+: M₃.toWord) : N < 15 := by
  classical
  have hCore : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  obtain ⟨D₀, z, E₀, hQ⟩ := hprepared.rank_two_middle_of_selected
    (by omega : 0 < m) hn (hprev 1 le_rfl)
    (hnormal.nested (by omega) hA) (hnormal.nested (by omega) hB) hselected
  obtain ⟨b, _hPrimitiveB, _hCyclicB, hRel, hMarker⟩ :=
    exists_low_rank_relator_cyclicPowerSubword m n hm hn hbound
      (hCore 1 le_rfl) a ha hcan hnot
  have hRelOne : b ^ n ∈ relators n 1 := hRel.resolve_right
    (fun hb => hNoMarker b hb hMarker)
  obtain ⟨b', hLength, hEqual⟩ := (mem_relators_one_iff n (b ^ n)).mp hRelOne
  have hBB' : b = b' := pow_left_injective (by omega : n ≠ 0) hEqual
  have hBLength : b.toWord.length = 1 := by rw [hBB']; exact hLength
  obtain ⟨c, hBWord⟩ := List.length_eq_one_iff.mp hBLength
  obtain ⟨phase, hCyclicMarker⟩ := (isCyclicPowerSubword_iff b a).mp hMarker
  rw [hBWord, List.flatten_replicate_singleton] at hCyclicMarker
  obtain ⟨markerBefore, suffix, hMarkerCut⟩ := hCyclicMarker
  let block := List.replicate 15 c ++ suffix ++ markerBefore
  have hBlockRotated : List.IsRotated block a.toWord := by
    have hRot : List.IsRotated block (a.toWord.rotate phase) := by
      rw [← hMarkerCut]
      simpa only [block, List.append_assoc] using
        (List.isRotated_append (l := markerBefore) (l' := List.replicate 15 c ++ suffix)).symm
    exact hRot.trans (show List.IsRotated (a.toWord.rotate phase) a.toWord from
      (show List.IsRotated a.toWord (a.toWord.rotate phase) from ⟨phase, rfl⟩).symm)
  obtain ⟨cut, hCutLength, hRotation⟩ := List.isRotated_iff_mod.mp hBlockRotated.symm
  let before := a.toWord.take cut
  let after := a.toWord.drop cut
  have hOriginalCut : a.toWord = before ++ after := (List.take_append_drop cut a.toWord).symm
  have hRotatedCut : block = after ++ before := by
    rw [← hRotation, List.rotate_eq_drop_append_take hCutLength]
  let rotated := FreeGroup.mk block
  have hCyclicBlock : FreeGroup.IsCyclicallyReduced block := by
    rw [← hRotation]
    exact cyclicallyReduced_rotate a.toWord hcan.cyclicallyReduced cut
  have hRotatedWord : rotated.toWord = block := by
    rw [FreeGroup.toWord_mk, hCyclicBlock.isReduced.reduce_eq]
  have hRotatedPrimitive : IsPrimitive rotated := by
    change IsPrimitive (FreeGroup.mk block)
    rw [← hRotation]
    exact ha.rotate cut
  have hRotatedCanonical : IsCyclicallyCanonical n 1 rotated := by
    change IsCyclicallyCanonical n 1 (FreeGroup.mk block)
    rw [← hRotation]
    exact hcan.rotate_of_core m n hm hn hbound 1 hCore cut
  have hRotatedNot : rotated ^ n ∉ (⋃ k ≤ 2, relators n k) := by
    change (FreeGroup.mk block) ^ n ∉ _
    rw [← hRotation]
    exact rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound 2 (by omega)
      hCore a hcan.cyclicallyReduced hnot cut
  have hRotatedNoMarker (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n 2) :
      ¬IsCyclicPowerSubword b rotated := by
    intro h
    change IsCyclicPowerSubword b (FreeGroup.mk block) at h
    rw [← hRotation] at h
    exact hNoMarker b hb (h.of_rotate_ambient hcan.cyclicallyReduced cut)
  have hPowerCut : (List.replicate N a.toWord).flatten =
      before ++ (List.replicate (N - 1) block).flatten ++ after := by
    have hFirst : (List.replicate N a.toWord).flatten =
        a.toWord ++ (List.replicate (N - 1) a.toWord).flatten := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [List.replicate_succ, List.flatten_cons]
    rw [hFirst, hOriginalCut, List.append_assoc, append_flatten_replicate_swap, ← hRotatedCut]
    simp only [List.append_assoc]
  have hFourteen : (List.replicate 14 rotated.toWord).flatten <:+:
      (List.replicate N a.toWord).flatten := by
    refine ⟨before, (List.replicate (N - 15) block).flatten ++ after, ?_⟩
    rw [hRotatedWord, hPowerCut, show N - 1 = 14 + (N - 15) by omega,
      List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  exact False.elim (rank_two_product_power_impossible_of_literal_earlier_marker
    hm hn hbound hprev A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB hprepared hframe
    D₀ z E₀ hQ rotated hRotatedPrimitive hRotatedCanonical hRotatedNot hRotatedNoMarker
    (suffix ++ markerBefore) c (by simp only [hRotatedWord, block, List.append_assoc])
    (hFourteen.trans hPower))

end BurnsideX.Proof
