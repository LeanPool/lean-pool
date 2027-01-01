/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ErdosNesetril.Replay.RunCollect

/-! Relate ascending coefficient collection to checked coefficients, support, and order. -/

@[expose] public section

namespace EN.Certificate.RunCollect

private theorem replayMerge_eq_merge_of_length_le {A : Type*}
    (comparison : A → A → Bool) (fuel : ℕ) (left right : List A)
    (hbound : left.length + right.length ≤ fuel) :
    replayMerge comparison fuel left right = List.merge left right comparison := by
  induction fuel generalizing left right with
  | zero =>
    cases left <;> cases right <;> simp_all [replayMerge]
  | succ remaining ih =>
    cases left with
    | nil => simp [replayMerge]
    | cons a left =>
      cases right with
      | nil => simp [replayMerge]
      | cons b right =>
        rw [replayMerge, List.cons_merge_cons]
        split
        · congr 1
          apply ih
          simp only [List.length_cons] at hbound ⊢
          omega
        · congr 1
          apply ih
          simp only [List.length_cons] at hbound ⊢
          omega

private theorem replayTakeRuns_nil {A : Type*} (comparison : A → A → Bool) (depth : ℕ) :
    replayTakeRuns comparison depth [] = ([], []) := by
  cases depth <;> rfl

private theorem replayTakeRuns_spec {A : Type*} (comparison : A → A → Bool)
    (htrans : ∀ a b c, comparison a b = true → comparison b c = true → comparison a c = true)
    (htotal : ∀ a b, (comparison a b || comparison b a) = true)
    (depth : ℕ) (entries : List A) :
    let runs := replayTakeRuns comparison depth entries
    runs.1.length ≤ 2 ^ depth ∧
      (runs.2 ≠ [] → runs.1.length = 2 ^ depth) ∧
      runs.1.Pairwise (fun a b => comparison a b = true) := by
  induction depth generalizing entries with
  | zero =>
    cases entries <;> simp [replayTakeRuns]
  | succ depth ih =>
    cases entries with
    | nil => simp [replayTakeRuns]
    | cons head tail =>
      let left := replayTakeRuns comparison depth (head :: tail)
      let right := replayTakeRuns comparison depth left.2
      have hl := ih (head :: tail)
      have hr := ih left.2
      change left.1.length ≤ 2 ^ depth ∧
        (left.2 ≠ [] → left.1.length = 2 ^ depth) ∧
        left.1.Pairwise (fun a b => comparison a b = true) at hl
      change right.1.length ≤ 2 ^ depth ∧
        (right.2 ≠ [] → right.1.length = 2 ^ depth) ∧
        right.1.Pairwise (fun a b => comparison a b = true) at hr
      have hbound : left.1.length + right.1.length ≤ 2 ^ (depth + 1) := by
        rw [pow_succ, Nat.mul_two]
        exact Nat.add_le_add hl.1 hr.1
      change (replayMerge comparison (2 ^ (depth + 1)) left.1 right.1).length ≤
          2 ^ (depth + 1) ∧
        (right.2 ≠ [] →
          (replayMerge comparison (2 ^ (depth + 1)) left.1 right.1).length = 2 ^ (depth + 1)) ∧
        (replayMerge comparison (2 ^ (depth + 1)) left.1 right.1).Pairwise
          (fun a b => comparison a b = true)
      rw [replayMerge_eq_merge_of_length_le _ _ _ _ hbound, List.length_merge]
      refine ⟨hbound, ?_, List.pairwise_merge htrans htotal _ _ hl.2.2 hr.2.2⟩
      intro hright
      have hleft : left.2 ≠ [] := by
        intro hempty
        apply hright
        change (replayTakeRuns comparison depth left.2).2 = []
        rw [hempty, replayTakeRuns_nil]
      rw [hl.2.1 hleft, hr.2.1 hright, pow_succ, Nat.mul_two]

private theorem replayRunSort_pairwise_of_length_le {A : Type*} (comparison : A → A → Bool)
    (htrans : ∀ a b c, comparison a b = true → comparison b c = true → comparison a c = true)
    (htotal : ∀ a b, (comparison a b || comparison b a) = true)
    (depth : ℕ) (entries : List A) (hsize : entries.length ≤ 2 ^ depth) :
    (replayRunSort comparison depth entries).Pairwise (fun a b => comparison a b = true) := by
  let runs := replayTakeRuns comparison depth entries
  have h := replayTakeRuns_spec comparison htrans htotal depth entries
  change runs.1.length ≤ 2 ^ depth ∧
    (runs.2 ≠ [] → runs.1.length = 2 ^ depth) ∧
    runs.1.Pairwise (fun a b => comparison a b = true) at h
  have hlength : runs.1.length + runs.2.length = entries.length := by
    rw [← List.length_append]
    exact (replayTakeRuns_perm comparison depth entries).length_eq
  have hEmpty : runs.2 = [] := by
    by_contra hn
    have hcap := h.2.1 hn
    have hnpos : 0 < runs.2.length := List.length_pos_iff.mpr hn
    omega
  change (runs.1 ++ runs.2).Pairwise (fun a b => comparison a b = true)
  simpa only [hEmpty, List.append_nil] using h.2.2

private def insertReplayKey (out : List PatternKey) (key : PatternKey) : List PatternKey :=
  match out with
  | [] => [key]
  | head :: _ => if head = key then out else key :: out

private theorem combineHead_keys (out : ReplayTerms) (term : PatternKey × ℚ) :
    (combineHead out term).map Prod.fst = insertReplayKey (out.map Prod.fst) term.1 := by
  cases out with
  | nil => rfl
  | cons head tail =>
    by_cases he : head.1 = term.1 <;> simp [combineHead, insertReplayKey, he]

private theorem fold_combineHead_keys (out entries : ReplayTerms) :
    (entries.foldl combineHead out).map Prod.fst =
      (entries.map Prod.fst).foldl insertReplayKey (out.map Prod.fst) := by
  induction entries generalizing out with
  | nil => rfl
  | cons entry entries ih =>
    simp only [List.foldl_cons, List.map_cons, ih, combineHead_keys]

private theorem mem_insertReplayKey {out : List PatternKey} {key p : PatternKey}
    (h : p ∈ insertReplayKey out key) : p = key ∨ p ∈ out := by
  cases out with
  | nil => exact .inl (by simpa [insertReplayKey] using h)
  | cons head tail =>
    by_cases he : head = key
    · exact .inr (by simpa [insertReplayKey, he] using h)
    · simpa [insertReplayKey, he] using h

private theorem insertReplayKey_pairwise (rank : PatternKey → ℕ)
    (out : List PatternKey) (key : PatternKey)
    (hout : out.Pairwise (fun a b => rank b < rank a))
    (hbound : ∀ p ∈ out, rank p ≤ rank key)
    (hunique : ∀ p ∈ out, rank p = rank key → p = key) :
    (insertReplayKey out key).Pairwise (fun a b => rank b < rank a) := by
  cases out with
  | nil => simp [insertReplayKey]
  | cons head tail =>
    by_cases he : head = key
    · simpa [insertReplayKey, he] using hout
    · rw [insertReplayKey, ite_eq_right he]
      refine List.pairwise_cons.mpr ⟨?_, hout⟩
      intro p hp
      exact lt_of_le_of_ne (hbound p hp) (by
        intro hRank
        have hhead : rank head = rank key := by
          apply le_antisymm (hbound head (by simp))
          rw [← hRank]
          rcases List.mem_cons.mp hp with rfl | hp
          · exact le_rfl
          · exact (List.pairwise_cons.mp hout).1 p hp |>.le
        exact he (hunique head (by simp) hhead))

private theorem fold_insertReplayKey_pairwise (rank : PatternKey → ℕ)
    (out entries : List PatternKey)
    (hout : out.Pairwise (fun a b => rank b < rank a))
    (hentries : entries.Pairwise (fun a b => rank a ≤ rank b))
    (hbound : ∀ p ∈ out, ∀ q ∈ entries, rank p ≤ rank q)
    (hunique : ∀ p ∈ out ++ entries, ∀ q ∈ out ++ entries, rank p = rank q → p = q) :
    (entries.foldl insertReplayKey out).Pairwise (fun a b => rank b < rank a) := by
  induction entries generalizing out with
  | nil => exact hout
  | cons head tail ih =>
    rw [List.foldl_cons]
    refine ih (insertReplayKey out head) (insertReplayKey_pairwise rank out head hout ?_ ?_)
      hentries.tail ?_ ?_
    · exact fun p hp => hbound p hp head (by simp)
    · exact fun p hp hRank =>
        hunique p (List.mem_append.mpr (.inl hp)) head
          (List.mem_append.mpr (.inr (by simp))) hRank
    · intro p hp q hq
      rcases mem_insertReplayKey hp with rfl | hp
      · exact (List.pairwise_cons.mp hentries).1 q hq
      · exact hbound p hp q (List.mem_cons_of_mem _ hq)
    · have hsubset : ∀ p ∈ insertReplayKey out head ++ tail, p ∈ out ++ (head :: tail) := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · rcases mem_insertReplayKey hp with rfl | hp
          · exact List.mem_append.mpr (.inr (by simp))
          · exact List.mem_append.mpr (.inl hp)
        · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hp))
      exact fun p hp q hq hRank => hunique p (hsubset p hp) q (hsubset q hq) hRank

private theorem fold_combineHead_pairwise (rank : PatternKey → ℕ) (entries : ReplayTerms)
    (horder : entries.Pairwise (fun a b => rank a.1 ≤ rank b.1))
    (hunique : ∀ p ∈ entries.map Prod.fst, ∀ q ∈ entries.map Prod.fst, rank p = rank q → p = q) :
    ((entries.foldl combineHead []).map Prod.fst).Pairwise (fun a b => rank b < rank a) := by
  rw [fold_combineHead_keys]
  apply fold_insertReplayKey_pairwise rank [] (entries.map Prod.fst)
  · exact List.Pairwise.nil
  · rwa [List.pairwise_map]
  · simp
  · simpa using hunique

private theorem subset_of_coefficients (left right : ReplayTerms)
    (hl : (left.map Prod.fst).Nodup) (hr : (right.map Prod.fst).Nodup)
    (hkeys : left.map Prod.fst ⊆ right.map Prod.fst) (hcoeff : ReplayCoefficientsEq left right) :
    left ⊆ right := by
  intro entry hEntry
  obtain ⟨key, q⟩ := entry
  have hKey := hkeys (List.mem_map.mpr ⟨(key, q), hEntry, rfl⟩)
  obtain ⟨⟨key', q'⟩, hRight, he⟩ := List.mem_map.mp hKey
  change key' = key at he
  subst key'
  have hvalue : q = q' := (sparseCoefficient_some key q left hl hEntry).symm.trans
    ((hcoeff key).trans (sparseCoefficient_some key q' right hr hRight))
  rwa [hvalue]

private theorem rows_eq_of_pairwise (rank : PatternKey → ℕ) (left right : ReplayTerms)
    (hl : (left.map Prod.fst).Pairwise (fun a b => rank b < rank a))
    (hr : (right.map Prod.fst).Pairwise (fun a b => rank b < rank a))
    (hkeys : ReplaySameKeys left right) (hcoeff : ReplayCoefficientsEq left right) :
    left = right := by
  have hleft : (left.map Prod.fst).Nodup := hl.imp fun h he => (ne_of_gt h) (congrArg rank he)
  have hright : (right.map Prod.fst).Nodup := hr.imp fun h he => (ne_of_gt h) (congrArg rank he)
  have hperm : left.Perm right := (List.perm_ext_iff_of_nodup
    (List.Nodup.of_map Prod.fst hleft) (List.Nodup.of_map Prod.fst hright)).mpr fun p =>
      ⟨fun hp => subset_of_coefficients _ _ hleft hright (fun k h => (hkeys k).1 h) hcoeff hp,
       fun hp => subset_of_coefficients _ _ hright hleft (fun k h => (hkeys k).2 h)
         (fun k => (hcoeff k).symm) hp⟩
  rw [List.pairwise_map] at hl hr
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (lt_asymm h h').elim) hl hr hperm

/-- Exact output of ascending collection from coefficient checks and a strict key order. -/
theorem replayCollect_eq_of_sorted_rows (terms rows : ReplayTerms)
    (hcoeff : ReplayCoefficientsEq terms rows) (hkeys : ReplaySameKeys terms rows)
    (horder : (rows.map Prod.fst).Pairwise
      (fun a b => replayPatternOrderKey b < replayPatternOrderKey a)) :
    replayCollect (fun a b => replayPatternDescending b a) terms = rows := by
  let comparison (a b : PatternKey × ℚ) := replayPatternDescending b.1 a.1
  let depth := terms.length.log2 + 1
  let sorted := replayRunSort comparison depth terms
  have hcompare (a b : PatternKey × ℚ) :
      comparison a b = decide (replayPatternOrderKey a.1 ≤ replayPatternOrderKey b.1) := rfl
  have hsize : terms.length ≤ 2 ^ depth := Nat.lt_log2_self.le
  have htrans (a b c : PatternKey × ℚ) (hab : comparison a b = true)
      (hbc : comparison b c = true) : comparison a c = true := by
    simp only [hcompare, decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  have htotal (a b : PatternKey × ℚ) : (comparison a b || comparison b a) = true := by
    simp only [hcompare, Bool.or_eq_true, decide_eq_true_eq]
    exact Nat.le_total _ _
  have hsorted :
      sorted.Pairwise (fun a b => replayPatternOrderKey a.1 ≤ replayPatternOrderKey b.1) := by
    simpa only [hcompare, decide_eq_true_eq] using
      replayRunSort_pairwise_of_length_le comparison htrans htotal depth terms hsize
  have hnr : ((rows.map Prod.fst).map replayPatternOrderKey).Nodup :=
    List.Pairwise.map replayPatternOrderKey (fun _ _ h => ne_of_gt h) horder
  have hsubset : sorted.map Prod.fst ⊆ rows.map Prod.fst := by
    intro key hk
    exact (hkeys key).1 (((replayRunSort_perm comparison depth terms).map Prod.fst).mem_iff.mp hk)
  have hstrict :
      ((replayCollect (fun a b => replayPatternDescending b a) terms).map Prod.fst).Pairwise
      (fun a b => replayPatternOrderKey b < replayPatternOrderKey a) := by
    change ((sorted.foldl combineHead []).map Prod.fst).Pairwise
      (fun a b => replayPatternOrderKey b < replayPatternOrderKey a)
    exact fold_combineHead_pairwise replayPatternOrderKey sorted hsorted fun _ ha _ hb he =>
      List.inj_on_of_nodup_map hnr (hsubset ha) (hsubset hb) he
  exact rows_eq_of_pairwise replayPatternOrderKey _ _ hstrict horder
    (fun p => (mem_replayCollect_keys _ _ p).trans (hkeys p))
    (fun p => (coefficient_replayCollect _ _ p).trans (hcoeff p))

end EN.Certificate.RunCollect
