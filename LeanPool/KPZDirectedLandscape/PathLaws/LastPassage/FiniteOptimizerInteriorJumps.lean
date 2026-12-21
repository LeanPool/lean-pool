/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteIndexGap

/-! # Finite optimizer interior jumps -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- A maximal tuple cannot admit a replacement of one jump with a strictly
smaller adjacent-row gap (DOV §2.1, equation E:lp-gaps). The gap is the
destination-row profile minus the departure-row profile, explicitly
`f j.succ - f j.castSucc`. -/
theorem optimizer_no_smaller_single_gap {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (t u : jumpSimplex k xy)
    (hmax : ∀ v : jumpSimplex k xy, pathLength f xy v ≤ pathLength f xy t)
    (j : Fin k) (hother : ∀ i : Fin k, i ≠ j → u.val i = t.val i) :
    ¬ gap f j (u.val j) < gap f j (t.val j) := by
  classical
  intro hlt
  -- All unchanged coordinates contribute equally to the gap sum.
  have hsum : gapSum f u < gapSum f t := by
    unfold gapSum
    apply Finset.sum_lt_sum
    · intro i hi
      by_cases hij : i = j
      · subst i
        exact le_of_lt hlt
      · rw [hother i hij]
    · exact ⟨j, Finset.mem_univ j, hlt⟩
  -- The endpoint-minus-gap identity turns this into a strict length gain.
  have hlength := hmax u
  rw [pathLength_eq_endpoints_sub_gapSum_aux f xy u,
    pathLength_eq_endpoints_sub_gapSum_aux f xy t] at hlength
  linarith

/-- A single jump can be replaced by any value between its neighbours while
remaining in the weak jump simplex of DOV §2.1, E:jump. -/
theorem jumpSimplex_update {k : ℕ} (xy : TimeInterval) (t : jumpSimplex k xy)
    (j : Fin k) (s : ℝ) (ha : xy.val.1 ≤ s) (hb : s ≤ xy.val.2)
    (hl : ∀ i : Fin k, i < j → t.val i ≤ s)
    (hr : ∀ i : Fin k, j < i → s ≤ t.val i) :
    Function.update t.val j s ∈ jumpSimplex k xy := by
  classical
  -- The updated value and every unchanged coordinate obey the endpoint bounds.
  rcases t.property with ⟨⟨hta, htb⟩, htmono⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    by_cases hij : i = j
    · subst i; simpa using ha
    · simpa [Function.update_of_ne hij] using hta i
  · intro i
    by_cases hij : i = j
    · subst i; simpa using hb
    · simpa [Function.update_of_ne hij] using htb i
  -- Ordering is unchanged except when one of the two indices is updated.
  · intro i l hil
    by_cases hi : i = j
    · subst i
      by_cases hlj : l = j
      · subst l; exact le_rfl
      · have hlt : j < l := lt_of_le_of_ne hil (Ne.symm hlj)
        simpa [Function.update_of_ne hlj] using hr l hlt
    · by_cases hl' : l = j
      · subst l
        have hlt : i < j := lt_of_le_of_ne hil hi
        simpa [Function.update_of_ne hi] using hl i hlt
      · simpa [Function.update_of_ne hi, Function.update_of_ne hl'] using htmono hil

/-- Local decreases of all adjacent-row gaps exclude endpoint jumps from every
maximal tuple (DOV §2.1, E:lp-gaps). The gap is `f j.succ - f j.castSucc`. -/
theorem optimizer_jumps_interior {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (hxy : xy.val.1 < xy.val.2)
    (hleft : ∀ j : Fin k, ∀ ε > 0, ∃ s, xy.val.1 < s ∧
      s < xy.val.1 + ε ∧ gap f j s < gap f j xy.val.1)
    (hright : ∀ j : Fin k, ∀ ε > 0, ∃ s, s < xy.val.2 ∧
      xy.val.2 - ε < s ∧ gap f j s < gap f j xy.val.2)
    (t : jumpSimplex k xy)
    (hmax : ∀ v : jumpSimplex k xy, pathLength f xy v ≤ pathLength f xy t) :
    ∀ j : Fin k, xy.val.1 < t.val j ∧ t.val j < xy.val.2 := by
  classical
  have hbounds := t.property.1
  have hmono := t.property.2
  -- If the left endpoint occurs, perturb its last occurrence.
  have hno_left : ∀ i : Fin k, t.val i ≠ xy.val.1 := by
    intro i hi
    let S : Finset (Fin k) := Finset.univ.filter (fun j => t.val j = xy.val.1)
    have hS : S.Nonempty := ⟨i, by simp [S, hi]⟩
    let j := S.max' hS
    have hj : t.val j = xy.val.1 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hafter : ∀ l : Fin k, j < l → xy.val.1 < t.val l := by
      intro l hjl
      have hle := hbounds.1 l
      have hne : t.val l ≠ xy.val.1 := by
        intro heq
        have hlS : l ∈ S := by simp [S, heq]
        have := S.le_max' l hlS
        exact (not_le_of_gt hjl) this
      exact lt_of_le_of_ne hle (Ne.symm hne)
    let B : Finset ℝ := insert xy.val.2 ((Finset.univ.filter (fun l : Fin k => j < l)).image t.val)
    have hB : B.Nonempty := ⟨xy.val.2, Finset.mem_insert_self _ _⟩
    let b := B.min' hB
    have hab : xy.val.1 < b := by
      have hz := B.min'_mem hB
      change xy.val.1 < B.min' hB
      rcases Finset.mem_insert.mp hz with hz | hz
      · simpa [hz] using hxy
      · obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp hz
        rw [← heq]
        exact hafter l (Finset.mem_filter.mp hl).2
    obtain ⟨s, has, hsb, hgap⟩ := hleft j (b - xy.val.1) (by linarith)
    have hsb' : s ≤ b := by linarith
    have hu : Function.update t.val j s ∈ jumpSimplex k xy := by
      apply jumpSimplex_update xy t j s (le_of_lt has)
      · exact hsb'.trans (Finset.min'_le B _ (Finset.mem_insert_self _ _))
      · intro l hlj
        exact (hmono (le_of_lt hlj)).trans (by rw [hj]; exact le_of_lt has)
      · intro l hjl
        apply hsb'.trans
        apply Finset.min'_le
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨l, by simp [hjl], rfl⟩
    let u : jumpSimplex k xy := ⟨Function.update t.val j s, hu⟩
    apply optimizer_no_smaller_single_gap f xy t u hmax j
      (by intro l hlj; exact Function.update_of_ne hlj _ _)
    simpa [u, hj] using hgap
  -- The right endpoint is handled symmetrically at its first occurrence.
  have hno_right : ∀ i : Fin k, t.val i ≠ xy.val.2 := by
    intro i hi
    let S : Finset (Fin k) := Finset.univ.filter (fun j => t.val j = xy.val.2)
    have hS : S.Nonempty := ⟨i, by simp [S, hi]⟩
    let j := S.min' hS
    have hj : t.val j = xy.val.2 := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hbefore : ∀ l : Fin k, l < j → t.val l < xy.val.2 := by
      intro l hlj
      have hle := hbounds.2 l
      have hne : t.val l ≠ xy.val.2 := by
        intro heq
        have hlS : l ∈ S := by simp [S, heq]
        have := S.min'_le l hlS
        exact (not_le_of_gt hlj) this
      exact lt_of_le_of_ne hle hne
    let B : Finset ℝ := insert xy.val.1 ((Finset.univ.filter (fun l : Fin k => l < j)).image t.val)
    have hB : B.Nonempty := ⟨xy.val.1, Finset.mem_insert_self _ _⟩
    let a := B.max' hB
    have hab : a < xy.val.2 := by
      have hz := B.max'_mem hB
      change B.max' hB < xy.val.2
      rcases Finset.mem_insert.mp hz with hz | hz
      · simpa [hz] using hxy
      · obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp hz
        rw [← heq]
        exact hbefore l (Finset.mem_filter.mp hl).2
    obtain ⟨s, hsb, has, hgap⟩ := hright j (xy.val.2 - a) (by linarith)
    have has' : a ≤ s := by linarith
    have hu : Function.update t.val j s ∈ jumpSimplex k xy := by
      refine jumpSimplex_update xy t j s ?_ (le_of_lt hsb) ?_ ?_
      · exact (Finset.le_max' B _ (Finset.mem_insert_self _ _)).trans has'
      · intro l hlj
        apply le_trans ?_ has'
        apply Finset.le_max'
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨l, by simp [hlj], rfl⟩
      · intro l hjl
        have hs : s ≤ t.val j := by rw [hj]; exact le_of_lt hsb
        exact hs.trans (hmono (le_of_lt hjl))
    let u : jumpSimplex k xy := ⟨Function.update t.val j s, hu⟩
    apply optimizer_no_smaller_single_gap f xy t u hmax j
      (by intro l hlj; exact Function.update_of_ne hlj _ _)
    simpa [u, hj] using hgap
  -- The endpoint bounds are strict; the statement is vacuous for no jumps.
  intro j
  exact ⟨lt_of_le_of_ne (hbounds.1 j) (Ne.symm (hno_left j)),
    lt_of_le_of_ne (hbounds.2 j) (hno_right j)⟩

end PathLaws.DL

end
