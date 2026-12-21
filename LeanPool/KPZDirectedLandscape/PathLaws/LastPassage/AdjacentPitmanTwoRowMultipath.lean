/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointPathFamilies
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AdjacentPitmanTwoRowLPP

/-! # Adjacent pitman two row multipath -/

@[expose] public section

open Set
open scoped BigOperators

namespace PathLaws.DL

/-- DOV E:j-conds: an admissible disjoint family has a nonempty allowed jump
interval for each path. -/
theorem twoRow_jumpInterval_nonempty_of_family {n : ℕ} (xy : Fin n → TimeInterval)
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (π : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy) :
    ∀ i, (Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i)).Nonempty := by
  -- Extract each path's unique jump and apply the product characterization.
  choose t ht using fun i => path_has_jump_times (π.val i)
  have hb := (twoRow_family_disjoint_iff xy π.val t ht hx hy).1 π.property
  intro i
  exact ⟨(t i).val 0, hb i⟩

/-- DOV L:n2-general: splitting at the allowed jump interval preserves each
    literal path length, with the two outer row increments separated. -/
theorem twoRow_pathLength_split (f : RowProfiles 1) (xy uv : TimeInterval)
    (t : jumpSimplex 1 xy) (s : jumpSimplex 1 uv)
    (ht : t.val 0 = s.val 0) :
    pathLength f xy t =
      (f 0 uv.val.1 - f 0 xy.val.1) + pathLength f uv s +
        (f 1 xy.val.2 - f 1 uv.val.2) := by
  -- Expand both one-jump lengths and cancel the common gap at the jump.
  rw [pathLength_eq_endpoints_sub_gapSum_aux, pathLength_eq_endpoints_sub_gapSum_aux]
  simp only [gapSum, Fin.sum_univ_one, gap, ht]
  change f 1 xy.val.2 - f 0 xy.val.1 - (f 1 (s.val 0) - f 0 (s.val 0)) =
    (f 0 uv.val.1 - f 0 xy.val.1) +
      (f 1 uv.val.2 - f 0 uv.val.1 - (f 1 (s.val 0) - f 0 (s.val 0))) +
      (f 1 xy.val.2 - f 1 uv.val.2)
  ring

/-- DOV L:n2-general and E:j-conds: the two outer increments adjacent to
    an overlap combine into the increment of the row sum; touching contributes zero. -/
theorem twoRow_adjacent_outer_increments (f : RowProfiles 1) (x y : ℝ) :
    (f 1 y - f 1 (min y x)) + (f 0 (max x y) - f 0 x) =
      if x < y then (f 1 y + f 0 y) - (f 1 x + f 0 x) else 0 := by
  -- In the strict overlap the minimum is x and the maximum is y.
  by_cases h : x < y
  · rw [ite_eq_left h, min_eq_right h.le, max_eq_right h.le]
    ring
  · -- Otherwise both outer increments vanish, including when the endpoints touch.
    have hyx : y ≤ x := le_of_not_gt h
    rw [ite_eq_right h, min_eq_left hyx, max_eq_left hyx]
    ring

/-- DOV L:n2-general and E:j-conds: attained gap maximizers on the allowed
    intervals can be assembled into a disjoint family. -/
theorem twoRow_exists_maximizing_family {n : ℕ} (f : RowProfiles 1)
    (xy : Fin n → TimeInterval)
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (π : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy) :
    ∃ (t : ∀ i, jumpSimplex 1 (xy i))
      (ρ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
      (∀ i, HasJumpTimes (ρ.val i) (t i)) ∧
      ∀ i, ∀ u ∈ Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i),
        f 0 u - f 1 u ≤ f 0 ((t i).val 0) - f 1 ((t i).val 0) := by
  -- Compactness attains a gap maximum on each nonempty allowed interval.
  have hne := twoRow_jumpInterval_nonempty_of_family xy hx hy π
  have hmax (i : Fin n) : ∃ s ∈ Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i),
      ∀ u ∈ Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i),
        f 0 u - f 1 u ≤ f 0 s - f 1 s := by
    obtain ⟨s, hs, hm⟩ := (isCompact_Icc : IsCompact
      (Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i))).exists_isMaxOn
      (hne i) ((f 0).continuous.sub (f 1).continuous).continuousOn
    exact ⟨s, hs, hm⟩
  choose s hs hm using hmax
  -- The accepted product encoder makes the independently chosen jumps disjoint.
  obtain ⟨t, ht, ρ, hρ, _⟩ := twoRow_existsUnique_family xy s hx hy hs
  refine ⟨t, ρ, hρ, ?_⟩
  intro i u hu
  rw [ht i]
  exact hm i u hu

/-- DOV L:n2-general: a single disjoint family attains the largest literal
    sum of path lengths among all disjoint families. -/
theorem twoRow_familyLength_attained {n : ℕ} (f : RowProfiles 1)
    (xy : Fin n → TimeInterval)
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (π : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy) :
    ∃ (t : ∀ i, jumpSimplex 1 (xy i))
      (ρ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
      (∀ i, HasJumpTimes (ρ.val i) (t i)) ∧
      ∀ (q : ∀ i, jumpSimplex 1 (xy i))
        (σ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
        (∀ i, HasJumpTimes (σ.val i) (q i)) →
        (∑ i, pathLength f (xy i) (q i)) ≤ ∑ i, pathLength f (xy i) (t i) := by
  -- Independently maximize the gap on every permitted jump interval.
  obtain ⟨t, ρ, hρ, hmax⟩ := twoRow_exists_maximizing_family f xy hx hy π
  refine ⟨t, ρ, hρ, ?_⟩
  intro q σ hσ
  have hq := (twoRow_family_disjoint_iff xy σ.val q hσ hx hy).1 σ.property
  -- The endpoint term is common, so each gap comparison bounds the path length.
  apply Finset.sum_le_sum
  intro i _
  have h := hmax i ((q i).val 0) (hq i)
  rw [pathLength_eq_endpoints_sub_gapSum_aux, pathLength_eq_endpoints_sub_gapSum_aux]
  simp only [gapSum, Fin.sum_univ_one, gap]
  change f 1 (xy i).val.2 - f 0 (xy i).val.1 -
    (f 1 ((q i).val 0) - f 0 ((q i).val 0)) ≤
    f 1 (xy i).val.2 - f 0 (xy i).val.1 -
    (f 1 ((t i).val 0) - f 0 ((t i).val 0))
  linarith

/-- DOV L:n2-general: the set of literal disjoint-family length sums is
    bounded above and its supremum is attained. -/
theorem twoRow_familyLength_sSup_attained {n : ℕ} (f : RowProfiles 1)
    (xy : Fin n → TimeInterval)
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (π : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy) :
    let S : Set ℝ := {v | ∃ (t : ∀ i, jumpSimplex 1 (xy i))
      (ρ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
      (∀ i, HasJumpTimes (ρ.val i) (t i)) ∧
      v = ∑ i, pathLength f (xy i) (t i)}
    BddAbove S ∧ sSup S ∈ S := by
  -- The independently maximized jumps give an upper bound attained in the set.
  obtain ⟨t, ρ, hρ, hmax⟩ := twoRow_familyLength_attained f xy hx hy π
  dsimp only
  let S : Set ℝ := {v | ∃ (q : ∀ i, jumpSimplex 1 (xy i))
      (σ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
      (∀ i, HasJumpTimes (σ.val i) (q i)) ∧
      v = ∑ i, pathLength f (xy i) (q i)}
  have hmem : (∑ i, pathLength f (xy i) (t i)) ∈ S := ⟨t, ρ, hρ, rfl⟩
  have hb : BddAbove S := by
    refine ⟨∑ i, pathLength f (xy i) (t i), ?_⟩
    rintro v ⟨q, σ, hσ, rfl⟩
    exact hmax q σ hσ
  refine ⟨hb, ?_⟩
  have heq : sSup S = ∑ i, pathLength f (xy i) (t i) := by
    apply le_antisymm
    · apply csSup_le ⟨_, hmem⟩
      rintro v ⟨q, σ, hσ, rfl⟩
      exact hmax q σ hσ
    · exact le_csSup hb hmem
  rw [heq]
  exact hmem

/-- DOV L:n2-general: summing outer increments groups them by adjacent
    overlap, with the initial and terminal increments equal to zero. -/
theorem twoRow_outer_sum (f : RowProfiles 1) {n : ℕ} (xy : Fin (n + 1) → TimeInterval) :
    (∑ i, (f 0 (twoRowJumpLower xy i) - f 0 (xy i).val.1)) +
      (∑ i, (f 1 (xy i).val.2 - f 1 (twoRowJumpUpper xy i))) =
    ∑ i : Fin n, (if (xy i.succ).val.1 < (xy i.castSucc).val.2 then
      (f 1 (xy i.castSucc).val.2 + f 0 (xy i.castSucc).val.2) -
      (f 1 (xy i.succ).val.1 + f 0 (xy i.succ).val.1) else 0) := by
  -- Remove the zero initial bottom and terminal top increments.
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [twoRowJumpLower, Fin.val_zero, ↓reduceDIte, sub_self, zero_add]
  have hl : twoRowJumpUpper xy (Fin.last n) = (xy (Fin.last n)).val.2 := by
    simp only [twoRowJumpUpper, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
  rw [hl, sub_self, add_zero, ← Finset.sum_add_distrib]
  -- Each remaining summand is the corresponding paired overlap increment.
  apply Finset.sum_congr rfl
  intro i _
  have hlo : twoRowJumpLower xy i.succ =
      max (xy i.succ).val.1 (xy i.castSucc).val.2 := by
    simp only [twoRowJumpLower, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    congr 2
  have hup : twoRowJumpUpper xy i.castSucc =
      min (xy i.castSucc).val.2 (xy i.succ).val.1 := by
    simp only [twoRowJumpUpper, Fin.val_castSucc, show i.val + 1 < n + 1 by omega,
      ↓reduceDIte]
    congr 2
  change (f 0 (twoRowJumpLower xy i.succ) - f 0 (xy i.succ).val.1) +
    (f 1 (xy i.castSucc).val.2 - f 1 (twoRowJumpUpper xy i.castSucc)) = _
  rw [hlo, hup]
  have h := twoRow_adjacent_outer_increments f (xy i.succ).val.1 (xy i.castSucc).val.2
  linarith

/-- DOV L:n2-general: every admissible jump tuple splits into one-jump
    lengths on the permitted intervals and the two sums of outer increments. -/
theorem twoRow_familyLength_split {n : ℕ} (f : RowProfiles 1)
    (xy uv : Fin n → TimeInterval) (t : ∀ i, jumpSimplex 1 (xy i))
    (hlo : ∀ i, (uv i).val.1 = twoRowJumpLower xy i)
    (hup : ∀ i, (uv i).val.2 = twoRowJumpUpper xy i)
    (ht : ∀ i, (t i).val 0 ∈ Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i)) :
    ∃ s : ∀ i, jumpSimplex 1 (uv i),
      (∀ i, (s i).val 0 = (t i).val 0) ∧
      (∑ i, pathLength f (xy i) (t i)) =
        (∑ i, pathLength f (uv i) (s i)) +
        ((∑ i, (f 0 (twoRowJumpLower xy i) - f 0 (xy i).val.1)) +
         (∑ i, (f 1 (xy i).val.2 - f 1 (twoRowJumpUpper xy i)))) := by
  -- Restrict each original jump to the permitted interval.
  let s : ∀ i, jumpSimplex 1 (uv i) := fun i =>
    ⟨fun _ => (t i).val 0, ⟨⟨fun _ => by rw [hlo]; exact (ht i).1,
      fun _ => by rw [hup]; exact (ht i).2⟩, monotone_const⟩⟩
  refine ⟨s, fun _ => rfl, ?_⟩
  -- Split each length, then rearrange the finite sums.
  have he (i : Fin n) : pathLength f (xy i) (t i) =
      (f 0 (twoRowJumpLower xy i) - f 0 (xy i).val.1) +
      pathLength f (uv i) (s i) +
      (f 1 (xy i).val.2 - f 1 (twoRowJumpUpper xy i)) := by
    have h := twoRow_pathLength_split f (xy i) (uv i) (t i) (s i) rfl
    simpa only [hlo, hup] using h
  simp_rw [he, Finset.sum_add_distrib]
  ring

/-- DOV L:n2-general: the independently maximizing family realizes the
    sum of one-jump extrema plus the outer row increments. -/
theorem twoRow_maximizing_family_split {n : ℕ} (f : RowProfiles 1)
    (xy uv : Fin n → TimeInterval)
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (hlo : ∀ i, (uv i).val.1 = twoRowJumpLower xy i)
    (hup : ∀ i, (uv i).val.2 = twoRowJumpUpper xy i)
    (π : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy) :
    ∃ (t : ∀ i, jumpSimplex 1 (xy i))
      (ρ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
      (∀ i, HasJumpTimes (ρ.val i) (t i)) ∧
      (∑ i, pathLength f (xy i) (t i)) =
        (∑ i, lastPassage f (uv i)) +
        ((∑ i, (f 0 (twoRowJumpLower xy i) - f 0 (xy i).val.1)) +
         (∑ i, (f 1 (xy i).val.2 - f 1 (twoRowJumpUpper xy i)))) := by
  -- Assemble a family whose individual jumps maximize the permitted gaps.
  obtain ⟨t, ρ, hρ, hmax⟩ := twoRow_exists_maximizing_family f xy hx hy π
  have hb := (twoRow_family_disjoint_iff xy ρ.val t hρ hx hy).1 ρ.property
  obtain ⟨s, hs, hsplit⟩ := twoRow_familyLength_split f xy uv t hlo hup hb
  refine ⟨t, ρ, hρ, ?_⟩
  rw [hsplit]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  -- The restricted jump attains the one-path last-passage value.
  have hmem : (s i).val 0 ∈ Icc (uv i).val.1 (uv i).val.2 :=
    ⟨(s i).property.1.1 0, (s i).property.1.2 0⟩
  have hm : ∀ u ∈ Icc (uv i).val.1 (uv i).val.2,
      f 0 u - f 1 u ≤ f 0 ((s i).val 0) - f 1 ((s i).val 0) := by
    intro u hu
    rw [hs i]
    apply hmax i u
    simpa only [hlo, hup] using hu
  rw [oneJump_lastPassage f (uv i) ((s i).val 0) hmem hm]
  rw [pathLength_eq_endpoints_sub_gapSum_aux]
  simp only [gapSum, Fin.sum_univ_one, gap]
  change f 1 (uv i).val.2 - f 0 (uv i).val.1 -
    (f 1 ((s i).val 0) - f 0 ((s i).val 0)) = _
  ring

/-- DOV L:n2-general: the supremum over actual disjoint families is the
    sum of the one-jump extrema and the outer row increments. -/
theorem twoRow_familyLength_sSup_split {n : ℕ} (f : RowProfiles 1)
    (xy uv : Fin n → TimeInterval)
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (hlo : ∀ i, (uv i).val.1 = twoRowJumpLower xy i)
    (hup : ∀ i, (uv i).val.2 = twoRowJumpUpper xy i)
    (π : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy) :
    sSup {v : ℝ | ∃ (t : ∀ i, jumpSimplex 1 (xy i))
      (ρ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
      (∀ i, HasJumpTimes (ρ.val i) (t i)) ∧
      v = ∑ i, pathLength f (xy i) (t i)} =
      (∑ i, lastPassage f (uv i)) +
      ((∑ i, (f 0 (twoRowJumpLower xy i) - f 0 (xy i).val.1)) +
       (∑ i, (f 1 (xy i).val.2 - f 1 (twoRowJumpUpper xy i)))) := by
  -- The independently maximizing family attains the proposed value.
  obtain ⟨t, ρ, hρ, heq⟩ := twoRow_maximizing_family_split f xy uv hx hy hlo hup π
  let S : Set ℝ := {v | ∃ (q : ∀ i, jumpSimplex 1 (xy i))
      (σ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
      (∀ i, HasJumpTimes (σ.val i) (q i)) ∧
      v = ∑ i, pathLength f (xy i) (q i)}
  have hmem : (∑ i, pathLength f (xy i) (t i)) ∈ S := ⟨t, ρ, hρ, rfl⟩
  have hb : BddAbove S := (twoRow_familyLength_sSup_attained f xy hx hy π).1
  -- Each restricted length is bounded by its one-path supremum.
  have hbound (v : ℝ) (hv : v ∈ S) : v ≤
      (∑ i, lastPassage f (uv i)) +
      ((∑ i, (f 0 (twoRowJumpLower xy i) - f 0 (xy i).val.1)) +
       (∑ i, (f 1 (xy i).val.2 - f 1 (twoRowJumpUpper xy i)))) := by
    obtain ⟨q, σ, hσ, rfl⟩ := hv
    have hq := (twoRow_family_disjoint_iff xy σ.val q hσ hx hy).1 σ.property
    obtain ⟨s, _, hs⟩ := twoRow_familyLength_split f xy uv q hlo hup hq
    rw [hs]
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    exact le_csSup (pathLength_range_compact_bounded_ordinary f (uv i)).2.2.1
      (Set.mem_range_self (s i))
  apply le_antisymm
  · exact csSup_le ⟨_, hmem⟩ hbound
  · rw [← heq]
    exact le_csSup hb hmem

/-- DOV L:n2-general: the paired outer increments are invariant under
    the centered row-sum identity for the Pitman transform. -/
theorem twoRow_outer_sum_pitman {n : ℕ} (f g : NonnegativePath)
    (xy : Fin n → TimeInterval) :
    (∑ i, ((twoRowProfiles f g) 0 (twoRowJumpLower xy i) -
      (twoRowProfiles f g) 0 (xy i).val.1)) +
    (∑ i, ((twoRowProfiles f g) 1 (xy i).val.2 -
      (twoRowProfiles f g) 1 (twoRowJumpUpper xy i))) =
    (∑ i, ((twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
      0 (twoRowJumpLower xy i) -
      (twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
      0 (xy i).val.1)) +
    (∑ i, ((twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
      1 (xy i).val.2 -
      (twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
      1 (twoRowJumpUpper xy i))) := by
  cases n with
  | zero => simp
  | succ n =>
    -- Group both outer sums over the same adjacent overlaps.
    rw [twoRow_outer_sum, twoRow_outer_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · -- The centering constants cancel between the overlap endpoints.
      have h1 := adjacentPitman_sum f g (Real.toNNReal (xy i.castSucc).val.2)
      have h2 := adjacentPitman_sum f g (Real.toNNReal (xy i.succ).val.1)
      simp only [twoRowProfiles, ite_true, Fin.isValue, ContinuousMap.coe_mk,
        show (1 : Fin 2) ≠ 0 by decide, ite_false]
      linarith
    · rfl

/-- DOV L:n2-general: the Pitman pair map preserves the supremum of
    literal length sums over the actual disjoint two-row path families. -/
theorem adjacentPitman_twoRow_multipath (f g : NonnegativePath) {n : ℕ}
    (xy : Fin n → TimeInterval)
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (hnonneg : ∀ i, 0 ≤ (xy i).val.1)
    (π : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy) :
    sSup {v : ℝ | ∃ (t : ∀ i, jumpSimplex 1 (xy i))
      (ρ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
      (∀ i, HasJumpTimes (ρ.val i) (t i)) ∧
      v = ∑ i, pathLength (twoRowProfiles f g) (xy i) (t i)} =
    sSup {v : ℝ | ∃ (t : ∀ i, jumpSimplex 1 (xy i))
      (ρ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
      (∀ i, HasJumpTimes (ρ.val i) (t i)) ∧
      v = ∑ i, pathLength
        (twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
        (xy i) (t i)} := by
  -- Admissibility makes every permitted interval nonempty.
  have hne := twoRow_jumpInterval_nonempty_of_family xy hx hy π
  let uv : Fin n → TimeInterval := fun i =>
    ⟨(twoRowJumpLower xy i, twoRowJumpUpper xy i), by
      obtain ⟨x, hx⟩ := hne i
      exact hx.1.trans hx.2⟩
  have hlo (i : Fin n) : (uv i).val.1 = twoRowJumpLower xy i := rfl
  have hup (i : Fin n) : (uv i).val.2 = twoRowJumpUpper xy i := rfl
  have hnonneg' (i : Fin n) : 0 ≤ (uv i).val.1 := by
    change 0 ≤ twoRowJumpLower xy i
    unfold twoRowJumpLower
    split
    · exact hnonneg i
    · exact (hnonneg i).trans (le_max_left _ _)
  -- Decompose both suprema over the same path-family carrier.
  rw [twoRow_familyLength_sSup_split (twoRowProfiles f g) xy uv hx hy hlo hup π,
    twoRow_familyLength_sSup_split
      (twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
      xy uv hx hy hlo hup π]
  -- One-path invariance preserves the extrema and centered sums preserve overlaps.
  have hone : (∑ i, lastPassage (twoRowProfiles f g) (uv i)) =
      ∑ i, lastPassage
        (twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g)) (uv i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact adjacentPitman_twoRow_lastPassage f g (uv i).val.1 (uv i).val.2
      (hnonneg' i) (uv i).property
  rw [hone, twoRow_outer_sum_pitman f g xy]

end PathLaws.DL

end
