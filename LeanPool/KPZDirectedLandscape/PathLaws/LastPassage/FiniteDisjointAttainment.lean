/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointFamilyVariationalSplit
import Mathlib.Tactic

/-! Disjoint jump tuples and attainment for DOV L:zk-tilde. -/

@[expose] public section

open Set
open scoped BigOperators

namespace PathLaws.DL

/-- DOV L:zk-tilde: two paths without jumps are disjoint exactly when their
open time domains do not overlap, for ordered endpoints. -/
theorem zeroJump_adjacentDisjoint_iff {ℓ : ℤ} {xy uv : TimeInterval}
    (π : Path 0 ℓ xy) (ρ : Path 0 ℓ uv)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    AdjacentDisjoint π ρ ↔ xy.val.2 ≤ uv.val.1 := by
  constructor
  · intro hd
    by_contra hn
    -- An interior overlap point forces equal path values on the sole row.
    obtain ⟨s, hs, ht⟩ := exists_between (lt_of_not_ge hn)
    have hp : s ∈ Ioo xy.val.1 xy.val.2 := ⟨lt_of_le_of_lt hx hs, ht⟩
    have hq : s ∈ Ioo uv.val.1 uv.val.2 := ⟨hs, lt_of_lt_of_le ht hy⟩
    have hb := path_value_bounds π ⟨s, hp.1.le, hp.2.le⟩
    have hc := path_value_bounds ρ ⟨s, hq.1.le, hq.2.le⟩
    have hd' := hd s hp hq
    simp only [Nat.cast_zero, sub_zero] at hb hc
    omega
  · intro h s hs ht
    -- Empty overlap makes the disjointness condition vacuous.
    exact False.elim ((not_lt_of_ge (hs.2.le.trans h)) ht.1)

/-- DOV L:zk-tilde: on a nonempty overlap, the earlier path has already
made its first jump at the later starting time. -/
theorem adjacentDisjoint_first_jump_le {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (π : Path (k + 1) ℓ xy) (ρ : Path (k + 1) ℓ uv)
    (t : jumpSimplex (k + 1) xy) (hπ : HasJumpTimes π t)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2)
    (hd : AdjacentDisjoint π ρ) (hover : uv.val.1 < xy.val.2) :
    t.val 0 ≤ uv.val.1 := by
  by_contra hn
  -- A point before the first jump would put the earlier path on the top row.
  obtain ⟨s, hs, ht⟩ := exists_between (lt_min hover (lt_of_not_ge hn))
  have hp : s ∈ Ioo xy.val.1 xy.val.2 :=
    ⟨lt_of_le_of_lt hx hs, lt_of_lt_of_le ht (min_le_left _ _)⟩
  have hq : s ∈ Ioo uv.val.1 uv.val.2 := ⟨hs, lt_of_lt_of_le hp.2 hy⟩
  have hb := (hπ 0 ⟨s, hp.1.le, hp.2.le⟩).1
    (lt_of_lt_of_le ht (min_le_right _ _))
  have hc := path_value_bounds ρ ⟨s, hq.1.le, hq.2.le⟩
  have hh := hd s hp hq
  dsimp [rowLevel] at hb
  omega

/-- DOV L:zk-tilde: on a nonempty overlap, the later path has not made
its last jump before the earlier ending time. -/
theorem adjacentDisjoint_end_le_last_jump {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (π : Path (k + 1) ℓ xy) (ρ : Path (k + 1) ℓ uv)
    (u : jumpSimplex (k + 1) uv) (hρ : HasJumpTimes ρ u)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2)
    (hd : AdjacentDisjoint π ρ) (hover : uv.val.1 < xy.val.2) :
    xy.val.2 ≤ u.val (Fin.last k) := by
  by_contra hn
  -- A point after the last jump would put the later path on the bottom row.
  obtain ⟨s, hs, ht⟩ := exists_between (max_lt hover (lt_of_not_ge hn))
  have hp : s ∈ Ioo xy.val.1 xy.val.2 :=
    ⟨lt_of_le_of_lt hx (lt_of_le_of_lt (le_max_left _ _) hs), ht⟩
  have hq : s ∈ Ioo uv.val.1 uv.val.2 :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hs, lt_of_lt_of_le ht hy⟩
  have hb := (hρ (Fin.last k) ⟨s, hq.1.le, hq.2.le⟩).2
    (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs))
  have hc := path_value_bounds π ⟨s, hp.1.le, hp.2.le⟩
  have hh := hd s hp hq
  dsimp [rowLevel] at hb
  omega

/-- DOV L:zk-tilde: consecutive earlier jumps interlace weakly with the
later jumps, with the later starting time as the boundary. -/
theorem adjacentDisjoint_jump_interlace {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (π : Path (k + 1) ℓ xy) (ρ : Path (k + 1) ℓ uv)
    (t : jumpSimplex (k + 1) xy) (u : jumpSimplex (k + 1) uv)
    (hπ : HasJumpTimes π t) (hρ : HasJumpTimes ρ u)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2)
    (hd : AdjacentDisjoint π ρ) (hover : uv.val.1 < xy.val.2) (j : Fin k) :
    t.val j.succ ≤ max uv.val.1 (u.val j.castSucc) := by
  by_contra hn
  have ht := lt_of_not_ge hn
  have he : max uv.val.1 (u.val j.castSucc) < xy.val.2 :=
    max_lt hover ((lt_of_le_of_lt (le_max_right _ _) ht).trans_le (t.property.1.2 _))
  -- A point between the later jump and the next earlier jump violates strict order.
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min he ht)
  have hp : s ∈ Ioo xy.val.1 xy.val.2 :=
    ⟨lt_of_le_of_lt hx (lt_of_le_of_lt (le_max_left _ _) hs),
      lt_of_lt_of_le hs' (min_le_left _ _)⟩
  have hq : s ∈ Ioo uv.val.1 uv.val.2 :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hs, lt_of_lt_of_le hp.2 hy⟩
  have hb := (hπ j.succ ⟨s, hp.1.le, hp.2.le⟩).1
    (lt_of_lt_of_le hs' (min_le_right _ _))
  have hc := (hρ j.castSucc ⟨s, hq.1.le, hq.2.le⟩).2
    (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs))
  have hh := hd s hp hq
  dsimp [rowLevel] at hb hc
  omega

/-- DOV L:zk-tilde: the closed jump inequalities characterize disjointness
for paths with a positive number of jumps and ordered endpoints. -/
theorem adjacentDisjoint_iff_jump_inequalities {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (π : Path (k + 1) ℓ xy) (ρ : Path (k + 1) ℓ uv)
    (t : jumpSimplex (k + 1) xy) (u : jumpSimplex (k + 1) uv)
    (hπ : HasJumpTimes π t) (hρ : HasJumpTimes ρ u)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    AdjacentDisjoint π ρ ↔
      (uv.val.1 < xy.val.2 → t.val 0 ≤ uv.val.1 ∧
        xy.val.2 ≤ u.val (Fin.last k) ∧
        ∀ j : Fin k, t.val j.succ ≤ max uv.val.1 (u.val j.castSucc)) := by
  constructor
  · intro hd hover
    -- The three necessary inequalities follow from the level cuts.
    exact ⟨adjacentDisjoint_first_jump_le π ρ t hπ hx hy hd hover,
      adjacentDisjoint_end_le_last_jump π ρ u hρ hx hy hd hover,
      adjacentDisjoint_jump_interlace π ρ t u hπ hρ hx hy hd hover⟩
  · intro h s hs ht
    -- The last later jump is unreached throughout the open overlap.
    have hover : uv.val.1 < xy.val.2 := lt_trans ht.1 hs.2
    obtain ⟨hfirst, hlast, hinter⟩ := h hover
    let sp : Icc xy.val.1 xy.val.2 := ⟨s, hs.1.le, hs.2.le⟩
    let sq : Icc uv.val.1 uv.val.2 := ⟨s, ht.1.le, ht.2.le⟩
    have hq := path_value_bounds ρ sq
    have hbefore := (hρ (Fin.last k) sq).1 (lt_of_lt_of_le hs.2 hlast)
    dsimp [rowLevel] at hbefore
    let n := (ℓ - ρ.val sq).toNat
    have hn : (n : ℤ) = ℓ - ρ.val sq := Int.toNat_of_nonneg (by omega)
    have hnk : n < k + 1 := by omega
    let i : Fin (k + 1) := ⟨n, hnk⟩
    -- The later path has reached its preceding cut, unless it is on the top row.
    have hreach : t.val i ≤ s := by
      by_cases hz : n = 0
      · have hi : i = 0 := Fin.ext hz
        rw [hi]
        exact hfirst.trans ht.1.le
      · let j : Fin k := ⟨n - 1, by omega⟩
        have hu : u.val j.castSucc ≤ s := by
          by_contra hu
          have hh := (hρ j.castSucc sq).1 (lt_of_not_ge hu)
          dsimp [rowLevel, j] at hh
          omega
        have hi : j.succ = i := Fin.ext (by dsimp [j, i]; omega)
        rw [← hi]
        exact (hinter j).trans (max_le ht.1.le hu)
    -- One extra earlier jump puts its level strictly below the later level.
    have hp := (hπ i sp).2 hreach
    dsimp [rowLevel, i] at hp
    change π.val sp < ρ.val sq
    omega

/-- DOV L:zk-tilde: encoded disjoint families form a closed subset of the
product of weak jump simplexes when both endpoint lists are ordered. -/
theorem isClosed_disjointFamilyJumps {n k : ℕ} {ℓ : ℤ}
    (xy : Fin n → TimeInterval)
    (hx : Monotone (fun i => (xy i).val.1))
    (hy : Monotone (fun i => (xy i).val.2)) :
    IsClosed {t : ∀ i, jumpSimplex k (xy i) |
      ∃ π : DisjointPathFamily (fun _ => k) (fun _ => ℓ) xy,
        ∀ i, HasJumpTimes (π.val i) (t i)} := by
  classical
  -- Encode each tuple by a path; adjacent disjointness is the only constraint.
  let S (i : Fin (n - 1)) : Set (∀ i, jumpSimplex k (xy i)) :=
    {t | ∃ (π : Path k ℓ (xy ⟨i.val, by omega⟩))
      (ρ : Path k ℓ (xy ⟨i.val + 1, by omega⟩)),
      HasJumpTimes π (t ⟨i.val, by omega⟩) ∧
      HasJumpTimes ρ (t ⟨i.val + 1, by omega⟩) ∧ AdjacentDisjoint π ρ}
  have heq : {t : ∀ i, jumpSimplex k (xy i) |
      ∃ π : DisjointPathFamily (fun _ => k) (fun _ => ℓ) xy,
        ∀ i, HasJumpTimes (π.val i) (t i)} = ⋂ i, S i := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨π, hπ⟩ i
      exact ⟨π.val _, π.val _, hπ _, hπ _, π.property i⟩
    · intro ht
      choose π hπ using fun i => jump_tuple_has_path ℓ (t i)
      refine ⟨⟨π, ?_⟩, hπ⟩
      intro i
      obtain ⟨p, q, hp, hq, hd⟩ := ht i
      have ep := path_unique_of_jump_times hp (hπ _)
      have eq := path_unique_of_jump_times hq (hπ _)
      simpa only [ep, eq] using hd
  rw [heq]
  apply isClosed_iInter
  intro i
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≤ b := by dsimp [a, b]; simp
  have hxa := hx hab
  have hya := hy hab
  -- For zero jumps the condition depends only on the endpoints.
  cases k with
  | zero =>
      by_cases ho : (xy a).val.2 ≤ (xy b).val.1
      · have : S i = Set.univ := by
          ext t
          simp only [Set.mem_univ, iff_true]
          obtain ⟨p, hp⟩ := jump_tuple_has_path ℓ (t a)
          obtain ⟨q, hq⟩ := jump_tuple_has_path ℓ (t b)
          exact ⟨p, q, hp, hq, (zeroJump_adjacentDisjoint_iff p q hxa hya).2 ho⟩
        rw [this]; exact isClosed_univ
      · have : S i = ∅ := by
          ext t
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨p, q, _, _, hd⟩
          exact ho ((zeroJump_adjacentDisjoint_iff p q hxa hya).1 hd)
        rw [this]; exact isClosed_empty
  | succ k =>
      by_cases ho : (xy b).val.1 < (xy a).val.2
      · -- On a nonempty overlap the constraints are finite weak inequalities.
        have he : S i = {t | (t a).val 0 ≤ (xy b).val.1 ∧
            (xy a).val.2 ≤ (t b).val (Fin.last k) ∧
            ∀ j : Fin k, (t a).val j.succ ≤
              max (xy b).val.1 ((t b).val j.castSucc)} := by
          ext t
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨p, q, hp, hq, hd⟩
            exact ((adjacentDisjoint_iff_jump_inequalities p q (t a) (t b)
              hp hq hxa hya).1 hd) ho
          · intro ht
            obtain ⟨p, hp⟩ := jump_tuple_has_path ℓ (t a)
            obtain ⟨q, hq⟩ := jump_tuple_has_path ℓ (t b)
            exact ⟨p, q, hp, hq,
              (adjacentDisjoint_iff_jump_inequalities p q (t a) (t b)
                hp hq hxa hya).2 (fun _ => ht)⟩
        rw [he]
        have hcoord (i : Fin n) (j : Fin (k + 1)) :
            Continuous (fun t : ∀ i, jumpSimplex (k + 1) (xy i) => (t i).val j) :=
          (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i))
        have hc : IsClosed {t : ∀ i, jumpSimplex (k + 1) (xy i) |
            ∀ j : Fin k, (t a).val j.succ ≤
              max (xy b).val.1 ((t b).val j.castSucc)} := by
          convert (isClosed_iInter fun j : Fin k => isClosed_le (hcoord a j.succ)
            ((continuous_const : Continuous (fun _ : ∀ i, jumpSimplex (k + 1) (xy i) =>
              (xy b).val.1)).max (hcoord b j.castSucc))) using 1
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact (isClosed_le (hcoord a 0) continuous_const).inter
          ((isClosed_le continuous_const (hcoord b (Fin.last k))).inter
            hc)
      · -- Empty overlap imposes no condition on the tuples.
        have : S i = Set.univ := by
          ext t
          simp only [Set.mem_univ, iff_true]
          obtain ⟨p, hp⟩ := jump_tuple_has_path ℓ (t a)
          obtain ⟨q, hq⟩ := jump_tuple_has_path ℓ (t b)
          refine ⟨p, q, hp, hq, ?_⟩
          apply (adjacentDisjoint_iff_jump_inequalities p q (t a) (t b)
            hp hq hxa hya).2
          exact fun h => False.elim (ho h)
        rw [this]; exact isClosed_univ

/-- DOV L:zk-tilde: the encoded disjoint-family jump set is compact. -/
theorem isCompact_disjointFamilyJumps {n k : ℕ} {ℓ : ℤ}
    (xy : Fin n → TimeInterval)
    (hx : Monotone (fun i => (xy i).val.1))
    (hy : Monotone (fun i => (xy i).val.2)) :
    IsCompact {t : ∀ i, jumpSimplex k (xy i) |
      ∃ π : DisjointPathFamily (fun _ => k) (fun _ => ℓ) xy,
        ∀ i, HasJumpTimes (π.val i) (t i)} := by
  -- Each weak simplex is compact, hence so is their finite product.
  let (i : Fin n) : CompactSpace (jumpSimplex k (xy i)) :=
    isCompact_iff_compactSpace.mp (isCompact_jumpSimplex_ordinary k (xy i))
  -- The disjointness constraints cut out a closed subset of that product.
  exact (isClosed_disjointFamilyJumps (ℓ := ℓ) xy hx hy).isCompact

/-- DOV L:zk-tilde: an admissible disjoint family attains the supremum of
its actual path-length sum. -/
theorem disjointFamilyLastPassage_attained {n k : ℕ} {ℓ : ℤ}
    (f : RowProfiles k) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible k ℓ xy) :
    ∃ t : DisjointFamilyJumps k ℓ xy,
      disjointFamilyLength f xy t = disjointFamilyLastPassage f xy h ∧
      ∀ u : DisjointFamilyJumps k ℓ xy,
        disjointFamilyLength f xy u ≤ disjointFamilyLength f xy t := by
  classical
  -- The actual sum of path lengths is continuous on the product of simplexes.
  let F : (∀ i, jumpSimplex k (xy i)) → ℝ := fun t => ∑ i, pathLength f (xy i) (t i)
  have hc : Continuous F := by
    dsimp [F]
    apply continuous_finsetSum
    intro i _
    exact (continuous_pathLength_ordinary f (xy i)).comp
      (continuous_apply i)
  -- Its image of the compact feasible set is exactly the family-length range.
  have he : F '' {t : ∀ i, jumpSimplex k (xy i) |
      ∃ π : DisjointPathFamily (fun _ => k) (fun _ => ℓ) xy,
        ∀ i, HasJumpTimes (π.val i) (t i)} =
      Set.range (disjointFamilyLength (ℓ := ℓ) f xy) := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
  have hr : IsCompact (Set.range (disjointFamilyLength (ℓ := ℓ) f xy)) := by
    rw [← he]
    exact (isCompact_disjointFamilyJumps (ℓ := ℓ) xy h.1 h.2.1).image hc
  obtain ⟨t₀⟩ := h.2.2
  obtain ⟨t, ht⟩ := hr.sSup_mem ⟨_, ⟨t₀, rfl⟩⟩
  -- The compact image contains its supremum and all other sums lie below it.
  refine ⟨t, ht, fun u => ?_⟩
  rw [ht]
  exact le_csSup hr.bddAbove (Set.mem_range_self u)

end PathLaws.DL

end
