/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathCode
import Mathlib.Tactic

/-! Disjoint finite path families and the two-row constraints of DOV, §2.1 and E:j-conds. -/

@[expose] public section

open Set

namespace PathLaws.DL

/-- DOV, §2.1: adjacent paths are ordered strictly on their common open time domain. -/
def AdjacentDisjoint {k l : ℕ} {a b : ℤ} {xy uv : TimeInterval}
    (π : Path k a xy) (ρ : Path l b uv) : Prop :=
  ∀ (s : ℝ) (hs : s ∈ Ioo xy.val.1 xy.val.2)
    (ht : s ∈ Ioo uv.val.1 uv.val.2),
      π.val ⟨s, hs.1.le, hs.2.le⟩ < ρ.val ⟨s, ht.1.le, ht.2.le⟩

/-- DOV, §2.1: a finite family is disjoint when each adjacent pair is disjoint. -/
def DisjointPathFamily {n : ℕ} (k : Fin n → ℕ) (ℓ : Fin n → ℤ)
    (xy : Fin n → TimeInterval) :=
  {π : ∀ i, Path (k i) (ℓ i) (xy i) //
    ∀ i : Fin (n - 1), AdjacentDisjoint (π ⟨i.val, by omega⟩) (π ⟨i.val + 1, by omega⟩)}

/-- DOV, E:jump: a two-row path is on row 2 before its jump and row 1 afterwards. -/
theorem twoRow_value {xy : TimeInterval} (π : Path 1 2 xy)
    (t : jumpSimplex 1 xy) (h : HasJumpTimes π t)
    (s : Icc xy.val.1 xy.val.2) :
    (s.val < t.val 0 → π.val s = 2) ∧ (t.val 0 ≤ s.val → π.val s = 1) := by
  -- The level-cut bounds and the endpoint bounds fix both values.
  have hb := path_value_bounds π s
  have hc := h 0 s
  dsimp [rowLevel] at hc
  constructor <;> intro hs
  · have := hc.1 hs
    omega
  · have := hc.2 hs
    omega

/-- DOV, E:j-conds: ordered two-row paths are disjoint exactly when their
jumps lie outside the open overlap. -/
theorem twoRow_adjacentDisjoint_iff {xy uv : TimeInterval}
    (π : Path 1 2 xy) (ρ : Path 1 2 uv)
    (t : jumpSimplex 1 xy) (u : jumpSimplex 1 uv)
    (hπ : HasJumpTimes π t) (hρ : HasJumpTimes ρ u)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    AdjacentDisjoint π ρ ↔
      (uv.val.1 < xy.val.2 → t.val 0 ≤ uv.val.1 ∧ xy.val.2 ≤ u.val 0) := by
  constructor
  · intro hd hover
    -- Every point of the overlap has the earlier path on row 1 and the later on row 2.
    have hlevels (s : ℝ) (hs : uv.val.1 < s) (ht : s < xy.val.2) :
        t.val 0 ≤ s ∧ s < u.val 0 := by
      have hsx : s ∈ Ioo xy.val.1 xy.val.2 := ⟨lt_of_le_of_lt hx hs, ht⟩
      have hsu : s ∈ Ioo uv.val.1 uv.val.2 := ⟨hs, lt_of_lt_of_le ht hy⟩
      have hi := hd s hsx hsu
      have hp := twoRow_value π t hπ ⟨s, hsx.1.le, hsx.2.le⟩
      have hq := twoRow_value ρ u hρ ⟨s, hsu.1.le, hsu.2.le⟩
      have bp := path_value_bounds π ⟨s, hsx.1.le, hsx.2.le⟩
      have bq := path_value_bounds ρ ⟨s, hsu.1.le, hsu.2.le⟩
      constructor
      · by_contra hn
        have := hp.1 (lt_of_not_ge hn)
        omega
      · by_contra hn
        have := hq.2 (le_of_not_gt hn)
        omega
    -- Density transfers the pointwise inequalities to the two overlap endpoints.
    constructor
    · by_contra hn
      obtain ⟨s, hs, ht⟩ := exists_between (lt_min hover (lt_of_not_ge hn))
      have hh := hlevels s hs (lt_of_lt_of_le ht (min_le_left _ _))
      exact (not_le_of_gt (lt_of_lt_of_le ht (min_le_right _ _))) hh.1
    · by_contra hn
      obtain ⟨s, hs, ht⟩ := exists_between (max_lt hover (lt_of_not_ge hn))
      have hh := hlevels s (lt_of_le_of_lt (le_max_left _ _) hs) ht
      exact (not_lt_of_ge (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs))) hh.2
  · intro h s hs ht
    -- At a common interior time the jump bounds put the paths on different rows.
    have hover : uv.val.1 < xy.val.2 := lt_trans ht.1 hs.2
    have hb := h hover
    have hp := (twoRow_value π t hπ ⟨s, hs.1.le, hs.2.le⟩).2 (le_trans hb.1 ht.1.le)
    have hq := (twoRow_value ρ u hρ ⟨s, ht.1.le, ht.2.le⟩).1 (lt_of_lt_of_le hs.2 hb.2)
    omega

/-- DOV, E:j-conds: the lower bound for the jump of path `i`. -/
def twoRowJumpLower {n : ℕ} (xy : Fin n → TimeInterval) (i : Fin n) : ℝ :=
  if h : i.val = 0 then (xy i).val.1
  else max (xy i).val.1 (xy ⟨i.val - 1, by omega⟩).val.2

/-- DOV, E:j-conds: the upper bound for the jump of path `i`. -/
def twoRowJumpUpper {n : ℕ} (xy : Fin n → TimeInterval) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then min (xy i).val.2 (xy ⟨i.val + 1, h⟩).val.1
  else (xy i).val.2

/-- DOV, E:j-conds: the adjacent jump constraints are exactly the product
of the closed intervals with neighboring endpoint bounds. -/
theorem twoRow_jump_bounds_iff {n : ℕ} (xy : Fin n → TimeInterval)
    (τ : Fin n → ℝ)
    (hτ : ∀ i, (xy i).val.1 ≤ τ i ∧ τ i ≤ (xy i).val.2) :
    (∀ i : Fin (n - 1),
      let a : Fin n := ⟨i.val, by omega⟩
      let b : Fin n := ⟨i.val + 1, by omega⟩
      (xy b).val.1 < (xy a).val.2 → τ a ≤ (xy b).val.1 ∧ (xy a).val.2 ≤ τ b) ↔
    ∀ i, τ i ∈ Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i) := by
  constructor
  · intro h i
    -- Each neighboring constraint is automatic when the open overlap is empty.
    constructor
    · unfold twoRowJumpLower
      split
      · exact (hτ i).1
      · rename_i hi
        apply max_le (hτ i).1
        let j : Fin (n - 1) := ⟨i.val - 1, by omega⟩
        have he : (⟨j.val + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
        have hc := h j
        dsimp only at hc
        rw [he] at hc
        by_cases ho : (xy i).val.1 < (xy ⟨i.val - 1, by omega⟩).val.2
        · exact (hc ho).2
        · exact (le_of_not_gt ho).trans (hτ i).1
    · unfold twoRowJumpUpper
      split
      · rename_i hi
        apply le_min (hτ i).2
        let j : Fin (n - 1) := ⟨i.val, by omega⟩
        have he : (⟨j.val, by omega⟩ : Fin n) = i := Fin.ext rfl
        have hc := h j
        dsimp only at hc
        rw [he] at hc
        by_cases ho : (xy ⟨i.val + 1, hi⟩).val.1 < (xy i).val.2
        · exact (hc ho).1
        · exact (hτ i).2.trans (le_of_not_gt ho)
      · exact (hτ i).2
  · intro h i
    -- The upper bound of the first jump and lower bound of the second give the overlap constraints.
    let a : Fin n := ⟨i.val, by omega⟩
    let b : Fin n := ⟨i.val + 1, by omega⟩
    dsimp only
    intro _
    have ha := (h a).2
    have hb := (h b).1
    unfold twoRowJumpUpper at ha
    unfold twoRowJumpLower at hb
    have han : a.val + 1 < n := by dsimp [a]; omega
    have hbn : b.val ≠ 0 := by dsimp [b]; omega
    simp only [han, ↓reduceDIte] at ha
    simp only [hbn, ↓reduceDIte] at hb
    have hab : (⟨a.val + 1, han⟩ : Fin n) = b := Fin.ext rfl
    have hba : (⟨b.val - 1, by omega⟩ : Fin n) = a := Fin.ext (by dsimp [a, b])
    rw [hab] at ha
    rw [hba] at hb
    exact ⟨ha.trans (min_le_right _ _), (le_max_right _ _).trans hb⟩

/-- DOV, E:j-conds: disjoint two-row paths correspond to the product of their
closed jump intervals. -/
theorem twoRow_family_disjoint_iff {n : ℕ} (xy : Fin n → TimeInterval)
    (π : ∀ i, Path 1 2 (xy i)) (t : ∀ i, jumpSimplex 1 (xy i))
    (hπ : ∀ i, HasJumpTimes (π i) (t i))
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2) :
    (∀ i : Fin (n - 1), AdjacentDisjoint (π ⟨i.val, by omega⟩)
      (π ⟨i.val + 1, by omega⟩)) ↔
    ∀ i, (t i).val 0 ∈ Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i) := by
  -- Each individual tuple is already bounded by its own endpoints.
  have ht : ∀ i, (xy i).val.1 ≤ (t i).val 0 ∧ (t i).val 0 ≤ (xy i).val.2 :=
    fun i => ⟨(t i).property.1.1 0, (t i).property.1.2 0⟩
  rw [← twoRow_jump_bounds_iff xy (fun i => (t i).val 0) ht]
  -- Apply the two-path equivalence independently to each adjacent pair.
  apply forall_congr'
  intro i
  exact twoRow_adjacentDisjoint_iff _ _ _ _ (hπ _) (hπ _)
    (hx (show (⟨i.val, by omega⟩ : Fin n) ≤ ⟨i.val + 1, by omega⟩ by simp))
    (hy (show (⟨i.val, by omega⟩ : Fin n) ≤ ⟨i.val + 1, by omega⟩ by simp))

/-- DOV, E:jump and E:j-conds: admissible two-row jumps determine a disjoint
family of paths with precisely those jumps. -/
theorem twoRow_exists_disjoint_family {n : ℕ} (xy : Fin n → TimeInterval)
    (t : ∀ i, jumpSimplex 1 (xy i))
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (ht : ∀ i, (t i).val 0 ∈ Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i)) :
    ∃ π : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy,
      ∀ i, HasJumpTimes (π.val i) (t i) := by
  -- Encode each jump tuple by its unique path.
  choose π hπ using fun i => jump_tuple_has_path 2 (t i)
  have hd := (twoRow_family_disjoint_iff xy π t hπ hx hy).2 ht
  exact ⟨⟨π, hd⟩, hπ⟩

/-- DOV, E:jump and E:j-conds: every point of the jump-interval product is
encoded by a unique disjoint family. -/
theorem twoRow_existsUnique_family {n : ℕ} (xy : Fin n → TimeInterval)
    (τ : Fin n → ℝ)
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (ht : ∀ i, τ i ∈ Icc (twoRowJumpLower xy i) (twoRowJumpUpper xy i)) :
    ∃ (t : ∀ i, jumpSimplex 1 (xy i)), (∀ i, (t i).val 0 = τ i) ∧
      ∃! π : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy,
        ∀ i, HasJumpTimes (π.val i) (t i) := by
  -- The product bounds include each path's own endpoint bounds.
  have hown (i : Fin n) : (xy i).val.1 ≤ τ i ∧ τ i ≤ (xy i).val.2 := by
    have h := ht i
    constructor
    · have hl : (xy i).val.1 ≤ twoRowJumpLower xy i := by
        unfold twoRowJumpLower
        split
        · exact le_rfl
        · exact le_max_left _ _
      exact hl.trans h.1
    · have hu : twoRowJumpUpper xy i ≤ (xy i).val.2 := by
        unfold twoRowJumpUpper
        split
        · exact min_le_left _ _
        · exact le_rfl
      exact h.2.trans hu
  let t : ∀ i, jumpSimplex 1 (xy i) := fun i =>
    ⟨fun _ => τ i, ⟨⟨fun _ => (hown i).1, fun _ => (hown i).2⟩,
      fun _ _ _ => le_rfl⟩⟩
  refine ⟨t, fun _ => rfl, ?_⟩
  -- The encoder supplies the family, and its jump times determine every path.
  obtain ⟨π, hπ⟩ := twoRow_exists_disjoint_family xy t hx hy ht
  refine ⟨π, hπ, ?_⟩
  intro ρ hρ
  apply Subtype.ext
  funext i
  exact path_unique_of_jump_times (hρ i) (hπ i)

end PathLaws.DL

end
