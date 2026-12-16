/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAuxBasic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Exit marks of a simple path: count, cells, visiting walk

* `mark_spec`: the structure of consecutive marks (the next mark is the first vertex at distance `≥
ρ`).
* `mark_count_le`: the number of marks is at most `(M / ρ) |γ| / n`.
* `marks_per_cell_le`: at most `cellConst g * n ^ 2` marks lie in one unit cell (a simple path
visits each vertex once).
* `exists_walk_through`: a lattice walk visits a given list of lattice points whose consecutive gaps
are bounded.
* `exists_cell_walk`: the cells of the marks are visited by a lattice walk of the cell lattice from
the origin of
  length at most `C₃ (r + 1)`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.MarksOnPathAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### Vertices along a walk -/

theorem getVert_eq_getD {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) {i : ℕ} (hi : i < γ.support.length) :
    γ.getVert i = γ.support.getD i s₀ := by
  rw [SimpleGraph.Walk.getVert_eq_getD_support, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem adj_getD {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) {i : ℕ} (hi : i + 1 < γ.support.length) :
    grid.Adj (γ.support.getD i s₀) (γ.support.getD (i + 1) s₀) := by
  rw [SimpleGraph.Walk.length_support] at hi
  rw [← getVert_eq_getD γ (by rw [SimpleGraph.Walk.length_support]; omega),
    ← getVert_eq_getD γ (by rw [SimpleGraph.Walk.length_support]; omega)]
  exact γ.adj_getVert_succ (by omega)

/-- Along a walk, the `(A,B)` distance of two vertices is at most the number of steps times `M / n`.
-/
theorem abDist_getD_le (g : RoadGeometry f) (n : ℕ+) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) {t s : ℕ}
    (hts : t ≤ s) (hs : s < γ.support.length) :
    abDist g n (γ.support.getD t s₀) (γ.support.getD s s₀) ≤ ((s - t : ℕ) : ℝ) * (stepConst g / (n
      : ℝ)) := by
  induction s, hts using Nat.le_induction with
  | base => simp [abDist_self]
  | succ s hts ih =>
    have h1 := ih (by omega)
    have h2 := abDist_step_le g n (adj_getD γ hs)
    have h3 := abDist_triangle g n (γ.support.getD t s₀) (γ.support.getD s s₀) (γ.support.getD (s +
      1) s₀)
    have e : ((s + 1 - t : ℕ) : ℝ) = ((s - t : ℕ) : ℝ) + 1 := by
      rw [show s + 1 - t = (s - t) + 1 by omega]
      push_cast
      ring
    rw [e]
    linarith

/-- Distinct indices of a simple path give distinct vertices. -/
theorem getD_injOn {s₀ s₁ : ℤ × ℤ} {γ : grid.Walk s₀ s₁} (hγ : γ.IsPath) {a b : ℕ}
    (ha : a < γ.support.length) (hb : b < γ.support.length)
    (h : γ.support.getD a s₀ = γ.support.getD b s₀) : a = b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb] at h
  exact (List.Nodup.getElem_inj_iff hγ.support_nodup).1 h

/-! ### The marks -/

section Marks

variable (g : RoadGeometry f) (n : ℕ+) (ρ : ℝ) {y : ℤ × ℤ} (γ : grid.Walk 0 y) {r : ℕ} {m : ℕ → ℕ}

/-- The structure of consecutive marks: the next mark is later, on the walk, at distance `≥ ρ` from
the previous one, and every
vertex strictly between is at distance `< ρ`. -/
theorem mark_spec (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) {i : ℕ} (hi : i < r) :
    m i < m (i + 1) ∧ m (i + 1) < γ.support.length ∧
      ρ ≤ abDist g n (γ.support.getD (m i) 0) (γ.support.getD (m (i + 1)) 0) ∧
      ∀ s', m i < s' → s' < m (i + 1) →
        abDist g n (γ.support.getD (m i) 0) (γ.support.getD s' 0) < ρ := by
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := exitMark_succ_spec g n ρ γ (hm (i + 1) hi)
  rw [hm i hi.le] at ht
  obtain rfl := Option.some.inj ht
  exact ⟨h1, h2, h3, h4⟩

theorem mark_zero (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) : m 0 = 0 := by
  have := hm 0 (Nat.zero_le _)
  rw [exitMark_zero] at this
  exact (Option.some.inj this).symm

theorem mark_lt_length (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) {i : ℕ} (hi : i ≤ r) :
    m i < γ.support.length := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [mark_zero g n ρ γ hm, SimpleGraph.Walk.length_support]
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact (mark_spec g n ρ γ hm (by omega)).2.1

theorem mark_strictMonoOn (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) {i j : ℕ} (hij : i <
j)
    (hj : j ≤ r) : m i < m j := by
  induction j, hij using Nat.le_induction with
  | base => exact (mark_spec g n ρ γ hm (by omega)).1
  | succ j hij ih =>
    exact (ih (by omega)).trans (mark_spec g n ρ γ hm (by omega)).1

/-- The marks are separated by at least `ρ n / M` steps. -/
theorem mark_gap (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) {i : ℕ} (hi : i < r) :
    ρ * (n : ℝ) ≤ stepConst g * ((m (i + 1) : ℝ) - m i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  obtain ⟨h1, h2, h3, -⟩ := mark_spec g n ρ γ hm hi
  have h4 := abDist_getD_le g n γ h1.le h2
  have e : ((m (i + 1) - m i : ℕ) : ℝ) = (m (i + 1) : ℝ) - m i := by
    rw [Nat.cast_sub h1.le]
  rw [e] at h4
  have h5 := h3.trans h4
  rw [mul_div_assoc', le_div_iff₀ hn] at h5
  linarith

/-- The number of marks is at most `(M / ρ) |γ| / n`. -/
theorem mark_count_le (hρ : 0 < ρ) (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) :
    (r : ℝ) ≤ (stepConst g / ρ) * (γ.length : ℝ) / (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hM := stepConst_pos g
  have key : ∀ i, i ≤ r → (i : ℝ) * (ρ * n) ≤ stepConst g * (m i : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [mark_zero g n ρ γ hm]
      simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := mark_gap g n ρ γ hm (show i < r by omega)
      push_cast
      nlinarith
  have h1 := key r le_rfl
  have h2 : (m r : ℝ) ≤ γ.length := by
    have := mark_lt_length g n ρ γ hm le_rfl
    rw [SimpleGraph.Walk.length_support] at this
    exact_mod_cast Nat.lt_succ_iff.1 this
  rw [div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- At most `cellConst g * n ^ 2` marks lie in one unit cell (a simple path visits each vertex
once).
-/
theorem marks_per_cell_le (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) (hγ : γ.IsPath) (z₀ :
ℤ × ℤ) :
    (((Finset.range (r + 1)).filter fun i => cellOf g n (γ.support.getD (m i) 0) = z₀).card : ℝ) ≤
      cellConst g * (n : ℝ) ^ 2 := by
  classical
  set F := (Finset.range (r + 1)).filter fun i => cellOf g n (γ.support.getD (m i) 0) = z₀ with hF
  have hinj : Set.InjOn (fun i => γ.support.getD (m i) 0) (F : Set ℕ) := by
    intro a ha b hb hab
    simp only [hF, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    have := getD_injOn hγ (mark_lt_length g n ρ γ hm (by omega)) (mark_lt_length g n ρ γ hm (by
    omega)) hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd this (mark_strictMonoOn g n ρ γ hm h (by omega)).ne
    · exact h
    · exact absurd this.symm (mark_strictMonoOn g n ρ γ hm h (by omega)).ne
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_of_same_cell g n z₀
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
  simp only [hF, Finset.mem_filter] at hi
  exact hi.2

end Marks

/-! ### Walks in the lattice -/

/-- Two lattice points at taxicab distance at most `N` are joined by a lattice walk of at most `N`
steps.
-/
theorem exists_walk_of_dist (N : ℕ) :
    ∀ a b : ℤ × ℤ, (b.1 - a.1).natAbs + (b.2 - a.2).natAbs ≤ N → ∃ p : grid.Walk a b, p.length ≤ N
    := by
  induction N with
  | zero =>
    intro a b h
    have h1 : a = b := by
      have : (b.1 - a.1).natAbs = 0 := by omega
      have h2 : (b.2 - a.2).natAbs = 0 := by omega
      ext <;> omega
    subst h1
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ N ih =>
    intro a b h
    by_cases hab : a = b
    · subst hab
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · have step : ∃ a' : ℤ × ℤ, grid.Adj a a' ∧ (b.1 - a'.1).natAbs + (b.2 - a'.2).natAbs ≤ N := by
        by_cases h1 : a.1 = b.1
        · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
          by_cases h3 : a.2 < b.2
          · refine ⟨(a.1, a.2 + 1), ?_, by simp only; omega⟩
            rw [grid, SimpleGraph.fromRel_adj]
            refine ⟨fun h => by simpa using congrArg Prod.snd h, Or.inl (Or.inr ?_)⟩
            exact Prod.ext (by simp) (by simp)
          · refine ⟨(a.1, a.2 - 1), ?_, by simp only; omega⟩
            rw [grid, SimpleGraph.fromRel_adj]
            refine ⟨fun h => by have := congrArg Prod.snd h; simp only at this; omega, Or.inr
            (Or.inr ?_)⟩
            exact Prod.ext (by simp) (by simp)
        · by_cases h3 : a.1 < b.1
          · refine ⟨(a.1 + 1, a.2), ?_, by simp only; omega⟩
            rw [grid, SimpleGraph.fromRel_adj]
            refine ⟨fun h => by simpa using congrArg Prod.fst h, Or.inl (Or.inl ?_)⟩
            exact Prod.ext (by simp) (by simp)
          · refine ⟨(a.1 - 1, a.2), ?_, by simp only; omega⟩
            rw [grid, SimpleGraph.fromRel_adj]
            refine ⟨fun h => by have := congrArg Prod.fst h; simp only at this; omega, Or.inr
            (Or.inl ?_)⟩
            exact Prod.ext (by simp) (by simp)
      obtain ⟨a', hadj, hd⟩ := step
      obtain ⟨p, hp⟩ := ih a' b hd
      exact ⟨SimpleGraph.Walk.cons hadj p, by simp; omega⟩

/-- A lattice walk from `c 0 = 0` to `c r` through the points `c 0, …, c r`, with consecutive gaps
of taxicab distance at most
`N`, of length at most `N r`. -/
theorem exists_walk_through (c : ℕ → ℤ × ℤ) (h0 : c 0 = 0) (N : ℕ) (r : ℕ)
    (hgap : ∀ i, i < r → ((c (i + 1)).1 - (c i).1).natAbs + ((c (i + 1)).2 - (c i).2).natAbs ≤ N) :
    ∃ β : grid.Walk 0 (c r), β.length ≤ N * r ∧ ∀ i, i ≤ r → c i ∈ β.support := by
  induction r with
  | zero =>
    refine ⟨(SimpleGraph.Walk.nil : grid.Walk 0 0).copy rfl h0.symm, by simp, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp [h0]
  | succ r ih =>
    obtain ⟨β, hβ, hmem⟩ := ih fun i hi => hgap i (by omega)
    obtain ⟨p, hp⟩ := exists_walk_of_dist N (c r) (c (r + 1)) (hgap r (by omega))
    refine ⟨β.append p, ?_, fun i hi => ?_⟩
    · rw [SimpleGraph.Walk.length_append]
      nlinarith
    · rw [SimpleGraph.Walk.mem_support_append_iff]
      rcases Nat.lt_or_ge i (r + 1) with h | h
      · exact Or.inl (hmem i (by omega))
      · obtain rfl : i = r + 1 := by omega
        exact Or.inr p.end_mem_support

/-! ### Cells of consecutive marks -/

theorem floor_natAbs_le (x y : ℝ) {B : ℝ} (h : |x - y| ≤ B) : (⌊x⌋ - ⌊y⌋).natAbs ≤ ⌈B + 1⌉₊ := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  rw [abs_le] at h
  have hB : (((⌊x⌋ - ⌊y⌋).natAbs : ℕ) : ℝ) ≤ B + 1 := by
    have : (((⌊x⌋ - ⌊y⌋).natAbs : ℕ) : ℝ) = |((⌊x⌋ : ℝ) - ⌊y⌋)| := by
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    rw [this, abs_le]
    constructor <;> linarith
  exact Nat.cast_le.1 (hB.trans (Nat.le_ceil _))

section CellWalk

variable (g : RoadGeometry f) (n : ℕ+) (ρ : ℝ) {y : ℤ × ℤ} (γ : grid.Walk 0 y) {r : ℕ} {m : ℕ → ℕ}

/-- Consecutive marks are at `(A,B)` distance at most `ρ + M`. -/
theorem mark_dist_le (hρ : 0 < ρ) (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) {i : ℕ} (hi :
i < r) :
    abDist g n (γ.support.getD (m i) 0) (γ.support.getD (m (i + 1)) 0) ≤ ρ + stepConst g := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hM := stepConst_pos g
  obtain ⟨h1, h2, h3, h4⟩ := mark_spec g n ρ γ hm hi
  have hs1 : abDist g n (γ.support.getD (m i) 0) (γ.support.getD (m (i + 1) - 1) 0) ≤ ρ := by
    by_cases hc : m (i + 1) - 1 = m i
    · rw [hc, abDist_self]
      exact hρ.le
    · exact (h4 _ (by omega) (by omega)).le
  have hadj := adj_getD γ (i := m (i + 1) - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hadj
  have hst := abDist_step_le g n hadj
  have hle : stepConst g / (n : ℝ) ≤ stepConst g := div_le_self hM.le hn1
  have := abDist_triangle g n (γ.support.getD (m i) 0) (γ.support.getD (m (i + 1) - 1) 0)
    (γ.support.getD (m (i + 1)) 0)
  linarith

/-- The cells of consecutive marks are at taxicab distance at most `2 ⌈ρ + M + 1⌉`. -/
theorem cell_gap_le (hρ : 0 < ρ) (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) {i : ℕ} (hi : i
< r) :
    (((cellOf g n (γ.support.getD (m (i + 1)) 0)).1 - (cellOf g n (γ.support.getD (m i)
    0)).1)).natAbs +
      (((cellOf g n (γ.support.getD (m (i + 1)) 0)).2 - (cellOf g n (γ.support.getD (m i)
      0)).2)).natAbs ≤
      2 * ⌈ρ + stepConst g + 1⌉₊ := by
  have hd := mark_dist_le g n ρ γ hρ hm hi
  have hc : ∀ j : Fin 2, |abPos g n (γ.support.getD (m (i + 1)) 0) j - abPos g n (γ.support.getD (m
  i) 0) j| ≤
      ρ + stepConst g := by
    intro j
    have := norm_le_pi_norm (abPos g n (γ.support.getD (m (i + 1)) 0) - abPos g n (γ.support.getD (m
    i) 0)) j
    rw [Real.norm_eq_abs] at this
    exact this.trans hd
  have e0 := floor_natAbs_le _ _ (hc 0)
  have e1 := floor_natAbs_le _ _ (hc 1)
  simp only [cellOf]
  omega

/-- The cells of the marks `0, …, r` are visited by a lattice walk of the cell lattice from the
origin of length at most
`2 ⌈ρ + M + 1⌉ (r + 1)`. -/
theorem exists_cell_walk (hρ : 0 < ρ) (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) :
    ∃ (y' : ℤ × ℤ) (β : grid.Walk 0 y'), β.length ≤ (2 * ⌈ρ + stepConst g + 1⌉₊) * (r + 1) ∧
      ∀ i, i ≤ r → cellOf g n (γ.support.getD (m i) 0) ∈ β.support := by
  have h0 : cellOf g n (γ.support.getD (m 0) 0) = 0 := by
    rw [mark_zero g n ρ γ hm]
    simp [cellOf, abPos_zero]
  obtain ⟨β, hβ, hmem⟩ := exists_walk_through (fun i => cellOf g n (γ.support.getD (m i) 0)) h0
    (2 * ⌈ρ + stepConst g + 1⌉₊) r fun i hi => cell_gap_le g n ρ γ hρ hm hi
  exact ⟨_, β, hβ.trans (Nat.mul_le_mul_left _ (Nat.le_succ r)), hmem⟩

end CellWalk

end AhlbergHoffman.Strict.Improvement.MarksOnPathAux
