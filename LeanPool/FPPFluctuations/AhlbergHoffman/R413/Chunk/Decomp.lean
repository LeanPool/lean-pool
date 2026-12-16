/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Chunk.Path
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Chunk.Greedy
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval

/-!
# Chunks of a lattice path

Fix `|b| ≤ 1` and integers `L, s ≥ 1`. A path `z` of length `n` is cut into chunks: starting at
index `t`, a chunk ends at the first index `k > t` with `|x(z k) - x(z t)| ≥ 2L` or
`|r(z k) - r(z t)| ≥ s` (`Exits`); if there is none, the remainder `[t, n]` is the final piece.
The chunk boundaries are `bd 0 = 0, bd (m + 1) = chunkEnd (bd m)`, and `nFull` is the number of
full chunks.

* `abs_sub_le_of_mem_chunk`: inside a full chunk `|Δx| ≤ 2L` and `|Δr| ≤ s + 1`;
* `chunk_mem_block`: every chunk lies in the block `B (cidx (z t))`, where
  `cidx y = (⌊x(y) / L⌋, ⌊r(y) / s⌋)` is the chunk index of its first vertex;
* `abs_cidx_sub_le`: consecutive chunk indices differ by at most `3` in each coordinate.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.R413

variable (b : ℝ) (L s : ℕ) (z : ℕ → ℤ × ℤ) (n : ℕ)

/-- The chunk starting at index `t` has been exited at index `k`. -/
def Exits (t k : ℕ) : Prop :=
  (2 * L : ℤ) ≤ |(z k).1 - (z t).1| ∨ (s : ℝ) ≤ |rc b (z k) - rc b (z t)|

/-- The chunk starting at `t` is full: it is exited before the end of the path. -/
def IsFull (t : ℕ) : Prop := ∃ k, t < k ∧ k ≤ n ∧ Exits b L s z t k

/-- The end of the chunk starting at `t`. -/
noncomputable def chunkEnd (t : ℕ) : ℕ :=
  open Classical in if h : IsFull b L s z n t then Nat.find h else n

/-- The chunk boundaries. -/
noncomputable def bd : ℕ → ℕ
  | 0 => 0
  | m + 1 => chunkEnd b L s z n (bd m)

variable {b L s z n}

theorem chunkEnd_spec {t : ℕ} (h : IsFull b L s z n t) :
    t < chunkEnd b L s z n t ∧ chunkEnd b L s z n t ≤ n ∧
      Exits b L s z t (chunkEnd b L s z n t) ∧
      ∀ k, t < k → k < chunkEnd b L s z n t → ¬ Exits b L s z t k := by
  classical
  rw [chunkEnd, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  refine ⟨h1, h2, h3, fun k hk hk' hex => Nat.find_min h hk' ⟨hk, by omega, hex⟩⟩

theorem not_exits_of_not_isFull {t : ℕ} (h : ¬ IsFull b L s z n t) {k : ℕ} (hk : t < k)
    (hkn : k ≤ n) : ¬ Exits b L s z t k :=
  fun hex => h ⟨k, hk, hkn, hex⟩

theorem bd_succ (m : ℕ) : bd b L s z n (m + 1) = chunkEnd b L s z n (bd b L s z n m) := rfl

theorem bd_zero : bd b L s z n 0 = 0 := rfl

/-- While all chunks are full, the boundaries increase and stay below `n`. -/
theorem le_bd_of_full {m : ℕ} (hfull : ∀ m' < m, IsFull b L s z n (bd b L s z n m')) :
    m ≤ bd b L s z n m ∧ bd b L s z n m ≤ n := by
  induction m with
  | zero => exact ⟨le_rfl, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨h1, -⟩ := ih fun m' hm' => hfull m' (by omega)
    obtain ⟨h3, h4, -⟩ := chunkEnd_spec (hfull m (by omega))
    rw [bd_succ]
    exact ⟨by omega, h4⟩

theorem exists_not_isFull : ∃ m, ¬ IsFull b L s z n (bd b L s z n m) := by
  by_contra h
  push Not at h
  have := le_bd_of_full (m := n + 1) (b := b) (L := L) (s := s) (z := z) (n := n)
    fun m' _ => h m'
  omega

/-- The number of full chunks. -/
noncomputable def nFull (b : ℝ) (L s : ℕ) (z : ℕ → ℤ × ℤ) (n : ℕ) : ℕ :=
  open Classical in Nat.find (exists_not_isFull (b := b) (L := L) (s := s) (z := z) (n := n))

theorem isFull_of_lt_nFull {m : ℕ} (hm : m < nFull b L s z n) :
    IsFull b L s z n (bd b L s z n m) := by
  classical
  have := Nat.find_min (exists_not_isFull (b := b) (L := L) (s := s) (z := z) (n := n)) hm
  push Not at this
  exact this

theorem not_isFull_nFull : ¬ IsFull b L s z n (bd b L s z n (nFull b L s z n)) := by
  classical
  exact Nat.find_spec (exists_not_isFull (b := b) (L := L) (s := s) (z := z) (n := n))

theorem bd_lt_bd_succ {m : ℕ} (hm : m < nFull b L s z n) :
    bd b L s z n m < bd b L s z n (m + 1) :=
  (chunkEnd_spec (isFull_of_lt_nFull hm)).1

theorem bd_le_n {m : ℕ} (hm : m ≤ nFull b L s z n) : bd b L s z n m ≤ n :=
  (le_bd_of_full fun m' hm' => isFull_of_lt_nFull (by omega)).2

theorem bd_mono {m m' : ℕ} (hmm' : m ≤ m') (hm' : m' ≤ nFull b L s z n) :
    bd b L s z n m ≤ bd b L s z n m' := by
  induction m' with
  | zero => rw [Nat.le_zero.1 hmm']
  | succ m' ih =>
    rcases hmm'.lt_or_eq with h | rfl
    · exact (ih (by omega) (by omega)).trans (bd_lt_bd_succ (by omega)).le
    · exact le_rfl

/-! ### Displacements inside a chunk -/

theorem abs_int_le_of_lt_add_one {u : ℤ} {M : ℕ} (h : |u| < 2 * M + 1) : |u| ≤ 2 * M := by
  omega

theorem step_fst_le {k : ℕ} (hz : grid.Adj (z k) (z (k + 1))) :
    |(z (k + 1)).1 - (z k).1| ≤ 1 := by
  rcases grid_adj_iff.1 hz with h | h | h | h <;> rw [h] <;> simp

/-- Before the end of a chunk there is no exit. -/
theorem abs_sub_lt_of_lt_chunkEnd (hL : 1 ≤ L) (hs : 1 ≤ s) {t : ℕ}
    (hfull : IsFull b L s z n t) {k : ℕ} (htk : t ≤ k) (hke : k < chunkEnd b L s z n t) :
    |(z k).1 - (z t).1| < 2 * L ∧ |rc b (z k) - rc b (z t)| < s := by
  obtain ⟨-, -, -, hmin⟩ := chunkEnd_spec hfull
  rcases htk.lt_or_eq with h | rfl
  · have := hmin k h hke
    simp only [Exits, not_or, not_le] at this
    exact this
  · simp only [sub_self, abs_zero]
    exact ⟨by omega, by exact_mod_cast hs⟩

/-- In the final piece there is no exit. -/
theorem abs_sub_lt_of_not_isFull (hL : 1 ≤ L) (hs : 1 ≤ s) {t : ℕ}
    (hnf : ¬ IsFull b L s z n t) {k : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    |(z k).1 - (z t).1| < 2 * L ∧ |rc b (z k) - rc b (z t)| < s := by
  rcases htk.lt_or_eq with h | rfl
  · have := not_exits_of_not_isFull hnf h hkn
    simp only [Exits, not_or, not_le] at this
    exact this
  · simp only [sub_self, abs_zero]
    exact ⟨by omega, by exact_mod_cast hs⟩

/-- Inside a full chunk `[t, e]`, `|Δx| ≤ 2L` and `|Δr| ≤ s + 1`. -/
theorem abs_sub_le_of_mem_chunk (hb : |b| ≤ 1) (hz : IsLPath z n) (hL : 1 ≤ L) (hs : 1 ≤ s)
    {t : ℕ} (hfull : IsFull b L s z n t) {k : ℕ} (htk : t ≤ k)
    (hke : k ≤ chunkEnd b L s z n t) :
    |(z k).1 - (z t).1| ≤ 2 * L ∧ |rc b (z k) - rc b (z t)| ≤ s + 1 := by
  obtain ⟨h1, h2, -, -⟩ := chunkEnd_spec hfull
  rcases hke.lt_or_eq with hlt | rfl
  · obtain ⟨a1, a2⟩ := abs_sub_lt_of_lt_chunkEnd hL hs hfull htk hlt
    exact ⟨a1.le, by linarith⟩
  · set e := chunkEnd b L s z n t
    obtain ⟨a1, a2⟩ := abs_sub_lt_of_lt_chunkEnd (k := e - 1) hL hs hfull (by omega) (by omega)
    have hadj : grid.Adj (z (e - 1)) (z (e - 1 + 1)) := hz (e - 1) (by omega)
    rw [show e - 1 + 1 = e by omega] at hadj
    have s1 : |(z e).1 - (z (e - 1)).1| ≤ 1 := by
      have := step_fst_le (z := z) (k := e - 1) (by rwa [show e - 1 + 1 = e by omega])
      rwa [show e - 1 + 1 = e by omega] at this
    have s2 := adj_rc_sub hb hadj
    constructor
    · have : |(z e).1 - (z t).1| < 2 * L + 1 := by
        calc |(z e).1 - (z t).1| ≤ |(z e).1 - (z (e - 1)).1| + |(z (e - 1)).1 - (z t).1| := by
              rw [← sub_add_sub_cancel (z e).1 (z (e - 1)).1]; exact abs_add_le _ _
          _ < 2 * L + 1 := by linarith
      omega
    · calc |rc b (z e) - rc b (z t)|
          ≤ |rc b (z e) - rc b (z (e - 1))| + |rc b (z (e - 1)) - rc b (z t)| := by
            rw [← sub_add_sub_cancel (rc b (z e)) (rc b (z (e - 1)))]; exact abs_add_le _ _
        _ ≤ s + 1 := by linarith

/-! ### Blocks and chunk indices -/

variable (b L s) in
/-- The block corner `v_{i,z} = (iL, ⌊b i L⌋ + z s)`. -/
noncomputable def vpos (p : ℤ × ℤ) : ℤ × ℤ := (p.1 * L, ⌊b * (p.1 * L : ℤ)⌋ + p.2 * s)

variable (b L s) in
/-- The block `B_{i,z} = v_{i,z} + {|x| ≤ 4L, |r| ≤ 4s}`. -/
def Block (p : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {y | |y.1 - p.1 * L| ≤ 4 * L ∧ |rc b y - rc b (vpos b L s p)| ≤ 4 * s}

variable (b L s) in
/-- The chunk index `(⌊x / L⌋, ⌊r / s⌋)` of a vertex. -/
noncomputable def cidx (y : ℤ × ℤ) : ℤ × ℤ := (y.1 / L, ⌊rc b y / s⌋)

theorem rc_vpos (p : ℤ × ℤ) :
    rc b (vpos b L s p) = ⌊b * (p.1 * L : ℤ)⌋ + p.2 * s - b * (p.1 * L : ℤ) := by
  simp [rc, vpos]

theorem rc_vpos_mem (p : ℤ × ℤ) :
    (p.2 * s : ℝ) - 1 < rc b (vpos b L s p) ∧ rc b (vpos b L s p) ≤ p.2 * s := by
  rw [rc_vpos]
  have h1 := Int.floor_le (b * (p.1 * L : ℤ))
  have h2 := Int.lt_floor_add_one (b * (p.1 * L : ℤ))
  constructor <;> linarith

theorem ediv_bounds (hL : 1 ≤ L) (u : ℤ) : u / L * L ≤ u ∧ u < u / L * L + L := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  exact ⟨Int.ediv_mul_le u hL'.ne', by
    have := Int.lt_ediv_add_one_mul_self u hL'
    linarith⟩

theorem floor_div_bounds (hs : 1 ≤ s) (u : ℝ) :
    (⌊u / s⌋ : ℝ) * s ≤ u ∧ u < (⌊u / s⌋ : ℝ) * s + s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 := Int.floor_le (u / s)
  have h2 := Int.lt_floor_add_one (u / s)
  constructor
  · calc (⌊u / s⌋ : ℝ) * s ≤ u / s * s := by gcongr
      _ = u := by field_simp
  · calc u = u / s * s := by field_simp
      _ < ((⌊u / s⌋ : ℝ) + 1) * s := by gcongr
      _ = (⌊u / s⌋ : ℝ) * s + s := by ring

/-- A vertex within `2L, s + 1` of the start of a chunk lies in the chunk's block. -/
theorem mem_block_of_near (hL : 1 ≤ L) (hs : 1 ≤ s) {y₀ y : ℤ × ℤ}
    (hx : |y.1 - y₀.1| ≤ 2 * L) (hr : |rc b y - rc b y₀| ≤ s + 1) :
    y ∈ Block b L s (cidx b L s y₀) := by
  obtain ⟨ex1, ex2⟩ := ediv_bounds hL y₀.1
  obtain ⟨fr1, fr2⟩ := floor_div_bounds hs (rc b y₀)
  obtain ⟨v1, v2⟩ := rc_vpos_mem (b := b) (L := L) (s := s) (cidx b L s y₀)
  simp only [cidx] at v1 v2 ⊢
  refine ⟨?_, ?_⟩
  · rw [abs_le] at hx ⊢
    constructor <;> linarith
  · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [abs_le] at hr ⊢
    constructor <;> linarith

/-- Chunk indices of nearby vertices differ by at most `3` in each coordinate. -/
theorem abs_cidx_sub_le (hL : 1 ≤ L) (hs : 1 ≤ s) {y₀ y : ℤ × ℤ}
    (hx : |y.1 - y₀.1| ≤ 2 * L) (hr : |rc b y - rc b y₀| ≤ s + 1) :
    |(cidx b L s y).1 - (cidx b L s y₀).1| ≤ 3 ∧ |(cidx b L s y).2 - (cidx b L s y₀).2| ≤ 3 := by
  obtain ⟨a1, a2⟩ := ediv_bounds hL y.1
  obtain ⟨b1, b2⟩ := ediv_bounds hL y₀.1
  obtain ⟨c1, c2⟩ := floor_div_bounds hs (rc b y)
  obtain ⟨d1, d2⟩ := floor_div_bounds hs (rc b y₀)
  simp only [cidx]
  refine ⟨?_, ?_⟩
  · rw [abs_le] at hx ⊢
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    constructor
    · by_contra h
      push Not at h
      have : (y.1 / L + 3) * L ≤ y₀.1 / L * L := by
        exact Int.mul_le_mul_of_nonneg_right (by omega) hL'.le
      nlinarith
    · by_contra h
      push Not at h
      have : (y₀.1 / L + 3) * L ≤ y.1 / L * L := by
        exact Int.mul_le_mul_of_nonneg_right (by omega) hL'.le
      nlinarith
  · have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [abs_le] at hr ⊢
    constructor
    · by_contra h
      push Not at h
      have h' : (⌊rc b y / s⌋ : ℝ) + 3 ≤ ⌊rc b y₀ / s⌋ := by exact_mod_cast (by omega : _)
      have : ((⌊rc b y / s⌋ : ℝ) + 3) * s ≤ (⌊rc b y₀ / s⌋ : ℝ) * s :=
        mul_le_mul_of_nonneg_right h' (by linarith)
      nlinarith
    · by_contra h
      push Not at h
      have h' : (⌊rc b y₀ / s⌋ : ℝ) + 3 ≤ ⌊rc b y / s⌋ := by exact_mod_cast (by omega : _)
      have : ((⌊rc b y₀ / s⌋ : ℝ) + 3) * s ≤ (⌊rc b y / s⌋ : ℝ) * s :=
        mul_le_mul_of_nonneg_right h' (by linarith)
      nlinarith

theorem cidx_zero : cidx b L s 0 = 0 := by
  simp [cidx, rc]

end AhlbergHoffman.R413
