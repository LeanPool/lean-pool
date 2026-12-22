/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Point

/-! # Folding a Euclidean space onto one or two pages -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}

/-- Place a nonnegative point on a page, using the distinguished page index on the spine. -/
def put (i : Fin N) (u : Flat d) (h : 0 ≤ u.snd) : Point N d where
  idx := if u.snd = 0 then ⟨0,Nat.zero_lt_of_lt i.isLt⟩ else i
  flat := u
  nonneg := h
  spine := by intro e; simp [e]

@[simp] theorem put_flat (i : Fin N) (a : 0 ≤ u.snd) : (put i u a).flat = u := rfl
@[simp] theorem put_self (x : Point N d) : put x.idx x.flat x.nonneg = x := by
  rcases x with ⟨i,u,a,b⟩
  by_cases e : u.snd = 0
  · have j : (⟨0,Nat.zero_lt_of_lt i.isLt⟩ : Fin N) = i := Fin.ext (b e).symm
    simp [put,e,j]
  simp [put,e]

theorem put_view (i j : Fin N) (a : 0 ≤ u.snd) :
    view (put i u a) j = if i = j then u else mirror u := by
  by_cases e : u.snd = 0
  · simp [view,mirror_fixed e]
  simp [view,put,e]

theorem put_dist (i j : Fin N) (a : 0 ≤ u.snd) (b : 0 ≤ v.snd) :
    dist (put i u a) (put j v b) = if i = j then dist u v else dist u (mirror v) := by
  rw [distance,put_flat,put_view,apply_ite (dist u)]
  by_cases e : u.snd = 0
  · have h := mirror_swap u v
    rw [mirror_fixed e] at h
    simp [← h]
  simp [put,e,eq_comm]

/-- Fold the two half-spaces of a flat page into the indicated pair of book pages. -/
def pair (i j : Fin N) (u : Flat d) : Point N d :=
  if h : 0 ≤ u.snd then put i u h else put j (mirror u) (by rw [mirror_snd]; linarith)

theorem pair_pos (i j : Fin N) (a : 0 ≤ u.snd) : pair i j u = put i u a := by simp [pair,a]

theorem pair_flip (i j : Fin N) (u : Flat d) : pair i j (mirror u) = pair j i u := by
  rcases lt_trichotomy u.snd 0 with a|a|a
  · simp [pair,a.not_ge,a.le]
  · rw [mirror_fixed a,pair_pos _ _ a.ge,pair_pos _ _ a.ge]
    apply view_injective
    ext1 k
    simp [put_view,mirror_fixed a]
  simp [pair,a.not_ge,a.le]

theorem pair_lip (i j : Fin N) : LipschitzWith 1 (pair (d := d) i j) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one,one_mul]
  unfold pair
  split <;> split <;> rw [put_dist]
  · simp
  · rw [mirror_mirror]
    split
    · simpa using mirror_gap (u := a) (v := mirror b) (by assumption) (by rw [mirror_snd];linarith)
    exact le_rfl
  · rw [mirror_swap,mirror_isometry.dist_eq]
    split
    · rw [← mirror_swap]
      simpa only [mirror_isometry.dist_eq] using mirror_gap (u := mirror a) (v :=
        b) (by rw [mirror_snd];linarith) (by assumption)
    exact le_rfl
  simp [mirror_isometry.dist_eq]

/-- Fold both half-spaces of a flat page into the same book page. -/
abbrev fold (i : Fin N) := pair (d := d) i i

end
end LiYau.Book
