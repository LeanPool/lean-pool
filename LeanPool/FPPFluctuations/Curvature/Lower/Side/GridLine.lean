/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.LineWinding
import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Strip
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum

/-! Extend a simple strip crossing by lattice rays lying outside the strip (pl:1504).
The construction and the winding-side argument are adapted from
`FPPFluctuations/Lattice/PowPatch/GridLine.lean`. -/

public section

namespace FPPCurvature

open AhlbergHoffman.Planar SimpleGraph

/-- Signed transverse height of the side boundary at distance `k`. -/
@[expose] def sideTailHeight (down : Bool) (k : ℤ) : ℤ := if down then -k else k

/-- Outside the strip, the ray alternates horizontal and vertical steps. The terminal ray can turn
downward. Both coordinates
have finite level sets, which permits the use of signed crossings after a quarter turn. -/
@[expose] def sideGridLine {n j y : ℤ}
    (down : Bool) (q : squareLattice.Walk (0, j) (n, y)) (k : ℤ) : ℤ × ℤ :=
  if k < 0 then ((k - 1) / 2, j + (k + 2) / 2)
  else if k ≤ (q.length : ℤ) then q.getVert k.toNat
  else (n + (k - (q.length : ℤ) + 1) / 2, y + sideTailHeight down ((k - (q.length : ℤ)) / 2))

theorem sideGridLine_at_index {n j y : ℤ} (down : Bool) (q : squareLattice.Walk (0, j) (n, y))
    {k : ℕ} (hk : k ≤ q.length) : sideGridLine down q k = q.getVert k := by
  simp [sideGridLine, hk]

theorem sideGridLine_index_of_column {n j y : ℤ} (down : Bool) (q : squareLattice.Walk (0, j) (n,
y))
    {k : ℤ} (hk : 0 ≤ (sideGridLine down q k).1 ∧ (sideGridLine down q k).1 ≤ n) :
    0 ≤ k ∧ k ≤ q.length := by
  unfold sideGridLine at hk
  split_ifs at hk <;> omega

theorem sideGridLine_isLine {n j y : ℤ} (down : Bool) (q : squareLattice.Walk (0, j) (n, y))
    (hq : q.IsPath) (hstrip : ∀ v ∈ q.support, 0 ≤ v.1 ∧ v.1 ≤ n) :
    IsLine squareLattice (sideGridLine down q) := by
  have hl (k : ℤ) (hk : k < 0) : sideGridLine down q k = ((k - 1) / 2, j + (k + 2) / 2) :=
    by simp only [sideGridLine, ite_eq_left hk]
  have hm (k : ℤ) (h₁ : 0 ≤ k) (h₂ : k ≤ q.length) :
      sideGridLine down q k = q.getVert k.toNat := by
    simp only [sideGridLine, not_lt.mpr h₁, ite_false, ite_eq_left h₂]
  have hr (k : ℤ) (hk : (q.length : ℤ) < k) :
      sideGridLine down q k = (n + (k - (q.length : ℤ) + 1) / 2, y + sideTailHeight down ((k -
      (q.length : ℤ)) / 2)) := by
    simp only [sideGridLine, not_lt.mpr (by omega : 0 ≤ k), ite_false, ite_eq_right hk.not_ge]
  constructor
  · intro k
    rcases lt_trichotomy k (-1) with hk | rfl | hk
    · rw [hl k (by omega), hl (k + 1) (by omega), squareLattice_adj_iff]
      omega
    · rw [hl (-1) (by omega), show (-1 : ℤ) + 1 = 0 by norm_num, hm 0 le_rfl (by omega)]
      simp [squareLattice_adj_iff]
    · obtain hk' | hk' | hk' := lt_trichotomy k (q.length : ℤ)
      · rw [hm k (by omega) hk'.le, hm (k + 1) (by omega) (by omega),
          show (k + 1).toNat = k.toNat + 1 by omega]
        exact q.adj_getVert_succ (by omega)
      · subst k
        rw [hm _ (by omega) le_rfl, hr _ (by omega)]
        simp [squareLattice_adj_iff, sideTailHeight]
      · rw [hr k hk', hr (k + 1) (by omega), squareLattice_adj_iff]
        unfold sideTailHeight
        split_ifs <;> omega
  · intro k l he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    by_cases hk : k < 0
    · rw [hl k hk] at h₁ h₂
      by_cases hl' : l < 0
      · rw [hl l hl'] at h₁ h₂
        omega
      · by_cases hm' : l ≤ (q.length : ℤ)
        · rw [hm l (by omega) hm'] at h₁
          have hh := (hstrip _ (Walk.getVert_mem_support q l.toNat)).1
          omega
        · rw [hr l (by omega)] at h₁
          have hn := (hstrip _ q.end_mem_support).1
          omega
    · by_cases hk' : k ≤ (q.length : ℤ)
      · have hkstrip := hstrip _ (Walk.getVert_mem_support q k.toNat)
        by_cases hl' : l < 0
        · rw [hm k (by omega) hk', hl l hl'] at h₁
          omega
        · by_cases hm' : l ≤ (q.length : ℤ)
          · rw [hm k (by omega) hk', hm l (by omega) hm'] at he
            have he' := hq.getVert_injOn (show k.toNat ≤ q.length by omega)
              (show l.toNat ≤ q.length by omega) he
            omega
          · rw [hm k (by omega) hk', hr l (by omega)] at h₁
            omega
      · rw [hr k (by omega)] at h₁ h₂
        by_cases hl' : l < 0
        · rw [hl l hl'] at h₁
          have hn := (hstrip _ q.end_mem_support).1
          omega
        · by_cases hm' : l ≤ (q.length : ℤ)
          · rw [hm l (by omega) hm'] at h₁
            have hh := (hstrip _ (Walk.getVert_mem_support q l.toNat)).2
            omega
          · rw [hr l (by omega)] at h₁ h₂
            unfold sideTailHeight at h₂
            split_ifs at h₂ <;> omega

/-- For a grid vertex in the strip, presence on the line is equivalent to presence on the
original walk. -/
theorem sideGridLine_mem_iff {n j y : ℤ} (down : Bool) (q : squareLattice.Walk (0, j) (n, y))
    {v : ℤ × ℤ} (hv : 0 ≤ v.1 ∧ v.1 ≤ n) :
    v ∈ Set.range (sideGridLine down q) ↔ v ∈ q.support := by
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only [sideGridLine] at hv ⊢
    split_ifs at hv ⊢ with hk hk'
    · omega
    · exact Walk.getVert_mem_support q _
    · omega
  · intro hv
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    exact ⟨k, sideGridLine_at_index down q hk⟩

/-- Both coordinate fibres of the extended line are finite. -/
theorem sideGridLine_coordinateFinite {n j y : ℤ} (down : Bool) (q : squareLattice.Walk (0, j) (n,
y))
    (a : ℤ) : {k : ℤ | (sideGridLine down q k).1 = a}.Finite ∧
      {k : ℤ | (sideGridLine down q k).2 = a}.Finite := by
  let R := 2 * (|n| + |j| + |y| + |a| + (q.length : ℤ) + 2)
  have hbounded {k : ℤ} (hk : (sideGridLine down q k).1 = a ∨ (sideGridLine down q k).2 = a) :
      k ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc]
    have hn : -|n| ≤ n ∧ n ≤ |n| := ⟨neg_abs_le n, le_abs_self n⟩
    have hj : -|j| ≤ j ∧ j ≤ |j| := ⟨neg_abs_le j, le_abs_self j⟩
    have hy : -|y| ≤ y ∧ y ≤ |y| := ⟨neg_abs_le y, le_abs_self y⟩
    have ha : -|a| ≤ a ∧ a ≤ |a| := ⟨neg_abs_le a, le_abs_self a⟩
    have hn₀ := abs_nonneg n
    have hj₀ := abs_nonneg j
    have hy₀ := abs_nonneg y
    have ha₀ := abs_nonneg a
    dsimp [sideGridLine] at hk
    split_ifs at hk with h₁ h₂
    · dsimp [R]
      rcases hk with hk | hk <;> omega
    · dsimp [R]
      omega
    · dsimp [R]
      rcases hk with hk | hk
      · omega
      · unfold sideTailHeight at hk
        split_ifs at hk <;> omega
  exact ⟨(Set.finite_Icc _ _).subset (fun _ hk => hbounded (Or.inl hk)),
    (Set.finite_Icc _ _).subset (fun _ hk => hbounded (Or.inr hk))⟩

/-- A lower start off the original crossing is on the right side of the extended line. -/
theorem sideGridLine_right_of_below {n i j y : ℤ} (down : Bool) (q : squareLattice.Walk (0, j) (n,
y))
    (hn : 0 ≤ n) (hstrip : ∀ v ∈ q.support, 0 ≤ v.1 ∧ v.1 ≤ n) (hij : i < j)
    (hi : (0, i) ∉ q.support) : IsRightOf (sideGridLine down q) (0, i) := by
  let ℓ := sideGridLine down q
  have hoff {b : ℤ} (hb : b < j) : ((-1 : ℤ), b) ∉ Set.range ℓ := by
    rintro ⟨k, hk⟩
    have h₁ := congrArg Prod.fst hk
    have h₂ := congrArg Prod.snd hk
    dsimp [ℓ, sideGridLine] at h₁ h₂
    split_ifs at h₁ h₂ with hh hq
    · omega
    · have h := (hstrip _ (Walk.getVert_mem_support q k.toNat)).1
      omega
    · omega
  let p := (hWalk i 0 (-1)).append (vWalk (-1) i (j - 1))
  refine ⟨-1, (-1, j - 1), ⟨?_, hoff (by omega), ?_⟩, p, ?_⟩
  · norm_num [ℓ, sideGridLine, squareLattice_adj_iff]
  · have h₁ : ℓ (-1) = (-1, j) := by norm_num [ℓ, sideGridLine]
    have h₂ : ℓ (-2) = (-2, j) := by norm_num [ℓ, sideGridLine]
    have h₃ : ℓ 0 = (0, j) := by simp [ℓ, sideGridLine]
    change CcwSBtw (ℓ (-2) - ℓ (-1)) ((-1, j - 1) - ℓ (-1)) (ℓ 0 - ℓ (-1))
    rw [h₁, h₂, h₃]
    have he₁ : ((-2 : ℤ), j) - (-1, j) = (-1, 0) := by ext <;> simp
    have he₂ : ((-1 : ℤ), j - 1) - (-1, j) = (0, -1) := by ext <;> simp
    have he₃ : ((0 : ℤ), j) - (-1, j) = (1, 0) := by ext <;> simp
    rw [he₁, he₂, he₃]
    decide
  · intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · obtain ⟨hy, h | h⟩ := mem_support_hWalk hv
      · omega
      · have hv' : v.1 = -1 ∨ v.1 = 0 := by omega
        rcases hv' with hv' | hv'
        · rw [show v = (-1, i) from Prod.ext hv' hy]
          exact hoff hij
        · rw [show v = (0, i) from Prod.ext hv' hy]
          exact fun hv => hi ((sideGridLine_mem_iff down q ⟨le_rfl, hn⟩).mp hv)
    · obtain ⟨hx, h | h⟩ := mem_support_vWalk hv
      · rw [show v = (-1, v.2) from Prod.ext hx rfl]
        exact hoff (by omega)
      · rw [show v = (-1, v.2) from Prod.ext hx rfl]
        exact hoff (by omega)

end FPPCurvature
