/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.CubeParity

/-! Compactness turns simultaneous changes of sign into a fixed point. -/

@[expose] public noncomputable section
namespace BGT.Cube
open Finset

/-- The unit cube of real-valued functions on the coordinate type. -/
abbrev Box (ι : Type) := ↥(Set.Icc (0 : ι → ℝ) 1)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x y : Grid ι} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem coord (x : Box ι) (i : ι) : 0 ≤ x.val i ∧ x.val i ≤ 1 :=
  ⟨x.property.1 i, x.property.2 i⟩

/-- The point in the unit cube obtained from a lattice point by truncation and division by `n`. -/
def vertex (n : ℕ) (x : Grid ι) : Box ι :=
  ⟨fun i => (min (x i) n : ℕ) / (n : ℝ), by
    constructor
    · intro i
      change 0 ≤ (min (x i) n : ℕ) / (n : ℝ)
      positivity
    intro i
    change (min (x i) n : ℕ) / (n : ℝ) ≤ 1
    by_cases h : n = 0
    · simp [h]
    exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (min_le_right _ _))⟩

theorem close_vertices (np : 0 < n) (hx : x ∈ offsets univ n) (hy : y ∈ offsets univ 2) :
    dist (vertex n x) (vertex n (x + y)) ≤ 1 / (n : ℝ) := by
  rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]
  intro i
  have a : x i < n := by simpa using offset_mem.mp hx i
  have c : y i < 2 := by simpa using offset_mem.mp hy i
  dsimp only [vertex, Pi.add_apply]
  rw [min_eq_left a.le, min_eq_left (show x i + y i ≤ n by omega), Nat.cast_add,
    Real.dist_eq, ← sub_div, sub_add_cancel_left, abs_div, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Nat.cast_pos.mpr np)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show y i ≤ 1 by omega)) (by positivity)

omit [Fintype ι] [DecidableEq ι] in
theorem opposite {a b e : ℝ} (alt : a ≤ 0 ∧ 0 ≤ b ∨ b ≤ 0 ∧ 0 ≤ a)
    (close : dist a b < e) : dist a 0 < e := by
  rw [Real.dist_eq, abs_lt] at close
  rw [Real.dist_eq, sub_zero, abs_lt]
  rcases alt with ⟨h, g⟩|⟨h, g⟩ <;> constructor <;> linarith

variable (f : Box ι → (ι → ℝ))
    (hf : Continuous f) (self : ∀ x : Box ι, f x ∈ Set.Icc (0 : ι → ℝ) 1)

omit [DecidableEq ι] in
include hf self in
theorem approx {e : ℝ} (ep : 0 < e) : ∃ x : Box ι, dist (f x - x.val) 0 < e := by
  classical
  let g : Box ι → ι → ℝ := fun x => f x - x.val
  have cg : Continuous g := hf.sub continuous_subtype_val
  obtain ⟨δ, dp, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cg) e ep
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt dp
  let n := m + 1
  have np : 0 < n := Nat.succ_pos _
  let b : ι → Grid ι → ZMod 2 := fun i x =>
    if x i = 0 then 0 else if x i = n ∨ g (vertex n x) i < 0 then 1 else 0
  have lo (i : ι) (x : Grid ι) (h : x i = 0) : b i x = 0 := by simp [b, h]
  have hi (i : ι) (x : Grid ι) (h : x i = n) : b i x = 1 := by simp [b, h, np.ne']
  have spec (i : ι) (x : Grid ι) :
      b i x = 0 ∧ 0 ≤ g (vertex n x) i ∨ b i x = 1 ∧ g (vertex n x) i ≤ 0 := by
    by_cases a : x i = 0
    · left
      refine ⟨lo _ _ a, sub_nonneg.mpr ?_⟩
      have z : (vertex n x).val i = 0 := by simp [vertex, a]
      rw [z]
      exact (self _).1 i
    by_cases c : x i = n
    · right
      refine ⟨hi _ _ c, sub_nonpos.mpr ?_⟩
      have z : (vertex n x).val i = 1 := by simp [vertex, c, np.ne']
      rw [z]
      exact (self _).2 i
    by_cases d : g (vertex n x) i < 0
    · exact Or.inr ⟨by simp [b, a, d], d.le⟩
    exact Or.inl ⟨by simp [b, a, c, d], le_of_not_gt d⟩
  obtain ⟨x, hx, p⟩ := changing_cube lo hi
  refine ⟨vertex n x, (dist_pi_lt_iff ep).mpr ?_⟩
  intro i
  obtain ⟨y, hy, ne⟩ := p i
  have z : 1 / (n : ℝ) < δ := by simpa [n] using hm
  have t := (dist_pi_lt_iff ep).mp (h ((close_vertices np hx hy).trans_lt z)) i
  apply opposite _ t
  rcases spec i x with ⟨a, c⟩|⟨a, c⟩ <;> rcases spec i (x + y) with ⟨d, k⟩|⟨d, k⟩
  · exact (ne (d.trans a.symm)).elim
  · exact Or.inr ⟨k, c⟩
  · exact Or.inl ⟨c, k⟩
  · exact (ne (d.trans a.symm)).elim

omit [Fintype ι] [DecidableEq ι] in
include hf self in
theorem fixed [Finite ι] : ∃ x : Box ι, f x = x.val := by
  classical
  let _ : Fintype ι := Fintype.ofFinite _
  let g : Box ι → ℝ := fun x => dist (f x - x.val) 0
  have cg : Continuous g := (hf.sub continuous_subtype_val).dist continuous_const
  have z : (Set.univ : Set (Box ι)).Nonempty :=
    ⟨⟨0, le_refl _, fun _ => zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨x, _, best⟩ := isCompact_univ.exists_isMinOn z cg.continuousOn
  use x
  by_contra h
  have pos : 0 < g x := dist_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨y, hy⟩ := approx f hf self pos
  exact hy.not_ge (best (Set.mem_univ y))

end BGT.Cube
