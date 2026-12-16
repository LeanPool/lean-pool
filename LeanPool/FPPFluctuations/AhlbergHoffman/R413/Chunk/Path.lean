/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.WalkCost
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.HEdge
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Lattice paths as vertex sequences

For the chunk argument a path is a vertex sequence `z : ℕ → ℤ × ℤ` with
`z k ~ z (k + 1)` for `k < n` (`IsLPath z n`); it is simple if `z` is injective on `[0, n]`.
The segment `[i, j]` has cost `segCost ω z i j = ∑_{i ≤ k < j} ω {z k, z (k + 1)}` and edge set
`segEdges z i j`. For a functional `g` on the lattice its defect is
`segDef ω g z i j = segCost - (g (z j) - g (z i))`; costs and defects are additive.

* `sum_segEdges`: on a simple path the cost of a segment is the sum over its edge set;
* `disjoint_segEdges`: segments of a simple path with disjoint index ranges have disjoint edge
  sets;
* `linZ m₀ a b y = m₀ y₁ + a (y₂ - b y₁)`, the functionals `f`, `f_±` on lattice points, and
  `segDef_step_ge`: a single step has defect at least `-max(|m₀ - a b|, |a|)` when `|b| ≤ 1`.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace AhlbergHoffman.R413

/-- The grid edge between two vertices (junk if they are not adjacent). -/
noncomputable def toEdge (x y : ℤ × ℤ) : Edge :=
  open Classical in if h : grid.Adj x y then ⟨s(x, y), h⟩ else hEdge 0

theorem coe_toEdge {x y : ℤ × ℤ} (h : grid.Adj x y) : (toEdge x y : Sym2 (ℤ × ℤ)) = s(x, y) := by
  rw [toEdge, dite_eq_left_of_eq_true (eq_true h)]

/-- A lattice path of length `n`. -/
def IsLPath (z : ℕ → ℤ × ℤ) (n : ℕ) : Prop := ∀ k < n, grid.Adj (z k) (z (k + 1))

/-- A path is simple on `[0, n]`. -/
def IsSimpleOn (z : ℕ → ℤ × ℤ) (n : ℕ) : Prop := ∀ i ≤ n, ∀ j ≤ n, z i = z j → i = j

/-- The cost of the segment `[i, j]`. -/
noncomputable def segCost (ω : Config) (z : ℕ → ℤ × ℤ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Ico i j, (ω (toEdge (z k) (z (k + 1))) : ℝ)

/-- The edge set of the segment `[i, j]`. -/
noncomputable def segEdges (z : ℕ → ℤ × ℤ) (i j : ℕ) : Finset Edge :=
  open Classical in (Ico i j).image fun k => toEdge (z k) (z (k + 1))

/-- The defect of the segment `[i, j]` with respect to `g`. -/
noncomputable def segDef (ω : Config) (g : ℤ × ℤ → ℝ) (z : ℕ → ℤ × ℤ) (i j : ℕ) : ℝ :=
  segCost ω z i j - (g (z j) - g (z i))

theorem segCost_nonneg (ω : Config) (z : ℕ → ℤ × ℤ) (i j : ℕ) : 0 ≤ segCost ω z i j :=
  sum_nonneg fun _ _ => NNReal.coe_nonneg _

@[simp] theorem segCost_self (ω : Config) (z : ℕ → ℤ × ℤ) (i : ℕ) : segCost ω z i i = 0 := by
  simp [segCost]

@[simp] theorem segDef_self (ω : Config) (g : ℤ × ℤ → ℝ) (z : ℕ → ℤ × ℤ) (i : ℕ) :
    segDef ω g z i i = 0 := by
  simp [segDef]

theorem segCost_add {ω : Config} {z : ℕ → ℤ × ℤ} {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    segCost ω z i j + segCost ω z j k = segCost ω z i k :=
  sum_Ico_consecutive _ hij hjk

theorem segDef_add {ω : Config} {g : ℤ × ℤ → ℝ} {z : ℕ → ℤ × ℤ} {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) : segDef ω g z i j + segDef ω g z j k = segDef ω g z i k := by
  rw [segDef, segDef, segDef, ← segCost_add hij hjk]
  ring

theorem segCost_mono {ω : Config} {z : ℕ → ℤ × ℤ} {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') :
    segCost ω z i j ≤ segCost ω z i' j' :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hi hj) fun _ _ _ => NNReal.coe_nonneg _

theorem segCost_succ (ω : Config) (z : ℕ → ℤ × ℤ) (k : ℕ) :
    segCost ω z k (k + 1) = ω (toEdge (z k) (z (k + 1))) := by
  simp [segCost]

/-! ### Simple paths: distinct edges -/

theorem toEdge_injOn {z : ℕ → ℤ × ℤ} {n : ℕ} (hz : IsLPath z n) (hs : IsSimpleOn z n) :
    Set.InjOn (fun k => toEdge (z k) (z (k + 1))) (Set.Iio n) := by
  intro k hk l hl h
  simp only [Set.mem_Iio] at hk hl
  have h' := congrArg (fun e : Edge => (e : Sym2 (ℤ × ℤ))) h
  simp only [coe_toEdge (hz k hk), coe_toEdge (hz l hl), Sym2.eq_iff] at h'
  rcases h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hs k (by omega) l (by omega) h1
  · have e1 := hs k (by omega) (l + 1) (by omega) h1
    have e2 := hs (k + 1) (by omega) l (by omega) h2
    omega

theorem sum_segEdges {z : ℕ → ℤ × ℤ} {n : ℕ} (hz : IsLPath z n) (hs : IsSimpleOn z n)
    (ω : Config) {i j : ℕ} (hj : j ≤ n) :
    ∑ e ∈ segEdges z i j, (ω e : ℝ) = segCost ω z i j := by
  classical
  rw [segEdges, sum_image]
  · rfl
  · intro k hk l hl h
    exact toEdge_injOn hz hs (Set.mem_Iio.2 (by simp at hk; omega))
      (Set.mem_Iio.2 (by simp at hl; omega)) h

theorem disjoint_segEdges {z : ℕ → ℤ × ℤ} {n : ℕ} (hz : IsLPath z n) (hs : IsSimpleOn z n)
    {i j i' j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ i' ∨ j' ≤ i) :
    Disjoint (segEdges z i j) (segEdges z i' j') := by
  classical
  rw [segEdges, segEdges, disjoint_left]
  intro e he he'
  simp only [mem_image, mem_Ico] at he he'
  obtain ⟨k, hk, rfl⟩ := he
  obtain ⟨l, hl, hkl⟩ := he'
  have := toEdge_injOn hz hs (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) hkl
  omega

/-! ### The lattice functionals -/

/-- `linZ m₀ a b y = m₀ x(y) + a r(y)` with `x(y) = y₁`, `r(y) = y₂ - b y₁`. -/
def linZ (m₀ a b : ℝ) (y : ℤ × ℤ) : ℝ := m₀ * y.1 + a * (y.2 - b * y.1)

/-- The transverse coordinate `r(y) = y₂ - b y₁`. -/
def rc (b : ℝ) (y : ℤ × ℤ) : ℝ := y.2 - b * y.1

theorem linZ_sub (m₀ a b : ℝ) (y y' : ℤ × ℤ) :
    linZ m₀ a b y' - linZ m₀ a b y = m₀ * (y'.1 - y.1 : ℤ) + a * (rc b y' - rc b y) := by
  simp only [linZ, rc]
  push_cast
  ring

theorem grid_adj_iff {x y : ℤ × ℤ} :
    grid.Adj x y ↔ (y = x + (1, 0) ∨ y = x + (0, 1) ∨ x = y + (1, 0) ∨ x = y + (0, 1)) := by
  simp only [grid, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h) <;> refine ⟨?_, ?_⟩ <;> subst h <;>
      simp [Prod.ext_iff]

theorem adj_fst_sub {x y : ℤ × ℤ} (h : grid.Adj x y) : |((y.1 - x.1 : ℤ) : ℝ)| ≤ 1 := by
  rcases grid_adj_iff.1 h with rfl | rfl | rfl | rfl <;> simp

theorem adj_rc_sub {b : ℝ} (hb : |b| ≤ 1) {x y : ℤ × ℤ} (h : grid.Adj x y) :
    |rc b y - rc b x| ≤ 1 := by
  have e : rc b y - rc b x = ((y.2 - x.2 : ℤ) : ℝ) - b * ((y.1 - x.1 : ℤ) : ℝ) := by
    simp only [rc]; push_cast; ring
  rw [e]
  rcases grid_adj_iff.1 h with rfl | rfl | rfl | rfl <;> simp [hb]

/-- The value of `linZ` on a unit step is at most `max(|m₀ - a b|, |a|)` in absolute value. -/
theorem abs_linZ_step_le (m₀ a b : ℝ) {x y : ℤ × ℤ} (h : grid.Adj x y) :
    |linZ m₀ a b y - linZ m₀ a b x| ≤ max |m₀ - a * b| |a| := by
  have e : linZ m₀ a b y - linZ m₀ a b x =
      (m₀ - a * b) * ((y.1 - x.1 : ℤ) : ℝ) + a * ((y.2 - x.2 : ℤ) : ℝ) := by
    simp only [linZ]; push_cast; ring
  rw [e]
  rcases grid_adj_iff.1 h with rfl | rfl | rfl | rfl <;> simp [abs_sub_comm]

/-- A single step has defect at least `-max(|m₀ - a b|, |a|)`. -/
theorem segDef_step_ge (ω : Config) (m₀ a b : ℝ) {z : ℕ → ℤ × ℤ} {k : ℕ}
    (h : grid.Adj (z k) (z (k + 1))) :
    -max |m₀ - a * b| |a| ≤ segDef ω (linZ m₀ a b) z k (k + 1) := by
  rw [segDef, segCost_succ]
  have h1 := abs_linZ_step_le m₀ a b h
  have h2 := NNReal.coe_nonneg (ω (toEdge (z k) (z (k + 1))))
  have h3 := (abs_le.1 h1).2
  linarith

end AhlbergHoffman.R413
