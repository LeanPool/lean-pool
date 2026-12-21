/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Continuum sheet extreme maximizers -/

@[expose] public section

open Set

namespace PathLaws.DL

/-- The seam points attaining the maximum of the two sheet pieces for endpoint
pair `p`. -/
def sheetSeamMaximizers (A B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Set ℝ :=
  {y | ∀ w, A (p.1, w) + B (w, p.2) ≤ A (p.1, y) + B (y, p.2)}

/-- Both extreme seam maximizers are increasing in the two endpoints, by the
quadrangle inequality in DOV Lemma 9.1 and the deterministic argument offered
after Proposition 9.2. -/
theorem exists_monotone_sheetSeam_extremes (A B : ℝ × ℝ → ℝ)
    (hA : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      A (x, y') + A (x', y) ≤ A (x, y) + A (x', y'))
    (hB : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      B (x, y') + B (x', y) ≤ B (x, y) + B (x', y'))
    (hc : ∀ p, IsCompact (sheetSeamMaximizers A B p))
    (hn : ∀ p, (sheetSeamMaximizers A B p).Nonempty) :
    ∃ left right : ℝ × ℝ → ℝ,
      Monotone left ∧ Monotone right ∧
      ∀ p, IsLeast (sheetSeamMaximizers A B p) (left p) ∧
        IsGreatest (sheetSeamMaximizers A B p) (right p) := by
  classical
  -- Compactness and nonemptiness give the least and greatest selections.
  have hl : ∀ p, ∃ y, IsLeast (sheetSeamMaximizers A B p) y := by
    intro p
    exact (hc p).exists_isLeast (hn p)
  have hr : ∀ p, ∃ y, IsGreatest (sheetSeamMaximizers A B p) y := by
    intro p
    exact (hc p).exists_isGreatest (hn p)
  choose left hleft using hl
  choose right hright using hr
  -- Crossing maximizers exchange their optimality when their seam order reverses.
  have cross {p q : ℝ × ℝ} (hpq : p ≤ q) {u v : ℝ}
      (hu : u ∈ sheetSeamMaximizers A B p)
      (hv : v ∈ sheetSeamMaximizers A B q) (hvu : v < u) :
      v ∈ sheetSeamMaximizers A B p ∧ u ∈ sheetSeamMaximizers A B q := by
    have hquadA := hA p.1 q.1 v u hpq.1 hvu.le
    have hquadB := hB v u p.2 q.2 hvu.le hpq.2
    have hpu : A (p.1, v) + B (v, p.2) ≤ A (p.1, u) + B (u, p.2) := hu v
    have hqv : A (q.1, u) + B (u, q.2) ≤ A (q.1, v) + B (v, q.2) := hv u
    -- Adding the sheet inequalities bounds the sum opposite to optimality.
    have hEqP : A (p.1, v) + B (v, p.2) = A (p.1, u) + B (u, p.2) := by
      linarith
    have hEqQ : A (q.1, u) + B (u, q.2) = A (q.1, v) + B (v, q.2) := by
      linarith
    constructor
    · intro w
      rw [hEqP]
      exact hu w
    · intro w
      rw [hEqQ]
      exact hv w
  refine ⟨left, right, ?_, ?_, ?_⟩
  -- A reversed least selection would force the opposite point into the earlier set.
  · intro p q hpq
    by_contra h
    have hlt : left q < left p := not_le.mp h
    have hxy := cross hpq (hleft p).1 (hleft q).1 hlt
    have hle : left p ≤ left q := (hleft p).2 hxy.1
    exact h hle
  -- The same exchange argument applies to greatest selections.
  · intro p q hpq
    by_contra h
    have hlt : right q < right p := not_le.mp h
    have hxy := cross hpq (hright p).1 (hright q).1 hlt
    have hle : right p ≤ right q := (hright q).2 hxy.2
    exact h hle
  · intro p
    exact ⟨hleft p, hright p⟩

/-- A continuous pair has a compact seam argmax set when its supplied global
maximum value is attained and all points matching that value are confined to
a bounded closed interval. The confinement premise is the all-maximizer
localization input used in DOV's stochastic composition setting (DOV
Proposition 9.2 and the subsequent all-maximizer localization argument). -/
theorem isCompact_sheetSeamMaximizers_of_bounded_attainment
    (A B : C(ℝ × ℝ, ℝ)) (p : ℝ × ℝ) (a b M : ℝ)
    (hupper : ∀ y, A (p.1, y) + B (y, p.2) ≤ M)
    (hattain : ∃ y ∈ Icc a b, A (p.1, y) + B (y, p.2) = M)
    (hconfined : ∀ y, A (p.1, y) + B (y, p.2) = M → y ∈ Icc a b) :
    IsCompact (sheetSeamMaximizers (fun z => A z) (fun z => B z) p) := by
  obtain ⟨y₀, hy₀I, hy₀⟩ := hattain
  -- The global upper bound and one attained value identify argmax with the level set.
  have hset : sheetSeamMaximizers (fun z => A z) (fun z => B z) p =
      {y | A (p.1, y) + B (y, p.2) = M} := by
    ext y
    constructor
    · intro hy
      have hmax := hy y₀
      change A (p.1, y₀) + B (y₀, p.2) ≤ A (p.1, y) + B (y, p.2) at hmax
      rw [hy₀] at hmax
      exact le_antisymm (hupper y) hmax
    · intro hy w
      change A (p.1, w) + B (w, p.2) ≤ A (p.1, y) + B (y, p.2)
      rw [hy]
      exact hupper w
  rw [hset]
  -- The level set is closed, and localization makes it a subset of `Icc a b`.
  have hclosed : IsClosed {y : ℝ | A (p.1, y) + B (y, p.2) = M} := by
    exact isClosed_eq (A.continuous.comp (continuous_const.prodMk continuous_id) |>.add
      (B.continuous.comp (continuous_id.prodMk continuous_const))) continuous_const
  apply IsCompact.of_isClosed_subset isCompact_Icc hclosed
  intro y hy
  exact hconfined y hy

end PathLaws.DL
