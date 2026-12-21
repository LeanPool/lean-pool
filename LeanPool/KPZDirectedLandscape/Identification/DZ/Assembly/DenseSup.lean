/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

import Mathlib.Topology.Instances.Rat
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Suprema of continuous functions over dense sets and running suprema

Real suprema `⨆ x, φ x` (Mathlib's convention: `0` when the range is unbounded above) of a
continuous `φ` are unchanged when `x` ranges over a dense set. The running supremum
`x ↦ ⨆ y ≤ x, g y` of a continuous `g` is continuous (it is identically `0` when unbounded).
These make the suprema in Dauvergne–Zhang's stationary horizon and metric compositions
measurable.
-/

public section

open Set Filter
open scoped Topology

namespace KPZIdentification.DZ

/-- Suprema of a continuous real function over a dense set equal its suprema, including the
unbounded convention. -/
theorem iSup_comp_eq_of_denseRange {X ι : Type*} [TopologicalSpace X] [Nonempty X] [Nonempty ι]
    {φ : X → ℝ} (hφ : Continuous φ) {e : ι → X} (he : DenseRange e) :
    ⨆ i, φ (e i) = ⨆ x, φ x := by
  have hle : ∀ c, (∀ i, φ (e i) ≤ c) → ∀ x, φ x ≤ c := by
    intro c hc x
    have hclosed : IsClosed {z | φ z ≤ c} := isClosed_le hφ continuous_const
    exact hclosed.closure_subset_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hc i) (he x)
  by_cases hb : BddAbove (range fun i => φ (e i))
  · have hb' : BddAbove (range φ) := by
      obtain ⟨c, hc⟩ := hb
      exact ⟨c, by rintro _ ⟨x, rfl⟩; exact hle c (fun i => hc (mem_range_self i)) x⟩
    refine le_antisymm (ciSup_le fun i => le_ciSup hb' (e i)) (ciSup_le fun x => ?_)
    exact hle _ (fun i => le_ciSup hb i) x
  · have hb' : ¬BddAbove (range φ) := fun h =>
      hb (h.mono (by rintro _ ⟨i, rfl⟩; exact mem_range_self _))
    rw [Real.iSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hb']

/-- Over `ℝ`, suprema of continuous functions are suprema over the rationals. -/
theorem iSup_rat_eq {φ : ℝ → ℝ} (hφ : Continuous φ) : ⨆ q : ℚ, φ q = ⨆ x, φ x :=
  iSup_comp_eq_of_denseRange hφ Rat.denseRange_cast

/-- The rationals clipped at `x` are dense in `(-∞, x]`. -/
theorem denseRange_ratClip (x : ℝ) :
    DenseRange fun q : ℚ => (⟨min (q : ℝ) x, min_le_right _ _⟩ : Iic x) := by
  refine Metric.denseRange_iff.mpr fun y r hr => ?_
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (y : ℝ) - r < y + r by linarith)
  refine ⟨q, ?_⟩
  change dist (y : ℝ) (min (q : ℝ) x) < r
  have hy : min (y : ℝ) x = y := min_eq_left y.property
  rw [Real.dist_eq, abs_sub_comm, ← hy]
  calc |min (q : ℝ) x - min (y : ℝ) x| ≤ max |(q : ℝ) - y| |x - x| := abs_min_sub_min_le_max _ _ _ _
    _ < r := by
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_lt]
      constructor <;> linarith

/-- The running supremum `⨆_{y ≤ x} g y` (real convention: `0` if unbounded). -/
@[expose] noncomputable def runSup (g : ℝ → ℝ) (x : ℝ) : ℝ := ⨆ y : Iic x, g y

theorem runSup_eq_rat {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    runSup g x = ⨆ q : ℚ, g (min (q : ℝ) x) :=
  (iSup_comp_eq_of_denseRange (φ := fun y : Iic x => g y) (hg.comp continuous_subtypeVal)
    (denseRange_ratClip x)).symm

theorem bddAbove_runSup_iff {g : ℝ → ℝ} (hg : Continuous g) (x x' : ℝ) :
    BddAbove (range fun y : Iic x => g y) ↔ BddAbove (range fun y : Iic x' => g y) := by
  have key : ∀ x x' : ℝ, x ≤ x' → BddAbove (range fun y : Iic x => g y) →
      BddAbove (range fun y : Iic x' => g y) := by
    intro x x' hxx' ⟨c, hc⟩
    obtain ⟨d, hd⟩ := (isCompact_Icc (a := x) (b := x')).bddAbove_image hg.continuousOn
    refine ⟨max c d, ?_⟩
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    rcases le_total y x with h | h
    · exact (hc ⟨⟨y, h⟩, rfl⟩).trans (le_max_left _ _)
    · exact (hd ⟨y, ⟨h, hy⟩, rfl⟩).trans (le_max_right _ _)
  have anti : ∀ x x' : ℝ, x ≤ x' → BddAbove (range fun y : Iic x' => g y) →
      BddAbove (range fun y : Iic x => g y) := by
    intro x x' hxx' h
    exact h.mono (by rintro _ ⟨⟨y, hy⟩, rfl⟩; exact ⟨⟨y, hy.trans hxx'⟩, rfl⟩)
  rcases le_total x x' with h | h
  · exact ⟨key x x' h, anti x x' h⟩
  · exact ⟨anti x' x h, key x' x h⟩

/-- **The running supremum of a continuous function is continuous.** -/
theorem continuous_runSup {g : ℝ → ℝ} (hg : Continuous g) : Continuous (runSup g) := by
  by_cases hb : BddAbove (range fun y : Iic (0 : ℝ) => g y)
  · have hbx : ∀ x, BddAbove (range fun y : Iic x => g y) :=
      fun x => (bddAbove_runSup_iff hg 0 x).mp hb
    have hge : ∀ x y, y ≤ x → g y ≤ runSup g x := fun x y hy =>
      le_ciSup (hbx x) (⟨y, hy⟩ : Iic x)
    refine Metric.continuous_iff.mpr fun x₀ ε hε => ?_
    obtain ⟨δ, hδ, hgδ⟩ := Metric.continuous_iff.mp hg x₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hgx₀ : g x₀ ≤ runSup g x₀ := hge x₀ x₀ le_rfl
    have hgx : g x ≤ runSup g x := hge x x le_rfl
    have hgxx₀ : |g x - g x₀| < ε / 3 := by
      have := hgδ x hx
      rwa [Real.dist_eq] at this
    -- every value up to `x` is below `runSup g x₀ + ε / 3`
    have h1 : runSup g x ≤ runSup g x₀ + ε / 3 := by
      refine ciSup_le fun ⟨y, hy⟩ => ?_
      rcases le_total y x₀ with h | h
      · linarith [hge x₀ y h]
      · have hyδ : dist y x₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          rw [Real.dist_eq, abs_lt] at hx
          constructor <;> linarith [mem_Iic.mp hy]
        have := hgδ y hyδ
        rw [Real.dist_eq, abs_lt] at this
        linarith
    -- every value up to `x₀` is below `runSup g x + 2ε/3`
    have h2 : runSup g x₀ ≤ runSup g x + 2 * (ε / 3) := by
      refine ciSup_le fun ⟨y, hy⟩ => ?_
      rcases le_total y x with h | h
      · linarith [hge x y h]
      · have hyδ : dist y x₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          rw [Real.dist_eq, abs_lt] at hx
          constructor <;> linarith [mem_Iic.mp hy]
        have := hgδ y hyδ
        rw [Real.dist_eq, abs_lt] at this
        rw [abs_lt] at hgxx₀
        linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hzero : ∀ x, runSup g x = 0 := fun x =>
      Real.iSup_of_not_bddAbove fun h => hb ((bddAbove_runSup_iff hg 0 x).mpr h)
    have : runSup g = fun _ => 0 := funext hzero
    rw [this]
    exact continuous_const

end KPZIdentification.DZ

end
