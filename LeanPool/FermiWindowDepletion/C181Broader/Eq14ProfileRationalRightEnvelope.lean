/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ProfileRationalDiagonal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-! # Eq14 Profile Rational Right Envelope -/

public section
noncomputable section
open Set Filter
open scoped Topology

namespace C181Broader

/-- The right-continuous monotone envelope of the common rational
subsequence values, using a strict rational right cut. -/
@[expose] def eq14RationalRightProfile (g : ℚ → ℝ) (x : ℝ) : ℝ :=
  sSup (g '' {q : ℚ | x < (q : ℝ)})

theorem eq14_rational_right_values_nonempty (g : ℚ → ℝ) (x : ℝ) :
    (g '' {q : ℚ | x < (q : ℝ)}).Nonempty := by
  obtain ⟨q, hq, -⟩ := exists_rat_btwn (lt_add_of_pos_right x zero_lt_one)
  exact ⟨g q, q, hq, rfl⟩

theorem eq14_rational_right_values_bdd (g : ℚ → ℝ) (B : ℝ)
    (hg : ∀ q, g q ∈ Icc (0 : ℝ) B) (x : ℝ) :
    BddAbove (g '' {q : ℚ | x < (q : ℝ)}) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨q, -, rfl⟩
  exact (hg q).2

/-- The rational right envelope is bounded, antitone, and continuous
from the right at every real depth. -/
theorem eq14_rational_right_profile_control (g : ℚ → ℝ) (B : ℝ)
    (hg : ∀ q, g q ∈ Icc (0 : ℝ) B) :
    Antitone (eq14RationalRightProfile g) ∧
      (∀ x, eq14RationalRightProfile g x ∈ Icc (0 : ℝ) B) ∧
      ∀ x : ℝ, ContinuousWithinAt (eq14RationalRightProfile g) (Ici x) x := by
  let h := eq14RationalRightProfile g
  have hBdd := eq14_rational_right_values_bdd g B hg
  have hNE := eq14_rational_right_values_nonempty g
  have hAnti : Antitone h := by
    intro x y hxy
    change sSup (g '' {q : ℚ | y < (q : ℝ)}) ≤ sSup (g '' {q : ℚ | x < (q : ℝ)})
    apply csSup_le (hNE y)
    rintro _ ⟨q, hq, rfl⟩
    exact le_csSup (hBdd x) ⟨q, hxy.trans_lt hq, rfl⟩
  refine ⟨hAnti, ?_, ?_⟩
  · intro x
    obtain ⟨_, q, hq, rfl⟩ := hNE x
    exact ⟨(hg q).1.trans (le_csSup (hBdd x) ⟨q, hq, rfl⟩),
      csSup_le (hNE x) (fun _ ⟨r, _, e⟩ => e ▸ (hg r).2)⟩
  · intro x
    apply Metric.continuousWithinAt_iff.2
    intro ε hε
    have hLt : h x - ε < sSup (g '' {q : ℚ | x < (q : ℝ)}) := sub_lt_self _ hε
    obtain ⟨_, ⟨q, hq, rfl⟩, hNear⟩ := exists_lt_of_lt_csSup (hNE x) hLt
    refine ⟨(q : ℝ)-x, sub_pos.mpr hq, ?_⟩
    intro y hy hyDist
    change x ≤ y at hy
    have hyq : y < (q : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hyDist
      linarith only [hyDist]
    have hlo : g q ≤ h y := le_csSup (hBdd y) ⟨q, hyq, rfl⟩
    change dist (h y) (h x) < ε
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hAnti hy))]
    linarith only [hlo, hNear]

end C181Broader
