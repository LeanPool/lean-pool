/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ProfileRationalRightEnvelope
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-! # Eq14 Native Profile Helly -/

public section
noncomputable section
open Set Filter
open scoped Topology

namespace C181Broader

/-- From convergence at rationals, squeeze the original antitone samples
at every continuity point of the same right envelope. -/
theorem eq14_rational_profile_tendsto_at_continuity (B : ℝ)
    (f : ℕ → ℝ → ℝ) (g : ℚ → ℝ) (hg : ∀ q, g q ∈ Icc (0 : ℝ) B)
    (hAnti : Antitone g) (hf : ∀ j, Antitone (f j))
    (hr : ∀ q : ℚ, Tendsto (fun j : ℕ => f j (q : ℝ)) atTop (𝓝 (g q)))
    (x : ℝ) (hc : ContinuousAt (eq14RationalRightProfile g) x) :
    Tendsto (fun j : ℕ => f j x) atTop (𝓝 (eq14RationalRightProfile g x)) := by
  let h := eq14RationalRightProfile g
  change Tendsto (fun j : ℕ => f j x) atTop (𝓝 (h x))
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  have hdLeft : dist (x-δ / 2) x < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hδ]
  have hdRight : dist (x + δ / 2) x < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hδ]
  have hNearLeft : |h (x-δ / 2) - h x| < ε / 2 := by
    simpa only [Real.dist_eq] using hNear hdLeft
  have hNearRight : |h (x + δ / 2) - h x| < ε / 2 := by
    simpa only [Real.dist_eq] using hNear hdRight
  obtain ⟨qLeft, hqLeft₁, hqLeft₂⟩ := exists_rat_btwn (sub_lt_self x (half_pos hδ))
  obtain ⟨qRight, hqRight₁, hqRight₂⟩ := exists_rat_btwn (lt_add_of_pos_right x (half_pos hδ))
  have hTop : g qLeft ≤ h (x-δ / 2) :=
    le_csSup (eq14_rational_right_values_bdd g B hg _) ⟨qLeft, hqLeft₁, rfl⟩
  have hBottom : h (x + δ / 2) ≤ g qRight := by
    change sSup (g '' {q : ℚ | x + δ / 2 < (q : ℝ)}) ≤ g qRight
    apply csSup_le (eq14_rational_right_values_nonempty g _)
    rintro _ ⟨q, hq, rfl⟩
    exact hAnti (Rat.cast_le.mp (hqRight₂.le.trans hq.le))
  have hU : g qLeft < h x + ε := by
    have hu := (abs_lt.mp hNearLeft).2
    linarith only [hTop, hu, hε]
  have hL : h x-ε < g qRight := by
    have hl := (abs_lt.mp hNearRight).1
    linarith only [hBottom, hl, hε]
  filter_upwards [(hr qLeft).eventually_lt_const hU, (hr qRight).eventually_const_lt hL] with j
    hjU hjL
  rw [Real.dist_eq, abs_lt]
  have hfU : f j x ≤ f j (qLeft : ℝ) := hf j hqLeft₂.le
  have hfL : f j (qRight : ℝ) ≤ f j x := hf j hqRight₁.le
  exact ⟨by linarith only [hjL, hfL], by linarith only [hjU, hfU]⟩

/-- Helly subsequence for the physical profile class: bounded antitone
profiles supported up to depth C have one antitone, right-continuous
subsequential limit at each continuity point, with the same bounds and cutoff. -/
theorem eq14_native_profile_helly_subsequence (B C : ℝ) (f : ℕ → ℝ → ℝ)
    (hB : ∀ j t, f j t ∈ Icc (0 : ℝ) B) (hf : ∀ j, Antitone (f j))
    (hCut : ∀ j t, C ≤ t → f j t = 0) :
    ∃ (h : ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Antitone h ∧ (∀ t, h t ∈ Icc (0 : ℝ) B) ∧
      (∀ t, C ≤ t → h t = 0) ∧ (∀ t, ContinuousWithinAt h (Ici t) t) ∧
      ∀ t : ℝ, ContinuousAt h t → Tendsto (fun j : ℕ => f (φ j) t) atTop (𝓝 (h t)) := by
  obtain ⟨g, φ, hφ, ha, hg, hr⟩ := eq14_bounded_antitone_rational_subsequence B f hB hf
  let h := eq14RationalRightProfile g
  obtain ⟨hAnti, hBound, hRight⟩ := eq14_rational_right_profile_control g B hg
  have hg0 (q : ℚ) (hq : C ≤ (q : ℝ)) : g q = 0 := by
    have hc : Tendsto (fun j : ℕ => f (φ j) (q : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hCut (φ j) q hq).symm)
    exact tendsto_nhds_unique (hr q) hc
  refine ⟨h, φ, hφ, hAnti, hBound, ?_, hRight, ?_⟩
  · intro t ht
    refine le_antisymm ?_ (hBound t).1
    change sSup (g '' {q : ℚ | t < (q : ℝ)}) ≤ 0
    apply csSup_le (eq14_rational_right_values_nonempty g t)
    rintro _ ⟨q, hq, rfl⟩
    exact (hg0 q (ht.trans hq.le)).le
  · exact eq14_rational_profile_tendsto_at_continuity B (fun j => f (φ j)) g hg ha
      (fun j => hf (φ j)) hr

end C181Broader
