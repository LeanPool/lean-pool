/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Deterministic time reversal for a least concave majorant on a strip interval. -/

@[expose] public section
open Set
namespace PathLaws.DL

/-- Time reversal gives the left-to-right transfer in Corwin–Hammond Lemma 5.10:
the reflected path has a literal least concave majorant with the same Lipschitz
constant. This verifies the majorant hypotheses used in that transfer. -/
theorem ch_strip_leastConcaveMajorant_reverse (T : ℝ) (K : NNReal)
    (f g : ℝ → ℝ)
    (hg : ConcaveOn ℝ (Icc 0 T) g)
    (hfg : ∀ t ∈ Icc 0 T, f t ≤ g t)
    (hleast : ∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) v →
      (∀ t ∈ Icc 0 T, f t ≤ v t) → ∀ t ∈ Icc 0 T, g t ≤ v t)
    (hK : LipschitzWith K (fun t : Icc (0 : ℝ) T => g t)) :
    let fR := fun t : ℝ => f (T - t)
    let gR := fun t : ℝ => g (T - t)
    ConcaveOn ℝ (Icc 0 T) gR ∧
      (∀ t ∈ Icc 0 T, fR t ≤ gR t) ∧
      (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) v →
        (∀ t ∈ Icc 0 T, fR t ≤ v t) → ∀ t ∈ Icc 0 T, gR t ≤ v t) ∧
      LipschitzWith K (fun t : Icc (0 : ℝ) T => gR t) := by
  dsimp only
  -- Reflection sends each point of the interval back into the same interval.
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, T - t ∈ Icc 0 T := by
    intro t ht
    rcases ht with ⟨ht0, htT⟩
    exact ⟨by linarith, by linarith⟩
  -- The affine barycentric identity transfers concavity through reflection.
  have hreflect : ∀ {u : ℝ → ℝ}, ConcaveOn ℝ (Icc 0 T) u →
      ConcaveOn ℝ (Icc 0 T) (fun t => u (T - t)) := by
    intro u hu
    refine ⟨convex_Icc 0 T, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hu.2 (hmem x hx) (hmem y hy) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [show T - (a * x + b * y) = a * (T - x) + b * (T - y) by
      linear_combination -T * hab]
    exact h
  refine ⟨hreflect hg, ?_, ?_, ?_⟩
  · -- Domination is inherited by evaluating at the reflected point.
    intro t ht
    exact hfg (T - t) (hmem t ht)
  · -- Reflect a competing majorant back before using literal leastness.
    intro v hv hfv t ht
    have hv' : ConcaveOn ℝ (Icc 0 T) (fun s => v (T - s)) := hreflect hv
    have hmajor : ∀ s ∈ Icc (0 : ℝ) T, f s ≤ v (T - s) := by
      intro s hs
      have h := hfv (T - s) (hmem s hs)
      have hss : T - (T - s) = s := by ring
      simpa only [hss] using h
    have h := hleast (fun s => v (T - s)) hv' hmajor (T - t) (hmem t ht)
    have htt : T - (T - t) = t := by ring
    simpa only [htt] using h
  · -- Reflection preserves distances on the interval subtype, so K is unchanged.
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let xr : Icc (0 : ℝ) T := ⟨T - (x : ℝ), hmem _ x.property⟩
    let yr : Icc (0 : ℝ) T := ⟨T - (y : ℝ), hmem _ y.property⟩
    have hdist : dist xr yr = dist x y := by
      change dist (T - (x : ℝ)) (T - (y : ℝ)) = dist (x : ℝ) (y : ℝ)
      rw [Real.dist_eq, Real.dist_eq]
      calc
        |T - (x : ℝ) - (T - (y : ℝ))| = |(y : ℝ) - (x : ℝ)| := by
          congr 1
          ring
        _ = |(x : ℝ) - (y : ℝ)| := abs_sub_comm _ _
    change dist (g (T - (x : ℝ))) (g (T - (y : ℝ))) ≤
      (K : ℝ) * dist x y
    calc
      dist (g (T - (x : ℝ))) (g (T - (y : ℝ))) ≤ (K : ℝ) * dist xr yr := by
        simpa [xr, yr] using hK.dist_le_mul xr yr
      _ = (K : ℝ) * dist x y := by rw [hdist]

end PathLaws.DL
