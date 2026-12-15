/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeOffDiagonalRoot
public import LeanPool.C173.C173Call34NativeBrightDark
import all LeanPool.C173.C173NativeProfileE1ScoreSeat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # C173 Native Spring Raw Word -/

public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call47

/-- At the true harmonic center the native normalized observed density
has empty-word value one, pointwise for its actual conditional kernel. -/
theorem native_spring_original_base_density
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    {H : ℝ} (hH : 0 ≤ H) (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (y : Call34.BrightPath H) :
    nativeGraphConditionalMixedJet G hH μ (harmonicGraphMatrix G α κ) T [] (α, κ, 0) y = 1 := by
  have h (p : StatePath ι H) :
      nativeGraphPathDensity G hH p (harmonicGraphMatrix G α κ) T (α, κ, 0) = 1 :=
    nativeGraphPathDensity_baseline_eq_one G hH hα hκ hT p
  unfold nativeGraphConditionalMixedJet
  simp only [nativeGraphPathMixedScore, NativeMixedScorePoly.score,
    NativeMixedScorePoly.eval, mul_one]
  simp only [h, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The original unprojected physical second spring direction is read
from exactly the normalized-density words used in the native B6 chart.
Given the *original* first shear for its root words, the quotient and
square-root product terms cancel rather than being discarded. This
identity does not yet evaluate the raw second density words. -/
theorem native_spring_original_raw_root_half
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    {H : ℝ} (hH : 0 ≤ H) (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (y : Call34.BrightPath H) (e : ℝ)
    (hK :
      nativeGraphConditionalMixedRootJet G hH μ (harmonicGraphMatrix G α κ) T
        [(0, 1, 0)] (α, κ, 0) y = 0)
    (hShear :
      nativeGraphConditionalMixedRootJet G hH μ (harmonicGraphMatrix G α κ) T
        [(0, 1, 0), (0, 0, 1)] (α, κ, 0) y =
      e * nativeGraphConditionalMixedRootJet G hH μ (harmonicGraphMatrix G α κ) T
        [(1, 0, 0)] (α, κ, 0) y) :
    let R w := nativeGraphConditionalMixedJet G hH μ (harmonicGraphMatrix G α κ) T w (α, κ, 0) y
    let F w := nativeGraphConditionalMixedRootJet G hH μ (harmonicGraphMatrix G α κ) T w (α, κ, 0) y
    F [(0, 1, 0), (0, 0, 1), (0, 0, 1)]/2-e * F [(1, 0, 0), (0, 0, 1)] =
      (R [(0, 1, 0), (0, 0, 1), (0, 0, 1)]/2-e * R [(1, 0, 0), (0, 0, 1)])/2 := by
  let R w := nativeGraphConditionalMixedJet G hH μ (harmonicGraphMatrix G α κ) T w (α, κ, 0) y
  let F w := nativeGraphConditionalMixedRootJet G hH μ (harmonicGraphMatrix G α κ) T w (α, κ, 0) y
  have h₀ : R [] = 1 := native_spring_original_base_density G hH μ hα hκ hT y
  have expand (w : List NativeGraphParams) : F w =
      (NativeMixedScorePoly.observedScore w).eval (fun _ => 0) (fun _ _ => 0) R := by
    unfold F nativeGraphConditionalMixedRootJet
    change √(R []) * (NativeMixedScorePoly.observedScore w).eval _ _ (fun j => R j/R []) = _
    simp only [h₀, Real.sqrt_one, div_one, one_mul]
  change F [(0, 1, 0)] = 0 at hK
  rw [expand] at hK
  simp only [NativeMixedScorePoly.observedScore, NativeMixedScorePoly.diff,
    NativeMixedScorePoly.eval, zero_add, mul_one] at hK
  have hrK : R [(0, 1, 0)] = 0 := by linarith
  change F [(0, 1, 0), (0, 0, 1)] = e * F [(1, 0, 0)] at hShear
  simp only [expand, NativeMixedScorePoly.observedScore, NativeMixedScorePoly.diff,
    NativeMixedScorePoly.eval, hrK, mul_zero, zero_mul, neg_zero, zero_add, add_zero,
      mul_one] at hShear
  have hrShear : R [(0, 1, 0), (0, 0, 1)] = e * R [(1, 0, 0)] := by linarith
  change F [(0, 1, 0), (0, 0, 1), (0, 0, 1)]/2-e * F [(1, 0, 0), (0, 0, 1)] =
      (R [(0, 1, 0), (0, 0, 1), (0, 0, 1)]/2-e * R [(1, 0, 0), (0, 0, 1)])/2
  simp only [expand, NativeMixedScorePoly.observedScore, NativeMixedScorePoly.diff,
    NativeMixedScorePoly.eval, hrK, hrShear, mul_zero, zero_mul, neg_zero, zero_add,
      add_zero, mul_one]
  ring

end C173.SpringBridge
