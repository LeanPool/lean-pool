/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CutNormSampling.SamplingLemma
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open HypergraphLimits MeasureTheory unitInterval

public theorem problem_vertexCutNorm_le_integral_arrayCutNorm_add :
    ∀ {V : Type*} {k : ℕ} [Fintype V], 1 < k → ∀ [Nonempty V]
      {K : (LowerFace (Fin k) k → I) → ℝ}, Measurable K → (∀ y, |K y| ≤ 1) →
      vertexCutNorm K ≤ (∫ x : LowerFace V k → I, arrayCutNorm (sampleArray K x)) +
        k ^ 2 / Fintype.card V :=
  vertexCutNorm_le_integral_arrayCutNorm_add

public theorem problem_abs_integral_arrayCutNorm_sub_le :
    ∀ {V : Type*} {k : ℕ} [Fintype V], 1 < k → ∀ [Nonempty V]
      {K : (LowerFace (Fin k) k → I) → ℝ}, Measurable K → (∀ y, |K y| ≤ 1) →
      |(∫ x : LowerFace V k → I, arrayCutNorm (sampleArray K x)) - vertexCutNorm K| ≤
        3 * k ^ 3 / (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) :=
  abs_integral_arrayCutNorm_sub_le

public theorem problem_measureReal_abs_arrayCutNorm_sub_ge_le :
    ∀ {V : Type*} {k : ℕ} [Fintype V], 1 < k → ∀ [Nonempty V]
      {K : (LowerFace (Fin k) k → I) → ℝ}, Measurable K → (∀ y, |K y| ≤ 1) →
      ∀ {ε : ℝ}, 0 ≤ ε →
      volume.real {x : LowerFace V k → I | 3 * k ^ 3 / (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) + ε ≤
        |arrayCutNorm (sampleArray K x) - vertexCutNorm K|} ≤
        2 * Real.exp (-ε ^ 2 * Fintype.card V / (2 * k ^ 2)) :=
  measureReal_abs_arrayCutNorm_sub_ge_le
