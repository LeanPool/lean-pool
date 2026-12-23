/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.RationalSlopeExponents.PaperStatements
public import LeanPool.RationalSlopeExponents.RelativeExample
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair
open scoped BigOperators

public theorem problem_projection_theorem :
    ∀ {k : ℕ} (S : Finset Slopes.Information.Dir) (s : ℚ)
      (hinf : none ∈ S) (_ : some 0 ∈ S) (_ : some 1 ∈ S) (_ : S.card = k + 3),
      ∃ D σ, Slopes.Projections.LeastComplexity (Slopes.Projections.extra S) s D ∧
        IsLeast {a : ℝ | ∀ A : Slopes.Points, A.Nonempty →
          ((A.image (Slopes.Information.π (some s))).card : ℝ) ≤
          ((S.sup' ⟨none, hinf⟩ (fun r ↦ (A.image (Slopes.Information.π r)).card) : ℕ) : ℝ)^a} σ ∧
        IsLeast {a : ℝ | ∀ (Ω : Type) [Fintype Ω] (z : Ω → Slopes.Information.Pt) (w : Ω → ℝ),
          (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
          Slopes.Projections.projectedEntropy z w (some s) ≤
            a * S.sup' ⟨none, hinf⟩ (Slopes.Projections.projectedEntropy z w)} σ ∧
        1 / (360000 * ((k : ℝ) + 1)^2 * ((Nat.log 2 (4 * k + 2) : ℝ) + 3) * D) ≤ 2 - σ ∧
        2 - σ ≤ 6 * (3 * (k : ℝ) + 1) * Real.log 2 / D :=
  Slopes.Projections.projection_theorem

public theorem problem_unrestricted_range :
    ∀ {k D : ℕ} (_ : 0 < k) (_ : 0 < D),
      1 / (360000 * ((k : ℝ) + 1)^2 * ((Nat.log 2 (4 * k + 2) : ℝ) + 3) * D) ≤
        sInf (Slopes.Strips.deficits k D) ∧
      sInf (Slopes.Strips.deficits k D) ≤ 2 / ((k : ℝ) * D + 1) :=
  Slopes.Projections.unrestricted_range

public theorem problem_extremal_bounds :
    ∀ {D k : ℕ} (_ : 0 < k) (_ : 0 < D),
      sInf (Slopes.Strips.deficits k D) ≤ sInf (Slopes.Strips.powerDeficits k D) ∧
      sInf (Slopes.Strips.powerDeficits k D) ≤ 2 / ((k : ℝ) * D + 1) ∧
      1 / (92 * (k : ℝ) * D) ≤ sInf (Slopes.Strips.powerDeficits k D) :=
  Slopes.Projections.extremal_bounds

public theorem problem_no_uniform_constant :
    ∀ {c : ℝ} (_ : 0 < c) {D : ℕ} (_ : 0 < D),
      ∃ k : ℕ, 0 < k ∧ ∃ R s, Slopes.Strips.Instance k D R s ∧ 2 - Slopes.Total.SD R s < c / D :=
  Slopes.Projections.no_uniform_constant

public theorem problem_relative_example :
    ∀ (m : ℕ) (_ : 0 < m),
      let s := (2 : ℚ)^(2 * m)
      2 < s - 1 ∧ Slopes.Projections.LeastComplexity [2] s m ∧
        Slopes.Projections.LeastComplexity [s - 1] s 1 :=
  Slopes.Projections.relative_example
