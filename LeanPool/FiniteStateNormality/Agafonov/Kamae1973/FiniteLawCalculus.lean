/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Finite-law calculus for the block-painting argument

Finite `L¹` comparisons, expectations, variances, event masses, Chebyshev's
inequality, and a finite union bound used in the finite block-painting proof of
Kamae (1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- The unnormalized `L¹` distance between two finite real arrays. -/
noncomputable def finiteLOne {D : Type*} [Fintype D]
    (p q : D → ℝ) : ℝ :=
  ∑ d, |p d - q d|

/-- Reindex a finite law along an equivalence of its finite carrier. -/
noncomputable def reindexLaw {D E : Type*}
    (e : D ≃ E) (p : D → ℝ) : E → ℝ :=
  fun y => p (e.symm y)

/-- Expectation of a real observable under a finite real array. -/
noncomputable def finiteExpectation {Ω : Type*} [Fintype Ω]
    (p X : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * X ω

/-- Variance of a real observable under a finite real array. -/
noncomputable def finiteVariance {Ω : Type*} [Fintype Ω]
    (p X : Ω → ℝ) : ℝ :=
  finiteExpectation p (fun ω => (X ω - finiteExpectation p X) ^ 2)

/-- Mass of a decidable event under a finite real array. -/
def finiteEventMass {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] : ℝ :=
  ∑ ω, if E ω then p ω else 0

/-- Finite `L¹` distance is nonnegative, as used in the finite estimates for
Kamae (1973), Theorem 3, p. 139. -/
theorem finiteLOne_nonneg {D : Type*} [Fintype D]
    (p q : D → ℝ) :
    0 ≤ finiteLOne p q := by
  classical
  unfold finiteLOne
  exact Finset.sum_nonneg fun d _ => abs_nonneg (p d - q d)

/-- A finite array has zero `L¹` distance from itself. -/
theorem finiteLOne_self {D : Type*} [Fintype D]
    (p : D → ℝ) :
    finiteLOne p p = 0 := by
  classical
  simp [finiteLOne]

/-- Finite `L¹` distance is symmetric. -/
theorem finiteLOne_symm {D : Type*} [Fintype D]
    (p q : D → ℝ) :
    finiteLOne p q = finiteLOne q p := by
  classical
  unfold finiteLOne
  apply Finset.sum_congr rfl
  intro d _
  exact abs_sub_comm (p d) (q d)

/-- Finite `L¹` distance satisfies the triangle inequality. -/
theorem finiteLOne_triangle {D : Type*} [Fintype D]
    (p q r : D → ℝ) :
    finiteLOne p r ≤ finiteLOne p q + finiteLOne q r := by
  classical
  unfold finiteLOne
  calc
    (∑ d, |p d - r d|) ≤
        ∑ d, (|p d - q d| + |q d - r d|) := by
      exact Finset.sum_le_sum fun d _ => abs_sub_le (p d) (q d) (r d)
    _ = (∑ d, |p d - q d|) + ∑ d, |q d - r d| := by
      rw [Finset.sum_add_distrib]

/-- Every coordinate difference is bounded by the full finite `L¹` distance. -/
theorem abs_sub_le_finiteLOne {D : Type*} [Fintype D]
    (p q : D → ℝ) (d : D) :
    |p d - q d| ≤ finiteLOne p q := by
  classical
  unfold finiteLOne
  exact Finset.single_le_sum
    (f := fun e : D => |p e - q e|)
    (fun e _ => abs_nonneg (p e - q e))
    (Finset.mem_univ d)

/-- The unnormalized `L¹` distance between two finite probability vectors is at
most two. -/
theorem finiteLOne_le_two_of_probability {D : Type*} [Fintype D]
    (p q : D → ℝ)
    (hp0 : ∀ d, 0 ≤ p d) (hq0 : ∀ d, 0 ≤ q d)
    (hp1 : ∑ d, p d = 1) (hq1 : ∑ d, q d = 1) :
    finiteLOne p q ≤ 2 := by
  classical
  unfold finiteLOne
  calc
    (∑ d, |p d - q d|) ≤ ∑ d, (p d + q d) := by
      apply Finset.sum_le_sum
      intro d _
      exact abs_le.mpr
        ⟨by linarith [hp0 d, hq0 d], by linarith [hp0 d, hq0 d]⟩
    _ = (∑ d, p d) + ∑ d, q d := by
      rw [Finset.sum_add_distrib]
    _ = 2 := by
      linarith

/-- Reindexing both finite arrays along an equivalence preserves their `L¹`
distance. -/
theorem finiteLOne_reindex {D E : Type*} [Fintype D] [Fintype E]
    (e : D ≃ E) (p q : D → ℝ) :
    finiteLOne (reindexLaw e p) (reindexLaw e q) = finiteLOne p q := by
  classical
  unfold finiteLOne reindexLaw
  exact e.symm.sum_comp (fun d => |p d - q d|)

/-- Coordinatewise convergence on a finite carrier implies convergence to zero
in finite `L¹`; this is the finite-limit bridge used in the block-painting proof
of Kamae (1973), Theorem 3, p. 139. -/
theorem tendsto_finiteLOne_zero {D : Type*} [Fintype D]
    {p : ℕ → D → ℝ} {q : D → ℝ}
    (h : ∀ d, Tendsto (fun k => p k d) atTop (𝓝 (q d))) :
    Tendsto (fun k => finiteLOne (p k) q) atTop (𝓝 0) := by
  classical
  unfold finiteLOne
  have hcoord (d : D) :
      Tendsto (fun k => |p k d - q d|) atTop (𝓝 0) := by
    have hsub := (h d).sub (tendsto_const_nhds (x := q d))
    have habs := hsub.abs
    simpa only [sub_self, abs_zero] using habs
  have hsum := tendsto_finsetSum (Finset.univ : Finset D)
    (fun d _ => hcoord d)
  simpa using hsum

/-- Chebyshev's inequality for a finite probability vector, in the form used by
the finite concentration argument for Kamae (1973), Theorem 3, p. 139. -/
theorem finite_chebyshev {Ω : Type*} [Fintype Ω]
    (p X : Ω → ℝ)
    (hp0 : ∀ ω, 0 ≤ p ω) (_hp1 : ∑ ω, p ω = 1)
    {ε : ℝ} (hε : 0 < ε) :
    finiteEventMass p
        (fun ω => ε ≤ |X ω - finiteExpectation p X|) ≤
      finiteVariance p X / ε ^ 2 := by
  classical
  have hεsq : 0 < ε ^ 2 := pow_pos hε 2
  calc
    finiteEventMass p
        (fun ω => ε ≤ |X ω - finiteExpectation p X|) ≤
        ∑ ω, p ω * (X ω - finiteExpectation p X) ^ 2 / ε ^ 2 := by
      unfold finiteEventMass
      apply Finset.sum_le_sum
      intro ω _
      by_cases hω : ε ≤ |X ω - finiteExpectation p X|
      · rw [ite_eq_left hω]
        apply (le_div_iff₀ hεsq).2
        have hsq :
            ε ^ 2 ≤ (X ω - finiteExpectation p X) ^ 2 := by
          have habs :
              ε ^ 2 ≤ |X ω - finiteExpectation p X| ^ 2 :=
            (sq_le_sq₀ hε.le (abs_nonneg _)).2 hω
          simpa only [sq_abs] using habs
        exact mul_le_mul_of_nonneg_left hsq (hp0 ω)
      · rw [ite_eq_right hω]
        exact div_nonneg
          (mul_nonneg (hp0 ω) (sq_nonneg _)) hεsq.le
    _ = finiteVariance p X / ε ^ 2 := by
      unfold finiteVariance finiteExpectation
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]

/-- The mass of a finite union of events is at most the sum of their masses, as
used in the simultaneous finite estimates for Kamae (1973), Theorem 3,
p. 139. -/
theorem finiteEventMass_iUnion_le {I Ω : Type*}
    [Fintype I] [Fintype Ω]
    (p : Ω → ℝ) (hp0 : ∀ ω, 0 ≤ p ω)
    (E : I → Ω → Prop) [∀ i, DecidablePred (E i)] :
    finiteEventMass p (fun ω => ∃ i, E i ω) ≤
      ∑ i, finiteEventMass p (E i) := by
  classical
  unfold finiteEventMass
  calc
    (∑ ω, if (∃ i, E i ω) then p ω else 0) ≤
        ∑ ω, ∑ i, if E i ω then p ω else 0 := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hω : ∃ i, E i ω
      · rw [ite_eq_left hω]
        obtain ⟨i, hi⟩ := hω
        have hsingle :
            (if E i ω then p ω else 0) ≤
              ∑ j : I, if E j ω then p ω else 0 := by
          exact Finset.single_le_sum
            (f := fun j : I => if E j ω then p ω else 0)
            (fun j _ => by
              by_cases hj : E j ω
              · simpa [hj] using hp0 ω
              · simp [hj])
            (Finset.mem_univ i)
        simpa [hi] using hsingle
      · rw [ite_eq_right hω]
        exact Finset.sum_nonneg fun i _ => by
          by_cases hi : E i ω
          · simpa [hi] using hp0 ω
          · simp [hi]
    _ = ∑ i, ∑ ω, if E i ω then p ω else 0 := by
      rw [Finset.sum_comm]

end Agafonov.Kamae1973
