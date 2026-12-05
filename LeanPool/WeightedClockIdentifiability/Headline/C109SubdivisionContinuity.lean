/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109SubdivisionSolve
public import LeanPool.WeightedClockIdentifiability.PhysicalRankOne

/-! Endpoint elimination gives a continuous extension at zero subdivision
scale of every marked or unmarked projected Green solve. The stationary
and backward potential calculations then use the same solved columns. -/

@[expose] public section

open Matrix C109SubdivisionMatrix C109SubdivisionSolve
open C109IsolatedIncidence (δ)
open scoped BigOperators

namespace C109SubdivisionContinuity

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The retained part of a regularized solve, extended to zero scale. -/
noncomputable def retainedSolve (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ)
    (col : H → ℝ) (z : ℝ) (ε : ℝ) : H → ℝ :=
  (effective S₀ u v ε a b)⁻¹ *ᵥ (col + correction u v ε a z)

/-- The full regularized solve, with the added component extending to zero. -/
noncomputable def solve (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ)
    (col : H → ℝ) (z : ℝ) (ε : ℝ) : H ⊕ Unit → ℝ :=
  let x := retainedSolve S₀ u v a b col z ε
  Sum.elim x (fun _ ↦ C109Subdivision.middle ε a b (x u) (x v) z)

theorem solve_actual (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ)
    (col : H → ℝ) (z : ℝ) (ε : ℝ) (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0)
    (hn : IsUnit (subdivided S₀ u v ε a b).det)
    (he : IsUnit (effective S₀ u v ε a b).det) :
    (subdivided S₀ u v ε a b)⁻¹ *ᵥ Sum.elim col (fun _ ↦ z) =
      solve S₀ u v a b col z ε :=
  inverse_column S₀ u v ε a b col z hε hd hn he

theorem solve_zero (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ) (col : H → ℝ) (z : ℝ) :
    solve S₀ u v a b col z 0 =
      Sum.elim ((effective S₀ u v 0 a b)⁻¹ *ᵥ (col + (fun i ↦ δ u i * z))) 0 := by
  funext i
  rcases i with i | i
  · change ((effective S₀ u v 0 a b)⁻¹ *ᵥ (col + correction u v 0 a z)) i = _
    have hc : correction u v 0 a z = fun i ↦ δ u i * z := by
      funext j
      simp [correction]
    rw [hc]
    rfl
  · simp [solve, C109Subdivision.middle]

theorem retained_continuous (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ)
    (col : H → ℝ) (z : ℝ) (h0 : (effective S₀ u v 0 a b).det ≠ 0) (i : H) :
    ContinuousAt (fun ε ↦ retainedSolve S₀ u v a b col z ε i) 0 := by
  have hg := effective_inverse_continuous S₀ u v a b h0
  unfold retainedSolve
  change ContinuousAt (fun ε ↦ ∑ j, (effective S₀ u v ε a b)⁻¹ i j *
    (col j + correction u v ε a z j)) 0
  apply tendsto_finsetSum
  intro j _
  apply ContinuousAt.mul
  · exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hg)
  · refine continuousAt_const.add ?_
    unfold correction
    have he : ContinuousAt (fun ε : ℝ ↦ ε * a) 0 :=
      continuousAt_id.mul continuousAt_const
    exact ((continuousAt_const.add (he.mul continuousAt_const)).mul continuousAt_const).div
      (continuousAt_const.add he) (by norm_num)

theorem solve_continuous (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ)
    (col : H → ℝ) (z : ℝ) (h0 : (effective S₀ u v 0 a b).det ≠ 0) (i : H ⊕ Unit) :
    ContinuousAt (fun ε ↦ solve S₀ u v a b col z ε i) 0 := by
  rcases i with i | i
  · exact retained_continuous S₀ u v a b col z h0 i
  · change ContinuousAt (fun ε ↦ C109Subdivision.middle ε a b
      (retainedSolve S₀ u v a b col z ε u) (retainedSolve S₀ u v a b col z ε v) z) 0
    unfold C109Subdivision.middle
    have hu := retained_continuous S₀ u v a b col z h0 u
    have hv := retained_continuous S₀ u v a b col z h0 v
    have hε : ContinuousAt (fun ε : ℝ ↦ ε) 0 := continuousAt_id
    exact (((hε.mul hu).add (((hε.pow 2).mul continuousAt_const).mul hv)).add
      ((hε.pow 2).mul continuousAt_const)).div
      (continuousAt_const.add (hε.mul continuousAt_const)) (by norm_num)

/-- Total unnormalized mass with no injection directly into the transient
vertex. The reciprocal is the sensor occupation. -/
noncomputable def total (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ)
    (inj : H → ℝ) (ε : ℝ) : ℝ :=
  1 + ∑ i, solve S₀ u v a b inj 0 ε i

theorem total_zero (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ) (inj : H → ℝ) :
    total S₀ u v a b inj 0 =
      CXS61.PhysicalRankOne.normalizer (effective S₀ u v 0 a b) inj := by
  unfold total CXS61.PhysicalRankOne.normalizer CXS61.PhysicalRankOne.injectionSolve
  rw [solve_zero, Fintype.sum_sum_type]
  simp only [mul_zero, Pi.add_def, add_zero, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    Finset.sum_const_zero]

theorem total_continuous (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ) (inj : H → ℝ)
    (h0 : (effective S₀ u v 0 a b).det ≠ 0) :
    ContinuousAt (total S₀ u v a b inj) 0 := by
  have hs : ContinuousAt (fun ε ↦ ∑ i, solve S₀ u v a b inj 0 ε i) 0 := by
    apply tendsto_finsetSum
    exact fun i _ ↦ solve_continuous S₀ u v a b inj 0 h0 i
  exact continuousAt_const.add hs

/-- For any forced incidence column, the edge potential is the sum of its
killed inverse solve, hence the extra component has no effect on its limit. -/
theorem potential_eq_sum {I : Type*} (S : Matrix H H ℝ) (U : Matrix H I ℝ) (e : I) :
    (CXS61.PhysicalRankOne.returnTime S ᵥ* U) e = ∑ i, (S⁻¹ *ᵥ fun j ↦ U j e) i := by
  unfold CXS61.PhysicalRankOne.returnTime
  change (∑ j, (∑ i, S⁻¹ i j) * U j e) = ∑ i, ∑ j, S⁻¹ i j * U j e
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

end C109SubdivisionContinuity

end
