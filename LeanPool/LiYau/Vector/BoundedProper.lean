/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedKernel

/-! # Completeness of the travel metric for bounded systems -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
universe u
variable {E : Type u} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
local notation "J" => 𝓘(ℝ,E)
variable {V : ι → Field 𝓘(ℝ, E) E}

theorem BoundedSystem.lower (c : BoundedSystem V) (a : Accessible V) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, dist x y ≤ C * duration V x y := by
  choose M h using fun i => c i 0
  simp only [norm_iteratedFDeriv_zero] at h
  let C := √(∑ i, M i ^ 2) + 1
  have p : 0 < C := by unfold C; positivity
  refine ⟨C,p,fun x y => ?_⟩
  have j := a.infimum x y
  by_cases e : x = y
  · subst y; rw [dist_self]
    exact mul_nonneg p.le (j.2 fun _ k => Travel.nonneg k)
  obtain ⟨l,b,d⟩ := exists_dual_vector ℝ (x-y) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e))
  let f := C⁻¹ • l
  have m (z : E) : horizontalPair V f f z ≤ 1 := by
    have q (i) : horizontal (V i) f z = C⁻¹ * l (coordinateWord V (.leaf i) z) := by
      rw [horizontal,mvfderiv_eq_fderiv,f.fderiv]
      rfl
    simp only [horizontalPair,q,← sq,mul_pow,← Finset.mul_sum,inv_pow]
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    have w (i) : |l (coordinateWord V (.leaf i) z)| ≤ M i := by
      simpa [b] using (l.le_opNorm (coordinateWord V (.leaf i) z)).trans
        (by simpa [b] using h i z : ‖l‖ * ‖coordinateWord V (.leaf i) z‖ ≤ M i)
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      sq_le_sq.mpr ((w i).trans (le_abs_self _)))).trans ?_
    unfold C
    nlinarith [Real.sq_sqrt (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (M i))),
      Real.sqrt_nonneg (∑ i, M i ^ 2)]
  have l₁ := j.2 (show |f x - f y| ∈ lowerBounds {r | Travel V x y r} from
    fun _ k => Travel.bound k f.contDiff.contMDiff m)
  rw [← map_sub] at l₁
  change |C⁻¹ * l (x-y)| ≤ _ at l₁
  rw [d, RCLike.ofReal_real_eq_id, id_eq,
    abs_of_nonneg (by positivity),inv_mul_le_iff₀ p] at l₁
  rwa [dist_eq_norm]


theorem BoundedSystem.proper (c : BoundedSystem V) (a : Accessible V) :
    @ProperSpace E a.metric.toPseudoMetricSpace := by
  obtain ⟨C,p,h⟩ := c.lower a
  let D := fun (x:E) r => isCompact_closedBall x (C*r)
  have l (y x : E) (r : ℝ) (i : duration V y x ≤ r) : y ∈ closedBall x (C*r) :=
    mem_closedBall.mpr ((h y x).trans (mul_le_mul_of_nonneg_left i p.le))
  have aux (X : Type u) [MetricSpace X] (g : ∀ x : X, ∀ r : ℝ, IsCompact (closedBall x r)) :
      ProperSpace X := ⟨g⟩
  refine @aux E a.metric fun x r => ?_
  have t (X : Type u) [MetricSpace X] (x : X) (r : ℝ) : IsClosed (closedBall x r) :=
    isClosed_closedBall
  exact (D x r).of_isClosed_subset (@t E a.metric x r) (fun y i => l y x r i)

end
end LiYau.VectorForm
