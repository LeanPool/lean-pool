/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.TravelProjection

/-! # Absolutely continuous realization at the prescribed travel cost -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


theorem Travel.ac (h : Travel V x y r) :
    ∃ γ, ACPath V γ (fun _ => r) 0 1 ∧ γ 0 = x ∧ γ 1 = y := by
  obtain ⟨γ,S,k,g,a,c,b⟩ := h.path
  have p := h.nonneg
  have m : MapsTo (fun t => r*t) (Icc (0:ℝ) 1) (Icc 0 r) :=
    fun _ i => ⟨mul_nonneg p i.1,mul_le_of_le_one_right p i.2⟩
  let L : ℝ →L[ℝ] ℝ := r • (1 : ℝ →L[ℝ] ℝ)
  refine ⟨fun t => γ (r*t),⟨zero_le_one,c.comp L.continuous.continuousOn m,?_,
    intervalIntegrable_const,?_⟩,by simpa using g,by simpa using a⟩
  · intro n φ d
    obtain ⟨C,j⟩ := projected_lipschitz k c b d
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    · rw [uIcc_of_le zero_le_one]
      exact j.comp L.lipschitzWith.lipschitzOnWith m
  rcases p.eq_or_lt with rfl|p
  · simp only [zero_mul]
    refine Eventually.of_forall fun t _ => ⟨0,?_,fun ξ _ => by simp⟩
    exact (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (γ 0) t).congr_mfderiv
      (ContinuousLinearMap.smulRight_zero (1 : ℝ →L[ℝ] ℝ)).symm
  have f : ((fun t => r*t) ⁻¹' insert 0 (insert r S)).Finite :=
    ((k.insert r).insert 0).preimage (fun _ _ _ _ e => mul_left_cancel₀ p.ne' e)
  have z : ∀ᵐ t : ℝ, r*t ∉ insert 0 (insert r S) := by
    rw [ae_iff]
    simp only [not_not]
    exact f.measure_zero volume
  filter_upwards [z] with t o i
  simp only [mem_insert_iff,not_or] at o
  have u := m i
  obtain ⟨α,j,v⟩ := b (r*t) ⟨lt_of_le_of_ne u.1 (Ne.symm o.1),lt_of_le_of_ne u.2 o.2.1⟩ o.2.2
  exact v.rescale j p.le

end VectorForm
end
end LiYau
