/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Nash.Cover

/-! # Summing local integral estimates on a separated net -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R t r s M : ℝ} {x y o : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

omit [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
theorem net_integral (hc : 1 ≤ c) (D : G.rowVolume R c) (hs : 0 < s) (j : s ≤ R)
    {S : Finset X} (hp : (↑S : Set X).Pairwise (fun a b => s ≤ dist a b))
    {f : X → ℝ} (i : Integrable f G.μ) (n : ∀ᵐ y ∂G.μ, 0 ≤ f y) :
    (∑ a ∈ S, ∫ y in ball a s, f y ∂G.μ) ≤ c^3 * ∫ y, f y ∂G.μ := by
  classical
  simp_rw [← integral_indicator measurableSet_ball]
  rw [← integral_finsetSum _ (fun a _ => i.indicator measurableSet_ball),← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ (fun a _ => i.indicator measurableSet_ball))
    (i.const_mul _)
  filter_upwards [n] with y hy
  let T := S.filter fun a => y ∈ ball a s
  have p := G.packing hc D hs j (x:=y) (S:=T)
    (hp.mono (by intro a ha;exact (Finset.mem_filter.mp ha).1))
    (fun a ha => (Finset.mem_filter.mp ha).2)
  change ∑ a ∈ S, (ball a s).indicator f y ≤ _
  simp only [Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right p hy

omit [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
theorem net_cover_integral {S : Finset X} (j : ∀ y ∈ ball o r, ∃ a ∈ S, y ∈ ball a s)
    {f : X → ℝ} (i : Integrable f G.μ) (n : ∀ᵐ y ∂G.μ, 0 ≤ f y) :
    (∫ y in ball o r, f y ∂G.μ) ≤ ∑ a ∈ S, ∫ y in ball a s, f y ∂G.μ := by
  simp_rw [← integral_indicator measurableSet_ball]
  rw [← integral_finsetSum _ (fun a _ => i.indicator measurableSet_ball)]
  apply integral_mono_ae (i.indicator measurableSet_ball)
    (integrable_finsetSum _ (fun a _ => i.indicator measurableSet_ball))
  filter_upwards [n] with y hy
  have b (a : X) (_ : a ∈ S) : 0 ≤ (ball a s).indicator f y :=
    by by_cases h : y ∈ ball a s <;> simp [h,hy]
  by_cases h : y ∈ ball o r
  · obtain ⟨a,ha,l⟩ := j y h
    rw [indicator_of_mem h]
    exact le_trans (le_of_eq (indicator_of_mem l f).symm) (Finset.single_le_sum b ha)
  rw [indicator_of_notMem h]
  exact Finset.sum_nonneg b

end ShortTimeKernel
end
end LiYau
