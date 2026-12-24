/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Parts

/-! # Locality with a smooth factor, and injectivity of the completed embedding -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s

theorem Test.local_energy (u : A.Test μ) {U : Set X} (o : IsOpen U)
    (k : tsupport u.val ⊆ U) {a : A.Space μ} (r : ℝ)
    (e : ∀ᵐ x ∂μ, x ∈ U → (A.form μ).j a x = r) :
    (A.form μ).energy u a = 0 := by
  obtain ⟨B,_,_,j,z,h⟩ := u.parts s o k
  rw [h,← zero_mul r,← z,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [e] with x hx
  by_cases b : x ∈ tsupport B
  · rw [hx (j b)]
  simp [image_eq_zero_of_notMem_tsupport b]

theorem injective (A : DiffusionSymbol I X) : Function.Injective (A.form μ).j := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a e
  have b : ∀ᵐ x ∂μ, x ∈ (univ : Set X) → (A.form μ).j a x = 0 := by
    rw [e]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx _
    exact hx
  obtain ⟨w,t⟩ := seq a
  apply inner_self_eq_zero (𝕜:=ℝ) |>.mp
  apply tendsto_nhds_unique_of_eventuallyEq
    (t.inner (tendsto_const_nhds (x:=a))) tendsto_const_nhds
  filter_upwards with n
  have z := (w n).local_energy s isOpen_univ (subset_univ _) 0 b
  rw [energy,e,inner_zero_right,sub_zero] at z
  exact z

end DiffusionSymbol
end
end LiYau
