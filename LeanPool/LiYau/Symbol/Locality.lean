/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Injective
public import LeanPool.LiYau.Symbol.Multiplier

/-! # Strong locality for the completed symbol form -/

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

theorem localized {U : Set X} (o : IsOpen U) {b : A.Space μ}
    (t : (A.form μ).Test U b) :
    ∃ v : ℕ → A.Test μ, (∀ n, tsupport (v n).val ⊆ U) ∧
      Tendsto (fun n => (v n : A.Space μ)) atTop (𝓝 b) := by
  obtain ⟨K,k,l,y⟩ := t
  obtain ⟨χ,c,h,j,m,e⟩ := bump I k o l
  let u : A.Test μ := (⟨χ,c,h⟩ : ↥(A.tests μ))
  obtain ⟨T,r⟩ := u.multiplier
  obtain ⟨w,q⟩ := seq b
  let v := fun n => u.product (w n)
  have z : Tendsto (fun n => (v n : A.Space μ)) atTop (𝓝 (T b)) :=
    ((T.continuous.tendsto b).comp q).congr fun n => r _
  refine ⟨v,fun n => tsupport_mul_subset_left.trans j,?_⟩
  have a : T b = b := by
    apply injective s
    apply tendsto_nhds_unique (((A.form μ).j.continuous.tendsto _).comp z)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have d := ((A.form μ).j.continuous.tendsto _).comp q
    rw [tendsto_iff_norm_sub_tendsto_zero] at d
    apply squeeze_zero (fun _ => norm_nonneg _) _ d
    intro n
    apply Lp.norm_le_norm_of_ae_le
    let D := A.form μ
    filter_upwards [Lp.coeFn_sub (D.j (v n)) (D.j b),Lp.coeFn_sub (D.j (w n)) (D.j b),
      (v n).ae,(w n).ae,y] with x hx hy hv hw hb
    change ‖(D.j (v n) - D.j b) x‖ ≤ ‖(D.j (w n) - D.j b) x‖
    rw [hx,hy,Pi.sub_apply,Pi.sub_apply,hv,hw]
    change ‖χ x * (w n).val x - D.j b x‖ ≤ _
    by_cases i : x ∈ K
    · rw [show χ x = 1 from (e x i).self_of_nhds,one_mul]
    rw [show D.j b x = 0 from hb i,sub_zero,sub_zero,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (m x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (m x).2
  rwa [a] at z

theorem stronglyLocal {U : Set X} (o : IsOpen U) {a b : A.Space μ}
    (t : (A.form μ).Test U b) (r : ℝ)
    (e : ∀ᵐ x ∂μ, x ∈ U → (A.form μ).j a x = r) :
    (A.form μ).energy a b = 0 := by
  obtain ⟨v,j,p⟩ := localized s o t
  apply tendsto_nhds_unique_of_eventuallyEq ((((A.form μ).energy a).continuous.tendsto b).comp p)
    tendsto_const_nhds
  filter_upwards with n
  change (A.form μ).energy a (v n) = 0
  rw [← (v n).local_energy s o (j n) r e,energy,energy,real_inner_comm a,real_inner_comm
    ((A.form μ).j a)]

end DiffusionSymbol
end
end LiYau
