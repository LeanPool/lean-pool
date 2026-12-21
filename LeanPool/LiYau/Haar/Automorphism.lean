/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import LeanPool.LiYau.Haar.ChartBounds
public import LeanPool.LiYau.Haar.DetRate

/-! # The Haar modulus of a Lie group automorphism is the absolute determinant at one -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff Pointwise
namespace LiYau
noncomputable section
namespace HaarChart
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless]
  [FiniteDimensional ℝ E]
variable [IsTopologicalGroup X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
theorem char_image (T : X ≃ₜ* X) (S : Set X) :
    (Measure.haar : Measure X).real (T '' S)⁻¹ =
      (mulEquivHaarChar T : ℝ) * (Measure.haar : Measure X).real S⁻¹ := by
  have j : T ⁻¹' (T '' S)⁻¹ = S⁻¹ := by
    ext x
    change (T x)⁻¹ ∈ T '' S ↔ x⁻¹ ∈ S
    rw [← map_inv,T.injective.mem_set_image]
  have e := mulEquivHaarChar_smul_preimage Measure.haar (X:=(T '' S)⁻¹) T
  rw [j] at e
  unfold Measure.real
  rw [← e,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]

/-- A map expressed in the manifold chart at the group identity. -/
def atOne (I : ModelWithCorners ℝ E H) (T : X → X) (z : E) :=
  let e := extChartAt I (1:X)
  e (T (e.symm z))

theorem char_det (T : X ≃ₜ* X) (m : ContMDiff I I ∞ T) :
    (mulEquivHaarChar T : ℝ) =
      |(fderiv ℝ (atOne I T) (extChartAt I (1:X) 1)).det| := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := extChartAt I (1:X)
  let F := atOne I T
  have l : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (e 1) :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt (extChartAt_target_mem_nhds _)
  have j : T (e.symm (e 1)) = 1 := by rw [e.left_inv (mem_extChartAt_source _),map_one]
  have k : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F (e 1) := by
    have a : ContMDiffAt I 𝓘(ℝ,E) ∞ e (T (e.symm (e 1))) := by
      rw [j]
      exact contMDiffAt_extChartAt
    exact a.comp (g:=e) (f:=T ∘ e.symm) _ ((m _).comp _ l)
  have w : (T ∘ e.symm) ⁻¹' e.source ∈ 𝓝 (e 1) :=
    (T.continuous.continuousAt.comp l.continuousAt).preimage_mem_nhds (by
      change e.source ∈ 𝓝 (T (e.symm (e 1)))
      rw [j]
      exact extChartAt_source_mem_nhds _)
  obtain ⟨N,n,a,b,ha,hb,p⟩ := bounds (X:=X) Measure.haar Measure.addHaar I
  let U := N ∩ e.target ∩ (T ∘ e.symm) ⁻¹' e.source
  have u : U ∈ 𝓝 (e 1) := inter_mem (inter_mem n (extChartAt_target_mem_nhds _)) w
  have v : InjOn F U := fun x hx y hy t => e.symm.injOn hx.1.2 hy.1.2
    (T.injective (e.injOn hx.2 hy.2 t))
  have q : F (e 1) = e 1 := congrArg e j
  refine det_rate (V:=fun S => (Measure.haar : Measure X).real (e.symm '' S)⁻¹)
    u q ((contMDiffAt_iff_contDiffAt.mp k).of_le (by simp)) v
    (fun S s => p S (s.trans (inter_subset_left.trans inter_subset_left))) ?_ ha hb
    (mulEquivHaarChar T).coe_nonneg
  intro S s _
  have h : e.symm '' (F '' S) = T '' (e.symm '' S) := by
    rw [image_image,image_image]
    exact image_congr fun y hy => e.left_inv (s hy).2
  rw [h]
  exact char_image T _

end HaarChart
end
end LiYau
