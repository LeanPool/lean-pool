/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Basic
public import LeanPool.LiYau.Vector.Bump

/-! # A coordinate frame with globally smooth cutoff -/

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
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [I.Boundaryless]
open VectorField
local notation "J" => 𝓘(ℝ,E)
local notation "ι" => Fin (Module.finrank ℝ E)

theorem chart_field (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    (x : X) (v : E) :
    ∃ V : Field I X, ∀ᶠ y in 𝓝 x,
      mfderiv I J (extChartAt I x) y (V.val y) = v := by
  let e := extChartAt I x
  have o : IsOpen e.source := isOpen_extChartAt_source _
  have smooth (y : X) (hy : y ∈ e.source) : ContMDiffAt I J ∞ e y :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I:=I)])
  let w : (z : E) → TangentSpace J z := fun _ => v
  have a : ContMDiff J (J).tangent ∞ (fun z => (w z : TangentBundle J E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  obtain ⟨χ,c,_,k,_,r⟩ := bump I isCompact_singleton o
    (singleton_subset_iff.mpr (mem_extChartAt_source x))
  have b : ContMDiffOn I I.tangent ∞ (fun z => (mpullback I J e w z : TangentBundle I X))
      e.source := by
    intro z hz
    exact (ContMDiffAt.mpullback_vectorField_preimage (a (e z))
      (smooth _ hz) (isInvertible_mfderiv_extChartAt hz) (by simp)).contMDiffWithinAt
  refine ⟨⟨χ • mpullback I J e w,c.contMDiffOn.smul_section_of_tsupport o k b⟩,?_⟩
  filter_upwards [o.eventually_mem (mem_extChartAt_source x),r x (mem_singleton x)]
    with y hy h
  change mfderiv I J e y (χ y • mpullback I J e w y) = v
  rw [show χ y = 1 from h,one_smul,mpullback_apply]
  exact ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm

theorem chart_probe (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    (x : X) (L : E →L[ℝ] ℝ) :
    ∃ f : X → ℝ, CMDiff ∞ f ∧ ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      mvfderiv I f y v = L (mfderiv I J (extChartAt I x) y v) := by
  let e := extChartAt I x
  have o : IsOpen e.source := isOpen_extChartAt_source _
  have smooth (y : X) (hy : y ∈ e.source) : ContMDiffAt I J ∞ e y :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I:=I)])
  obtain ⟨χ,c,_,k,_,r⟩ := bump I isCompact_singleton o
    (singleton_subset_iff.mpr (mem_extChartAt_source x))
  refine ⟨χ * (L ∘ e),?_,?_⟩
  · intro y
    by_cases h : y ∈ tsupport χ
    · exact (c y).mul (L.contMDiffAt.comp y (smooth _ (k h)))
    apply contMDiffAt_const (c:=(0:ℝ)).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
    simp [hz]
  filter_upwards [o.eventually_mem (mem_extChartAt_source x),
    (r x (mem_singleton x)).eventually_nhds] with y hy h v
  have t : χ * (L ∘ e) =ᶠ[𝓝 y] L ∘ e :=
    h.mono fun z hz => by simp [hz]
  unfold mvfderiv
  rw [t.mfderiv_eq,mfderiv_comp y ((L.contMDiffAt (n:=∞)).mdifferentiableAt (by simp))
    ((smooth _ hy).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
  rfl

end DiffusionSymbol
end
end LiYau
