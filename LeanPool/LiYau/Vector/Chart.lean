/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import LeanPool.LiYau.Vector.Cost

/-! # Compact coordinate neighborhoods for smooth fields -/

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
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}
variable [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]

theorem coordinates (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] [I.Boundaryless]
    (e : E ≃L[ℝ] F) (x : X) :
    ∃ (φ : X → F) (ψ : F → X), CMDiff ∞ φ ∧ ContMDiffAt 𝓘(ℝ,F) I ∞ ψ (φ x) ∧
      ∀ᶠ z in 𝓝 x, ψ (φ z) = z := by
  let C := extChartAt I x
  have o := (chartAt H x).open_source
  have m := mem_chart_source H x
  obtain ⟨U,u,p,s,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=x)) o (singleton_subset_iff.mpr m)
  obtain ⟨W,w,j,t,_⟩ := exists_open_between_and_isCompact_closure k o s
  obtain ⟨g,c,_,l,r⟩ := exists_contMDiff_support_eq_eq_one_iff I w isClosed_closure j
  let φ : X → F := g • (e ∘ C)
  let ψ : F → X := C.symm ∘ e.symm
  have b : CMDiff ∞ φ := by
    intro z
    by_cases hz : z ∈ tsupport g
    · have a : z ∈ (chartAt H x).source := t (by rwa [tsupport,l] at hz)
      exact (c z).smul (e.toContinuousLinearMap.contMDiffAt.comp z
        (contMDiffAt_extChartAt' a))
    have i : φ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp [φ,hy]
    exact contMDiffAt_const.congr_of_eventuallyEq i
  have d : ∀ᶠ z in 𝓝 x, φ z = e (C z) ∧ ψ (φ z) = z := by
    filter_upwards [u.mem_nhds (p (mem_singleton x))] with z hz
    have q : φ z = e (C z) := by
      rw [show φ z = g z • e (C z) from rfl,(r z).mp (subset_closure hz),one_smul]
    refine ⟨q,?_⟩
    rw [q,show ψ (e (C z)) = C.symm (e.symm (e (C z))) from rfl,e.symm_apply_apply]
    apply C.left_inv
    rw [extChartAt_source]
    exact s (subset_closure hz)
  refine ⟨φ,ψ,b,?_,d.mono fun _ h => h.2⟩
  have a : ContMDiffAt 𝓘(ℝ,E) I ∞ C.symm (C x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt (extChartAt_target_mem_nhds x)
  have he : e.symm (φ x) = C x := by rw [d.self_of_nhds.1,e.symm_apply_apply]
  rw [← he] at a
  exact a.comp _ e.symm.toContinuousLinearMap.contMDiffAt


omit [Fintype ι] in
theorem neighborhood [Finite ι] (V : ι → Field I X) (x : X) (e : E ≃L[ℝ] F) :
    ∃ (φ : X → F) (K : Set X) (L : ι → ℝ), CMDiff ∞ φ ∧ IsCompact K ∧ x ∈ interior K ∧
      InjOn φ K ∧ ∀ z ∈ K, ∀ w ∈ K, ∀ i,
        ‖push φ (V i) z - push φ (V i) w‖ ≤ L i * ‖φ z - φ w‖ := by
  let := Fintype.ofFinite ι
  obtain ⟨φ,ψ,c,j,r⟩ := coordinates I e x
  have b (i : ι) : ContDiffAt ℝ 1 (push φ (V i) ∘ ψ) (φ x) :=
    (((push_smooth c (V i)) _).comp _ j).contDiffAt.of_le (by simp)
  choose L T t l using fun i => (b i).exists_lipschitzOnWith
  have m : ∀ᶠ z in 𝓝 x, ψ (φ z) = z ∧ ∀ i, φ z ∈ T i :=
    r.and (eventually_all.mpr fun i => (c.continuous.tendsto x).eventually (t i))
  obtain ⟨K,k,u,s⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr m)
  have h (z) (hz : z ∈ K) : ψ (φ z) = z ∧ ∀ i, φ z ∈ T i := interior_subset (s hz)
  refine ⟨φ,K,fun i => L i,c,k,u,?_,?_⟩
  · intro z hz w hw a
    exact (h z hz).1.symm.trans ((congrArg ψ a).trans (h w hw).1)
  intro z hz w hw i
  have q := (l i).dist_le_mul _ ((h z hz).2 i) _ ((h w hw).2 i)
  simpa only [Function.comp_apply,(h z hz).1,(h w hw).1,dist_eq_norm] using q

end VectorForm
end
end LiYau
