/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import LeanPool.LiYau.Vector.ContactLip
public import LeanPool.LiYau.Vector.Arc
public import LeanPool.LiYau.Vector.Chart

/-! # The contact inequality controls subunit oscillation
The function need only be continuous. -/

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
open LiYau.Envelope
variable {K T : Set X} {L : ι → ℝ} {γ : ℝ → X} {u w : ℝ}

variable [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]

theorem Contact.travel (p : Contact V f) (b : Continuous f) (q : Travel V x y r) :
    f x - f y ≤ r := by
  induction q with
  | join _ _ i j => linarith
  | @arc R γ a C d =>
    refine compare_interior a (b.comp_continuousOn C) ?_
    intro u hu
    obtain ⟨φ,K,L,c,k,m,i,l⟩ := neighborhood V (γ u) toEuclidean
    obtain ⟨T,t,h,s⟩ := exists_compact_subset isOpen_interior m
    have e : ∀ᶠ z in 𝓝 u, z ∈ Ioo 0 R ∧ γ z ∈ T :=
      (show ∀ᶠ z in 𝓝 u, z ∈ Ioo 0 R from isOpen_Ioo.mem_nhds hu).and
        ((C.continuousAt (Icc_mem_nhds hu.1 hu.2)).eventually (mem_interior_iff_mem_nhds.mp h))
    obtain ⟨δ,pδ,j⟩ := Metric.mem_nhds_iff.mp e
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u pδ)]
      with w hw ow
    have g (v) (hv : v ∈ Icc u w) : v ∈ Ioo 0 R ∧ γ v ∈ T := by
      apply j
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
      exact lt_of_le_of_lt (sub_le_sub_right hv.2 _) ((le_abs_self _).trans_lt
        (by simpa [mem_ball,Real.dist_eq] using ow : |w-u| < δ))
    exact arc_chart c k ⟨_,interior_subset m⟩ t s i l b p (show u < w from hw).le
      (C.mono (fun v hv => Ioo_subset_Icc_self (g v hv).1))
      (fun _ hv => (g _ hv).2) (fun v hv => d v (g _ (Ico_subset_Icc_self hv)).1)

theorem ControlDistance.contact_iff (h : ControlDistance V) (b : Continuous f) :
    Contact V f ↔ LipschitzWith 1 f := by
  refine ⟨fun p => LipschitzWith.of_dist_le_mul fun x y => ?_,h.contact⟩
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  have j (x y : X) : f x - f y ≤ dist x y :=
    (h x y).2 fun _ q => p.travel b q
  exact ⟨by linarith [j y x,dist_comm x y],j x y⟩

end VectorForm
end
end LiYau
