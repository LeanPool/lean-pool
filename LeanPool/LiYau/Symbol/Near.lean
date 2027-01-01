/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Metric

/-! # Local domain and energy for data smooth near a compact set -/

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
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {D : FormData μ F} {h : D.IsDirichlet}
open FormData FormData.IsDirichlet
variable {A}

namespace IsClosure
variable (p : A.IsClosure h)
include p
variable [SigmaFinite μ]
open FormData.IsDirichlet.HorizontalForm (smooth_bump)

theorem near_compact {K : Set X} (k : IsCompact K)
    (c : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    D.LocalDomain K f ∧ ∀ᵐ x ∂μ, x ∈ K → h.localGamma p.dominant f x = A.pair f f x := by
  let U := interior {x | CMDiffAt ∞ f x}
  have j : K ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (c x hx)
  obtain ⟨χ,d,l,i,_,w⟩ := bump I k isOpen_interior j
  have b : CMDiff ∞ (χ * f) := by
    intro x
    by_cases m : x ∈ tsupport χ
    · exact (d x).mul (show CMDiffAt ∞ f x from interior_subset (i m))
    apply contMDiffAt_const (c:=(0:ℝ)).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp m] with y hy
    simp [hy]
  let V := interior {x | χ x = 1}
  have a : K ⊆ V := fun x hx => mem_interior_iff_mem_nhds.mpr (w _ hx)
  have e : EqOn f (χ*f) V := fun y hy => by
    rw [Pi.mul_apply,show χ y = 1 from interior_subset hy,one_mul]
  constructor
  · obtain ⟨v,r⟩ := p.mem b l.mul_right
    intro x hx
    refine ⟨V,isOpen_interior,a hx,v,?_⟩
    filter_upwards [r] with y hy hz
    exact hy.trans (e hz).symm
  have q := h.localGamma_local p.dominant (f:=f) (g:=χ*f) (c:=0)
    (show IsOpen V from isOpen_interior) (Eventually.of_forall fun y hy => by rw [e hy,add_zero])
  filter_upwards [(ae_restrict_iff' (show IsOpen V from isOpen_interior).measurableSet).mp q,
    p.gamma_smooth b] with x hx hy hz
  exact (hx (a hz)).trans (hy.trans (A.pair_congr
    (((show IsOpen V from isOpen_interior).eventually_mem (a hz)).mono fun _ m => (e m).symm)))

end IsClosure
end DiffusionSymbol
end
end LiYau
