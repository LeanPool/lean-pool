/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Laplacian
public import LeanPool.LiYau.Form.WeakL2

/-! # The distributional heat equation for compactly supported tensor tests -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable {J L : Set ℝ} {O U : Set X} {u w : ℝ → X → ℝ}
include B

omit B [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] in
theorem laplace_off (V : ι → Field I X) (A : ι → X → ℝ)
    (z : x ∉ tsupport f) : laplace V A f x = 0 := by
  have d (i : ι) : horizontal (V i) (horizontal (V i) f) x = 0 :=
    off _ (fun h => z (closure_minimal (s:=Function.support (horizontal (V i) f))
      (fun _ hw => by_contra fun m => hw (off (V i) m)) (isClosed_tsupport f) h))
  simp [laplace,off _ z,d]

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem weak_tensor (h : (form μ V).Weak L U u) (o : IsOpen U) (k : IsCompact J)
    (b : OrdConnected J) (i : J ⊆ L)
    {ζ : ℝ → ℝ} (z : ContDiff ℝ ∞ ζ) (m : tsupport ζ ⊆ interior J)
    (c : CMDiff ∞ f) (p : HasCompactSupport f) (r : tsupport f ⊆ U) :
    (∫ s, deriv ζ s * ∫ y, u s y * f y ∂μ) =
      -(∫ s, ζ s * ∫ y, laplace V A f y * u s y ∂μ) := by
  obtain ⟨O,l,j,n,d⟩ := exists_open_between_and_isCompact_closure p.isCompact o r
  obtain ⟨a,⟨_,e⟩,q⟩ := h.2 J k b i O l d n
  obtain ⟨v,t⟩ := smooth_mem μ V c p
  have g : ⇑((form μ V).j v) =ᵐ[μ] f := t none
  have y : (form μ V).Test O v :=
    ⟨_,p.isCompact,j,g.mono fun _ hy hn => hy.trans (image_eq_zero_of_notMem_tsupport hn)⟩
  refine Eq.trans ?_ ((q ζ z m v y).trans ?_)
  · apply integral_congr_ae
    filter_upwards [e] with s hs
    by_cases hz : deriv ζ s = 0
    · simp [hz]
    have w := hs (interior_subset (m (tsupport_deriv_subset (subset_closure hz))))
    rw [FormData.mass_eq]
    congr 1
    apply integral_congr_ae
    filter_upwards [w,g] with x hx hy
    rw [hy]
    by_cases i : x ∈ tsupport f
    · rw [hx (j i)]
    rw [image_eq_zero_of_notMem_tsupport i,mul_zero,mul_zero]
  · rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [e] with s hs
    by_cases hz : ζ s = 0
    · simp [hz]
    have w := hs (interior_subset (m (subset_closure hz)))
    rw [(hV).symm,by_parts V A B c p g,mul_neg]
    congr 2
    apply integral_congr_ae
    filter_upwards [w] with x hx
    by_cases i : x ∈ tsupport f
    · rw [hx (j i)]
    rw [laplace_off V A i,zero_mul,zero_mul]

end VectorForm
end
end LiYau
