/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Operator

/-! # The mixed second-order formula in a coordinate neighborhood -/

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
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s
local notation "Y" => VectorForm.horizontal
local notation "ι" => Fin (Module.finrank ℝ E)
variable [I.Boundaryless]

omit s [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem weighted_parts [IsLocallyFiniteMeasure μ] {v : Field I X} {B : X → ℝ}
    (a : Adjoint μ v B) (c : CMDiff ∞ f) (d : CMDiff ∞ g) (k : HasCompactSupport g) :
    (∫ x, f x * Y v g x ∂μ) = ∫ x, (B x * f x - Y v f x) * g x ∂μ := by
  have e := a.2 _ (c.mul d) k.mul_left
  simp_rw [VectorForm.horizontal_mul v c d,Pi.mul_apply,← mul_assoc,mul_comm (g _) (Y v f _)] at e
  have j :=
    ((VectorForm.horizontal_continuous v c).mul d.continuous).integrable_of_hasCompactSupport
    (μ:=μ) k.mul_left
  rw [integral_add (f:=fun x => f x * Y v g x) (g:=fun x => Y v f x * g x)
    ((c.continuous.mul (VectorForm.horizontal_continuous v d)).integrable_of_hasCompactSupport
    (VectorForm.compact v k).mul_left) j] at e
  simp_rw [sub_mul]
  rw [integral_sub (f:=fun x => B x * f x * g x) (g:=fun x => Y v f x * g x)
    (((a.1.mul c.continuous).mul d.continuous).integrable_of_hasCompactSupport
    k.mul_left) j]
  exact eq_sub_of_add_eq e

omit [I.Boundaryless] in
theorem op_mixed_near (x : X) :
    ∃ (V W : ι → Field I X) (B : ι → X → ℝ), (∀ i, CMDiff ∞ (B i)) ∧
      ∀ᶠ x in 𝓝 x, ∀ f : X → ℝ, CMDiff ∞ f →
      A.operator s f x = ∑ i, (Y (W i) (Y (V i) f) x - B i x * Y (V i) f x) := by
  have := s.locallyFinite
  obtain ⟨V,W,t⟩ := A.mixed x
  obtain ⟨U,l,o,m⟩ := _root_.mem_nhds_iff.mp t
  choose B b a using fun i => s.adjoint (W i)
  refine ⟨V,W,B,b,?_⟩
  filter_upwards [o.mem_nhds m] with x hx
  intro f c
  let G := fun i z => B i z * Y (V i) f z - Y (W i) (Y (V i) f) z
  have r (i) : CMDiff ∞ (G i) := ((b i).mul (VectorForm.smooth _ c)).sub (VectorForm.smooth _
    (VectorForm.smooth _ c))
  have C : CMDiff ∞ (fun z => ∑ i, G i z) :=
    contMDiff_finsetSum (f:=G) fun i _ => r i
  suffices A.operator s f x = -(∑ i, G i x) by
    simpa only [G,← Finset.sum_neg_distrib,neg_sub] using this
  apply A.op_local s o hx c C
  intro g d k j
  have e (y : X) : A.pair f g y = ∑ i, Y (V i) f y * Y (W i) g y := by
    by_cases q : y ∈ tsupport g
    · exact l (j q) f g
    change Y (A.grad c) g y = _
    simp [off _ q]
  simp_rw [e,Finset.sum_mul]
  rw [integral_finsetSum,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => weighted_parts (a i) (VectorForm.smooth _ c) d k
  · exact fun i _ => ((r i).continuous.mul d.continuous).integrable_of_hasCompactSupport k.mul_left
  · exact fun i _ => ((VectorForm.horizontal_continuous _ c).mul
      (VectorForm.horizontal_continuous _ d)).integrable_of_hasCompactSupport
        (VectorForm.compact _ k).mul_left

omit [I.Boundaryless] in
theorem op_mixed (x : X) :
    ∃ (V W : ι → Field I X) (B : ι → X → ℝ), ∀ f : X → ℝ, CMDiff ∞ f →
      A.operator s f x = ∑ i, (Y (W i) (Y (V i) f) x - B i x * Y (V i) f x) := by
  obtain ⟨V,W,B,_,e⟩ := A.op_mixed_near s x
  exact ⟨V,W,B,e.self_of_nhds⟩

end DiffusionSymbol
end
end LiYau
