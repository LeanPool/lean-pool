/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Space
public import LeanPool.LiYau.Vector.Bump

/-! # Closability and locality against smooth tests by integration by parts -/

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

theorem Test.parts (u : A.Test μ) {U : Set X} (o : IsOpen U) (k : tsupport u.val ⊆ U) :
    ∃ B : X → ℝ, CMDiff ∞ B ∧ HasCompactSupport B ∧ tsupport B ⊆ U ∧
      (∫ x, B x ∂μ) = 0 ∧ ∀ a : A.Space μ,
        (A.form μ).energy u a = ∫ x, B x * (A.form μ).j a x ∂μ := by
  obtain ⟨L,h,r⟩ := s.adjoint (A.grad u.smooth)
  obtain ⟨χ,d,l,j,_,w⟩ := bump I u.compact.isCompact o k
  let B := L * χ
  have C : CMDiff ∞ B := h.mul d
  have K : HasCompactSupport B := l.mul_left
  have m := C.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) K
  refine ⟨B,C,K,(tsupport_mul_subset_right.trans j),?_,fun a => ?_⟩
  · change (∫ x, L x * χ x ∂μ) = 0
    rw [← r.2 _ d l]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases b : x ∈ tsupport u.val
    · rw [VectorForm.horizontal_congr _ (w x b)]
      simp [VectorForm.horizontal,mvfderiv_const,Pi.one_def]
    change A.pair u.val χ x = 0
    rw [A.pair_comm]
    exact off (A.grad d) b
  rw [← VectorForm.pairing m.coeFn_toLp]
  obtain ⟨v,t⟩ := seq a
  apply tendsto_nhds_unique_of_eventuallyEq ((((A.form μ).energy u).continuous.tendsto a).comp t)
    ((((A.form μ).j.continuous.tendsto a).comp t).inner tendsto_const_nhds)
  filter_upwards with n
  let z := v n
  change (A.form μ).energy u z = inner ℝ ((A.form μ).j z) (m.toLp B)
  rw [u.energy_eq z,VectorForm.pairing m.coeFn_toLp]
  have M (x : X) : A.pair u.val z.val x = VectorForm.horizontal (A.grad u.smooth) (χ*z.val) x := by
    by_cases b : x ∈ tsupport u.val
    · exact VectorForm.horizontal_congr (f:=z.val) (g:=χ*z.val) (A.grad u.smooth)
        ((w _ b).mono fun y q => by simp [q])
    change A.pair u.val z.val x = A.pair u.val (χ*z.val) x
    rw [A.pair_comm u.val z.val,A.pair_comm u.val (χ*z.val)]
    exact (off (A.grad z.smooth) b).trans (off (A.grad (d.mul z.smooth)) b).symm
  simp_rw [M]
  rw [r.2 _ (d.mul z.smooth) l.mul_right]
  apply integral_congr_ae
  filter_upwards [z.ae] with x hx
  simp [B,hx,mul_assoc]

end DiffusionSymbol
end
end LiYau
