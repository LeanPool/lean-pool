/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Gamma

/-! # Integration by parts for the closure of a smooth diffusion symbol -/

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
variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
open FormData.IsDirichlet.HorizontalForm (smooth_bump)

omit [CompleteSpace F] in
theorem generator {a : F} (c : CMDiff ∞ f) (k : HasCompactSupport f)
    (e : ⇑(D.j a) =ᵐ[μ] f) :
    ∃ B : X → ℝ, Continuous B ∧ HasCompactSupport B ∧ ∀ b : F,
      D.energy a b = ∫ x, B x * D.j b x ∂μ := by
  obtain ⟨L,_,r⟩ := s.adjoint (A.grad c)
  obtain ⟨χ,U,d,l,o,j,w⟩ := smooth_bump I k.isCompact
  let B := L * χ
  have C : Continuous B := r.1.mul d.continuous
  have K : HasCompactSupport B := l.mul_left
  have m := C.memLp_of_hasCompactSupport (μ:=μ) (p:=2) K
  refine ⟨B,C,K,fun b => ?_⟩
  rw [← VectorForm.pairing m.coeFn_toLp]
  obtain ⟨u,i,t⟩ := p.seq b
  apply tendsto_nhds_unique_of_eventuallyEq (((D.energy a).continuous.tendsto b).comp t)
    (((D.j.continuous.tendsto b).comp t).inner tendsto_const_nhds)
  filter_upwards with n
  let v : X → ℝ := (u n).val
  have z : ⇑(D.j (h.coreLift (u n))) =ᵐ[μ] v := h.coreLift_ae _
  change D.energy a (h.coreLift (u n)) = inner ℝ (D.j (h.coreLift (u n))) (m.toLp B)
  rw [p.energy c k (i n) (u n).val.hasCompactSupport e z,VectorForm.pairing m.coeFn_toLp]
  have M (x : X) : A.pair f v x = VectorForm.horizontal (A.grad c) (χ*v) x := by
    by_cases b : x ∈ tsupport f
    · exact VectorForm.horizontal_congr (f:=v) (g:=χ*v) (A.grad c) ((o.eventually_mem (j b)).mono
        fun y q => by simp only [Pi.mul_apply,show χ y = 1 from w q,one_mul])
    change A.pair f v x = A.pair f (χ*v) x
    rw [A.pair_comm f v,A.pair_comm f (χ*v)]
    exact (VectorForm.off (A.grad (f:=v) (i n)) b).trans
      (VectorForm.off (A.grad (d.mul (i n))) b).symm
  change (∫ x, A.pair f v x ∂μ) = _
  simp_rw [M]
  rw [r.2 _ (d.mul (i n)) l.mul_right]
  apply integral_congr_ae
  filter_upwards [z] with x hx
  simp [B,hx,v,mul_assoc]

end IsClosure
end DiffusionSymbol
end
end LiYau
