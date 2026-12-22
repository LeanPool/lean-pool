/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Core

/-! # Weak derivatives on the closed graph, including variable divergence -/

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

omit [MetricSpace X] [BorelSpace X] in
theorem pairing {u w : Lp ℝ 2 μ} (r : ⇑w =ᵐ[μ] g) :
    inner ℝ u w = ∫ x, g x * u x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [r] with x hx
  change w x * u x = _
  rw [hx]

variable [IsFiniteMeasureOnCompacts μ]

/-- Weak integration by parts. A represents the negative divergence relative to μ. -/
def Adjoint (μ : Measure X) (v : Field I X) (A : X → ℝ) : Prop :=
  Continuous A ∧ ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
    (∫ x, horizontal v f x ∂μ) = ∫ x, A x * f x ∂μ

/-- Each field in the family has a continuous formal adjoint coefficient. -/
def HasAdjoints (μ : Measure X) (V : ι → Field I X) : Prop :=
  ∀ i, ∃ A, Adjoint μ (V i) A

theorem distribution (a : Space μ V) (i : ι) (d : CMDiff ∞ g) (l : HasCompactSupport g)
    {A : X → ℝ} (div : Adjoint μ (V i) A) :
    (∫ x, g x * read μ V (some i) a x ∂μ) +
      (∫ x, horizontal (V i) g x * read μ V none a x ∂μ) =
    ∫ x, A x * g x * read μ V none a x ∂μ := by
  obtain ⟨b,r⟩ := smooth_mem μ V d l
  have q : ⇑(read μ V none b) =ᵐ[μ] g := r none
  have s : ⇑(read μ V (some i) b) =ᵐ[μ] horizontal (V i) g := r (some i)
  obtain ⟨u,e,t⟩ := seq a
  have m : MemLp (fun x => A x * g x) 2 μ :=
    (div.1.mul d.continuous).memLp_of_hasCompactSupport l.mul_left
  rw [← pairing q,← pairing s,← pairing m.coeFn_toLp]
  have T (j : Option ι) := ((read μ V j).continuous.tendsto a).comp t
  apply tendsto_nhds_unique_of_eventuallyEq
    (((T (some i)).inner (𝕜:=ℝ) tendsto_const_nhds).add
      ((T none).inner (𝕜:=ℝ) tendsto_const_nhds))
    ((T none).inner (𝕜:=ℝ) tendsto_const_nhds)
  filter_upwards with n
  obtain ⟨f,c,k,h⟩ := e n
  have p : ⇑(read μ V none (u n)) =ᵐ[μ] f := h none
  have z : ⇑(read μ V (some i) (u n)) =ᵐ[μ] horizontal (V i) f := h (some i)
  simp only [Function.comp_apply]
  rw [pairing q,pairing s,pairing m.coeFn_toLp,← integral_add]
  · convert div.2 (g*f) (d.mul c) l.mul_right using 1
    · apply integral_congr_ae
      filter_upwards [p,z] with x hx hy
      rw [hx,hy,horizontal_mul _ d c,mul_comm (horizontal _ _ x)]
    · apply integral_congr_ae
      filter_upwards [p] with x hx
      rw [hx,Pi.mul_apply,mul_assoc]
  · exact (d.continuous.memLp_of_hasCompactSupport (p:=2) l).integrable_mul
      (Lp.memLp _)
  · exact ((horizontal_continuous _ d).memLp_of_hasCompactSupport (p:=2)
      (compact _ l)).integrable_mul (Lp.memLp _)

end VectorForm
end
end LiYau
