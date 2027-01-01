/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Dilation
public import LeanPool.LiYau.Vector.Subunit

/-! # Rescaling absolutely continuous curves by the differential -/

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
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}
variable {φ ψ : X → X} {a δ M : ℝ}

variable {γ : ℝ → X} {σ : ℝ → ℝ}

theorem Scales.speed (d : Scales V φ a) (p : 0 < a) {v : TangentSpace I x}
    (j : SpeedLE V x v r) : SpeedLE V (φ x) (mfderiv I I φ x v) (a*r) := by
  intro ξ m
  have b := j (a⁻¹ • ξ.comp (mfderiv I I φ x)) (by
    change (∑ i, (a⁻¹ * ξ (mfderiv I I φ x ((V i).val x)))^2) ≤ 1
    simp only [d.push,
      map_smul,smul_eq_mul,inv_mul_cancel_left₀ p.ne']
    exact m)
  change |a⁻¹ * ξ (mfderiv I I φ x v)| ≤ r at b
  simp only [
    abs_mul,abs_inv,abs_of_pos p] at b
  exact (inv_mul_le_iff₀ p).mp b

theorem Scales.path (d : Scales V φ a) (p : 0 < a) (c : ACPath V γ σ s t) :
    ACPath V (φ ∘ γ) (fun z => a*σ z) s t := by
  refine ⟨c.ordered,d.smooth.continuous.comp_continuousOn c.continuous,
    fun n ψ h => c.ac n (ψ ∘ φ) (h.comp d.smooth),c.integrable.const_mul _,?_⟩
  filter_upwards [c.speed] with z hz i
  obtain ⟨v,j,k⟩ := hz i
  refine ⟨_,?_,d.speed p k⟩
  have h := (((d.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z j)
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  change mfderiv I I φ (γ z) (r • v) = r • mfderiv I I φ (γ z) v
  rw [map_smul]

theorem Scales.dist_le (d : Scales V φ a) (p : 0 < a) (l : SubunitDistance V) (x y : X) :
    dist (φ x) (φ y) ≤ a * dist x y := by
  apply (div_le_iff₀' p).mp
  apply (l x y).2
  rintro r ⟨γ,σ,c,e,g,rfl⟩
  rw [div_le_iff₀' p,← intervalIntegral.integral_const_mul]
  exact (l _ _).1 ⟨_,_,d.path p c,congrArg φ e,congrArg φ g,rfl⟩

end VectorForm
end
end LiYau
