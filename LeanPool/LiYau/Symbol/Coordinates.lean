/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Basic
public import LeanPool.LiYau.Symbol.RootUniform

/-! # The coordinate quadratic form as a smooth family in point and direction -/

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
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {φ : X → G}
  {ψ : G → X} {v w : G}

/-- Turn a coordinate vector into a covector by differentiating the coordinate map. -/
def probe (φ : X → G) (x : X) : G →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) where
  toFun v := (innerSL ℝ v).comp (mvfderiv I φ x)
  map_add' u v := by ext; simp
  map_smul' t v := by ext; simp

/-- The bilinear form on coordinate vectors induced by the diffusion symbol. -/
def coordForm (φ : X → G) (x : X) : G →ₗ[ℝ] G →ₗ[ℝ] ℝ :=
  let L := probe (I:=I) φ x
  LinearMap.mk₂ ℝ (fun v w => L w (A.map x (L v)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

omit [IsManifold I ∞ X] in
theorem probe_eq (c : CMDiff ∞ φ) (x : X) (v : G) :
    probe (I:=I) φ x v = mvfderiv I ((innerSL ℝ v) ∘ φ) x := by
  have h : CMDiff ∞ (innerSL ℝ v) := (innerSL ℝ v).contMDiff
  ext u
  rw [mvfderiv_comp_apply _ ((h _).mdifferentiableAt (by simp))
    ((c x).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv,(innerSL ℝ v).hasFDerivAt.fderiv]
  rfl

theorem coord_nonneg (φ : X → G) (x : X) (v : G) :
    0 ≤ A.coordForm φ x v v := A.nonneg x (probe (I:=I) φ x v)

theorem coord_smooth (c : CMDiff ∞ φ) (v w : G) :
    CMDiff ∞ (fun x => A.coordForm φ x v w) := by
  have t (v : G) : CMDiff ∞ ((innerSL ℝ v) ∘ φ) := (innerSL ℝ v).contMDiff.comp c
  have d := VectorForm.smooth (A.grad (t v)) (t w)
  convert d using 1
  funext x
  change probe (I:=I) φ x w (A.map x (probe (I:=I) φ x v)) = _
  rw [probe_eq c,probe_eq c]
  rfl

variable [FiniteDimensional ℝ G]

theorem coord_expand (φ : X → G) (x : X) (v : G) :
    let b := Module.finBasis ℝ G
    A.coordForm φ x v v = ∑ i, ∑ j, b.coord i v * (b.coord j v * A.coordForm φ x (b i) (b j)) := by
  let b := Module.finBasis ℝ G
  let L := A.coordForm φ x
  have m : ∑ i, b.coord i v • b i = v := b.sum_repr v
  have e (u : G) : L u v = ∑ i, b.coord i v * L u (b i) := by
    conv => lhs; rw [← m]
    simp only [map_sum,map_smul,smul_eq_mul]
  change L v v = _
  conv => lhs; arg 1; rw [← m]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,e,Finset.mul_sum]
  rfl

theorem coord_joint (c : CMDiff ∞ φ) :
    ContMDiff (I.prod 𝓘(ℝ,G)) 𝓘(ℝ,ℝ) ∞ (fun z : X × G => A.coordForm φ z.1 z.2 z.2) := by
  let b := Module.finBasis ℝ G
  have d (i) : ContMDiff (I.prod 𝓘(ℝ,G)) 𝓘(ℝ,ℝ) ∞ (fun z : X × G => b.coord i z.2) :=
    (b.coord i).toContinuousLinearMap.contMDiff.comp contMDiff_snd
  simp_rw [A.coord_expand]
  exact ContMDiff.sum (fun i _ => ContMDiff.sum fun j _ =>
    (d i).mul ((d j).mul ((A.coord_smooth c (b i) (b j)).comp contMDiff_fst)))

end DiffusionSymbol
end
end LiYau
