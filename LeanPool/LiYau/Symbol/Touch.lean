/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Generator
public import LeanPool.LiYau.Symbol.Perturb
public import LeanPool.LiYau.Symbol.LocalCap

/-! # The viscosity inequality from admissibility, by energy comparison -/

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
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]

theorem compact_touch (a : h.Admissible p.dominant f) (c : CMDiff ∞ g)
    (k : HasCompactSupport g) (j : f x = g x) (q : ∀ᶠ y in 𝓝 x, f y ≤ g y) :
    A.pair g g x ≤ 1 := by
  by_contra! R
  obtain ⟨U,l,o,i⟩ := _root_.mem_nhds_iff.mp
    (q.and (((A.pair_continuous c c).tendsto x).eventually (lt_mem_nhds R)))
  obtain ⟨φ,d,K,u,r,t⟩ := bump I isCompact_singleton o (singleton_subset_iff.mpr i)
  obtain ⟨v,e⟩ := p.mem c k
  obtain ⟨w,z⟩ := p.mem d K
  obtain ⟨L,C,H,b⟩ := p.generator s c k e
  obtain ⟨M,N,J,m⟩ := p.generator s d K z
  obtain ⟨δ,y,B⟩ := A.margin c d C N K.isCompact (fun _ hy => (l (u hy)).2)
  have E' : ⇑(D.j (v - δ • w)) =ᵐ[μ] lowerTest g φ δ := by
    rw [map_sub,map_smul]
    filter_upwards [e,z,Lp.coeFn_sub (D.j v) (δ • D.j w),Lp.coeFn_smul δ (D.j w)]
      with x e' z' a' b'
    apply a'.trans
    rw [Pi.sub_apply,b',Pi.smul_apply,smul_eq_mul,e',z']
    rfl
  have F' (a : F) : D.energy (v - δ • w) a =
      ∫ x, (L x - δ*M x)*D.j a x ∂μ := by
    have L' := C.memLp_of_hasCompactSupport (p:=2) (μ:=μ) H
    have M' := N.memLp_of_hasCompactSupport (p:=2) (μ:=μ) J
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,b,m,sub_mul,mul_assoc]
    have A₁ : Integrable (fun x => L x * D.j a x) μ := L'.integrable_mul (Lp.memLp _)
    have A₂ : Integrable (fun x => M x * D.j a x) μ := M'.integrable_mul (Lp.memLp _)
    rw [integral_sub A₁ (A₂.const_mul δ),integral_const_mul]
  have Z (a) (i : a ∈ U) (t : lowerTest g φ δ a < f a) : a ∈ tsupport φ := by
    apply subset_tsupport
    intro w
    change φ a = 0 at w
    simp [lowerTest,w] at t
    exact t.not_ge (l i).1
  refine no_local_cap a E' (lower_smooth c d δ).continuous
    (C.sub (continuous_const.mul N)) F' o K.isCompact u i ?_ Z ?_
  · have E : φ x = 1 := (t x (mem_singleton x)).self_of_nhds
    simp [lowerTest,E,j,y]
  filter_upwards [p.gamma_smooth (lower_smooth c d δ)] with a X' i' l'
  rw [X']
  apply B a (Z a i' l') _ (sub_nonneg.mpr l'.le)
  simp only [lowerTest,Pi.sub_apply,Pi.mul_apply]
  linarith [(l i').1,mul_le_of_le_one_right y.le (r a).2]

theorem touch (a : h.Admissible p.dominant f) (c : CMDiff ∞ g)
    (m : IsLocalMax (f - g) x) : A.pair g g x ≤ 1 := by
  obtain ⟨φ,U,d,k,o,j,t⟩ := smooth_bump I (isCompact_singleton (x:=x))
  let G := fun y => g y + (f-g) x
  have C : CMDiff ∞ G := c.add contMDiff_const
  have J : G =ᶠ[𝓝 x] φ * G :=
    (o.eventually_mem (j (mem_singleton x))).mono fun y i => by
      simp only [Pi.mul_apply,show φ y = 1 from t i,one_mul]
  have h' : A.pair (φ*G) (φ*G) x ≤ 1 := by
    apply p.compact_touch s a (d.mul C) k.mul_right
    · rw [← J.self_of_nhds]; simp [G]
    filter_upwards [m,J] with y H e
    rw [← e]
    exact sub_le_iff_le_add'.mp H
  rw [← A.pair_congr J] at h'
  have e : mvfderiv I G x = mvfderiv I g x := by
    change mvfderiv I (g + fun _ => (f-g) x) x = _
    rw [mvfderiv_add ((c x).mdifferentiableAt (by simp)) mdifferentiableAt_const]
    simp [mvfderiv_const]
  unfold pair at *
  rwa [e] at h'

end IsClosure
end DiffusionSymbol
end
end LiYau
