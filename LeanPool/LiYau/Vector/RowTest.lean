/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeakDistributional
public import LeanPool.LiYau.Vector.KernelEquation

/-! # Differentiating a heat row against a moving test -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
variable {T : ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 μ}
local notation "L" => Ioo (0:ℝ) T
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "J" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (I.prod I)
variable {w : ℝ → X → ℝ} {x : X}
include B K

omit [μ.IsOpenPosMeasure] [I.Boundaryless] in
theorem moving_test (c : ContMDiff P 𝓘(ℝ, ℝ) ∞ w.uncurry) (k : HasCompactSupport w.uncurry)
    (j : 0 < t) (x : X) :
    HasDerivAt (fun s => ∫ y, p s x y * w s y ∂μ)
      (∫ y, adjointTest V A w (t,y) * p t x y ∂μ) t := by
  let U := Prod.snd '' tsupport w.uncurry
  have r : IsCompact U := k.image continuous_snd
  have z (s : ℝ) (y) (hy : y ∉ U) : w s y = 0 :=
    image_eq_zero_of_notMem_tsupport (f:=w.uncurry) (x:=(s,y)) (fun v => hy ⟨_,v,rfl⟩)
  obtain ⟨a,l,e⟩ := form_path μ V c r z
  let D := form μ V
  have h : HasDerivAt (fun s => inner ℝ (D.j (a s)) (K.row s x))
      (D.timeTest a t (K.formRow 0 t x)) t := by
    have d := D.j.hasFDerivAt.comp_hasDerivAt t
      ((l.differentiable (by simp) t).hasDerivAt)
    have m := d.inner ℝ (K.row_derivative j x)
    rw [FormData.timeTest_apply,K.formRow_equation 0 j,sub_neg_eq_add,add_comm]
    have r₁ : D.mass (deriv a t) (K.formRow 0 t x) = inner ℝ (D.j (deriv a t)) (K.row t x) := by
      change inner ℝ _ ((form μ V).j (K.formRow 0 t x)) = _
      rw [K.j_formRow 0 j,K.rowD_zero]
    rw [r₁]
    exact m
  have v : ⇑(D.j (K.formRow 0 t x)) =ᵐ[μ] p t x := by
    rw [K.j_formRow 0 j,K.rowD_zero]
    exact K.row_ae j x
  rw [test_pair B (f:=p t x) c r z l e (v.mono fun _ hx _ => hx)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds j] with s i
  exact K.pair_eq i x (e s)

end
end LiYau.VectorForm
