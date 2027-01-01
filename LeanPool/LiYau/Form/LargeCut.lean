/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.LargeCut
public import LeanPool.LiYau.Form.CutKernel
public import LeanPool.LiYau.Form.OperatorProduct
public import LeanPool.LiYau.Form.SliceMoment

/-! # Exhaustion by compactly supported functions in the generator domain -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable {χ g : X → ℝ} {M r : ℝ} {z : X}

/-- A compactly supported cutoff with a unit plateau and controlled spatial energy. -/
structure SpatialCut (z : X) (r M : ℝ) (χ g : X → ℝ) : Prop where
  cont : Continuous χ
  range : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  one : ∀ x ∈ ball z r, χ x = 1
  compact : HasCompactSupport χ
  lap : D.Laplacian χ g
  bound : ∀ᵐ x ∂μ, |g x| ≤ M
  grad : ∀ᵐ x ∂μ, Real.sqrt (h.localGamma d χ x) ≤ M

theorem SpatialCut.flat {U : Set X} {u : ℝ} (q : h.SpatialCut d z r M χ g)
    (o : IsOpen U) (e : ∀ x ∈ U, χ x = u) :
    ∀ᵐ x ∂μ, x ∈ U → g x = 0 ∧ h.localGamma d χ x = 0 := by
  apply (ae_restrict_iff' o.measurableSet).mp
  have E := h.localGamma_local d (f := χ) (g := fun _ => u) (c := 0) o
    (Eventually.of_forall fun x hx => by rw [e x hx,add_zero])
  filter_upwards [h.laplacian_local q.lap o e,E,ae_restrict_of_ae
    (h.localGamma_constant d u)] with x i j k using ⟨i,j.trans k⟩

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

theorem spatial_cuts (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ r in atTop, ∃ χ g, h.SpatialCut d z r M χ g := by
  let : Nonempty X := ⟨z⟩
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicCut h d m (K.rowBound_LY h d m hδ L)
  have e : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  let C := G.aΘ * (2 * 1 / 1) + G.bΘ * (Λ + A)
  let B := Real.sqrt (G.aΘ ^ 2 * (Λ + A))
  refine ⟨max 1 (max C B),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (16 * (Real.sqrt Λ * 2 + 2 * Real.sqrt (A*2)))] with r hr hR
  obtain ⟨χ,c,u,i,k,l,w⟩ := G.large_cut hA hΛ hδ e z (r := 2*r) (by positivity) (by linarith)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at i
  obtain ⟨g,j,_,v⟩ := (show D.GeneratorBound χ C from l).laplacian
  refine ⟨χ,g,c,u,i,k,j,v.mono fun _ hx =>
    hx.trans ((le_max_left C B).trans (le_max_right _ _)),?_⟩
  exact w.mono fun _ hx => (Real.sqrt_le_sqrt hx).trans
    ((le_max_right C B).trans (le_max_right _ _))
end Kernel
end
end LiYau.FormData.IsDirichlet
