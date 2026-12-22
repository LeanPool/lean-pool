/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IMS
public import LeanPool.LiYau.Form.JetWindow

/-! # Local form-norm domination for all heat kernel derivatives -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
variable {χ : X → ℝ} {M : F →L[ℝ] F} {o : X} {R : ℝ}
include K m

theorem localized_jet (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (k : ℕ) (ha : 0 < a) (ab : a < b) (bc : b < c)
    (l : LipschitzWith 1 χ) (u : ∀ x, |χ x| ≤ 1) (j : tsupport χ ⊆ ball o R)
    (e : ∀ f, ∀ᵐ x ∂μ, D.j (M f) x = χ x * D.j f x) :
    ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ y, ‖M (K.formRow k t y)‖ ≤ B * p c o y := by
  obtain ⟨C,hC,H⟩ := K.jet_window h d m hA hΛ hδ L k ha ab bc o R
  obtain ⟨D₀,hD,J⟩ := K.jet_window h d m hA hΛ hδ L (k+1) ha ab bc o R
  obtain ⟨r,G⟩ := h.intrinsic_rademacher d m isOpen_univ l.lipschitzOnWith
  simp only [Measure.restrict_univ,NNReal.coe_one,one_pow] at G
  have E := h.gamma_vanish d (χ := χ) (isClosed_tsupport χ).isOpen_compl
    (c := 0) (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  refine ⟨Real.sqrt (3*μ.real (ball o R)) * (C+D₀),?_⟩
  intro t ht y
  have pt := ha.trans_le ht.1
  have pc := K.pos _ ((ha.trans ab).trans bc) o y
  let v := K.formRow k t y
  let f := fun x => iteratedDeriv k (fun s => p s y x) t
  have V : ⇑(D.j v) =ᵐ[μ] f := K.point_version k pt y
  have W : ⇑(D.j (M v)) =ᵐ[μ] fun x => χ x * f x := by
    filter_upwards [e v,V] with x hx hy using hx.trans (congrArg (χ x * ·) hy)
  have Z : ⇑(D.j (M (M v))) =ᵐ[μ] fun x => χ x * (χ x * f x) := by
    filter_upwards [e (M v),W] with x hx hy using hx.trans (congrArg (χ x * ·) hy)
  rw [mul_assoc]
  refine h.localized_norm d isOpen_ball (h.intrinsic_ball_finite d m o R) r l.continuous
    (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@j _) hx))
    (E.mono fun _ he hx => he (mt (@j _) hx)) u G (K.jet_continuous h k pt y)
    V W Z (K.point_version (k+1) pt y) (K.formRow_equation k pt y _) (by positivity) ?_
  intro x hx
  rw [K.point_symm k pt y x,K.point_symm (k+1) pt y x,add_mul]
  exact ⟨(H t ht x (ball_subset_closedBall hx) y).trans (le_add_of_nonneg_right (by positivity)),
    (J t ht x (ball_subset_closedBall hx) y).trans (le_add_of_nonneg_left (by positivity))⟩
end Kernel
end
end LiYau.FormData.IsDirichlet
