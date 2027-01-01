/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Weight
public import LeanPool.LiYau.Symbol.Metric

/-! # Weighted smooth approximation of intrinsic cutoffs -/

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
variable [SigmaFinite μ]
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
open Comparison
variable {M B R : ℝ} {a b : F}

theorem close_test (a : F) (r : 0 < R) :
    ∃ (g : X → ℝ) (b : F), CMDiff ∞ g ∧ HasCompactSupport g ∧ ⇑(D.j b) =ᵐ[μ] g ∧
      ‖D.j a - D.j b‖ ≤ R ∧ ‖h.formSlope p.dominant b - h.formSlope p.dominant a‖ ≤ R := by
  obtain ⟨w,i,t⟩ := p.seq a
  have l := ((D.j.continuous.tendsto a).comp t)
  have m := (((h.formSlope_lipschitz p.dominant).continuous.tendsto a).comp t)
  obtain ⟨n,u,v⟩ := ((l.eventually (ball_mem_nhds _ r)).and
    (m.eventually (ball_mem_nhds _ r))).exists
  rw [dist_comm,dist_eq_norm] at u
  rw [dist_eq_norm] at v
  exact ⟨_,_,i n,(w n).val.hasCompactSupport,h.coreLift_ae _,u.le,v.le⟩

theorem weighted_norm (c : CMDiff ∞ g) (e : ⇑(D.j b) =ᵐ[μ] g)
    (i : ∀ᵐ x ∂μ, h.formGamma p.dominant a x ≤ R ^ 2)
    {w : X → ℝ} (y : Continuous w) (v : ∀ x, w x ^ 2 ≤ M ^ 2)
    (k : Integrable (fun x => w x ^ 2) μ) (z : (∫ x, w x ^ 2 ∂μ) ≤ B) :
    (∫ x, w x ^ 2 * A.pair g g x ∂μ) ≤
      2*B*R^2 + 2*M^2*‖h.formSlope p.dominant b - h.formSlope p.dominant a‖^2 := by
  have u := weight_le (φ:=fun x => w x ^ 2) (y.pow 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) v (EventuallyEq.rfl (f:=⇑(h.formSlope p.dominant b)) (l:=ae μ))
    (EventuallyEq.rfl (f:=⇑(h.formSlope p.dominant a)))
  have o : (∫ x, w x ^ 2 * h.formGamma p.dominant a x ∂μ) ≤ B * R^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right z (sq_nonneg _))
    rw [← integral_mul_const]
    apply integral_mono_ae (weight_mem (y.pow 2).aestronglyMeasurable
      (fun _ => sq_nonneg _) v (EventuallyEq.rfl (f:=⇑(h.formSlope p.dominant a))))
      (k.mul_const _)
    filter_upwards [i] with x hx
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have q : A.pair g g =ᵐ[μ] h.formGamma p.dominant b :=
    (p.gamma_smooth c).symm.trans (h.localGamma_global p.dominant e)
  refine le_trans (le_of_eq (integral_congr_ae (EventuallyEq.rfl.mul q))) (u.trans ?_)
  change 2 * (∫ x, w x ^ 2 * h.formGamma p.dominant a x ∂μ) + _ ≤ _
  linarith only [o]

theorem weighted_error (c : CMDiff ∞ g) (e : ⇑(D.j b) =ᵐ[μ] g)
    (i : ∀ᵐ x ∂μ, h.formGamma p.dominant a x ≤ R ^ 2)
    (j : ‖h.formSlope p.dominant b - h.formSlope p.dominant a‖ ≤ R)
    {w : X → ℝ} (y : Continuous w) (v : ∀ x, w x ^ 2 ≤ M ^ 2)
    (k : Integrable (fun x => w x ^ 2) μ) (z : (∫ x, w x ^ 2 ∂μ) ≤ B) :
    (∫ x, w x ^ 2 * A.pair g g x ∂μ) ≤ (2*B + 2*M^2)*R^2 := by
  refine (p.weighted_norm c e i y v k z).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) j 2)
    (sq_nonneg M)]

end IsClosure
end DiffusionSymbol
end
end LiYau
