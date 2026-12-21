/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.LogEnergy
public import LeanPool.LiYau.Regular.Small

/-! # Raising the infimum from a lower bound on half the ball -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Regularity
open Kernel
include m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel



variable {f : X → ℝ} {S : Set X}

/-- The persistence of a lower bound of a supersolution on a specified portion of a ball. -/
def Raise (R K : ℝ) : Prop :=
  ∀ {o : X} {r M : ℝ} {f : X → ℝ} {S : Set X}, 0 < r → r ≤ R → 0 ≤ M → M*r^2 ≤ 1 →
    Super h d (ball o (2*r)) f M → MeasurableSet S → S ⊆ ball o r →
    μ.real (ball o r)/2 ≤ μ.real S → (∀ᵐ x ∂μ, x ∈ S → K ≤ f x) →
      ∀ᵐ x ∂μ, x ∈ ball o (r/2) → 1/2 ≤ f x

omit m hc Dbl hC P [MetricSpace X] [MeasurableSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] [CompleteSpace X] in
theorem large_constant {η D : ℝ} (p : 0 < η) (q : 0 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ D < A^2/2 ∧ D ≤ A^2*η := by
  let A := √(2*D+D/η+1)
  have E : A^2 = 2*D+D/η+1 := sq_sqrt (by positivity)
  refine ⟨A,by unfold A; positivity,by linarith [show 0 ≤ D/η by positivity],?_⟩
  rw [← div_le_iff₀ p]
  linarith

theorem raise : ∃ K : ℝ, 1 ≤ K ∧ Raise h d R K := by
  obtain ⟨η,p,b⟩ := small h d m hc Dbl hC P
  obtain ⟨A,q,i,j⟩ := large_constant p (show 0 ≤ 24*C*c by positivity)
  refine ⟨exp (2*A+1),one_le_exp (by positivity),?_⟩
  intro o r M f S hr w l u H k s t e
  apply b hr w l u (Super.restrict h d H (ball_subset_ball (by linarith)))
  obtain ⟨a,E,L⟩ := log_energy h d m hr zero_lt_one l u H
  let G : BallData X := ⟨μ,inferInstance,h.intrinsic_ball_finite d m⟩
  let V := μ.real (ball o r)
  have v : 0 < V := G.V_pos o hr
  have B : μ.real (ball o (2*r)) ≤ c*V := G.volume_double hc Dbl hr w o
  have F₀ := h.intrinsic_ball_finite d m o r
  let : IsFiniteMeasure (μ.restrict (ball o r)) := isFiniteMeasure_restrict.mpr F₀.ne
  let z := ⨍ y in ball o r, D.j a y ∂μ
  let g := fun x => (D.j a x - z)^2
  have I : IntegrableOn g (ball o r) μ :=
    ((Lp.memLp (D.j a)).restrict (ball o r) |>.sub (memLp_const z)).integrable_sq
  have Q : (∫ x in ball o r, g x ∂μ) ≤ 24*C*c*V := by
    refine (P.real h d hC hr w o a F₀).trans ((mul_le_mul_of_nonneg_left
      (L.trans (mul_le_mul_of_nonneg_left B (by positivity))) (by positivity)).trans_eq ?_)
    field_simp
  have Z : 1 + A ≤ z := by
    by_contra! h₀
    have B₀ : A^2 * μ.real S ≤ 24*C*c*V := by
      refine (rectangle F₀ k s I ?_ (fun _ => sq_nonneg _)).trans Q
      filter_upwards [e,E] with x hx hy hz
      apply pow_le_pow_left₀ q.le
      rw [hy (s hz)]
      have B₁ := log_le_log (exp_pos _) ((hx hz).trans (le_add_of_nonneg_right zero_le_one))
      rw [log_exp] at B₁
      linarith
    have J := (mul_le_mul_of_nonneg_left t (sq_nonneg A)).trans B₀
    change A^2*(V/2) ≤ 24*C*c*V at J
    nlinarith [mul_lt_mul_of_pos_right i v]
  have B₀ : A^2 * μ.real (sublevel o r 1 f) ≤ 24*C*c*V := by
    refine (rectangle F₀ (level_meas _ _ _ H.2.1) inter_subset_left I ?_
      (fun _ => sq_nonneg _)).trans Q
    filter_upwards [E] with x hx hy
    unfold g
    rw [hx hy.1,← neg_sq (log (f x + 1) - z)]
    apply pow_le_pow_left₀ q.le
    have h₀ := log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos (H.2.2.1 x) zero_lt_one)
    linarith [show f x < 1 from hy.2]
  apply le_of_mul_le_mul_left _ (pow_pos q 2)
  rw [← mul_assoc]
  exact B₀.trans (mul_le_mul_of_nonneg_right j v.le)

end Regularity
end
end LiYau.FormData.IsDirichlet
