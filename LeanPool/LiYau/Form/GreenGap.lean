/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashPair
public import LeanPool.LiYau.Form.GreenInverse
public import LeanPool.LiYau.Form.KilledEstimate

/-! # A Dirichlet spectral gap on balls with room for an exterior ball -/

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
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

/-- A spectral gap cost assembled from the doubling and Poincaré constants. -/
def gapCost (c C : ℝ) := 1 + (2+2*c^2)*C*9

omit K m Dbl P hc in
theorem gapCost_pos : 0 < gapCost c C := by unfold gapCost; positivity

theorem green_gap (hr : 0 < r) (j : 3 * r ≤ R) (far : ∃ z, 2 * r ≤ dist o z)
    (a : F) (e : ∀ᵐ x ∂μ, x ∉ ball o r → D.j a x = 0) :
    ‖D.j a‖^2 ≤ gapCost c C * r^2 * D.energy a a := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  obtain ⟨z,hz⟩ := far
  obtain ⟨y,hy⟩ := exists_at_dist o z (by positivity) hz
  let U := ball o r
  let V := ball y r
  let W := ball o (3*r)
  have l : U ⊆ W := ball_subset_ball (by linarith)
  have k : V ⊆ W := by
    intro x hx
    rw [mem_ball,dist_comm]
    have := mem_ball.mp hx
    linarith [dist_triangle o y x,dist_comm x y]
  have n : ∀ x ∈ V, x ∉ U := by
    intro x hx hx'
    linarith [dist_triangle o x y,mem_ball.mp hx,mem_ball.mp hx',dist_comm x o]
  have q := G.volume_move hc Dbl hr (by linarith) (n:=2) (x:=o) (y:=y) (by norm_num; exact hy.le)
  let f := ⇑(D.j a)
  let A := ⨍ y in W, f y ∂μ
  let g := fun x => (f x - A)^2
  have w := G.measure_ball_lt_top o (3*r)
  let : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.mpr w.ne
  let : IsFiniteMeasure (μ.restrict U) :=
    isFiniteMeasure_restrict.mpr (G.measure_ball_lt_top o r).ne
  have i : IntegrableOn g W μ :=
    ((Lp.memLp (D.j a)).restrict W |>.sub (memLp_const A)).integrable_sq
  have b : (∫ x in W, g x ∂μ) ≤ C*(3*r)^2 * D.energy a a := by
    refine (P.real h d hC (by positivity) j o a w).trans ?_
    rw [← h.formGamma_mass d]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral
      (h.formGamma_integrable d a) (Eventually.of_forall (h.formGamma_nonneg d a))) (by positivity)
  have p' : G.V y r * A^2 ≤ ∫ x in W, g x ∂μ := by
    refine le_trans (le_of_eq ?_) (setIntegral_mono_set i
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall k))
    have z' : (∫ x in V, g x ∂μ) = ∫ _ in V, A^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae e,
        ae_restrict_mem (show MeasurableSet V from measurableSet_ball)]
        with x hx hV
      simp [g,f,hx (n x hV)]
    rw [z',setIntegral_const,smul_eq_mul]
    rfl
  have z' : G.V o r * A^2 ≤ c^2 * ∫ x in W, g x ∂μ := by
    apply (mul_le_mul_of_nonneg_right q (sq_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left p' (sq_nonneg _)
  have u : ‖D.j a‖^2 = ∫ x in U, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    by_cases i : x ∈ ball o r
    · simp [i,f,sq]
    simp [i,hx i]
  rw [u]
  calc
    _ ≤ ∫ x in U, 2*g x + 2*A^2 ∂μ := by
      apply integral_mono (Lp.memLp _ |>.integrable_sq.integrableOn)
        (((i.mono_set l).const_mul _).add (integrable_const _))
      intro x
      change f x ^ 2 ≤ 2*(f x - A)^2 + 2*A^2
      nlinarith [sq_nonneg (f x - 2*A)]
    _ ≤ (2+2*c^2) * ∫ x in W, g x ∂μ := by
      rw [integral_add ((i.mono_set l).const_mul _) (integrable_const _),integral_const_mul,
        setIntegral_const,smul_eq_mul]
      have a' := setIntegral_mono_set i (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall l)
      change 2 * _ + G.V o r * (2*A^2) ≤ _
      linarith
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2+2*c^2)).trans ?_
      unfold gapCost
      linarith [mul_nonneg (sq_nonneg r) (h.nonneg a)]

end Kernel
end
end LiYau.FormData.IsDirichlet
