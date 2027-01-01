/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Mean
public import LeanPool.LiYau.Form.NashRow

/-! # Translation invariance supplies the heat Nash inequality on unimodular groups -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L
variable [μ.IsMulRightInvariant] {w : Lp ℝ 2 μ} {U : Set X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
include m
variable [IsIsometricSMul X X] (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
include hc Dbl

omit K L m hc Dbl [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
    [μ.Regular] [SigmaFinite μ] [μ.IsMulRightInvariant] [SecondCountableTopology X] in
theorem group_ball (μ : Measure X) [μ.IsMulLeftInvariant] (x : X) (r : ℝ) :
    μ (ball x r) = μ (ball 1 r) := by
  have e : (fun y => x*y) ⁻¹' ball x r = ball 1 r := by
    ext y
    have q := dist_mul_left x y 1
    rw [mul_one] at q
    simp only [mem_preimage,mem_ball,q]
  rw [← e,(measurePreserving_mul_left μ x).measure_preimage measurableSet_ball.nullMeasurableSet]

omit m hc Dbl [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
    [μ.Regular] [SigmaFinite μ] [μ.IsMulRightInvariant] [SecondCountableTopology X]
    [IsIsometricSMul X X] [IsTopologicalGroup X] [μ.IsMulLeftInvariant] in
theorem row_norm_one (ht : 0 < t) (x : X) : ‖K.row t x‖ = ‖K.row t 1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,K.row_inner ht ht,K.row_inner ht ht]
  simpa using L _ (add_pos ht ht) x 1 1

omit [μ.IsMulRightInvariant] in
theorem group_local_nash : HeatNash h R c 1 := by
  intro ε r M pε u hr j n o v i b
  let G := K.intrinsicShort h d m
  have ht := pow_pos hr 2
  let f := fun x => inner ℝ v (K.row (r^2) x)
  let a := h.heatLift v (r^2)
  have e : ⇑(D.j a) =ᵐ[μ] f := by unfold a;rw [h.j_heatLift _ ht];exact K.heat_version ht v
  have l : D.HasOperator (D.j a) (-h.jet 1 (r^2) v) := by
    unfold a
    rw [h.j_heatLift _ ht,← h.jet_zero]
    exact h.jet_operator 0 ht v
  have w (x) : |f x| ≤ ‖v‖ * ‖K.row (r^2) 1‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [K.row_norm_one L ht x])
  have g : Continuous f := continuous_const.inner (K.row_continuous ht)
  have E : ⇑(h.heat (r^2) v) =ᵐ[μ] f := K.heat_version ht v
  have B : (∫ x, |f x| ∂μ) ≤ M :=
    (integral_congr_ae (E.mono fun _ hx => congrArg abs hx.symm)).trans_le b
  have J := K.group_mean_control d L m l e w g (K.translate_heat_continuous L v ht)
    (U:=ball o (n*r)) (G.measure_ball_lt_top _ _) (mul_pos pε hr) (i.congr E) B
    (zero_le_one.trans hc) (by
      let : μ.IsHaarMeasure := ⟨⟩
      exact right_control (h.intrinsic_ball_finite d m 1 _) Dbl (mul_pos pε hr)
        ((mul_le_of_le_one_left hr.le u).trans j) hc)
  have z : (∫ y in ball o (n*r), (h.heat (r^2) v y)^2 ∂μ) =
      ∫ y in ball o (n*r), f y ^2 ∂μ :=
    integral_congr_ae (ae_restrict_of_ae (E.mono fun _ hx => congrArg (· ^2) hx))
  rw [z]
  refine J.trans (add_le_add ?_ ?_)
  · change _ ≤ _ * (c^3 * D.energy a a)
    have h₀ := h.nonneg a
    have H : c ≤ c^3 := by simpa using pow_le_pow_right₀ hc (by norm_num : 1 ≤ (3:ℕ))
    rw [one_mul]
    exact mul_le_mul (by linarith [sq_nonneg (ε*r)])
      (mul_le_mul_of_nonneg_right H h₀) (by positivity) (by positivity)
  have q := net_volume h d m hc Dbl pε u hr j (n:=n) (x:=o) (o:=o)
    (by rw [dist_self];positivity)
  rw [← group_ball μ o (ε*r)]
  have l' : 0 < (μ (ball o (ε*r))).toReal := G.V_pos o (mul_pos pε hr)
  have y : 0 < (μ (ball o r)).toReal := G.V_pos o hr
  rw [div_mul_eq_mul_div,div_le_div_iff₀ l' y]
  refine (mul_le_mul_of_nonneg_left q (show 0 ≤ 2*M^2 by positivity)).trans ?_
  have H := one_le_pow₀ hc (n:=3)
  have j' : 0 ≤ netCost c ε n := by unfold netCost; positivity
  convert le_mul_of_one_le_left (show 0 ≤ 2*M^2*(netCost c ε n*(μ (ball o (ε*r))).toReal)
    by positivity) H using 1
  ring

omit [μ.IsMulRightInvariant] in
theorem group_nash : HeatNash h R c 1 := K.group_local_nash d L m hc Dbl

end Kernel
end
end LiYau.FormData.IsDirichlet
