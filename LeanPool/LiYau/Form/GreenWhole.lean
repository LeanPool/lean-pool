/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GreenPart

/-! # The correction for a ball covering the entire space -/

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
variable {v : Lp ℝ 2 μ} (l : D.HasOperator (D.j a) v)
include l

omit hc Dbl in
theorem green_center (hr : 0 < r) (j : 3 * r ≤ R) (u : ball o (2 * r) = univ) :
    ∃ b : F, D.HasOperator (D.j b) v ∧
      ‖D.j b‖^2 ≤ gapCost c C * r^2 * D.energy b b := by
  let : ProperSpace X := h.intrinsic_proper d m
  have k : IsCompact (univ : Set X) := by
    have q := ball_subset_closedBall (x:=o) (ε:=2*r)
    rw [u] at q
    exact (isCompact_closedBall o (2*r)).of_isClosed_subset isClosed_univ q
  let A := ⨍ y in ball o (2*r), D.j a y ∂μ
  obtain ⟨w,hw⟩ := h.oneOn k
  let y := A • w
  have e : ∀ᵐ x ∂μ, D.j y x = A := by
    unfold y
    rw [map_smul]
    filter_upwards [hw,Lp.coeFn_smul A (D.j w)] with x hx hy
    rw [hy,Pi.smul_apply,smul_eq_mul,hx (mem_univ _),mul_one]
  have z (φ : F) : D.energy y φ = 0 := h.stronglyLocal univ isOpen_univ φ
    ⟨univ,k,Subset.rfl,Eventually.of_forall (fun _ hx => (hx (mem_univ _)).elim)⟩
    y A (e.mono fun _ hx _ => hx)
  obtain ⟨f,hf,q⟩ := l
  have i := h.injective hf
  subst f
  refine ⟨a-y,⟨a-y,rfl,fun φ => by simp [z,q]⟩,?_⟩
  have b : ‖D.j (a-y)‖^2 = ∫ x in ball o (2*r), (D.j a x - A)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,u,setIntegral_univ,map_sub]
    apply integral_congr_ae
    filter_upwards [e,Lp.coeFn_sub (D.j a) (D.j y)] with x hx hy
    rw [hy,Pi.sub_apply,hx,Real.inner_apply,sq]
  have t := P.real h d hC (show 0 < 2*r by positivity) (by linarith) o a
    ((K.intrinsicShort h d m).measure_ball_lt_top _ _)
  rw [b,show D.energy (a-y) (a-y) = D.energy a a by simp [z,h.symm a y]]
  refine t.trans ?_
  rw [u,setIntegral_univ,h.formGamma_mass d]
  apply mul_le_mul_of_nonneg_right _ (h.nonneg _)
  unfold gapCost
  nlinarith [mul_nonneg hC (sq_nonneg r),mul_nonneg (sq_nonneg c) (mul_nonneg hC (sq_nonneg r))]

theorem green_whole (hr : 0 < r) (j : 3 * r ≤ R) (u : ball o (2 * r) = univ)
    (hM : 0 ≤ M) (b : ∀ᵐ x ∂μ, |v x| ≤ M) :
    ∃ a : F, (∀ φ, D.energy a φ = inner ℝ v (D.j φ)) ∧
      (∀ᵐ x ∂μ.restrict (ball o r), |D.j a x| ≤ greenCost hc hC * r^2 * M) ∧
      D.energy a a ≤ gapCost c C * r^2 * M^2 * (μ (ball o (2*r))).toReal := by
  obtain ⟨w,⟨f,e,i⟩,q⟩ := K.green_center h d m hC P l hr j u
  have z := h.injective e
  subst f
  have t : μ (ball o (2*r)) < ⊤ := (K.intrinsicShort h d m).measure_ball_lt_top o (2*r)
  rw [u] at t
  have a' := cut_norm_bound MeasurableSet.univ t b
  rw [cutL2_norm MeasurableSet.univ v (Eventually.of_forall fun _ hx =>
    (hx (mem_univ _)).elim),← u] at a'
  have p' := gapCost_pos (c:=c) hC
  rw [i] at q
  have n := green_norm q (by positivity)
  have f : ‖D.j w‖^2 ≤ (gapCost c C * r^2 * M)^2 * (μ (ball o (2*r))).toReal := by
    refine (pow_le_pow_left₀ (norm_nonneg _) n 2).trans ?_
    rw [mul_pow,mul_pow (gapCost c C * r^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left a' (sq_nonneg _)
  refine ⟨w,i,?_,?_⟩
  · have g := h.green_ceiling (pow_pos hr 2) hM
      (show D.HasOperator (D.j w) v from ⟨w,rfl,i⟩) b
    filter_upwards [ae_restrict_of_ae g,ae_restrict_of_ae (K.heat_version (pow_pos hr 2) (D.j w)),
      ae_restrict_mem measurableSet_ball] with x hx hy hz
    rw [hy,real_inner_comm] at hx
    exact hx.trans ((add_le_add_left (abs_real_inner_le_norm _ _) _).trans
      (K.green_bound h d m hc Dbl hC P hr (by linarith) hz hM f))
  rw [i]
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans ?_)
  rw [mul_left_comm,← sq,mul_assoc (gapCost c C * r^2) (M^2)]
  exact mul_le_mul_of_nonneg_left a' (by positivity)

end Kernel
end
end LiYau.FormData.IsDirichlet
