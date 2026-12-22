/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Energy
public import LeanPool.LiYau.Regular.Scale

/-! # Small low-value set implies an essential lower bound -/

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



variable {f : X → ℝ} {α η : ℝ}

omit m hc Dbl hC P [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [μ.Regular] [SigmaFinite μ] [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem rectangle {S U : Set X} (k : μ U < ⊤) (i : MeasurableSet S) (l : S ⊆ U)
    (j : IntegrableOn f U μ) (b : ∀ᵐ x ∂μ, x ∈ S → M ≤ f x) (q : ∀ x, 0 ≤ f x) :
    M * μ.real S ≤ ∫ x in U, f x ∂μ := by
  refine le_trans ?_ (setIntegral_mono_set j (Eventually.of_forall q) (Eventually.of_forall l))
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  exact integral_mono_ae (integrableOn_const (lt_of_le_of_lt (measure_mono l) k).ne)
    (j.mono_set l) ((ae_restrict_iff' i).mpr b)

omit m hc Dbl hC P [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem Super.restrict {U S : Set X} (H : Super h d U f M) (l : S ⊆ U) : Super h d S f M :=
  ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,fun v i b k n e =>
    H.2.2.2.2 v i b k n (fun x hx => e x (mt (@l x) hx))⟩

theorem sublevel_step (hr : 0 < r) (j : r ≤ R) (a : 0 < α) (b : α ≤ 1) (p : 0 ≤ M)
    (u : M * r ^ 2 ≤ 1) (H : Super h d (ball o r) f M) (n : ℕ) :
    let Y := fun k => μ.real (sublevel o (level k*r) (level k) f)
    Y (n+1) ≤ (4*C*c^3*α^2 + coeff c α * ratio c ^ n * Y n / μ.real (ball o r))*Y n := by
  intro Y
  have v := ENNReal.toReal_pos (measure_ball_pos μ o hr).ne' (h.intrinsic_ball_finite d m o r).ne
  obtain ⟨l,g⟩ := gap_bounds n
  have q : level (n+1)*r < level n*r := by
    apply mul_lt_mul_of_pos_right _ hr
    rw [← sub_pos,level_gap]
    exact l
  have w := mul_le_of_le_one_left hr.le (level_bounds n).2
  obtain ⟨z,i,e,E,y⟩ := energy h d m q (level_bounds n).2 p
    (Super.restrict h d H (ball_subset_ball w))
  rw [← sub_mul,level_gap] at E
  have J := local_nash h d m hc Dbl hC P (by positivity : 0 < α*gap n^2)
    ((mul_le_of_le_one_right a.le (pow_le_one₀ l.le g)).trans b) hr j 1 o z i e
  rw [Nat.cast_one,one_mul] at J
  apply reduce_step hc hC a hr v (show 0 ≤ Y n from measureReal_nonneg) n u
  refine le_trans ?_ (J.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left E (by positivity)) (by positivity)) le_rfl))
  apply rectangle (h.intrinsic_ball_finite d m o r) (level_meas _ _ _ H.2.1)
    (inter_subset_left.trans (ball_subset_ball (q.le.trans w)))
    (Lp.memLp (D.j z)).integrable_sq.integrableOn _ (fun _ => sq_nonneg _)
  filter_upwards [y] with x hx hy
  rw [hx hy.1]
  apply pow_le_pow_left₀ l.le
  rw [← level_gap]
  exact (sub_le_sub_left (le_of_lt hy.2) _).trans (le_max_left _ _)

/-- A smallness criterion for the sublevel measure of a supersolution to bound it below inside
the ball. -/
def Small (R η : ℝ) : Prop :=
  ∀ {o : X} {r M : ℝ} {f : X → ℝ}, 0 < r → r ≤ R → 0 ≤ M → M*r^2 ≤ 1 →
    Super h d (ball o r) f M → μ.real (sublevel o r 1 f) ≤ η * μ.real (ball o r) →
      ∀ᵐ x ∂μ, x ∈ ball o (r/2) → 1/2 ≤ f x

theorem small : ∃ η : ℝ, 0 < η ∧ Small h d R η := by
  obtain ⟨η,e,α,a,b,t⟩ := scale_choice hc hC
  refine ⟨η,e,?_⟩
  intro o r M f hr j p u H z
  let Y := fun k => μ.real (sublevel o (level k*r) (level k) f)
  have v : 0 < μ.real (ball o r) :=
    ENNReal.toReal_pos (measure_ball_pos μ o hr).ne' (h.intrinsic_ball_finite d m o r).ne
  have l := t _ v Y (fun _ => measureReal_nonneg)
    (by simpa [Y,show level 0 = 1 by norm_num [level]] using z)
    (sublevel_step h d m hc Dbl hC P hr j a b p u H)
  let S := sublevel o (r/2) (1/2) f
  have L : μ.real S ≤ 0 := by
    apply ge_of_tendsto' l
    intro n
    apply measureReal_mono _ (lt_of_le_of_lt (measure_mono inter_subset_left)
      (h.intrinsic_ball_finite d m o (level n*r))).ne
    exact inter_subset_inter (ball_subset_ball (by nlinarith [(level_bounds n).1]))
      (fun x hx => lt_trans hx (level_bounds n).1)
  have E : μ S = 0 := ((ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm L measureReal_nonneg)).resolve_right
      (lt_of_le_of_lt (measure_mono inter_subset_left) (h.intrinsic_ball_finite d m o (r/2))).ne
  filter_upwards [show ∀ᵐ x ∂μ, x ∉ S from ae_iff.mpr (by simpa using E)] with x hx hy
  exact le_of_not_gt fun h₀ => hx ⟨hy,h₀⟩

end Regularity
end
end LiYau.FormData.IsDirichlet
