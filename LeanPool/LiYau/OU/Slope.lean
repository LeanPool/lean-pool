/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Metric

/-! # The energy density of the heat evolution agrees with the squared classical derivative -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ContDiff
namespace LiYau.OU
noncomputable section

/-- The identity between the heat-evolved form slope and the absolute derivative. -/
def slopeFormula (t : ℝ) (f : H) : Prop :=
  ⇑(dir.formSlope dom (dir.heatLift f t)) =ᵐ[γ] fun x => |deriv (P t f) x|

theorem slope_closed {t : ℝ} (h : 0 < t) {u : ℕ → H} {f : H} (l : Tendsto u atTop (𝓝 f))
    (p : ∀ n, slopeFormula t (u n)) : slopeFormula t f := by
  have E := (dir.formSlope_lipschitz dom).continuous.continuousAt.tendsto.comp
    ((dir.heatLift_continuous h).continuousAt.tendsto.comp l)
  obtain ⟨s,j,r⟩ := (tendstoInMeasure_of_tendsto_Lp E).exists_seq_tendsto_ae
  have A := graph_limit (w:=fun n => ⇑(u n)) (fun _ => EventuallyEq.rfl) l
  unfold slopeFormula at *
  filter_upwards [r,ae_all_iff.mpr p] with x hx bx
  obtain ⟨C,_,w⟩ := uniform h |x|
  have T := test_limit A (grad_cont t x) (fun y => (w x le_rfl y).2)
  have D (f : H) := (differentiate h x ((Lp.memLp f).integrable (by norm_num))).2.deriv
  rw [D]
  apply tendsto_nhds_unique hx
  apply (T.abs.comp j.tendsto_atTop).congr'
  filter_upwards with n
  exact ((bx (s n)).trans (congrArg abs (D (u (s n))))).symm

theorem slope_all {t : ℝ} (h : 0 < t) (f : H) : slopeFormula t f := by
  obtain ⟨u,m,l⟩ := mem_closure_iff_seq_limit.mp (VectorForm.dense γ V f)
  apply slope_closed h l
  intro n
  obtain ⟨a,e⟩ := m n
  rw [← e]
  obtain ⟨w,W,T⟩ := VectorForm.seq a
  apply slope_closed h ((D.j.continuous.tendsto a).comp T)
  intro i
  obtain ⟨g,c,k,r⟩ := W i
  have Q : ⇑(D.j (w i)) =ᵐ[γ] g := r none
  have J : ⇑(D.j (dir.heatLift (D.j (w i)) t)) =ᵐ[γ] P t g := mehler.heatLift_rep dir h Q
  unfold slopeFormula
  simp only [Function.comp_apply]
  rw [P_congr t Q]
  filter_upwards [dir.formSlope_rep dom J,smooth_gamma (smooth h (contMDiff_iff_contDiff.mp c) k)]
    with x hx hy
  rw [hx,hy,sqrt_sq_eq_abs]

theorem slope_rep {t : ℝ} (h : 0 < t) {f : ℝ → ℝ} (i : MemLp f 2 γ) :
    ∀ᵐ x ∂γ, √(dir.localGamma dom (P t f) x) = |deriv (P t f) x| := by
  let w := i.toLp f
  have E : ⇑(D.j (dir.heatLift w t)) =ᵐ[γ] P t f := by
    rw [dir.j_heatLift _ h,← P_congr t i.coeFn_toLp]
    exact represents t h w
  have Y := slope_all h w
  unfold slopeFormula at Y
  rw [P_congr t (show ⇑w =ᵐ[γ] f from i.coeFn_toLp)] at Y
  exact (dir.formSlope_rep dom E).symm.trans Y
end
end LiYau.OU
