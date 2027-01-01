/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.TimeIntegral
public import LeanPool.LiYau.Form.FluxWindow
public import LeanPool.LiYau.Form.PartDuhamel

/-! # The generator of the heat integral on a positive time window -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}

theorem lift_window (u : Lp ℝ 2 μ) (hs : 0 < s) (j : s ≤ t) :
    ContinuousOn (h.heatLift u) (uIcc s t) := by
  rw [uIcc_of_le j]
  exact (h.heatLift_smooth u).continuousOn.mono (fun _ hx => hs.trans_le hx.1)

theorem lift_integral (u : Lp ℝ 2 μ) (hs : 0 < s) (j : s ≤ t) :
    D.j (∫ r in s..t, h.heatLift u r) = ∫ r in s..t, h.heat r u := by
  rw [← D.j.intervalIntegral_comp_comm (h.lift_window u hs j).intervalIntegrable]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le j]
  exact fun _ hx => h.j_heatLift _ (hs.trans_le hx.1)

theorem lift_integral_operator (u : Lp ℝ 2 μ) (hs : 0 < s) (j : s ≤ t) :
    D.HasOperator (∫ r in s..t, h.heat r u) (h.heat s u - h.heat t u) := by
  refine ⟨_,h.lift_integral u hs j,fun v => ?_⟩
  have c := (D.energy v).continuous.comp_continuousOn (h.lift_window u hs j)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => inner ℝ (D.j v) (h.heat r u))
    (f' := fun r => -D.energy v (h.heatLift u r)) (a := s) (b := t)
    (fun r hr => by
      rw [uIcc_of_le j] at hr
      rw [h.symm v]
      exact h.heat_pair_diff v u (hs.trans_le hr.1)) c.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg,(D.energy v).intervalIntegral_comp_comm
    (h.lift_window u hs j).intervalIntegrable] at e
  rw [h.symm _ v,real_inner_comm,inner_sub_right,← neg_sub,← e,neg_neg]

namespace Kernel
variable [SecondCountableTopology X] [BorelSpace X] [SigmaFinite μ]
    {h} {p : ℝ → X → X → ℝ} (K : h.Kernel p)

include K

theorem avg_version (e : ⇑u =ᵐ[μ] f) (hs : 0 < s) :
    ⇑(s⁻¹ • (∫ r in s..2*s, h.heat r u) : Lp ℝ 2 μ) =ᵐ[μ]
      fun x => 1/s * ∫ r in s..2*s, ∫ y, p r x y * f y ∂μ := by
  filter_upwards [K.time_ae hs.le (show s ≤ 2*s by linarith) e,
    Lp.coeFn_smul s⁻¹ (∫ r in s..2*s, h.heat r u)] with x hx hy
  rw [hy,Pi.smul_apply,smul_eq_mul,hx,one_div]

theorem avg_dom [Nonempty X] (e : ⇑u =ᵐ[μ] f) (hs : 0 < s) {C : ℝ}
    (b : ∀ x, |((∫ y, p (2 * s) x y * f y ∂μ) - ∫ y, p s x y * f y ∂μ) / s| ≤ C) :
    D.GeneratorBound (fun x => 1/s * ∫ r in s..2*s, ∫ y, p r x y * f y ∂μ) C := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨a,j,l⟩ := h.lift_integral_operator u hs (show s ≤ 2*s by linarith)
  refine ⟨(abs_nonneg _).trans (b x),_,s⁻¹ • (h.heat s u - h.heat (2*s) u),
    K.avg_version e hs,⟨s⁻¹ • a,by rw [map_smul,j],?_⟩,?_⟩
  · intro v
    rw [map_smul,real_inner_smul_left]
    change s⁻¹ * D.energy a v = _
    rw [l]
  filter_upwards [Lp.coeFn_smul s⁻¹ (h.heat s u - h.heat (2*s) u),
    Lp.coeFn_sub (h.heat s u) (h.heat (2*s) u),K.heat_version hs u,
    K.heat_version (show 0 < 2*s by positivity) u] with y hy hj hi hk
  rw [hy,Pi.smul_apply,smul_eq_mul,hj,Pi.sub_apply,hi,hk,← K.pair_eq hs y e,
    ← K.pair_eq (show 0 < 2 * s by positivity) y e, mul_comm, ← div_eq_mul_inv,
    ← neg_sub, neg_div, abs_neg]
  exact b y

end Kernel
end
end LiYau.FormData.IsDirichlet
