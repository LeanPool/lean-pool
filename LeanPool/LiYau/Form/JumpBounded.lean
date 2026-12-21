/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JumpFatou
public import LeanPool.LiYau.Form.HeatApprox

/-! # The killed energy estimate for bounded form-domain functions -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] {h : D.IsDirichlet}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable {p : ℝ → X → X → ℝ} {K : h.Kernel p}
namespace Kernel
namespace KilledRows
variable (R : KilledRows h K o)
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {w z : Lp ℝ 2 μ}

variable (d : h.EnergyDominant) {M : ℝ}

theorem jump_smooth (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M) (l : D.HasOperator (D.j a) w)
    (b : μ U < ⊤) (ht : 0 < t) :
    R.jumpIntegral t (D.j a) ≤ ENNReal.ofReal (2*t * ∫ x in U, h.formGamma d a x ∂μ) := by
  obtain ⟨y,e⟩ := h.bounded_product a a i i
  simp_rw [← sq] at e
  let z := indicatorConstLp 2 o.measurableSet b.ne (1:ℝ)
  have j : ⇑z =ᵐ[μ] U.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  unfold jumpIntegral
  rw [R.jump_eq ht (EventuallyEq.refl _ _) e j]
  exact ENNReal.ofReal_le_ofReal (R.jump_operator d i j e l ht)

theorem jump_bounded (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M) (g : 0 ≤ M)
    (b : μ U < ⊤) (ht : 0 < t) :
    R.jumpIntegral t (D.j a) ≤ ENNReal.ofReal (2*t * ∫ x in U, h.formGamma d a x ∂μ) := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have p (n : ℕ) : 0 < r n := by unfold r; positivity
  let y (n : ℕ) := h.heatLift (D.j a) (r n)
  have l : Tendsto y atTop (𝓝 a) :=
    h.heatLift_limit a p tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk,hx⟩ := (tendstoInMeasure_of_tendsto_Lp ((D.j.continuous.tendsto a).comp l)
    ).exists_seq_tendsto_ae
  apply (R.jump_fatou (a := fun n => ⇑(D.j (y (k n)))) (fun n =>
    (Lp.stronglyMeasurable _).measurable) (ae_restrict_of_ae hx)).trans
  have q := (ENNReal.continuous_ofReal.tendsto _).comp
    ((((h.formGamma_set_continuous d o.measurableSet).tendsto a).comp
      (l.comp hk.tendsto_atTop)).const_mul (2*t))
  apply le_trans _ q.liminf_eq.le
  refine liminf_le_liminf ?_
  filter_upwards with n
  obtain ⟨w,hw,_⟩ := h.heat_equation (p (k n)) (D.j a)
  have e : D.j (y (k n)) = h.heat (r (k n)) (D.j a) := h.j_heatLift _ (p _)
  apply R.jump_smooth d (M := M) ?_ (e.symm ▸ hw : D.HasOperator (D.j (y (k n))) w) b ht
  rw [e]
  exact h.heat_abs_bound (p _).le g i

end KilledRows
end Kernel
end IsDirichlet
end
end LiYau.FormData
