/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.PE

/-! # Evaluation of the localized Neumann flux as a linear functional -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

variable {V U : Set X}

lemma truncated_pair {q : X → ℝ} (hq : MemLp q 2 volume) (x : X) :
    ∃ A : H →L[ℝ] ℝ, ∀ w : H,
      A w = ∫ y : X, (Iic x).indicator q y * w y := by
  have hm := hq.indicator (measurableSet_Iic (a := x)).nullMeasurableSet
  refine ⟨innerSL ℝ (hm.toLp _),fun w => ?_⟩
  change inner ℝ (hm.toLp _) w = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with y hy
  rw [Real.inner_apply,hy,mul_comm]

lemma flux_integral {p : ℝ → ℝ} (hp : AbsolutelyContinuousOnInterval p 0 1)
    (h0 : p 0 = 0) (x : X) :
    (∫ y : X, (Iic x).indicator (fun z : X => deriv p z) y) = p x := by
  have hs : uIcc 0 (x:ℝ) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le x.property.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right x.property.2
  rw [← sub_zero (p x),← h0,← (hp.mono hs).integral_deriv_eq_sub,
    ← intervalIntegral.integral_indicator x.property,← integral_interval]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ≤ x
  · rw [indicator_of_mem (mem_Iic.mpr h),
      indicator_of_mem (show (y:ℝ) ∈ {z : ℝ | z ≤ (x:ℝ)} from h)]
  · rw [indicator_of_notMem (mt mem_Iic.mp h),
      indicator_of_notMem (show (y:ℝ) ∉ {z : ℝ | z ≤ (x:ℝ)} from h)]

/-- On a fixed patch the same pair of bounded functionals evaluates the
flux of every solution, including all its time derivatives. -/
theorem flux_eval (ho : IsOpen U) (hv : IsOpen V) (hs : closure V ⊆ U) :
    ∃ A B : X → H →L[ℝ] ℝ, ∀ u b, LocalPoisson U u b →
      ∃ p : ℝ → ℝ, AbsolutelyContinuousOnInterval p 0 1 ∧ p 0 = 0 ∧ p 1 = 0 ∧
        (∀ x : X, p x = A x b + B x (grad u)) ∧
        ∀ᵐ (x : X) ∂volume.restrict V, grad u x = p x ∧ deriv p x = b x := by
  obtain ⟨χ,k,hl,ht,h1⟩ := local_cutoff ho hs
  have hm : MemLp χ 2 volume :=
    hl.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : MemLp (slopeD χ) 2 volume := by
    obtain ⟨c,hc⟩ := lipschitz_lift hl
    exact (Lp.memLp (grad c)).ae_eq (slopeD_form hc).symm
  choose A ha using truncated_pair hm
  choose B hb using truncated_pair hn
  refine ⟨A,B,?_⟩
  intro u b h
  obtain ⟨w,d,he,hd⟩ := localize_flux hl ht h
  obtain ⟨v,hv'⟩ := grad_surjective w
  have hp : Poisson v d := fun z => by rw [energy_eq,hv']; exact hd z
  obtain ⟨p,hp,h0,hp1,hw,hb'⟩ := (poisson_iff v d).mp hp
  rw [hv'] at hw
  refine ⟨p,hp,h0,hp1,?_,?_⟩
  · intro x
    have H := measurableSet_Iic (a := x) |>.nullMeasurableSet (μ := volume)
    rw [← flux_integral hp h0,ha,hb]
    erw [← integral_add
      ((hm.indicator H).integrable_mul (Lp.memLp b))
      ((hn.indicator H).integrable_mul (Lp.memLp (grad u)))]
    apply integral_congr_ae
    filter_upwards [he,hb'] with y e a
    by_cases h : y ∈ Iic x
    · simp only [indicator_of_mem h,Pi.mul_apply,a,e.2]
    · simp [indicator_of_notMem h]
  obtain ⟨c,hc⟩ := lipschitz_lift hl
  have hz := grad_local c hv (c := 1) (hc.mono fun x hx hx' => hx.trans (h1 x hx'))
  rw [ae_restrict_iff' hv.measurableSet]
  filter_upwards [he,hw,hb',hz,slopeD_form hc] with x e a b' z s hx
  rw [e.1,h1 x hx,one_mul] at a
  rw [e.2,h1 x hx,one_mul,s,z hx,zero_mul,add_zero] at b'
  exact ⟨a,b'⟩

end LiYau.Interval
