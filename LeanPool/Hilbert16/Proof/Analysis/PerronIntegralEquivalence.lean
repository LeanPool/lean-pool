/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.ExponentialGreenCalculus
public import Mathlib.Analysis.ODE.Basic

/-! # PerronIntegralEquivalence

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, proof of lem:dulac, lines
265–267. Agent expansion of the omitted invariant-manifold construction on the existing
Lyapunov–Perron route.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology NNReal

namespace Hilbert16

/-- Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, proof of lem:dulac, lines
265–267. Agent expansion of the omitted invariant-manifold construction on the existing
Lyapunov–Perron route.

The bounded forward saddle ODE is equivalent to the explicit Perron integral equations, and
fixed paths satisfy the ODE within the closed half-line.

Proof:

Use the max norm on R×R and the ordinary supremum norm on bounded continuous half-line paths.
Let M≥0 bound ||w(t)|| for t≥0 and put f_i(t)=R_i(w(t)). Continuity of R and w gives continuity
of each f_i on the closed half-line. Since R(0)=0 and R is ell-Lipschitz, ell≥0 and |f_i(t)|≤ell
M. Apply the scalar Green-calculus child with c=mu and c=lam to these forcings. It gives
absolute integrability of every displayed kernel integral, including the unshifted unstable
integrand exp(-lam*s)f_2(s). No differentiability of R or uniform continuity of w on the entire
half-line is used.

Assume (i). On each [0,t] with t>0 the function U(s)=exp(mu*s)w1(s) is continuous. At interior s
its derivative is mu exp(mu*s)w1(s)+exp(mu*s)(-mu*w1(s)+f_1(s))=exp(mu*s)f_1(s). This derivative
is continuous and integrable on [0,t]. Apply the endpoint-continuous FTC
M_G09D_InteriorDerivativeIntegral, which requires no derivative at zero: U(t)-U(0)=integral_0^t
exp(mu*s)f_1(s)ds. Use w1(0)=a, multiply by exp(-mu*t), pull that constant into the integral,
and combine exponentials. This is the required stable equation. At t=0 it is the given initial
identity and the integral over the degenerate interval is zero.

Still under (i), put V(s)=exp(-lam*s)w2(s). Its derivative for s>0 is exp(-lam*s)f_2(s), by
cancellation of the linear terms. Apply the child also to the bounded continuous function w2:
the bound |V(s)|≤M exp(-lam*s) shows V(s) tends to zero. For any t≥0, V is continuous at t from
the right and its derivative is absolutely integrable on (t,infinity). Thus
M_G06C_IntegralIoiAtTop gives integral_(t,infinity) exp(-lam*s)f_2(s)ds= -exp(-lam*t)w2(t).
Multiplication by -exp(lam*t) yields exactly w2(t)=-integral_(t,infinity)
exp(-lam*(s-t))f_2(s)ds. This is also the limit of the finite identity with terminal term
exp(-lam*(L-t))w2(L), whose absolute value tends to zero. The minus sign is forced by limit
minus endpoint in the semi-infinite FTC.

Assume (ii). Write A_c f(t)=integral_0^t exp(-c*(t-s))f(s)ds and B_c f(t)=integral_(t,infinity)
exp(-c*(s-t))f(s)ds, as in the child. For t>0 the child gives (A_mu f_1)prime=-mu*A_mu f_1+f_1
and (B_lam f_2)prime=lam*B_lam f_2-f_2. Differentiate w1=exp(-mu*t)a+A_mu f_1 and w2=-B_lam f_2
to obtain the two asserted ODE equations; in particular the unstable forcing has sign plus. At
zero A_mu f_1=0, hence w1(0)=a. The same formulas give right derivatives at zero (within Ici 0).
Coordinatewise differentiation yields the derivative of the R×R path. This proves (i) iff (ii)
without assigning any arbitrary negative-time values to w.
-/
theorem perronIntegralEquivalence
    (mu lam : ℝ) (hmu : 0 < mu) (hlam : 0 < lam)
    (ell : ℝ≥0) (R : (ℝ × ℝ) → ℝ × ℝ)
    (hR : Continuous R) (hRzero : R 0 = 0) (hRlip : LipschitzWith ell R) :
    let F : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-mu * z.1, lam * z.2) + R z
    let P : ℝ → (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ := fun a w t ↦
      (Real.exp (-mu * t) * a +
        ∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (w s)).1,
       -(∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w s)).2))
    let bounded : (ℝ → ℝ × ℝ) → Prop := fun w ↦
      ContinuousOn w (Ici 0) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (0 : ℝ), ‖w t‖ ≤ M
    let orbit : ℝ → (ℝ → ℝ × ℝ) → Prop := fun a w ↦
      (w 0).1 = a ∧ ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (F (w t)) t
    let fixed : ℝ → (ℝ → ℝ × ℝ) → Prop := fun a w ↦ EqOn w (P a w) (Ici 0)
    (∀ a w, bounded w → (orbit a w ↔ fixed a w)) ∧
    (∀ a w, bounded w → fixed a w → IsIntegralCurveOn w (fun _ ↦ F) (Ici 0)) := by
  let F : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-mu * z.1, lam * z.2) + R z
  let P : ℝ → (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ := fun a w t ↦
      (Real.exp (-mu * t) * a +
        ∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (w s)).1,
       -(∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w s)).2))
  let bounded : (ℝ → ℝ × ℝ) → Prop := fun w ↦
      ContinuousOn w (Ici 0) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (0 : ℝ), ‖w t‖ ≤ M
  let orbit : ℝ → (ℝ → ℝ × ℝ) → Prop := fun a w ↦
      (w 0).1 = a ∧ ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (F (w t)) t
  let fixed : ℝ → (ℝ → ℝ × ℝ) → Prop := fun a w ↦ EqOn w (P a w) (Ici 0)
  have forcing (w : ℝ → ℝ × ℝ) (hw : bounded w) :
      ∃ M : ℝ, 0 ≤ M ∧
        (∀ t ∈ Ici (0 : ℝ), |(R (w t)).1| ≤ M) ∧
        (∀ t ∈ Ici (0 : ℝ), |(R (w t)).2| ≤ M) := by
    obtain ⟨_, M, hM, hwM⟩ := hw
    refine ⟨(ell : ℝ) * M, mul_nonneg ell.coe_nonneg hM, ?_, ?_⟩
    · intro t ht
      exact (norm_fst_le (R (w t))).trans ((hRlip.norm_le_mul hRzero (w t)).trans
        (mul_le_mul_of_nonneg_left (hwM t ht) ell.coe_nonneg))
    · intro t ht
      exact (norm_snd_le (R (w t))).trans ((hRlip.norm_le_mul hRzero (w t)).trans
        (mul_le_mul_of_nonneg_left (hwM t ht) ell.coe_nonneg))
  have hcurve (a : ℝ) (w : ℝ → ℝ × ℝ) (hw : bounded w) (hfix : fixed a w) :
      IsIntegralCurveOn w (fun _ ↦ F) (Ici 0) := by
    obtain ⟨M, hM, hb1, hb2⟩ := forcing w hw
    have hc := hR.comp_continuousOn hw.1
    obtain ⟨_, _, _, _, hA, _, _, _, _⟩ :=
      exponentialGreenCalculus mu M hmu hM (fun s ↦ (R (w s)).1) hc.fst hb1
    obtain ⟨_, _, _, _, hB, _, _, _, _⟩ :=
      exponentialGreenCalculus lam M hlam hM (fun s ↦ (R (w s)).2) hc.snd hb2
    intro t ht
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-mu * s) * a)
        (Real.exp (-mu * t) * (-mu) * a) t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).const_mul (-mu)).exp).mul_const a
    have hd := HasDerivWithinAt.prodMk
      (he.hasDerivWithinAt.add (hA t ht).1) ((hB t ht).2.neg)
    have hw1 := congrArg Prod.fst (hfix ht)
    have hw2 := congrArg Prod.snd (hfix ht)
    dsimp [P] at hw1 hw2
    have hdP : HasDerivWithinAt (P a w) (F (w t)) (Ici 0) t := by
      convert hd using 1
      apply Prod.ext <;> dsimp [F] <;> simp only [hw1, hw2] <;> ring
    exact hdP.congr (fun u hu ↦ hfix hu) (hfix ht)
  refine ⟨?_, hcurve⟩
  intro a w hw
  constructor
  · intro ho
    obtain ⟨M, hM, hb1, hb2⟩ := forcing w hw
    have hc := hR.comp_continuousOn hw.1
    have hd1 (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun u ↦ Real.exp (mu * u) * (w u).1)
          (Real.exp (mu * s) * (R (w s)).1) s := by
      have hp : HasDerivAt (fun u ↦ (w u).1) (-mu * (w s).1 + (R (w s)).1) s :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (ho.2 s hs)
      convert (((hasDerivAt_id s).const_mul mu).exp).mul hp using 1
      · rfl
      · simp only [id_eq]
        ring
    have hd2 (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun u ↦ Real.exp (-lam * u) * (w u).2)
          (Real.exp (-lam * s) * (R (w s)).2) s := by
      have hp : HasDerivAt (fun u ↦ (w u).2) (lam * (w s).2 + (R (w s)).2) s :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (ho.2 s hs)
      convert (((hasDerivAt_id s).const_mul (-lam)).exp).mul hp using 1
      · rfl
      · simp only [id_eq]
        ring
    have hc1 : ContinuousOn (fun s ↦ Real.exp (mu * s) * (w s).1) (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw.1.fst
    have hc2 : ContinuousOn (fun s ↦ Real.exp (-lam * s) * (w s).2) (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw.1.snd
    obtain ⟨Mw, hMw, hwM⟩ := hw.2
    obtain ⟨_, _, _, _, _, _, _, _, hlim⟩ :=
      exponentialGreenCalculus lam Mw hlam hMw (fun s ↦ (w s).2) hw.1.snd
        (fun s hs ↦ (norm_snd_le (w s)).trans (hwM s hs))
    have htail : IntegrableOn (fun s ↦ Real.exp (-lam * s) * (R (w s)).2) (Ioi 0) := by
      have H := exponentialGreenCalculus lam M hlam hM (fun s ↦ (R (w s)).2) hc.snd hb2
      simpa only [sub_zero] using (H.1 0 (by simp)).2
    intro t ht
    apply Prod.ext
    · change (w t).1 = Real.exp (-mu * t) * a + _
      have hcont : ContinuousOn (fun s ↦ Real.exp (mu * s) * (R (w s)).1) (Icc 0 t) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          hc.fst).mono (fun _ hs ↦ hs.1)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (hc1.mono (fun _ hs ↦ hs.1)) (fun s hs ↦ hd1 s hs.1)
        (hcont.intervalIntegrable_of_Icc ht)
      simp only [mul_zero, Real.exp_zero, one_mul, ho.1] at hFTC
      have hi : (∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (w s)).1) =
          Real.exp (-mu * t) * ∫ s in (0 : ℝ)..t, Real.exp (mu * s) * (R (w s)).1 := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hi, hFTC]
      have he : Real.exp (-mu * t) * Real.exp (mu * t) = 1 := by
        rw [← Real.exp_add]
        simp only [neg_mul, neg_add_cancel, Real.exp_zero]
      rw [mul_sub, ← mul_assoc, he]
      ring
    · change (w t).2 = -(∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w s)).2)
      have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto
        ((hc2 t ht).mono (Ici_subset_Ici.mpr ht))
        (fun s hs ↦ hd2 s (show 0 < s from lt_of_le_of_lt ht hs))
        (htail.mono_set (Ioi_subset_Ioi ht)) hlim
      have hi : (∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w s)).2) =
          Real.exp (lam * t) * ∫ s in Ioi t, Real.exp (-lam * s) * (R (w s)).2 := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with s
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hi, hFTC]
      have he : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
        rw [← Real.exp_add]
        simp only [neg_mul, add_neg_cancel, Real.exp_zero]
      simp only [zero_sub, mul_neg, neg_neg, ← mul_assoc, he, one_mul]
  · intro hfix
    refine ⟨?_, ?_⟩
    · have h := congrArg Prod.fst (hfix (show (0 : ℝ) ∈ Ici 0 by simp))
      simpa [P] using h
    · intro t ht
      exact (hcurve a w hw hfix t (show 0 ≤ t from ht.le)).hasDerivAt (Ici_mem_nhds ht)

end Hilbert16
