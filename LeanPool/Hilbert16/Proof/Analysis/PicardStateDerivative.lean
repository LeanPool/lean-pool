/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.UniformFirstOrderRemainder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Identifying the state derivative of a confined integral-equation family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274;
`coord/PROOF_ROUTE.md`, Section 2 item 4; node `G09D_PicardStateDerivative`.
This is the uniform-remainder step of the Picard/Volterra proof of local C¹ dependence.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- A supplied Volterra solution is the actual state derivative of a confined Picard family.

Source: source §2.4, lines 265–274; expanded local-C¹ proof steps 3–4.
The objects `Φ` and `V` are supplied, with explicit integral equations and continuity;
neither derivative existence nor flow existence is a hypothesis.

Proof:
1. Write `I=[-h,h]` and `q=hL<1`. Fix `x∈U`. Since `U` is open, `x+v∈U`
   for all sufficiently small `v`. Fix any `ε>0`. The uniform first-order remainder
   theorem for `X` on the compact convex `B⊆Ω` gives `δ>0` with remainder bound
   `ε‖b-a‖` whenever `a,b∈B` and `‖b-a‖<δ`.
2. Take `v` small enough that `C‖v‖<δ`. The comparison hypothesis bounds
   `d_v(t)=Φ(t,x+v)-Φ(t,x)` by `C‖v‖` uniformly in `t∈I`. Both states lie in `B`,
   so `R_v(t)=X(Φ(t,x+v))-X(Φ(t,x))-DX(Φ(t,x))d_v(t)` is bounded by
   `ε C‖v‖` on `I`. This includes `C=0`, when the state differences vanish.
3. Apply the continuous linear evaluation map at `v` to the operator integral equation
   for `V(x,·)`. Continuity of its integrand supplies integrability, and
   `ContinuousLinearMap.intervalIntegral_apply` moves evaluation inside the integral.
   Subtract this equation from the difference of the two equations for `Φ`.
   For `e_v(t)=d_v(t)-V(x,t)v`, the initial terms cancel, and
   `e_v(t)=∫₀ᵗ (DX(Φ(u,x))e_v(u)+R_v(u)) du`.
4. The continuous function `‖e_v(t)‖` attains a maximum `D≥0` on the nonempty
   compact interval `I`. Its integral equation and the bound on `DX` give
   `‖e_v(t)‖≤|t|*(L D+ε C‖v‖)≤q D+h ε C‖v‖` for all `t∈I`.
   This uses the absolute length of the oriented interval, including negative times.
   At a maximizing time, rearrange and divide by `1-q>0` to get
   `D≤h ε C/(1-q)*‖v‖`.
5. Given any desired error factor `η>0`, apply the preceding steps with
   `ε=η/(h*C/(1-q)+1)>0`; choose a positive state radius also below
   `δ/(C+1)`. Then `D≤η‖v‖` throughout that neighborhood. Thus for each `t∈I`
   the remainder `Φ(t,x+v)-Φ(t,x)-V(x,t)v` is `o(‖v‖)` as `v→0`.
   The Fréchet derivative criterion gives the conclusion. The open initial domain
   makes this an ambient derivative even at the two closed time endpoints.
   No derivative of `DX`, second derivative of `Φ`, or uniqueness theorem is used.
-/
theorem picardStateDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω B U : Set E) (X : E → E) (h L C : ℝ)
    (Φ : ℝ → E → E) (V : E → ℝ → E →L[ℝ] E)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hB : IsCompact B) (hconv : Convex ℝ B) (hBΩ : B ⊆ Ω) (hU : IsOpen U)
    (hh : 0 < h) (hL : 0 ≤ L) (hsmall : h * L < 1) (hC : 0 ≤ C)
    (hDX : ∀ z ∈ B, ‖fderiv ℝ X z‖ ≤ L)
    (hΦ : ContinuousOn (fun z : ℝ × E ↦ Φ z.1 z.2) (Icc (-h) h ×ˢ U))
    (hrange : ∀ t ∈ Icc (-h) h, ∀ x ∈ U, Φ t x ∈ B)
    (heq : ∀ t ∈ Icc (-h) h, ∀ x ∈ U,
      Φ t x = x + ∫ u in (0 : ℝ)..t, X (Φ u x))
    (hbound : ∀ t ∈ Icc (-h) h, ∀ x ∈ U, ∀ w ∈ U,
      ‖Φ t x - Φ t w‖ ≤ C * ‖x - w‖)
    (hV : ContinuousOn (fun z : E × ℝ ↦ V z.1 z.2) (U ×ˢ Icc (-h) h))
    (hVeq : ∀ x ∈ U, ∀ t ∈ Icc (-h) h,
      V x t = ContinuousLinearMap.id ℝ E +
        ∫ u in (0 : ℝ)..t, (fderiv ℝ X (Φ u x)).comp (V x u)) :
    ∀ t ∈ Icc (-h) h, ∀ x ∈ U, HasFDerivAt (Φ t) (V x t) x := by
  intro t ht x hx
  let I := Icc (-h) h
  have hzero : (0 : ℝ) ∈ I := ⟨by linarith, hh.le⟩
  have hseg (s : ℝ) (hs : s ∈ I) : uIcc 0 s ⊆ I :=
    uIcc_subset_Icc hzero hs
  have hphi (y : E) (hy : y ∈ U) : ContinuousOn (fun s ↦ Φ s y) I :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs ↦ ⟨hs, hy⟩)
  have hxp (y : E) (hy : y ∈ U) : ContinuousOn (fun s ↦ X (Φ s y)) I :=
    hX.continuousOn.comp (hphi y hy) (fun s hs ↦ hBΩ (hrange s hs y hy))
  let A := fun s ↦ fderiv ℝ X (Φ s x)
  have hA : ContinuousOn A I :=
    (hX.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp (hphi x hx)
      (fun s hs ↦ hBΩ (hrange s hs x hx))
  have hvc : ContinuousOn (V x) I :=
    hV.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs ↦ ⟨hx, hs⟩)
  have hav : ContinuousOn (fun s ↦ (A s).comp (V x s)) I := hA.clm_comp hvc
  have hgap : 0 < 1 - h * L := sub_pos.mpr hsmall
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro η hη
  let ε := η * (1 - h * L) / (h * (C + 1))
  have hCp : 0 < C + 1 := by linarith
  have hε : 0 < ε := div_pos (mul_pos hη hgap) (mul_pos hh hCp)
  have hεeq : h * ε * (C + 1) = η * (1 - h * L) := by
    dsimp [ε]
    field_simp
  have hεcoef : h * ε * C ≤ η * (1 - h * L) := by
    nlinarith [mul_pos hh hε]
  obtain ⟨δ, hδ, hrem⟩ := uniformFirstOrderRemainder Ω B X hΩ hX hB hconv hBΩ ε hε
  have hnear : ∀ᶠ v : E in nhds 0, x + v ∈ U := by
    have hadd : ContinuousAt (fun v : E ↦ x + v) 0 := continuousAt_const.add continuousAt_id
    exact hadd (hU.mem_nhds (by simpa using hx))
  have hsmallv : ∀ᶠ v : E in nhds 0, ‖v‖ < δ / (C + 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hδ hCp)] with v hv
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  filter_upwards [hnear, hsmallv] with v hvU hvsmall
  have hCv : C * ‖v‖ < δ := by
    have hvsmall' := (lt_div_iff₀ hCp).mp hvsmall
    nlinarith [norm_nonneg v]
  have hd (s : ℝ) (hs : s ∈ I) : ‖Φ s (x + v) - Φ s x‖ ≤ C * ‖v‖ := by
    simpa only [add_sub_cancel_left] using hbound s hs (x + v) hvU x hx
  have hr (s : ℝ) (hs : s ∈ I) :
      ‖X (Φ s (x + v)) - X (Φ s x) - A s (Φ s (x + v) - Φ s x)‖
        ≤ ε * C * ‖v‖ := by
    calc
      _ ≤ ε * ‖Φ s (x + v) - Φ s x‖ :=
        hrem _ (hrange s hs x hx) _ (hrange s hs (x + v) hvU)
          ((hd s hs).trans_lt hCv)
      _ ≤ ε * (C * ‖v‖) := mul_le_mul_of_nonneg_left (hd s hs) hε.le
      _ = _ := by ring
  let e := fun s ↦ Φ s (x + v) - Φ s x - V x s v
  have hecont : ContinuousOn e I :=
    ((hphi (x + v) hvU).sub (hphi x hx)).sub (hvc.clm_apply continuousOn_const)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hzero⟩ hecont.norm
  let D := ‖e s₀‖
  have hD : 0 ≤ D := norm_nonneg _
  have hmax' (s : ℝ) (hs : s ∈ I) : ‖e s‖ ≤ D := hmax hs
  have heq' (s : ℝ) (hs : s ∈ I) :
      e s = ∫ u in (0 : ℝ)..s,
        X (Φ u (x + v)) - X (Φ u x) - A u (V x u v) := by
    have hi₁ := ((hxp (x + v) hvU).mono (hseg s hs)).intervalIntegrable
      (μ := MeasureTheory.volume)
    have hi₂ := ((hxp x hx).mono (hseg s hs)).intervalIntegrable
      (μ := MeasureTheory.volume)
    have hi₃ : IntervalIntegrable (fun u ↦ A u (V x u v)) MeasureTheory.volume 0 s := by
      simpa only [ContinuousLinearMap.comp_apply] using
        ((hav.clm_apply (continuousOn_const (c := v))).mono (hseg s hs)).intervalIntegrable
          (μ := MeasureTheory.volume)
    have hve : V x s v = v + ∫ u in (0 : ℝ)..s, A u (V x u v) := by
      calc
        V x s v = (ContinuousLinearMap.id ℝ E +
            ∫ u in (0 : ℝ)..s, (A u).comp (V x u)) v :=
          congrArg (fun T : E →L[ℝ] E ↦ T v) (hVeq x hx s hs)
        _ = _ := by
          rw [add_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.intervalIntegral_apply
              ((hav.mono (hseg s hs)).intervalIntegrable)]
          rfl
    rw [intervalIntegral.integral_sub (hi₁.sub hi₂) hi₃,
      intervalIntegral.integral_sub hi₁ hi₂]
    dsimp only [e]
    rw [heq s hs (x + v) hvU, heq s hs x hx, hve]
    abel
  have hest (s : ℝ) (hs : s ∈ I) : ‖e s‖ ≤ (L * D + ε * C * ‖v‖) * h := by
    rw [heq' s hs]
    have hint : ‖∫ u in (0 : ℝ)..s,
        X (Φ u (x + v)) - X (Φ u x) - A u (V x u v)‖ ≤
          (L * D + ε * C * ‖v‖) * |s - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      have huI := hseg s hs (uIoc_subset_uIcc hu)
      have halg : X (Φ u (x + v)) - X (Φ u x) - A u (V x u v) =
          A u (e u) +
            (X (Φ u (x + v)) - X (Φ u x) - A u (Φ u (x + v) - Φ u x)) := by
        dsimp only [e]
        rw [map_sub]
        abel
      rw [halg]
      apply (norm_add_le _ _).trans
      apply add_le_add _ (hr u huI)
      calc
        ‖A u (e u)‖ ≤ ‖A u‖ * ‖e u‖ := (A u).le_opNorm _
        _ ≤ L * D := mul_le_mul (hDX _ (hrange u huI x hx)) (hmax' u huI)
          (norm_nonneg _) hL
    apply hint.trans
    simp only [sub_zero]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hs)
      (add_nonneg (mul_nonneg hL hD) (by positivity))
  have hfinal : D ≤ η * ‖v‖ := by
    have h₀ := hest s₀ hs₀
    have hc := mul_le_mul_of_nonneg_right hεcoef (norm_nonneg v)
    dsimp only [D] at *
    nlinarith
  exact (hmax' t ht).trans hfinal

end Hilbert16
