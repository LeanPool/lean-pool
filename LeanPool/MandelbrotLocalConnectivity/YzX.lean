/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzA
public import LeanPool.MandelbrotLocalConnectivity.PrimitiveSize
public import LeanPool.MandelbrotLocalConnectivity.BersRD
public import LeanPool.MandelbrotLocalConnectivity.Transport
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-! # The metric condition for `s ↦ m_s⁻¹(v(s))`

`m` is a holomorphic motion of the plane, `v` holomorphic on the disk, `X s = m_s⁻¹(v s)`. Where
`s ↦ m_s(X s₀) - v s` has a simple zero at `s₀`, `X` is metrically quasiconformal near `s₀`, with
a constant that depends only on a bound `ρ < 1` for `‖s₀‖`.
This is the inverse of the map in `transv` (`MLC/YzA.lean`), done directly: for `|a - s₀| = |b -
s₀|` the distances of `m_a(X a)`, `m_a(X s₀)` and of `m_b(X b)`, `m_b(X s₀)` are comparable (`=
|κ| |a - s₀| (1 + o(1))`), and
`m_b⁻¹` is a time of a holomorphic motion with another base point (`rebase`), so it is
quasisymmetric with the same constant.
* `inv_qs`; `near_cond`; `near_inj` (`X` is injective near `s₀`); `exists_mqc`: the statement in a
  coordinate `ψ`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Near (Schottky)
open MLC.Slod (IsMot)
open MLC.Gehr (Cond MQc)

/-- the motion with the base point `b` -/
lemma rebase (N : Transport.Motion) {b : ℂ} (hb : ‖b‖ < 1) :
    IsMot univ fun σ y => N.H (moeb b σ) ((N.H b).symm y)
    where
  start y
    _ := by
    have : moeb b 0 = b := by simp [moeb]
    simp only [this, Homeomorph.apply_symm_apply]
  hol y _ := (N.hol _).comp (moeb_diff hb) (moeb_maps hb)
  inj σ _ := ((N.H _).injective.comp (N.H b).symm.injective).injOn

/-- **the inverse of a time of a motion is quasisymmetric** -/
theorem inv_qs (hS : Schottky) (K : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ S : ℝ,
      1 ≤ S ∧
        ∀ (N : Transport.Motion) (b : ℂ),
          ‖b‖ ≤ ρ →
            ∀ p q z : ℂ,
              q ≠ z →
                ‖p - z‖ ≤ K * ‖q - z‖ →
                  ‖(N.H b).symm p - (N.H b).symm z‖ ≤
                    S * ‖(N.H b).symm q - (N.H b).symm z‖ :=
  by
  obtain ⟨S, h1, h⟩ := IsMot.qs hS K hρ
  refine ⟨S, h1, fun N b hb p q z hq hle => ?_⟩
  have e : ∀ y, N.H (moeb b (-b)) ((N.H b).symm y) = (N.H b).symm y := fun y =>
    by
    have : moeb b (-b) = 0 := by simp [moeb]
    rw [this, N.start]
  have :=
    h univ _ (rebase N (hb.trans_lt hρ)) p trivial q trivial z trivial hq hle (-b)
      (by rwa [norm_neg])
  simp only [e] at this; exact this

lemma symm_cont (N : Transport.Motion) {v : ℂ → ℂ} {s₀ : ℂ} (hv : ContinuousAt v s₀)
    (hs : s₀ ∈ ball (0 : ℂ) 1) : ContinuousAt (fun s => (N.H s).symm (v s)) s₀ :=
  ContinuousAt.comp (g := fun p : ℂ × ℂ => (N.H p.1).symm p.2) (f := fun s => (s, v s))
    (N.cont_symm.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩))
    (continuousAt_id.prodMk hv)

/-- **the metric condition** -/
theorem near_cond (hS : Schottky) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ H : ℝ,
      1 ≤ H ∧
        ∀ (N : Transport.Motion) (v : ℂ → ℂ) (s₀ x₀ : ℂ),
          DifferentiableOn ℂ v (ball 0 1) →
            ‖s₀‖ < ρ →
              N.H s₀ x₀ = v s₀ →
                deriv (fun s => N.H s x₀ - v s) s₀ ≠ 0 →
                  ∃ δ > 0,
                    ∀ a ∈ ball s₀ δ,
                      ∀ b ∈ ball s₀ δ,
                        ‖a - s₀‖ ≤ 2 * ‖b - s₀‖ →
                          ‖b - s₀‖ ≤ 2 * ‖a - s₀‖ →
                            ‖(N.H a).symm (v a) - x₀‖ ≤ H * ‖(N.H b).symm (v b) - x₀‖ :=
  by
  obtain ⟨S, hS1, hqs⟩ := inv_qs hS 16 hρ
  refine ⟨S, hS1, fun N v s₀ x₀ hv hs₀ e₀ hκ => ?_⟩
  set κ := deriv (fun s => N.H s x₀ - v s) s₀ with hκd
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  have hs₀1 : s₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hs₀.trans hρ)
  have hd : HasDerivAt (fun s => N.H s x₀ - v s) κ s₀ :=
    (((N.hol x₀).sub hv).differentiableAt (isOpen_ball.mem_nhds hs₀1)).hasDerivAt
  have e1 :
    ∀ᶠ s in 𝓝 s₀,
      ‖κ‖ / 2 * ‖s - s₀‖ ≤ ‖N.H s x₀ - v s‖ ∧ ‖N.H s x₀ - v s‖ ≤ 2 * ‖κ‖ * ‖s - s₀‖ :=
    by
    filter_upwards [BersR.near_deriv hd hκ] with s hs
    rw [show N.H s₀ x₀ - v s₀ = 0 from sub_eq_zero.2 e₀, sub_zero] at hs
    have := mul_nonneg hκ0.le (norm_nonneg (s - s₀))
    constructor <;> nlinarith [hs.1, hs.2]
  set R := (1 - ρ) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  obtain ⟨B, hB⟩ :
    ∃ B : ℝ, ∀ s : ℂ, ‖s‖ ≤ ρ + R → ∀ x, ‖x - x₀‖ ≤ 1 → ‖N.H s x - N.H s x₀‖ < B :=
    by
    have hK : IsCompact (closedBall (0 : ℂ) (ρ + R) ×ˢ closedBall x₀ 1) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨B, hB⟩ :=
      hK.exists_bound_of_continuousOn
        (N.cont.mono fun p hp =>
          ⟨mem_ball_zero_iff.2
              ((mem_closedBall_zero_iff.1 hp.1).trans_lt (by rw [hR]; linarith)),
            mem_univ _⟩)
    refine ⟨2 * B + 1, fun s hs x hx => ?_⟩
    have h1 := hB (s, x) ⟨mem_closedBall_zero_iff.2 hs, mem_closedBall_iff_norm.2 hx⟩
    have h2 := hB (s, x₀) ⟨mem_closedBall_zero_iff.2 hs, mem_closedBall_self zero_le_one⟩
    have := norm_sub_le (N.H s x) (N.H s x₀)
    simp only at h1 h2; linarith
  have hBp : 0 < B := (norm_nonneg _).trans_lt (hB s₀ (by linarith) x₀ (by simp))
  have hX₀ : (N.H s₀).symm (v s₀) = x₀ := by rw [← e₀, Homeomorph.symm_apply_apply]
  have e2 : ∀ᶠ s in 𝓝 s₀, ‖(N.H s).symm (v s) - x₀‖ ≤ 1 :=
    by
    have h1 := symm_cont N (hv.continuousOn.continuousAt (isOpen_ball.mem_nhds hs₀1)) hs₀1
    have h2 := h1.eventually_mem (closedBall_mem_nhds _ one_pos)
    filter_upwards [h2] with s hs
    rw [hX₀] at hs; exact mem_closedBall_iff_norm.1 hs
  have e3 :
    ∀ᶠ s in 𝓝 s₀,
      ‖s - s₀‖ ≤ R / 8 ∧
        (s ≠ s₀ → 12 / R * ‖s - s₀‖ * Real.log (2 * B / ‖κ‖ / ‖s - s₀‖) ≤ Real.log 2) :=
    by
    have h1 : Tendsto (fun s : ℂ => ‖s - s₀‖) (𝓝 s₀) (𝓝 0) :=
      by
      have := ((continuous_id.sub (continuous_const (y := s₀))).norm).tendsto s₀
      simpa using this
    refine (h1.eventually_le_const (by positivity)).and ?_
    have h2 :=
      (small_log (c := 12 / R) (C := 2 * B / ‖κ‖) (by positivity)).eventually_le_const
        (Real.log_pos one_lt_two)
    obtain ⟨δ, hδ, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    filter_upwards [h1.eventually_lt_const hδ] with s hs hne
    exact h3 ⟨norm_pos_iff.2 (sub_ne_zero.2 hne), hs⟩
  have e4 : ∀ᶠ s in 𝓝 s₀, ‖s‖ < ρ :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hs₀
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨δ, hδ, fun a ha b hb hab hba => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3, ⟨a4, a5⟩, a6⟩ := h4 a ha
  obtain ⟨⟨b1, -⟩, -, ⟨b4, -⟩, b6⟩ := h4 b hb
  set xa := (N.H a).symm (v a) with hxa
  set xb := (N.H b).symm (v b) with hxb
  have ea : N.H a xa = v a := (N.H a).apply_symm_apply _
  have eb : N.H b xb = v b := (N.H b).apply_symm_apply _
  by_cases hx : xa = x₀
  · rw [hx, sub_self, norm_zero]; positivity
  have ha0 : a ≠ s₀ := fun h => hx (by rw [hxa, h]; exact hX₀)
  have n1 : 0 < ‖a - s₀‖ := norm_pos_iff.2 (sub_ne_zero.2 ha0)
  have hball : ∀ s ∈ ball b R, ‖s‖ ≤ ρ + R := fun s hs =>
    by
    have := norm_le_norm_add_norm_sub' s b
    rw [mem_ball_iff_norm] at hs; linarith
  have hball1 : ball b R ⊆ ball 0 1 := fun s hs =>
    mem_ball_zero_iff.2 ((hball s hs).trans_lt (by rw [hR]; linarith))
  have hne : ∀ s, N.H s xa - N.H s x₀ ≠ 0 := fun s h =>
    hx ((N.H s).injective (sub_eq_zero.1 h))
  have hdab : ‖a - b‖ ≤ 3 * ‖a - s₀‖ :=
    by
    have := norm_sub_le_norm_sub_add_norm_sub a s₀ b
    rw [norm_sub_rev s₀] at this;
    linarith
      -- the difference changes little between the times `a`, `b`
  have k1 : ‖N.H b xa - N.H b x₀‖ ≤ 2 * ‖N.H a xa - N.H a x₀‖ :=
    by
    by_cases hle : ‖N.H b xa - N.H b x₀‖ ≤ ‖N.H a xa - N.H a x₀‖
    · linarith [norm_nonneg (N.H a xa - N.H a x₀)]
    push Not at hle
    have k2 :=
      harnack (φ := fun s => N.H s xa - N.H s x₀) (s := b) (s' := a) (R := R) (B := B)
        (((N.hol xa).sub (N.hol x₀)).mono hball1) (fun s _ => hne s)
        (fun s hs => hB s (hball s hs) xa a3) hR0 (by linarith)
    refine k2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← Real.le_log_iff_exp_le two_pos]
    refine le_trans ?_ (a5 ha0)
    have n2 : 0 < ‖N.H b xa - N.H b x₀‖ := norm_pos_iff.2 (hne b)
    have k3 : ‖κ‖ / 2 * ‖a - s₀‖ ≤ ‖N.H b xa - N.H b x₀‖ := by
      rw [ea, norm_sub_rev] at hle; exact a1.trans hle.le
    have k4 : 0 ≤ Real.log (B / ‖N.H b xa - N.H b x₀‖) :=
      Real.log_nonneg ((one_le_div n2).2 (hB b (hball _ (mem_ball_self hR0)) xa a3).le)
    have k5 : Real.log (B / ‖N.H b xa - N.H b x₀‖) ≤ Real.log (2 * B / ‖κ‖ / ‖a - s₀‖) :=
      by
      refine Real.log_le_log (by positivity) ?_
      rw [div_div, div_le_div_iff₀ n2 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left k3 hBp.le]
    have k6 : 4 * (‖a - b‖ / R) ≤ 12 / R * ‖a - s₀‖ := by
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hR0]; linarith
    exact mul_le_mul k6 k5 k4 (by positivity)
  have k7 : ‖N.H b xa - N.H b x₀‖ ≤ 16 * ‖N.H b xb - N.H b x₀‖ :=
    by
    rw [ea, norm_sub_rev (v a)] at k1
    rw [eb, norm_sub_rev (v b)]
    have := mul_le_mul_of_nonneg_left hab hκ0.le
    linarith
  have hbx : N.H b xb ≠ N.H b x₀ := fun h =>
    by
    rw [h, sub_self, norm_zero, mul_zero] at k7
    exact hne b (norm_le_zero_iff.1 k7)
  have := hqs N b b6.le _ _ _ hbx k7
  simpa only [Homeomorph.symm_apply_apply] using this

/-- **`X` is injective near `s₀`** -/
theorem near_inj (N : Transport.Motion) {v : ℂ → ℂ} {s₀ x₀ : ℂ} (hv : DifferentiableOn ℂ v (ball 0
    1)) (hs₀ : s₀ ∈ ball (0 : ℂ) 1) (e₀ : N.H s₀ x₀ = v s₀) (hκ : deriv (fun s => N.H s x₀ - v s)
    s₀ ≠ 0) :
    ∃ δ > 0, InjOn (fun s => (N.H s).symm (v s)) (ball s₀ δ) := by
  set κ := deriv (fun s => N.H s x₀ - v s) s₀ with hκd
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  have hF : ∀ x, DifferentiableOn ℂ (fun s => N.H s x - v s) (ball 0 1) := fun x => (N.hol x).sub hv
  have h1 : TendstoLocallyUniformlyOn (fun x s => N.H s x - v s) (fun s => N.H s x₀ - v s) (𝓝 x₀)
      (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK hKc
    have hc : ContinuousOn (Function.uncurry fun (x : ℂ) (s : ℂ) => N.H s x - v s)
        (closedBall x₀ 1 ×ˢ K) := by
      refine ContinuousOn.sub ?_ ?_
      · exact N.cont.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨hK hp.2,
          mem_univ _⟩
      · exact (hv.continuousOn.mono hK).comp (t := K) continuousOn_snd fun p hp => hp.2
    have h2 := UniformContinuousOn.tendstoUniformlyOn (F := fun (x : ℂ) (s : ℂ) => N.H s x - v s)
        (((isCompact_closedBall x₀ 1).prod hKc).uniformContinuousOn_of_continuous hc)
        (mem_closedBall_self zero_le_one)
    rwa [nhdsWithin_eq_nhds.2 (closedBall_mem_nhds x₀ one_pos)] at h2
  have h2 := h1.deriv (Eventually.of_forall hF) isOpen_ball
  have h3 : ContinuousAt (deriv fun s => N.H s x₀ - v s) s₀ := ((hF x₀).deriv
      isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hs₀)
  obtain ⟨t, ht, h4⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 h2 (‖κ‖ / 4) (by positivity) s₀ hs₀
  rw [isOpen_ball.nhdsWithin_eq hs₀] at ht
  have h5 : ∀ᶠ s in 𝓝 s₀, dist (deriv (fun s => N.H s x₀ - v s) s) κ < ‖κ‖ / 4 :=
      h3.eventually_mem (ball_mem_nhds _ (show 0 < ‖κ‖ / 4 by positivity))
  obtain ⟨δ₁, hδ₁, h6⟩ := Metric.eventually_nhds_iff_ball.1 (h5.and (ht : ∀ᶠ s in 𝓝 s₀, s ∈ t)
      |>.and (isOpen_ball.mem_nhds hs₀ : ∀ᶠ s in 𝓝 s₀, s ∈ ball (0 : ℂ) 1))
  have h7 := symm_cont N (hv.continuousOn.continuousAt (isOpen_ball.mem_nhds hs₀)) hs₀
  rw [ContinuousAt, ← e₀, Homeomorph.symm_apply_apply] at h7
  obtain ⟨δ₂, hδ₂, h8⟩ := Metric.eventually_nhds_iff_ball.1 (h7.eventually h4)
  refine ⟨min δ₁ δ₂, by positivity, fun a ha b hb e => ?_⟩
  have e : (N.H a).symm (v a) = (N.H b).symm (v b) := e
  have ha1 := ball_subset_ball (min_le_left δ₁ δ₂) ha; have hb1 := ball_subset_ball (min_le_left
      δ₁ δ₂) hb
  have h9 := h8 a (ball_subset_ball (min_le_right _ _) ha)
  set x := (N.H a).symm (v a) with hx
  have k1 : N.H a x - v a = 0 := sub_eq_zero.2 ((N.H a).apply_symm_apply _)
  have k2 : N.H b x - v b = 0 := by rw [e]; exact sub_eq_zero.2 ((N.H b).apply_symm_apply _)
  have k3 : ∀ s ∈ ball s₀ δ₁, HasDerivWithinAt (fun s => N.H s x - v s - κ * s) (deriv (fun s =>
      N.H s x - v s) s - κ) (ball s₀ δ₁) s := fun s hs => by
    have := ((hF x).differentiableAt (isOpen_ball.mem_nhds (h6 s hs).2)).hasDerivAt.sub
        ((hasDerivAt_id s).const_mul κ)
    simp only [mul_one] at this; exact this.hasDerivWithinAt
  have k4 := (convex_ball s₀ δ₁).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖κ‖ / 2)
      k3 (fun s hs => by
    have a1 := h9 s (h6 s hs).1.2; have a2 := (h6 s hs).1.1
    rw [dist_eq_norm] at a1 a2
    rw [norm_sub_rev] at a1
    calc _ = ‖(deriv (fun s => N.H s x - v s) s - deriv (fun s => N.H s x₀ - v s) s)
        + (deriv (fun s => N.H s x₀ - v s) s - κ)‖ := by congr 1; ring
      _ ≤ ‖κ‖ / 4 + ‖κ‖ / 4 := (norm_add_le _ _).trans (add_le_add a1.le a2.le)
      _ = _ := by ring) hb1 ha1
  rw [k1, k2, show 0 - κ * a - (0 - κ * b) = -(κ * (a - b)) by ring, norm_neg, norm_mul] at k4
  by_contra hne
  have : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith [mul_pos hκ0 this]

/-- **`c ↦ m_{ψ(c)}⁻¹(p(c))` is locally quasiconformal** where the zeros are simple, with a
constant that depends only on `ρ` -/
theorem exists_mqc (hS : Schottky) {ρ : ℝ} (hρ : ρ < 1) : ∃ H : ℝ, 1 ≤ H ∧ ∀ (N :
    Transport.Motion) (ψ p : ℂ → ℂ) (U O : Set ℂ), IsOpen U → DifferentiableOn ℂ ψ U → InjOn ψ U →
    ψ '' U = ball 0 1 → DifferentiableOn ℂ p U → IsOpen O → O ⊆ U →
    (∀ c ∈ O, ‖ψ c‖ < ρ ∧ deriv (fun c' => p c' - N.H (ψ c') ((N.H (ψ c)).symm (p c))) c ≠ 0)
        → ∀ c ∈ O, ∃ ε > 0, ball c ε ⊆ O ∧ MQc (ball c ε) (fun c => (N.H (ψ c)).symm (p c)) H := by
  obtain ⟨H, hH, key⟩ := near_cond hS hρ
  refine ⟨H, hH, fun N ψ p U O hU hψ hi him hp hO hOU h => ?_⟩
  obtain ⟨g1, g2⟩ := Two.inv_holo hU hψ hi
  set g := Function.invFunOn ψ U
  rw [him] at g1 g2
  have hm : ∀ {c}, c ∈ U → ψ c ∈ ball (0 : ℂ) 1 := fun hc => him ▸ mem_image_of_mem ψ hc
  have hg : ∀ {c}, c ∈ U → g (ψ c) = c := fun hc => hi (g1 _ (hm hc)).1 hc (g1 _ (hm hc)).2
  have hv : DifferentiableOn ℂ (p ∘ g) (ball 0 1) := hp.comp g2 fun s hs => (g1 s hs).1
  have hvc : ∀ {c}, c ∈ U → (p ∘ g) (ψ c) = p c := fun hc => congrArg p (hg hc)
  have hψ' : ∀ {c}, c ∈ U → HasDerivAt ψ (deriv ψ c) c := fun hc => (hψ.differentiableAt
      (hU.mem_nhds hc)).hasDerivAt
  -- the zero in the coordinate `s = ψ c`
  have hz : ∀ c ∈ O, deriv (fun s => N.H s ((N.H (ψ c)).symm (p c)) - (p ∘ g) s) (ψ c) ≠ 0 :=
      fun c hc h0 => by
    have hcU := hOU hc
    have d1 := (((N.hol ((N.H (ψ c)).symm (p c))).sub hv).differentiableAt (isOpen_ball.mem_nhds
        (hm hcU))).hasDerivAt
    have d2 : HasDerivAt (fun s => N.H s ((N.H (ψ c)).symm (p c)) - (p ∘ g) s) 0 (ψ c) :=
        by rw [← h0]; exact d1
    have d3 := (d2.comp c (hψ' hcU)).neg
    refine (h c hc).2 ?_
    rw [zero_mul, neg_zero] at d3
    refine (d3.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hU.mem_nhds hcU] with c' hc'
    simp only [Pi.neg_apply, Function.comp_apply, hg hc', neg_sub]
  intro c hc
  have hcU := hOU hc
  obtain ⟨δ, hδ, hinj⟩ := near_inj N hv (hm hcU) (by rw [Homeomorph.apply_symm_apply, hvc hcU])
      (hz c hc)
  have h1 := (hψ' hcU).continuousAt.eventually_mem (ball_mem_nhds _ hδ)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (hO.mem_nhds hc : ∀ᶠ x in 𝓝 c,
      x ∈ O))
  refine ⟨ε, hε, fun x hx => (h2 x hx).2, isOpen_ball, fun x hx => ?_, fun x hx y hy e => ?_,
      fun x hx => ?_⟩
  · have hxU := hOU (h2 x hx).2
    exact (ContinuousAt.comp (g := fun p : ℂ × ℂ => (N.H p.1).symm p.2) (f := fun c => (ψ c, p c))
        (N.cont_symm.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hm hxU, mem_univ _⟩))
      ((hψ' hxU).continuousAt.prodMk (hp.continuousOn.continuousAt (hU.mem_nhds
          hxU)))).continuousWithinAt
  · have hxU := hOU (h2 x hx).2; have hyU := hOU (h2 y hy).2
    refine hi hxU hyU (hinj (h2 x hx).1 (h2 y hy).1 ?_)
    simp only [hvc hxU, hvc hyU]; exact e
  · have hxO := (h2 x hx).2
    have hxU := hOU hxO
    obtain ⟨η, hη, h3⟩ := key N _ (ψ x) _ hv (h x hxO).1 (by rw [Homeomorph.apply_symm_apply,
        hvc hxU]) (hz x hxO)
    have hne : deriv ψ x ≠ 0 := Koebe.deriv_ne_zero_of_injOn hU hψ hi hxU
    have hn0 : 0 < ‖deriv ψ x‖ := norm_pos_iff.2 hne
    obtain ⟨r₀, hr₀, h4⟩ := Metric.eventually_nhds_iff_ball.1 ((BersR.near_deriv (hψ' hxU)
        hne).and (((hψ' hxU).continuousAt.eventually_mem (ball_mem_nhds _ hη)).and (hU.mem_nhds
        hxU : ∀ᶠ y in 𝓝 x, y ∈ U)))
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr a b ha hb
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h4 a (by rw [mem_ball, ha]; exact hr.2)
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h4 b (by rw [mem_ball, hb]; exact hr.2)
    rw [dist_eq_norm] at ha hb
    rw [ha] at a1 a2; rw [hb] at b1 b2
    have := mul_pos hn0 hr.1
    have h5 := h3 _ a3 _ b3 (by nlinarith) (by nlinarith)
    rw [hvc a4, hvc b4] at h5
    rw [dist_eq_norm, dist_eq_norm]; exact h5

end MLC.Yoc
