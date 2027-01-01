/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CriticalOrbit
public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit
public import LeanPool.MandelbrotLocalConnectivity.RootCycle

/-! # The cycle born at a satellite root: Proposition A.9 of [Jas26b]

`f_c(z) = z² + c`. All results are in the namespace `MLC.SatRoot`.

* `local_cycle`: the local analysis. For `F_μ(u) = μ u + O(u²)` near `(ξ, 0)`, `ξ` a primitive
  `q`-th root of unity, and
  `F_ξ^q(u) - u = β u^(q+1) + O(u^(q+2))`, `β ≠ 0`: exactly `q` small zeros of `Φ_μ`, simple, one
  `q`-cycle, multiplier `m(μ)`
  holomorphic at `ξ`, `m(ξ) = 1`, `m'(ξ) = -q²/ξ`.
* `LeauFatou.nondeg`: `β ≠ 0` for `f_c^p` at a point of a `p`-cycle whose multiplier is a
  primitive `q`-th root of unity.
* `proposition_A_9`: Proposition A.9; the conclusion is the structure `A9`.
  `proposition_A_9_of_ext`: the same with the
  extension of `ψ_H` near `ξ` ([Jas26d, Theorem 1.3]) as a hypothesis; in `proposition_A_9` it is
  supplied by `MLC/NoTwins.lean`.
* `exists_attached`: the component `H'` attached at `ψ_H(ξ)` exists and is unique; `attached_two`:
  a concrete instance.
* `labelled_turn`: the monodromy at the root. The cycle of `H'`, continued around `λ = 1`, is
  shifted by `ν' p` labels,
  `ξ^ν' = e(1/q)`; the conclusion is the structure `Labelled`.
* `exists_rootData`: the structure `Near.RootData` of `MLC/RootCycle.lean`, with all its fields.
* `lemma_4_1_c`: Lemma 4.1(c), with `W(μ)` a function of `μ ∈ D(0, 1+κ) \ {1}` as a set. It needs
  neither Proposition A.9 nor
  `LeauFatou`. `lemma_4_1_c_labelled`: the labels of `W` near `μ = 1`.

Hypotheses, all ACCEPTED: `LeauFatou` (Milnor, Lemma 10.1, Theorems 10.5 and 10.15);
`Cusp.Uniformization` and `Near.Schottky`
(only in `proposition_A_9` and `exists_ext`, through [Jas26d, Theorem 1.3]); `Quad.Charts`
(Douady-Hubbard, only in
`exists_attached`); the fields of `Attached` and `Quad.MultChart` (Douady-Hubbard). `FinOrb.Comp`,
in the statements of Lemma
4.1(c), contains [Jas26b, Theorem 2.1], which is NEW.

The proof differs from the paper. Instead of Rouché's theorem in `u = τ w`, the equation `F_μ^q(u)
= u` is solved for `μ` as a
function of `u`; then `μ - ξ = T(u)^q` with `T` a local coordinate, and the `q` zeros are
`T⁻¹(t)`, `t^q = μ - ξ`. The paper's
"this set belongs to `H'`" is derived from the definition of `H'` (its root is `c₀`) and from the
uniqueness of the parabolic
cycle (`LeauFatou.unique`). -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.SatRoot

section tools

/--
Division by the second variable: if `G(x, 0) = 0` near `x₀`, then `G(x, u) = u Φ(x, u)` with
`Φ` of class `C¹`
(`Φ(x, u) = ∫₀¹ ∂_u G(x, t u) dt`). -/
lemma hadamard {G : ℂ × ℂ → ℂ} {x₀ : ℂ} (hG : AnalyticAt ℂ G (x₀, 0))
    (h0 : ∀ᶠ x in 𝓝 x₀, G (x, 0) = 0) :
    ∃ Φ : ℂ × ℂ → ℂ, ContDiffAt ℂ 1 Φ (x₀, 0) ∧ ∀ᶠ p in 𝓝 (x₀, (0 : ℂ)), G p = p.2 * Φ p :=
  by
  have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x₀, (0 : ℂ)), G (p.1, 0) = 0 :=
    (continuous_fst.tendsto (x₀, (0 : ℂ))).eventually h0
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 (hG.eventually_analyticAt.and h2)
  set B := ball (x₀, (0 : ℂ)) r
  set k := closedBall (0 : ℂ) 1
  have hin : ∀ p ∈ B, ∀ t ∈ k, ((p.1, t * p.2) : ℂ × ℂ) ∈ B :=
    by
    intro p hp t ht
    simp only [B, mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_mul] at hp ⊢
    have : ‖t‖ ≤ 1 := by simpa [k] using ht
    exact ⟨hp.1, lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) this) hp.2⟩
  let F : ℂ × ℂ → ℂ → ℂ := fun p t => fderiv ℂ G (p.1, t * p.2) (0, 1)
  let ν : Measure ℂ := (volume.restrict (Icc (0 : ℝ) 1)).map ((↑) : ℝ → ℂ)
  have hF : ContDiffOn ℂ 1 F.uncurry (B ×ˢ k) :=
    by
    intro v hv
    have a1 : AnalyticAt ℂ G (v.1.1, v.2 * v.1.2) := (hrs _ (hin _ hv.1 _ hv.2)).1
    have a2 : ContDiffAt ℂ 1 (fderiv ℂ G) (v.1.1, v.2 * v.1.2) := a1.fderiv.contDiffAt
    have a3 : ContDiffAt ℂ 1 (fun v : (ℂ × ℂ) × ℂ => ((v.1.1, v.2 * v.1.2) : ℂ × ℂ)) v := by
      fun_prop
    have a4 : ContDiffAt ℂ 1 (fun v : (ℂ × ℂ) × ℂ => fderiv ℂ G (v.1.1, v.2 * v.1.2)) v :=
      ContDiffAt.comp v a2 a3
    exact (a4.clm_apply contDiffAt_const).contDiffWithinAt
  have hk : IsCompact k := isCompact_closedBall _ _
  have hfin : ν k ≠ ⊤ :=
    by
    have : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      rw [Measure.map_apply Complex.measurable_ofReal MeasurableSet.univ]
      simp
    exact measure_ne_top _ _
  refine ⟨fun p => ∫ a in k, F p a ∂ν, ?_, ?_⟩
  · exact
      (ContDiffOn.parametric_integral (n := 1) isOpen_ball hk subset_rfl hF hfin).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with p hp
    have e1 : ∫ a in k, F p a ∂ν = ∫ t in (0 : ℝ)..1, F p t :=
      by
      have me : MeasurableEmbedding ((↑) : ℝ → ℂ) :=
        Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding
      rw [me.setIntegral_map, Measure.restrict_restrict (me.measurable hk.measurableSet),
        intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      congr 2
      ext t
      simp only [mem_inter_iff, mem_preimage, k, mem_closedBall, dist_zero_right,
        Complex.norm_real, mem_Icc, and_iff_right_iff_imp, Real.norm_eq_abs, abs_le]
      intro h; constructor <;> linarith [h.1, h.2]
    have hk' : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) ∈ k :=
      by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simp only [k, mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have e2 :
      ∫ t in (0 : ℝ)..1, p.2 * F p t =
        G (p.1, ((1 : ℝ) : ℂ) * p.2) - G (p.1, ((0 : ℝ) : ℂ) * p.2) :=
      by
      refine
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ =>
          G (p.1, (t : ℂ) * p.2)) (fun t ht => ?_) ?_
      · have b1 := (hrs _ (hin _ hp _ (hk' t ht))).1.differentiableAt.hasFDerivAt
        have b2 : HasDerivAt (fun t : ℂ => ((p.1, t * p.2) : ℂ × ℂ)) (0, 1 * p.2) (t : ℂ) :=
          (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).mul_const _)
        have b3 := (HasFDerivAt.comp_hasDerivAt (t : ℂ) b1 b2).comp_ofReal
        have e : ((0 : ℂ), 1 * p.2) = p.2 • ((0 : ℂ), (1 : ℂ)) := by simp
        rw [e, map_smul, smul_eq_mul] at b3
        exact b3
      · refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul ?_
        have c1 := hF.continuousOn
        exact
          c1.comp (f := fun t : ℝ => (p, (t : ℂ))) (by fun_prop) fun t ht => ⟨hp, hk' t ht⟩
    rw [e1, ← intervalIntegral.integral_const_mul, e2]
    simp [(hrs p hp).2]

lemma analyticAt_of_contDiffAt_one {f : ℂ → ℂ} {x : ℂ} (h : ContDiffAt ℂ 1 f x) :
    AnalyticAt ℂ f x :=
  by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually (by simp)] with y hy using hy.differentiableAt (by simp)

lemma exists_root {h : ℂ → ℂ} {x₀ : ℂ} (hh : AnalyticAt ℂ h x₀) (h0 : h x₀ ≠ 0) {q : ℕ}
    (hq : 0 < q) : ∃ R : ℂ → ℂ, AnalyticAt ℂ R x₀ ∧ R x₀ ≠ 0 ∧ ∀ z, R z ^ q = h z :=
  by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (h x₀) hq
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hq.ne'] at hc; exact h0 hc.symm
  refine ⟨fun z => c * (h z / h x₀) ^ ((q : ℂ)⁻¹), ?_, ?_, fun z => ?_⟩
  · refine
      analyticAt_const.mul
        (AnalyticAt.cpow (hh.div analyticAt_const h0) analyticAt_const ?_)
    simp [h0]
  · simp [h0, hc0]
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hq.ne', hc]; field_simp

lemma exists_inverse {T : ℂ → ℂ} {a : ℂ} (hT : AnalyticAt ℂ T a) (h0 : deriv T a ≠ 0) :
    ∃ S : ℂ → ℂ,
      AnalyticAt ℂ S (T a) ∧
        S (T a) = a ∧
          HasDerivAt S (deriv T a)⁻¹ (T a) ∧
            (∀ᶠ u in 𝓝 a, S (T u) = u) ∧ ∀ᶠ t in 𝓝 (T a), T (S t) = t :=
  by
  have hs : HasStrictDerivAt T (deriv T a) a := hT.hasStrictDerivAt
  have hs' := hs.hasStrictFDerivAt_equiv h0
  refine
    ⟨hs.localInverse T _ a h0, ?_, hs'.localInverse_apply_image, ?_,
      hs'.eventually_left_inverse, hs'.eventually_right_inverse⟩
  · exact
      (ContDiffAt.to_localInverse (n := ⊤) (f' :=
          ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h0)) hT.contDiffAt
          hs'.hasFDerivAt (by simp)).analyticAt
  · exact (hs.to_localInverse h0).hasDerivAt

/-- An analytic function with a limit of `E(u)/u^q` is divisible by `u^q`. -/
lemma div_pow {E : ℂ → ℂ} (hE : AnalyticAt ℂ E 0) {q : ℕ} {c : ℂ}
    (h : Tendsto (fun u => E u / u ^ q) (𝓝[≠] 0) (𝓝 c)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = c ∧ ∀ u ≠ 0, E u = u ^ q * g u := by
  refine ⟨Function.update (fun u => E u / u ^ q) 0 c, ?_, by simp, fun u hu => ?_⟩
  · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.2 h)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hE.eventually_analyticAt] with u hu hE'
    have hu' : u ≠ 0 := hu
    have hd : DifferentiableAt ℂ (fun u => E u / u ^ q) u :=
      hE'.differentiableAt.fun_div (differentiableAt_id.pow q) (pow_ne_zero q hu')
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hu'] with v hv
    rw [Function.update_of_ne hv]
  · rw [Function.update_of_ne hu]; field_simp

lemma root_isolated {ξ : ℂ} {q : ℕ} (hq : 0 < q) (hξ : ξ ^ q = 1) :
    ∀ᶠ z in 𝓝 ξ, z ^ q = 1 → z = ξ :=
  by
  have h0 : ξ ≠ 0 := by rintro rfl; rw [zero_pow hq.ne'] at hξ; exact zero_ne_one hξ
  have h1 : (q : ℂ) * ξ ^ (q - 1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hq.ne') (pow_ne_zero _ h0)
  have h2 := (hasDerivAt_pow q ξ).eventually_ne (c := 1) h1
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h2] with z hz hz1
  by_contra hne
  exact hz hne hz1

/--
a function invariant under multiplication by a primitive `q`-th root of unity is a function of the
`q`-th power
-/
lemma descend {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {q : ℕ} (hq : 0 < q) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ q) (h : ∀ᶠ t in 𝓝 0, g (ξ * t) = g t) :
    ∃ m : ℂ → ℂ, AnalyticAt ℂ m 0 ∧ ∀ᶠ t in 𝓝 0, m (t ^ q) = g t :=
  by
  have hξn : ‖ξ‖ = 1 := norm_eq_one_of_pow_eq_one hξ.pow_eq_one hq.ne'
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hg.eventually_analyticAt)
  have hinv : ∀ j : ℕ, ∀ t ∈ ball (0 : ℂ) r, g (ξ ^ j * t) = g t :=
    by
    intro j t ht
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, (hrs (ξ ^ j * t) (by simpa [hξn] using ht)).1, ih]
  have hinv' : ∀ s t : ℂ, t ∈ ball (0 : ℂ) r → s ^ q = t ^ q → g s = g t :=
    by
    intro s t ht hst
    by_cases h0 : t = 0
    · subst h0; rw [zero_pow hq.ne'] at hst; rw [pow_eq_zero_iff hq.ne' |>.1 hst]
    · have h1 : (s / t) ^ q = 1 := by rw [_root_.div_pow, hst, div_self (pow_ne_zero _ h0)]
      have : NeZero q := ⟨hq.ne'⟩
      obtain ⟨j, -, hj⟩ := hξ.eq_pow_of_pow_eq_one h1
      have : s = ξ ^ j * t := by rw [hj]; field_simp
      rw [this, hinv j t ht]
  set rt : ℂ → ℂ := fun x => x ^ ((q : ℂ)⁻¹)
  have hrt : ∀ x, rt x ^ q = x := fun x => Complex.cpow_nat_inv_pow x hq.ne'
  have hrtn : ∀ x, x ∈ ball (0 : ℂ) (r ^ q) → rt x ∈ ball (0 : ℂ) r :=
    by
    intro x hx
    rw [mem_ball_zero_iff] at hx ⊢
    rw [← hrt x, norm_pow] at hx
    exact lt_of_pow_lt_pow_left₀ q hr.le hx
  have hrc : Tendsto rt (𝓝 0) (𝓝 0) :=
    by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε ^ q, by positivity, fun {x} hx => ?_⟩
    rw [dist_zero_right] at hx ⊢
    rw [← hrt x, norm_pow] at hx
    exact lt_of_pow_lt_pow_left₀ q hε.le hx
  have hm : ∀ t ∈ ball (0 : ℂ) r, g (rt (t ^ q)) = g t := fun t ht => hinv' _ _ ht (hrt _)
  refine ⟨fun x => g (rt x), ?_, ?_⟩
  · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (pow_pos hr q))] with x hx hx1
      have hx0 : x ≠ 0 := hx
      set t := rt x
      have ht : t ∈ ball (0 : ℂ) r := hrtn x hx1
      have htx : t ^ q = x := hrt x
      have ht0 : t ≠ 0 := by rintro h; rw [h, zero_pow hq.ne'] at htx; exact hx0 htx.symm
      have hd : deriv (fun t : ℂ => t ^ q) t ≠ 0 :=
        by
        rw [(hasDerivAt_pow q t).deriv]
        exact mul_ne_zero (by exact_mod_cast hq.ne') (pow_ne_zero _ ht0)
      obtain ⟨L, hL, hL1, -, -, hL2⟩ :=
        exists_inverse (T := fun t : ℂ => t ^ q) (a := t) (by fun_prop) hd
      simp only [htx] at hL hL1 hL2
      have hgL : AnalyticAt ℂ (fun y => g (L y)) x :=
        AnalyticAt.comp (g := g) (f := L) (by rw [hL1]; exact (hrs t ht).2) hL
      refine hgL.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [hL2,
        hL.continuousAt.eventually (by rw [hL1]; exact isOpen_ball.mem_nhds ht)] with y h1
        h2
      exact hinv' _ _ h2 (by rw [h1, hrt])
    · have h0 : rt 0 = 0 := by simp [rt, hq.ne']
      have : ContinuousAt g (rt 0) := by rw [h0]; exact hg.continuousAt
      exact ContinuousAt.comp (g := g) (f := rt) this (by rw [ContinuousAt, h0]; exact hrc)
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with t ht using hm t ht

lemma hasDerivAt_mul_cont {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun u => u * g u) (g 0) 0 :=
  by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have : u ≠ 0 := hu
  simp [slope_def_field, this]

end tools

/-! ## The local analysis -/

section localpart

/--
What the local analysis gives for a family `F_μ(u) = μ u + O(u²)` near `(ξ, 0)`. The `q` nonzero
fixed points of `F_μ^q`
near `0` are the points `S(τ)` with `τ^q = μ - ξ`; `T` is the inverse function of `S`, and `m(μ)`
is their multiplier.
-/
structure Born (F : ℂ → ℂ → ℂ) (q : ℕ) (ξ : ℂ) (S T m : ℂ → ℂ) : Prop where
  S_an : AnalyticAt ℂ S 0
  S0 : S 0 = 0
  dS : deriv S 0 ≠ 0
  T_an : AnalyticAt ℂ T 0
  T0 : T 0 = 0
  ST : ∀ᶠ u in 𝓝 0, S (T u) = u
  TS : ∀ᶠ t in 𝓝 0, T (S t) = t
  zeros : ∀ᶠ p : ℂ × ℂ in 𝓝 (ξ, 0), p.2 ≠ 0 → ((F p.1)^[q] p.2 = p.2 ↔ T p.2 ^ q = p.1 - ξ)
  step : ∀ᶠ t in 𝓝 0, F (ξ + t ^ q) (S t) = S (ξ * t)
  m_an : AnalyticAt ℂ m ξ
  m_one : m ξ = 1
  dm : HasDerivAt m (-(q : ℂ) ^ 2 / ξ) ξ
  mult : ∀ᶠ t in 𝓝 0, HasDerivAt (F (ξ + t ^ q))^[q] (m (ξ + t ^ q)) (S t)

variable {F : ℂ → ℂ → ℂ} {q : ℕ} {ξ β : ℂ}

lemma iter_an (hF : AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (ξ, 0)) (h0 : F ξ 0 = 0)
    (n : ℕ) : AnalyticAt ℂ (fun p : ℂ × ℂ => (F p.1)^[n] p.2) (ξ, 0) ∧ (F ξ)^[n] 0 = 0 := by
  induction n with
  | zero => exact ⟨by simpa using! analyticAt_snd, rfl⟩
  | succ n ih =>
    refine ⟨?_, by rw [Function.iterate_succ_apply', ih.2, h0]⟩
    simp only [Function.iterate_succ_apply']
    refine
      AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun p : ℂ × ℂ =>
        (p.1, (F p.1)^[n] p.2)) ?_ (AnalyticAt.prod analyticAt_fst ih.1)
    simp only [ih.2]; exact hF

private lemma analytic_multiplier (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q) (hξ0 : ξ ≠ 0)
    (hF : AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (ξ, 0)) (hF0 : F ξ 0 = 0)
    (hFderiv : HasDerivAt (F ξ) ξ 0)
    {S T M₀ h : ℂ → ℂ} {Φ : ℂ × ℂ → ℂ} {A : ℂ} (hA : A = q / ξ)
    (hΦ : ContDiffAt ℂ 1 Φ (ξ, 0)) (hL1 : fderiv ℂ Φ (ξ, 0) (1, 0) = A)
    (hΦ1 : ∀ᶠ p in 𝓝 (ξ, (0 : ℂ)), ContDiffAt ℂ 1 Φ p)
    (hΦG : ∀ᶠ p : ℂ × ℂ in 𝓝 (ξ, 0), (F p.1)^[q] p.2 - p.2 = p.2 * Φ p)
    (hM₀ : AnalyticAt ℂ M₀ 0) (hM00 : M₀ 0 = ξ)
    (hM₀0 : ∀ᶠ u in 𝓝 0, Φ (M₀ u, u) = 0) (hME : ∀ u, M₀ u = ξ + u ^ q * h u)
    (hh : AnalyticAt ℂ h 0) (hh0' : h 0 ≠ 0) (hS : AnalyticAt ℂ S 0)
    (hS0 : S 0 = 0) (hTS : ∀ᶠ t in 𝓝 0, T (S t) = t)
    (hTq : ∀ u, T u ^ q = M₀ u - ξ)
    (hzeros : ∀ᶠ p : ℂ × ℂ in 𝓝 (ξ, 0), p.2 ≠ 0 →
      ((F p.1)^[q] p.2 = p.2 ↔ T p.2 ^ q = p.1 - ξ))
    (hact : ∀ᶠ u in 𝓝 0, T (F (M₀ u) u) = ξ * T u)
    (hstep : ∀ᶠ t in 𝓝 0, F (ξ + t ^ q) (S t) = S (ξ * t)) :
    ∃ m : ℂ → ℂ, AnalyticAt ℂ m ξ ∧ m ξ = 1 ∧
      HasDerivAt m (-(q : ℂ) ^ 2 / ξ) ξ ∧
      ∀ᶠ t in 𝓝 0, HasDerivAt (F (ξ + t ^ q))^[q] (m (ξ + t ^ q)) (S t) := by
  have hξ1 := hξ.pow_eq_one
  set J : ℂ × ℂ → ℂ := fun p => (F p.1)^[q] p.2
  have hJ : AnalyticAt ℂ J (ξ, 0) := (iter_an hF hF0 q).1
  have hMt : Tendsto (fun u => (M₀ u, u)) (𝓝 0) (𝓝 (ξ, 0)) := by
    have := hM₀.continuousAt.tendsto
    rw [hM00] at this
    exact this.prodMk_nhds tendsto_id
  have hvt : Tendsto (fun u => F (M₀ u) u) (𝓝 0) (𝓝 0) := by
    have := hF.continuousAt.tendsto.comp hMt
    simp only [hF0] at this
    exact this
  have hSt : Tendsto S (𝓝 0) (𝓝 0) := by
    have := hS.continuousAt.tendsto
    rwa [hS0] at this
  have hMS : ∀ᶠ t in 𝓝 0, M₀ (S t) = ξ + t ^ q := by
    filter_upwards [hTS] with t ht
    have := hTq (S t)
    rw [ht] at this
    linear_combination -this
  set D : ℂ → ℂ := fun u => fderiv ℂ J (M₀ u, u) (0, 1)
  have hD : ∀ᶠ u in 𝓝 0, HasDerivAt (F (M₀ u))^[q] (D u) u := by
    filter_upwards [hMt.eventually hJ.eventually_analyticAt] with u hu
    exact HasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((M₀ u, v) : ℂ × ℂ)) u
        hu.differentiableAt.hasFDerivAt
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have hDan : AnalyticAt ℂ D 0 := by
    have a1 : AnalyticAt ℂ (fderiv ℂ J) (ξ, 0) := hJ.fderiv
    have a2 : AnalyticAt ℂ (fun u => fderiv ℂ J (M₀ u, u)) 0 :=
      AnalyticAt.comp (g := fderiv ℂ J) (f := fun u => (M₀ u, u)) (by rw [hM00]; exact a1)
          (AnalyticAt.prod hM₀ analyticAt_id)
    exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp a2
  have hDinv : ∀ᶠ u in 𝓝 0, D (F (M₀ u) u) = D u := by
    have a1 : Tendsto (fun u => fderiv ℂ (fun p : ℂ × ℂ => F p.1 p.2) (M₀ u, u) (0, 1)) (𝓝 0)
        (𝓝 ξ) := by
      have b1 := hF.fderiv.continuousAt.tendsto.comp hMt
      have b2 : HasDerivAt (F ξ) (fderiv ℂ (fun p : ℂ × ℂ => F p.1 p.2) (ξ, 0) (0, 1)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((ξ, v) : ℂ × ℂ)) 0
            hF.differentiableAt.hasFDerivAt
          ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
      rw [← b2.unique hFderiv]
      exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).continuous.tendsto _).comp b1
    have hM₀t : Tendsto M₀ (𝓝 0) (𝓝 ξ) := by have := hM₀.continuousAt.tendsto; rwa [hM00] at this
    filter_upwards [a1.eventually_ne hξ0, hMt.eventually hF.eventually_analyticAt, hD, hact,
      (hM₀t.prodMk_nhds hvt).eventually hJ.eventually_analyticAt, hMt.eventually hzeros]
          with u b1 b2 b3 b4 b5 b6
    have e1 : M₀ (F (M₀ u) u) = M₀ u := by
      have := hTq (F (M₀ u) u); rw [b4, mul_pow, hξ1, one_mul, hTq] at this; linear_combination
          -this
    have c1 : HasDerivAt (F (M₀ u)) (fderiv ℂ (fun p : ℂ × ℂ => F p.1 p.2) (M₀ u, u) (0, 1)) u :=
      HasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((M₀ u, v) : ℂ × ℂ)) u
          b2.differentiableAt.hasFDerivAt
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have c2 : HasDerivAt (F (M₀ u))^[q] (D (F (M₀ u) u)) (F (M₀ u) u) := by
      simp only [D, e1]
      exact HasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((M₀ u, v) : ℂ × ℂ)) (F (M₀ u) u)
        b5.differentiableAt.hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have hfix : (F (M₀ u))^[q] u = u := by
      by_cases hu : u = 0
      · subst hu; rw [hM00]; exact Function.iterate_fixed hF0 q
      · exact (b6 hu).2 (hTq u)
    have c3 := c2.comp u c1
    have c4 := HasDerivAt.comp (h₂ := F (M₀ u)) (h := (F (M₀ u))^[q]) u (by rw [hfix]; exact c1) b3
    rw [← Function.iterate_succ, Function.iterate_succ'] at c3
    have := c3.unique c4
    exact mul_right_cancel₀ b1 (this.trans (mul_comm _ _))
  set g : ℂ → ℂ := fun t => D (S t)
  have hg : AnalyticAt ℂ g 0 := AnalyticAt.comp (g := D) (f := S) (by rw [hS0]; exact hDan) hS
  have hginv : ∀ᶠ t in 𝓝 0, g (ξ * t) = g t := by
    filter_upwards [hstep, hMS, hSt.eventually hDinv] with t a1 a2 a3
    simp only [g]; rw [← a1, ← a2, a3]
  obtain ⟨m₁, hm₁, hm₁g⟩ := descend hg hq hξ hginv
  -- `D(u) = 1 + u^q e(u)`
  set e : ℂ → ℂ := fun u => -(q * h u + u * deriv h u) * fderiv ℂ Φ (M₀ u, u) (1, 0)
  have hDe : ∀ᶠ u in 𝓝 0, D u = 1 + u ^ q * e u := by
    filter_upwards [hMt.eventually hΦ1, hMt.eventually hΦG.eventually_nhds, hD,
        hM₀0.eventually_nhds, hh.eventually_analyticAt]
      with u a1 a2 a3 a4 a5
    set Lu := fderiv ℂ Φ (M₀ u, u)
    have hLu : HasFDerivAt Φ Lu (M₀ u, u) := (a1.differentiableAt (by simp)).hasFDerivAt
    have b1 : HasDerivAt (fun v => Φ (M₀ u, v)) (Lu (0, 1)) u :=
      HasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((M₀ u, v) : ℂ × ℂ)) u hLu ((hasDerivAt_const
          _ _).prodMk (hasDerivAt_id' _))
    have b2 : D u = 1 + (1 * Φ (M₀ u, u) + u * Lu (0, 1)) := by
      have c1 := (hasDerivAt_id' u).add ((hasDerivAt_id' u).fun_mul b1)
      refine a3.unique (c1.congr_of_eventuallyEq ?_)
      have : Tendsto (fun v : ℂ => (M₀ u, v)) (𝓝 u) (𝓝 (M₀ u, u)) := (by fun_prop : Continuous fun
          v : ℂ => (M₀ u, v)).tendsto u
      filter_upwards [this.eventually a2] with v hv
      simp only [Pi.add_apply]; linear_combination hv
    have b3 : HasDerivAt M₀ (q * u ^ (q - 1) * h u + u ^ q * deriv h u) u := by
      have := ((hasDerivAt_pow q u).fun_mul a5.differentiableAt.hasDerivAt).const_add ξ
      exact this.congr_of_eventuallyEq (Eventually.of_forall hME)
    have b4 : HasDerivAt (fun v => Φ (M₀ v, v)) (Lu (q * u ^ (q - 1) * h u + u ^ q * deriv h u,
        1)) u :=
      HasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((M₀ v, v) : ℂ × ℂ)) u hLu (b3.prodMk
          (hasDerivAt_id' _))
    have b5 := b4.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq a4)
    have b6 : ((q * u ^ (q - 1) * h u + u ^ q * deriv h u, 1) : ℂ × ℂ) =
        (q * u ^ (q - 1) * h u + u ^ q * deriv h u) • ((1 : ℂ), (0 : ℂ)) + (0, 1) := by simp
    rw [b6, map_add, map_smul, smul_eq_mul] at b5
    have b7 : u ^ (q - 1) * u = u ^ q := by rw [← pow_succ, Nat.sub_add_cancel hq]
    rw [b2, a4.self_of_nhds]
    simp only [e]
    linear_combination u * b5 - (q * h u * Lu (1, 0)) * b7
  have het : Tendsto (fun u => e u / h u) (𝓝 0) (𝓝 (-(q : ℂ) ^ 2 / ξ)) := by
    have a1 : Tendsto (fun u => fderiv ℂ Φ (M₀ u, u) (1, 0)) (𝓝 0) (𝓝 A) := by
      rw [← hL1]
      have b0 : ContinuousAt (fderiv ℂ Φ) (ξ, 0) := (hΦ.fderiv_right (m := 0) (by
          simp)).continuousAt
      exact ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).continuous.tendsto _).comp
          (b0.tendsto.comp hMt)
    have a2 : Tendsto (fun u => -(q * h u + u * deriv h u)) (𝓝 0) (𝓝 (-(q * h 0 + 0 * deriv h 0)))
        :=
      ((hh.continuousAt.tendsto.const_mul _).add (tendsto_id.mul hh.deriv.continuousAt.tendsto)).neg
    have a3 := (a2.mul a1).div hh.continuousAt.tendsto hh0'
    have a4 : -(q * h 0 + 0 * deriv h 0) * A / h 0 = -(q : ℂ) ^ 2 / ξ :=
        by rw [hA]; field_simp; ring
    rw [a4] at a3; exact a3
  have hkey : ∀ᶠ t in 𝓝 0, m₁ (t ^ q) = 1 + t ^ q * (e (S t) / h (S t)) := by
    filter_upwards [hm₁g, hSt.eventually hDe, hTS, hSt.eventually (hh.continuousAt.eventually_ne
        hh0')] with t a1 a2 a3 a4
    have b1 : t ^ q = S t ^ q * h (S t) := by
      have := hTq (S t); rw [a3, hME] at this; linear_combination this
    rw [a1]; simp only [g]; rw [a2]
    rw [b1]; field_simp
  have hm₁0 : m₁ 0 = 1 := by
    have := hkey.self_of_nhds; rwa [zero_pow hq.ne', zero_mul, add_zero] at this
  have hm₁' : HasDerivAt m₁ (-(q : ℂ) ^ 2 / ξ) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    set rt : ℂ → ℂ := fun x => x ^ ((q : ℂ)⁻¹)
    have hrt : ∀ x, rt x ^ q = x := fun x => Complex.cpow_nat_inv_pow x hq.ne'
    have hrc : Tendsto rt (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      refine ⟨ε ^ q, by positivity, fun {x} hx => ?_⟩
      rw [dist_zero_right] at hx ⊢
      rw [← hrt x, norm_pow] at hx
      exact lt_of_pow_lt_pow_left₀ q hε.le hx
    refine (((het.comp hSt).comp hrc).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hrc.eventually hkey)] with x hx a1
    have hx' : x ≠ 0 := hx
    rw [hrt] at a1
    simp only [Function.comp, slope_def_field, a1, hm₁0, sub_zero]; field_simp; ring
  refine ⟨fun μ => m₁ (μ - ξ), ?_, by simpa using hm₁0, ?_, ?_⟩
  · exact AnalyticAt.comp (g := m₁) (f := fun μ => μ - ξ) (by simpa using hm₁) (by fun_prop)
  · have : HasDerivAt m₁ (-(q : ℂ) ^ 2 / ξ) (ξ - ξ) := by simpa using hm₁'
    exact this.comp_sub_const ξ ξ
  · filter_upwards [hSt.eventually hD, hm₁g, hMS] with t a1 a2 a3
    rw [a3] at a1
    rw [add_sub_cancel_left, a2]; exact a1

theorem local_born (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q)
    (hF : AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (ξ, 0)) (h0 : ∀ᶠ μ in 𝓝 ξ, F μ 0 = 0)
    (h1 : ∀ᶠ μ in 𝓝 ξ, HasDerivAt (F μ) μ 0) (hβ : β ≠ 0)
    (hflat : (fun u => (F ξ)^[q] u - u - β * u ^ (q + 1)) =O[𝓝 0] fun u => u ^ (q + 2)) :
    ∃ S T m : ℂ → ℂ, Born F q ξ S T m := by
  have hξ1 := hξ.pow_eq_one
  have hξ0 : ξ ≠ 0 := by rintro rfl; rw [zero_pow hq.ne'] at hξ1; exact zero_ne_one hξ1
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hF0 : F ξ 0 = 0 := h0.self_of_nhds
  set J : ℂ × ℂ → ℂ := fun p => (F p.1)^[q] p.2
  have hJ : AnalyticAt ℂ J (ξ, 0) := (iter_an hF hF0 q).1
  -- the function `Φ`
  obtain ⟨Φ, hΦ, hΦG⟩ := hadamard (G := fun p => J p - p.2) (x₀ := ξ) (hJ.fun_sub analyticAt_snd)
      (by
    filter_upwards [h0] with μ hμ
    simp only [J, sub_zero]; exact Function.iterate_fixed hμ q)
  have hΦ1 : ∀ᶠ p in 𝓝 (ξ, (0 : ℂ)), ContDiffAt ℂ 1 Φ p := hΦ.eventually (by simp)
  have hin : Tendsto (fun μ : ℂ => (μ, (0 : ℂ))) (𝓝 ξ) (𝓝 (ξ, 0)) := (by fun_prop : Continuous fun
      μ : ℂ => (μ, (0 : ℂ))).tendsto ξ
  have hΦ0 : ∀ᶠ μ in 𝓝 ξ, Φ (μ, 0) = μ ^ q - 1 := by
    filter_upwards [h0, h1, hin.eventually hΦ1, hin.eventually hΦG.eventually_nhds]
        with μ a0 a1 a2 a3
    have b1 : HasDerivAt (fun u => J (μ, u) - u) (μ ^ q - 1) 0 := by
      have := HasDerivAt.iterate 0 a1 a0 q
      exact this.sub (hasDerivAt_id' _)
    have b2 : ContinuousAt (fun u : ℂ => Φ (μ, u)) 0 := ContinuousAt.comp (g := Φ) (f :=
        fun u : ℂ => (μ, u)) a2.continuousAt (by fun_prop)
    have b3 := hasDerivAt_mul_cont b2
    refine b3.unique (b1.congr_of_eventuallyEq ?_)
    have : Tendsto (fun u : ℂ => (μ, u)) (𝓝 0) (𝓝 (μ, 0)) := (by fun_prop : Continuous fun u : ℂ
        => (μ, u)).tendsto 0
    filter_upwards [this.eventually a3] with u hu using hu.symm
  set A : ℂ := q * ξ ^ (q - 1)
  have hA : A = q / ξ := by
    have : ξ ^ (q - 1) * ξ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hq, hξ1]
    simp only [A]; field_simp; linear_combination this
  have hA0 : A ≠ 0 := by rw [hA]; exact div_ne_zero hq0 hξ0
  set L := fderiv ℂ Φ (ξ, 0)
  have hL : HasStrictFDerivAt Φ L (ξ, 0) := hΦ.hasStrictFDerivAt_fderiv (by simp)
  have hL1 : L (1, 0) = A := by
    have b1 : HasDerivAt (fun μ : ℂ => ((μ, 0) : ℂ × ℂ)) (1, 0) ξ := (hasDerivAt_id' _).prodMk
        (hasDerivAt_const _ _)
    have b2 : HasDerivAt (fun μ => Φ (μ, 0)) (L (1, 0)) ξ := HasFDerivAt.comp_hasDerivAt ξ
        hL.hasFDerivAt b1
    exact b2.unique (((hasDerivAt_pow q ξ).sub_const 1).congr_of_eventuallyEq hΦ0)
  have hΦξ : Φ (ξ, 0) = 0 := by rw [hΦ0.self_of_nhds, hξ1, sub_self]
  -- the implicit function `μ = M₀(u)`
  obtain ⟨M₀, hM₀, hM00, hM₀z⟩ : ∃ M₀ : ℂ → ℂ, AnalyticAt ℂ M₀ 0 ∧ M₀ 0 = ξ ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (ξ, 0), Φ p = 0 ↔ M₀ p.2 = p.1 := by
    have c1 : ContDiffAt ℂ 1 (fun v : ℂ × ℂ => Φ (v.2, v.1)) (0, ξ) :=
      ContDiffAt.comp (g := Φ) (f := fun v : ℂ × ℂ => (v.2, v.1)) (0, ξ) hΦ (by fun_prop)
    have c2 : HasDerivAt (fun μ => Φ (μ, 0)) (fderiv ℂ (fun v : ℂ × ℂ => Φ (v.2, v.1)) (0, ξ) (0,
        1)) ξ :=
      HasFDerivAt.comp_hasDerivAt (f := fun μ : ℂ => ((0, μ) : ℂ × ℂ)) ξ (c1.differentiableAt (by
          simp)).hasFDerivAt
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have c3 := c2.unique (((hasDerivAt_pow q ξ).sub_const 1).congr_of_eventuallyEq hΦ0)
    have hinv : (fderiv ℂ (fun v : ℂ × ℂ => Φ (v.2, v.1)) (0, ξ) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
      refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 A hA0), ?_⟩
      ext; simp [c3, A]
    refine ⟨c1.implicitFunction (by simp) hinv, analyticAt_of_contDiffAt_one
        (c1.contDiffAt_implicitFunction (by simp) hinv),
      c1.implicitFunction_apply_self (by simp) hinv, ?_⟩
    have c4 := c1.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    have c5 : Tendsto (fun p : ℂ × ℂ => (p.2, p.1)) (𝓝 (ξ, 0)) (𝓝 (0, ξ)) := (by fun_prop :
        Continuous fun p : ℂ × ℂ => (p.2, p.1)).tendsto _
    filter_upwards [c5.eventually c4] with p hp
    simpa [hΦξ] using hp
  have hMt : Tendsto (fun u => (M₀ u, u)) (𝓝 0) (𝓝 (ξ, 0)) := by
    have := hM₀.continuousAt.tendsto; rw [hM00] at this; exact this.prodMk_nhds tendsto_id
  have hM₀0 : ∀ᶠ u in 𝓝 0, Φ (M₀ u, u) = 0 := by
    filter_upwards [hMt.eventually hM₀z] with u hu using hu.2 rfl
  -- `M₀(u) - ξ = u^q h(u)`
  have hβ' : Tendsto (fun u => Φ (ξ, u) / u ^ q) (𝓝[≠] 0) (𝓝 β) := by
    have c1 : Tendsto (fun u : ℂ => (ξ, u)) (𝓝 0) (𝓝 (ξ, 0)) := (by fun_prop : Continuous fun u :
        ℂ => (ξ, u)).tendsto 0
    have c2 : (fun u => Φ (ξ, u) / u ^ q - β) =O[𝓝[≠] 0] fun u => u := by
      have := (hflat.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).mul (Asymptotics.isBigO_refl (fun u :
          ℂ => (u ^ (q + 1))⁻¹) (𝓝[≠] 0))
      refine this.congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (c1.eventually hΦG)] with u hu h
        have hu' : u ≠ 0 := hu
        simp only [J] at h
        rw [h]; field_simp; ring
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : u ≠ 0 := hu
        field_simp; ring
    have c3 := c2.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa using c3.add_const β
  have hE : Tendsto (fun u => (M₀ u - ξ) / u ^ q) (𝓝[≠] 0) (𝓝 (-β / A)) := by
    -- `A (M₀ u - ξ) + Φ(ξ, u) = o(M₀ u - ξ)`
    have c1 : (fun u => A * (M₀ u - ξ) + Φ (ξ, u)) =o[𝓝 0] fun u => M₀ u - ξ := by
      have d1 := hL.isLittleO
      have d2 : Tendsto (fun u => ((M₀ u, u), (ξ, u))) (𝓝 0) (𝓝 (((ξ, 0) : ℂ × ℂ), ((ξ, 0)
          : ℂ × ℂ))) :=
        hMt.prodMk_nhds ((by fun_prop : Continuous fun u : ℂ => (ξ, u)).tendsto 0)
      have d3 := (d1.comp_tendsto d2)
      have d4 : (fun u => A * (M₀ u - ξ) + Φ (ξ, u)) =o[𝓝 0] fun u => ((M₀ u, u) : ℂ × ℂ) - (ξ, u)
          := by
        refine (d3.neg_left).congr' ?_ (Eventually.of_forall fun u => rfl)
        filter_upwards [hM₀0] with u hu
        have : ((M₀ u, u) : ℂ × ℂ) - (ξ, u) = (M₀ u - ξ) • ((1 : ℂ), (0 : ℂ)) := by simp
        simp only [Function.comp, this, map_smul, hL1, hu, smul_eq_mul]; ring
      refine d4.trans_isBigO (Asymptotics.isBigO_of_le _ fun u => ?_)
      simp [Prod.norm_def]
    have c2 : (fun u => M₀ u - ξ) =O[𝓝 0] fun u => Φ (ξ, u) := by
      have : (fun u => A * (M₀ u - ξ) - (A * (M₀ u - ξ) + Φ (ξ, u))) =O[𝓝 0] fun u => Φ (ξ, u) := by
        refine (Asymptotics.isBigO_refl _ _).neg_left.congr_left fun u => by ring
      have e : (fun u => M₀ u - ξ) =O[𝓝 0] fun u => A * (M₀ u - ξ) - (A * (M₀ u - ξ) + Φ (ξ, u))
          := by
        have e1 : (fun u => A * (M₀ u - ξ) + Φ (ξ, u)) =o[𝓝 0] fun u => A * (M₀ u - ξ) :=
          c1.trans_isBigO (Asymptotics.isBigO_self_const_mul hA0 _ _)
        have e2 := e1.right_isBigO_sub
        exact (Asymptotics.isBigO_self_const_mul hA0 _ _).trans e2
      exact e.trans this
    have c3 : Tendsto (fun u => (A * (M₀ u - ξ) + Φ (ξ, u)) / u ^ q) (𝓝[≠] 0) (𝓝 0) := by
      have d1 : (fun u => Φ (ξ, u)) =O[𝓝[≠] 0] fun u => u ^ q := by
        refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ hβ'
        filter_upwards [self_mem_nhdsWithin] with u hu h
        exact absurd h (pow_ne_zero _ hu)
      exact ((c1.trans_isBigO c2).mono nhdsWithin_le_nhds |>.trans_isBigO d1).tendsto_div_nhds_zero
    have c4 := (c3.sub hβ').div_const A
    rw [zero_sub] at c4
    refine c4.congr fun u => ?_
    field_simp; ring
  obtain ⟨h, hh, hh0, hhE⟩ := div_pow (hM₀.sub analyticAt_const) hE
  have hh0' : h 0 ≠ 0 := by rw [hh0]; exact div_ne_zero (neg_ne_zero.2 hβ) hA0
  have hME : ∀ u, M₀ u = ξ + u ^ q * h u := fun u => by
    by_cases hu : u = 0
    · subst hu; rw [hM00, zero_pow hq.ne']; ring
    · have := hhE u hu; simp only [Pi.sub_apply] at this; linear_combination this
  obtain ⟨R, hR, hR0, hRq⟩ := exists_root hh hh0' hq
  set T : ℂ → ℂ := fun u => u * R u
  have hT : AnalyticAt ℂ T 0 := analyticAt_id.mul hR
  have hT0 : T 0 = 0 := by simp [T]
  have hTq : ∀ u, T u ^ q = M₀ u - ξ := fun u => by simp only [T]; rw [mul_pow, hRq, hME]; ring
  have hdT : deriv T 0 ≠ 0 := by rw [(hasDerivAt_mul_cont hR.continuousAt).deriv]; exact hR0
  obtain ⟨S, hS, hS0, hdS, hST, hTS⟩ := exists_inverse hT hdT
  rw [hT0] at hS hS0 hdS hTS
  have hSt : Tendsto S (𝓝 0) (𝓝 0) := by have := hS.continuousAt.tendsto; rwa [hS0] at this
  have hMS : ∀ᶠ t in 𝓝 0, M₀ (S t) = ξ + t ^ q := by
    filter_upwards [hTS] with t ht
    have := hTq (S t); rw [ht] at this; linear_combination -this
  have hzeros : ∀ᶠ p : ℂ × ℂ in 𝓝 (ξ, 0), p.2 ≠ 0 → ((F p.1)^[q] p.2 = p.2 ↔ T p.2 ^ q = p.1 - ξ)
      := by
    filter_upwards [hΦG, hM₀z] with p a1 a2 a3
    simp only [J] at a1
    rw [← sub_eq_zero, a1, mul_eq_zero, or_iff_right a3, a2, hTq, sub_left_inj]
  -- the action of `F`
  obtain ⟨K, hK, hKF⟩ := hadamard hF h0
  have hKξ : K (ξ, 0) = ξ := by
    have b2 : ContinuousAt (fun u : ℂ => K (ξ, u)) 0 :=
      ContinuousAt.comp (g := K) (f := fun u : ℂ => (ξ, u)) hK.continuousAt (by fun_prop)
    refine (hasDerivAt_mul_cont b2).unique (h1.self_of_nhds.congr_of_eventuallyEq ?_)
    have : Tendsto (fun u : ℂ => (ξ, u)) (𝓝 0) (𝓝 (ξ, 0)) := (by fun_prop : Continuous fun u : ℂ
        => (ξ, u)).tendsto 0
    filter_upwards [this.eventually hKF] with u hu using hu.symm
  have hKt : Tendsto (fun u => K (M₀ u, u)) (𝓝 0) (𝓝 ξ) := by
    have := hK.continuousAt.tendsto.comp hMt; rwa [hKξ] at this
  have hvt : Tendsto (fun u => F (M₀ u) u) (𝓝 0) (𝓝 0) := by
    have := hF.continuousAt.tendsto.comp hMt; simp only [hF0] at this; exact this
  have hact : ∀ᶠ u in 𝓝 0, T (F (M₀ u) u) = ξ * T u := by
    have r1 : Tendsto (fun u => K (M₀ u, u) * R (F (M₀ u) u) / R u) (𝓝 0) (𝓝 (ξ * R 0 / R 0)) :=
      (hKt.mul (hR.continuousAt.tendsto.comp hvt)).div hR.continuousAt.tendsto hR0
    rw [mul_div_cancel_right₀ _ hR0] at r1
    have hR' : ∀ᶠ u in 𝓝 0, R u ≠ 0 := hR.continuousAt.eventually_ne hR0
    have hM₀t : Tendsto M₀ (𝓝 0) (𝓝 ξ) := by have := hM₀.continuousAt.tendsto; rwa [hM00] at this
    filter_upwards [r1.eventually (root_isolated hq hξ1), hR', hvt.eventually hR',
        hMt.eventually hKF,
      hKt.eventually_ne hξ0, hMt.eventually hzeros, (hM₀t.prodMk_nhds hvt).eventually hzeros]
          with u a1 a2 a3 a4 a5 a6 a7
    by_cases hu : u = 0
    · subst hu; simp [hM00, hF0, hT0]
    · have hv : F (M₀ u) u ≠ 0 := by rw [a4]; exact mul_ne_zero hu a5
      have b1 := (a6 hu).2 (hTq u)
      have b2 := (a7 hv).1 (by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', b1])
      have hTu : T u ≠ 0 := mul_ne_zero hu a2
      have b3 : K (M₀ u, u) * R (F (M₀ u) u) / R u = T (F (M₀ u) u) / T u := by
        simp only [T]; nth_rewrite 2 [a4]; field_simp
      have b4 := a1 (by rw [b3, _root_.div_pow, b2, ← hTq u, div_self (pow_ne_zero _ hTu)])
      rw [b3] at b4
      rw [← b4]; field_simp
  have hstep : ∀ᶠ t in 𝓝 0, F (ξ + t ^ q) (S t) = S (ξ * t) := by
    filter_upwards [hSt.eventually hact, hTS, hMS, hSt.eventually (hvt.eventually hST)]
        with t a1 a2 a3 a4
    rw [a3] at a1 a4
    rw [a2] at a1
    rw [← a1, a4]
  obtain ⟨m, hm, hm₁, hdm, hmult⟩ :=
    analytic_multiplier hq hξ hξ0 hF hF0 h1.self_of_nhds hA hΦ hL1 hΦ1 hΦG
      hM₀ hM00 hM₀0 hME hh hh0' hS hS0 hTS hTq hzeros hact hstep
  refine ⟨S, T, m, hS, hS0, ?_, hT, hT0, hST, hTS, hzeros, hstep, hm, hm₁, hdm, hmult⟩
  rw [hdS.deriv]
  exact inv_ne_zero hdT

end localpart

/-! ## The local part of Proposition A.9 -/

section paper_local

/-- what holds for small `t` holds for all `q`-th roots of `μ - ξ`, `μ` near `ξ` -/
lemma ev_root {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) (q : ℕ) (ξ : ℂ) :
    ∀ᶠ μ in 𝓝 ξ, ∀ t, t ^ q = μ - ξ → P t := by
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [ball_mem_nhds ξ (pow_pos hr q)] with μ hμ t ht
  refine hrs t ?_
  rw [mem_ball_iff_norm, ← ht, norm_pow] at hμ
  rw [mem_ball_zero_iff]
  exact lt_of_pow_lt_pow_left₀ q hr.le hμ

variable {F : ℂ → ℂ → ℂ} {q : ℕ} {ξ β : ℂ}

/-- **The local part of Proposition A.9.** `F_μ(u) = μ u + O(u²)`, holomorphic in `(μ, u)` near
`(ξ, 0)`, `ξ` a primitive
`q`-th root of unity, `F_ξ^q(u) - u = β u^(q+1) + O(u^(q+2))`, `β ≠ 0`. There is `ρ₀ > 0` such
that for every radius `ρ ≤ ρ₀`
and every `μ ≠ ξ` close to `ξ`: the function `Φ_μ(u) = (F_μ^q(u) - u)/u` has exactly `q` zeros in
`0 < |u| < ρ`, they are
simple, `F_μ` permutes them in one cycle of length `q`, and their common multiplier is `m(μ)`,
where `m` is holomorphic near
`ξ` with `m(ξ) = 1` and `m'(ξ) = -q²/ξ`. (At `u = 0` the value of `Φ_μ` is `μ^q - 1 ≠ 0`.) -/
theorem local_cycle (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q)
    (hF : AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (ξ, 0)) (h0 : ∀ᶠ μ in 𝓝 ξ, F μ 0 = 0)
    (h1 : ∀ᶠ μ in 𝓝 ξ, HasDerivAt (F μ) μ 0) (hβ : β ≠ 0)
    (hflat : (fun u => (F ξ)^[q] u - u - β * u ^ (q + 1)) =O[𝓝 0] fun u => u ^ (q + 2)) :
    ∃ m : ℂ → ℂ, AnalyticAt ℂ m ξ ∧ m ξ = 1 ∧ HasDerivAt m (-(q : ℂ) ^ 2 / ξ) ξ ∧
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ μ in 𝓝[≠] ξ, ∃ u : ZMod q → ℂ,
          Function.Injective u ∧
        {v ∈ ball (0 : ℂ) ρ | v ≠ 0 ∧ ((F μ)^[q] v - v) / v = 0} = range u ∧
        (∀ i, F μ (u i) = u (i + 1)) ∧
        ∀ i, HasDerivAt (F μ)^[q] (m μ) (u i) ∧ deriv (fun v => ((F μ)^[q] v - v) / v) (u i)
            ≠ 0 := by
  obtain ⟨S, T, m, B⟩ := local_born hq hξ hF h0 h1 hβ hflat
  have : NeZero q := ⟨hq.ne'⟩
  have hξ1 := hξ.pow_eq_one
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hq.ne'
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 B.zeros
  obtain ⟨r', hr', hrs'⟩ := Metric.eventually_nhds_iff_ball.1 B.ST
  refine ⟨m, B.m_an, B.m_one, B.dm, min r r', lt_min hr hr', fun ρ hρ hρ' => ?_⟩
  have hSt : Tendsto S (𝓝 0) (𝓝 0) := by have := B.S_an.continuousAt.tendsto; rwa [B.S0] at this
  have hm1 : ∀ᶠ μ in 𝓝[≠] ξ, m μ ≠ 1 := B.dm.eventually_ne
    (div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (by exact_mod_cast hq.ne'))) hξ0)
  filter_upwards [self_mem_nhdsWithin, hm1, nhdsWithin_le_nhds (ball_mem_nhds ξ hr),
    nhdsWithin_le_nhds (ev_root (B.TS.and (B.step.and (B.mult.and (hSt.eventually (ball_mem_nhds
        (0 : ℂ) hρ))))) q ξ)]
    with μ hμ a1 a2 a3
  have hμ' : μ ≠ ξ := hμ
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (μ - ξ) hq
  have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow hq.ne'] at ht; exact hμ' (sub_eq_zero.1 ht.symm)
  have hj : ∀ j : ℕ, (ξ ^ j * t) ^ q = μ - ξ := fun j => by
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hξ1, one_pow, one_mul, ht]
  have hμt : ∀ s : ℂ, s ^ q = μ - ξ → ξ + s ^ q = μ := fun s hs => by rw [hs]; ring
  set u : ZMod q → ℂ := fun i => S (ξ ^ i.val * t)
  have hTu : ∀ i, T (u i) = ξ ^ i.val * t := fun i => (a3 _ (hj _)).1
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by
    have := hTu i; rw [h, B.T0] at this
    exact mul_ne_zero (pow_ne_zero _ hξ0) ht0 this.symm
  have hub : ∀ i, u i ∈ ball (0 : ℂ) ρ := fun i => (a3 _ (hj _)).2.2.2
  have hz : ∀ v ∈ ball (0 : ℂ) ρ, v ≠ 0 → ((F μ)^[q] v = v ↔ T v ^ q = μ - ξ) := fun v hv hv0 => by
    refine hrs (μ, v) ?_ hv0
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨a2, (mem_ball.1 hv).trans_le (hρ'.trans (min_le_left _ _))⟩
  have hufix : ∀ i, (F μ)^[q] (u i) = u i := fun i => (hz _ (hub i) (hu0 i)).2 (by rw [hTu, hj])
  refine ⟨u, fun i j hij => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · have h2 : ξ ^ i.val * t = ξ ^ j.val * t := by rw [← hTu, ← hTu, hij]
    exact ZMod.val_injective q (hξ.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) (mul_right_cancel₀ ht0
        h2))
  · ext v
    simp only [mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨hv, hv0, hvz⟩
      rw [div_eq_zero_iff, or_iff_left hv0, sub_eq_zero, hz v hv hv0] at hvz
      have h2 : (T v / t) ^ q = 1 := by rw [_root_.div_pow, hvz, ht, div_self (sub_ne_zero.2 hμ')]
      obtain ⟨j, hjq, hj'⟩ := hξ.eq_pow_of_pow_eq_one h2
      refine ⟨(j : ZMod q), ?_⟩
      simp only [u, ZMod.val_natCast, Nat.mod_eq_of_lt hjq]
      rw [hj', div_mul_cancel₀ _ ht0]
      exact hrs' v ((mem_ball.1 hv).trans_le (hρ'.trans (min_le_right _ _)))
    · rintro ⟨i, rfl⟩
      exact ⟨hub i, hu0 i, by rw [hufix, sub_self, zero_div]⟩
  · have h2 := (a3 _ (hj i.val)).2.1
    rw [hμt _ (hj _)] at h2
    simp only [u]
    have hmod : ∀ n : ℕ, ξ ^ (n % q) = ξ ^ n := fun n => by
      conv_rhs => rw [← Nat.mod_add_div n q, pow_add, pow_mul, hξ1, one_pow, mul_one]
    rw [h2, ← mul_assoc, ← pow_succ', ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, hmod]
  · have h2 := (a3 _ (hj i.val)).2.2.1
    rw [hμt _ (hj _)] at h2
    refine ⟨h2, ?_⟩
    have key : ∀ w : ℂ, w ≠ 0 → (F μ)^[q] w = w → HasDerivAt (F μ)^[q] (m μ) w →
        deriv (fun v => ((F μ)^[q] v - v) / v) w = (m μ - 1) / w := fun w hw hfw hdw => by
      refine ((hdw.fun_sub (hasDerivAt_id' _)).fun_div (hasDerivAt_id' w) hw).deriv.trans ?_
      rw [hfw]; field_simp; ring
    rw [key _ (hu0 i) (hufix i) h2]
    exact div_ne_zero (sub_ne_zero.2 a1) (hu0 i)

end paper_local

/-! ## The number `β` is nonzero -/

section parabolic

/--
**Leau-Fatou, with the critical point theorem.** PROVED (`RootMap.Flower.leauFatou`): Milnor,
*Dynamics in One Complex Variable* (3rd ed.), Lemma
10.1 (an orbit that converges to a fixed point of multiplier one without landing on it is
asymptotic to `v / k^(1/N)` for an
attraction vector `v`), Theorem 10.5 (the flower theorem), Theorem 10.15 (every immediate basin
contains a critical point);
stated for the iterates `g = f_c^n`. If `g(α + u) = α + u + a u^(N+1) + O(u^(N+2))`, `a ≠ 0`, `N ≥
1`, then the attraction
vectors at `α` are the `N` solutions of `N a v^N = -1`, and for each of them there is a critical
point `κ` of `g` whose
orbit converges to `α` in the direction `v`: `k^(1/N) (g^k(κ) - α) → v`. -/
def LeauFatou : Prop :=
  ∀ (c α : ℂ) (n N : ℕ) (a : ℂ),
    0 < n →
      0 < N →
        a ≠ 0 →
          (fun u => (f c)^[n] (α + u) - α - u - a * u ^ (N + 1)) =O[𝓝 0]
              (fun u => u ^ (N + 2)) →
            ∀ v : ℂ,
              N * a * v ^ N = -1 →
                ∃ κ : ℂ,
                  deriv (f c)^[n] κ = 0 ∧
                    Tendsto
                      (fun k : ℕ =>
                        (((k : ℝ) ^ (1 / (N : ℝ)) : ℝ) : ℂ) * ((f c)^[n * k] κ - α))
                      atTop (𝓝 v)

/-- `f_c^(nk+e)(0)` converges to `α` in the direction `v` -/
def Conv (c α : ℂ) (n N : ℕ) (v : ℂ) (e : ℕ) : Prop :=
  Tendsto
    (fun k : ℕ =>
      (((((k + 1 : ℕ) : ℝ)) ^ (1 / (N : ℝ)) : ℝ) : ℂ) * ((f c)^[n * k + e] 0 - α))
    atTop (𝓝 v)

lemma cont_iter (c : ℂ) (n : ℕ) : Continuous (f c)^[n] :=
  ((FinOrb.differentiable_f c).iterate n).continuous

lemma LeauFatou.conv (hP : LeauFatou) {c α : ℂ} {n N : ℕ} {a : ℂ} (hn : 0 < n) (hN : 0 < N)
    (ha : a ≠ 0)
    (h :
      (fun u => (f c)^[n] (α + u) - α - u - a * u ^ (N + 1)) =O[𝓝 0] (fun u => u ^ (N + 2)))
    {v : ℂ} (hv : N * a * v ^ N = -1) : ∃ e, 0 < e ∧ e ≤ n ∧ Conv c α n N v e :=
  by
  obtain ⟨κ, h1, h2⟩ := hP c α n N a hn hN ha h v hv
  rw [(FinOrb.iter_deriv c κ n).deriv, Finset.prod_eq_zero_iff] at h1
  obtain ⟨j, hj, hj0⟩ := h1
  rw [Finset.mem_range] at hj
  have hj0' : (f c)^[j] κ = 0 := (mul_eq_zero.1 hj0).resolve_left two_ne_zero
  refine ⟨n - j, by omega, by omega, ?_⟩
  refine (h2.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
  have : (f c)^[n * (k + 1)] κ = (f c)^[n * k + (n - j)] 0 :=
    by
    rw [← hj0', ← Function.iterate_add_apply]; congr 2
    rw [mul_add, mul_one, add_assoc, Nat.sub_add_cancel hj.le]
  simp only [Function.comp, this]

lemma rho_atTop {N : ℕ} (hN : 0 < N) :
    Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ (1 / (N : ℝ))) atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

lemma Conv.lim {c α : ℂ} {n N : ℕ} {v : ℂ} {e : ℕ} (hN : 0 < N) (h : Conv c α n N v e) :
    Tendsto (fun k : ℕ => (f c)^[n * k + e] 0) atTop (𝓝 α) :=
  by
  have h1 :
    Tendsto (fun k : ℕ => ((((((k + 1 : ℕ) : ℝ)) ^ (1 / (N : ℝ)) : ℝ) : ℂ))⁻¹) atTop
      (𝓝 0) :=
    by
    have := (Complex.continuous_ofReal.tendsto 0).comp (rho_atTop hN).inv_tendsto_atTop
    simpa [Function.comp_def] using this
  have h2 := (h1.mul h).add_const α
  rw [zero_mul, zero_add] at h2
  refine h2.congr fun k => ?_
  have : ((((((k + 1 : ℕ) : ℝ)) ^ (1 / (N : ℝ)) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp; ring

/-- the first term of `f_c^n(α + u) - α - u` at a fixed point of multiplier one -/
lemma exists_expansion {c α : ℂ} {n : ℕ} (hn : 0 < n) (hfix : (f c)^[n] α = α)
    (hd : HasDerivAt (f c)^[n] 1 α) :
    ∃ (N : ℕ) (g : ℂ → ℂ),
      0 < N ∧
        AnalyticAt ℂ g 0 ∧
          g 0 ≠ 0 ∧
            (∀ᶠ u in 𝓝 0, (f c)^[n] (α + u) - α - u = u ^ (N + 1) * g u) ∧
              (fun u => (f c)^[n] (α + u) - α - u - g 0 * u ^ (N + 1)) =O[𝓝 0]
                (fun u => u ^ (N + 2)) :=
  by
  set G : ℂ → ℂ := fun u => (f c)^[n] (α + u) - α - u
  have hdiff : Differentiable ℂ (f c)^[n] := (FinOrb.differentiable_f c).iterate n
  have hGd : Differentiable ℂ G :=
    by
    have : Differentiable ℂ fun u => (f c)^[n] (α + u) := hdiff.comp (by fun_prop)
    exact (this.sub_const _).sub differentiable_id
  have hG : AnalyticAt ℂ G 0 := hGd.analyticAt 0
  have hne : analyticOrderAt G 0 ≠ ⊤ :=
    by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    have h1 :=
      (AnalyticOnNhd.eq_of_eventuallyEq (f := G) (g := 0) (fun x _ => hGd.analyticAt x)
        (fun x _ => analyticAt_const) h)
    refine FinOrb.iterate_ne_id c hn isOpen_univ ⟨(0 : ℂ), mem_univ _⟩ fun z _ => ?_
    have h2 := congrFun h1 (z - α)
    simp only [G, Pi.zero_apply, add_sub_cancel] at h2
    linear_combination h2
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 hne
  obtain ⟨g, hg, hg0, hgG⟩ := hG.analyticOrderAt_eq_natCast.1 hM.symm
  simp only [sub_zero, smul_eq_mul] at hgG
  have hd' : HasDerivAt G 0 0 :=
    by
    have h1 : HasDerivAt (fun u => (f c)^[n] (α + u)) 1 0 :=
      by
      have : HasDerivAt (f c)^[n] 1 (α + 0) := by simpa using hd
      exact this.comp_const_add α 0
    exact ((h1.sub_const α).fun_sub (hasDerivAt_id' _)).congr_deriv (by ring)
  have hM2 : 2 ≤ M := by
    by_contra hcon
    interval_cases M
    · have := hgG.self_of_nhds; simp only [G, add_zero, hfix, pow_zero, one_mul] at this
      exact hg0 (by rw [← this]; ring)
    · have h1 : HasDerivAt G (g 0) 0 :=
        (hasDerivAt_mul_cont hg.continuousAt).congr_of_eventuallyEq
          (hgG.mono fun u hu => by simp only [hu, pow_one])
      exact hg0 (h1.unique hd')
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  refine ⟨N, g, by omega, hg, hg0, hgG, ?_⟩
  have h1 : (fun u => g u - g 0) =O[𝓝 0] fun u => u := by
    simpa using hg.differentiableAt.isBigO_sub
  refine
    ((Asymptotics.isBigO_refl (fun u : ℂ => u ^ (N + 1)) (𝓝 0)).mul h1).congr' ?_
      (Eventually.of_forall fun u => by ring)
  filter_upwards [hgG] with u hu
  simp only [G] at hu; rw [hu]; ring

lemma exists_attr {N : ℕ} (hN : 0 < N) {a : ℂ} (ha : a ≠ 0) :
    ∃ v : ℂ, v ≠ 0 ∧ N * a * v ^ N = -1 :=
  by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / (N * a)) hN
  have h1 : N * a * v ^ N = -1 := by rw [hv]; field_simp
  refine ⟨v, ?_, h1⟩
  rintro rfl; rw [zero_pow hN.ne', mul_zero] at h1; norm_num at h1

/--
Two fixed points of `f_c^n` of multiplier one lie on one cycle, because both attract the only
critical point.
-/
lemma LeauFatou.unique (hP : LeauFatou) {c z z' : ℂ} {n : ℕ} (hn : 0 < n)
    (hz : (f c)^[n] z = z) (hd : HasDerivAt (f c)^[n] 1 z) (hz' : (f c)^[n] z' = z')
    (hd' : HasDerivAt (f c)^[n] 1 z') : ∃ D, z' = (f c)^[D] z :=
  by
  obtain ⟨N, g, hN, -, hg0, -, hO⟩ := exists_expansion hn hz hd
  obtain ⟨N', g', hN', -, hg0', -, hO'⟩ := exists_expansion hn hz' hd'
  obtain ⟨v, -, hv⟩ := exists_attr hN hg0
  obtain ⟨v', -, hv'⟩ := exists_attr hN' hg0'
  obtain ⟨e, he, hen, h1⟩ := hP.conv hn hN hg0 hO hv
  obtain ⟨e', he', hen', h2⟩ := hP.conv hn hN' hg0' hO' hv'
  refine ⟨n + e' - e, ?_⟩
  have h3 := ((cont_iter c (n + e' - e)).tendsto z).comp (h1.lim hN)
  refine
    tendsto_nhds_unique ((h2.lim hN').comp (tendsto_add_atTop_nat 1)) (h3.congr fun k => ?_)
  simp only [Function.comp]
  rw [← Function.iterate_add_apply]; congr 1
  rw [mul_add]; omega

lemma ratio_one {N : ℕ} :
    Tendsto
      (fun k : ℕ =>
        ((((k + 1 : ℕ) : ℝ)) ^ (1 / (N : ℝ))) / (((k + 1 + 1 : ℕ) : ℝ)) ^ (1 / (N : ℝ)))
      atTop (𝓝 1) :=
  by
  have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
    by
    have h2 : Tendsto (fun k : ℕ => 1 - 1 / ((k + 1 + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      by
      refine tendsto_const_nhds.sub ?_
      exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    rw [sub_zero] at h2
    refine h2.congr fun k => ?_
    have : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have h2 := h1.rpow_const (p := 1 / (N : ℝ)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  refine h2.congr fun k => ?_
  rw [Real.div_rpow (by positivity) (by positivity)]

/--
**`β ≠ 0`**: at a cycle of exact period `p` whose multiplier is a primitive `q`-th root of unity,
`f_c^(pq)(α + u) = α + u + β u^(q+1) + O(u^(q+2))` with `β ≠ 0`, that is, there are exactly `q`
attracting directions.
-/
theorem LeauFatou.nondeg (hP : LeauFatou) {c α ξ : ℂ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hper : Function.minimalPeriod (f c) α = p) (hξ : IsPrimitiveRoot ξ q)
    (hd : HasDerivAt (f c)^[p] ξ α) :
    ∃ β : ℂ,
      β ≠ 0 ∧
        (fun u => (f c)^[p * q] (α + u) - α - u - β * u ^ (q + 1)) =O[𝓝 0] fun u =>
          u ^ (q + 2) :=
  by
  have hξ1 := hξ.pow_eq_one
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hq.ne'
  have hfix : (f c)^[p] α = α := by
    have := Function.iterate_minimalPeriod (f := f c) (x := α); rwa [hper] at this
  have hs : ∀ s : ℕ, (f c)^[p * s] α = α ∧ HasDerivAt (f c)^[p * s] (ξ ^ s) α := fun s =>
    by
    rw [Function.iterate_mul]
    exact ⟨Function.iterate_fixed hfix s, HasDerivAt.iterate α hd hfix s⟩
  have hn : 0 < p * q := Nat.mul_pos hp hq
  obtain ⟨N, g, hN, hg, hg0, hgG, hO⟩ :=
    exists_expansion hn (hs q).1 (by have := (hs q).2; rwa [hξ1] at this)
  suffices N = q by subst this; exact ⟨g 0, hg0, hO⟩
  refine Nat.dvd_antisymm ?_ ?_
  · -- the directions are permuted transitively
    obtain ⟨v, hv0, hv⟩ := exists_attr hN hg0
    set ω : ℂ := exp (2 * π * I / N)
    have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
    have hv' : N * g 0 * (ω * v) ^ N = -1 := by rw [mul_pow, hω.pow_eq_one, one_mul, hv]
    obtain ⟨e, he, hen, h1⟩ := hP.conv hn hN hg0 hO hv
    obtain ⟨e', he', hen', h2⟩ := hP.conv hn hN hg0 hO hv'
    set D := p * q + e' - e
    have hD : ∀ k, (f c)^[D] ((f c)^[p * q * k + e] 0) = (f c)^[p * q * (k + 1) + e'] 0 :=
      fun k => by
      rw [← Function.iterate_add_apply]; congr 1
      rw [mul_add]; omega
    have h3 := ((cont_iter c D).tendsto α).comp (h1.lim hN)
    have h4 : (f c)^[D] α = α :=
      by
      refine
        tendsto_nhds_unique (h3.congr fun k => ?_)
          ((h2.lim hN).comp (tendsto_add_atTop_nat 1))
      simp only [Function.comp]; exact hD k
    obtain ⟨s, hsD⟩ : p ∣ D := by rw [← hper]; exact Function.IsPeriodicPt.minimalPeriod_dvd h4
    have hdD := (hs s).2
    rw [← hsD] at hdD
    set ρ : ℕ → ℂ := fun k => ((((k + 1 : ℕ) : ℝ)) ^ (1 / (N : ℝ)) : ℝ)
    set x : ℕ → ℂ := fun k => (f c)^[p * q * k + e] 0
    have hx : Tendsto x atTop (𝓝 α) := h1.lim hN
    have k1 : Tendsto (fun k => ρ k * ((f c)^[D] (x k) - α)) atTop (𝓝 (ξ ^ s * v)) :=
      by
      have o1 := (hasDerivAt_iff_isLittleO.1 hdD).comp_tendsto hx
      have o2 :
        (fun k => ρ k * ((f c)^[D] (x k) - (f c)^[D] α - (x k - α) • ξ ^ s)) =o[atTop]
          fun k => ρ k * (x k - α) :=
        (Asymptotics.isBigO_refl ρ atTop).mul_isLittleO o1
      have o3 := (o2.trans_isBigO (h1.isBigO_one ℂ)).tendsto_div_nhds_zero
      have o4 := o3.add (h1.const_mul (ξ ^ s))
      rw [zero_add] at o4
      refine o4.congr fun k => ?_
      simp only [h4, ρ, x, smul_eq_mul, div_one]; ring
    have k2 : Tendsto (fun k => ρ k * ((f c)^[D] (x k) - α)) atTop (𝓝 (ω * v)) :=
      by
      have r1 := (Complex.continuous_ofReal.tendsto 1).comp (ratio_one (N := N))
      have r2 := r1.mul (h2.comp (tendsto_add_atTop_nat 1))
      rw [Complex.ofReal_one, one_mul] at r2
      refine r2.congr fun k => ?_
      have : ((((((k + 1 + 1 : ℕ) : ℝ)) ^ (1 / (N : ℝ)) : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos (by positivity) _).ne'
      simp only [Function.comp, ρ, x, hD k, Complex.ofReal_div]
      field_simp
    have k3 := mul_right_cancel₀ hv0 (tendsto_nhds_unique k1 k2)
    refine hω.dvd_of_pow_eq_one q ?_
    rw [← k3, ← pow_mul, mul_comm, pow_mul, hξ1, one_pow]
  · -- `F` commutes with `F^q`
    set F : ℂ → ℂ := fun u => (f c)^[p] (α + u) - α
    set G : ℂ → ℂ := fun u => (f c)^[p * q] (α + u) - α - u
    have hF0 : F 0 = 0 := by simp [F, hfix]
    have hFd : HasStrictDerivAt F ξ 0 :=
      by
      have h1 : AnalyticAt ℂ F 0 :=
        by
        have : Differentiable ℂ F :=
          by
          have h2 : Differentiable ℂ fun u => (f c)^[p] (α + u) :=
            ((FinOrb.differentiable_f c).iterate p).comp (by fun_prop)
          exact h2.sub_const _
        exact this.analyticAt 0
      have h2 : HasDerivAt F ξ 0 :=
        by
        have : HasDerivAt (f c)^[p] ξ (α + 0) := by simpa using hd
        exact (this.comp_const_add α 0).sub_const α
      have := h1.hasStrictDerivAt; rwa [h2.deriv] at this
    have hGt : Tendsto (fun u => G u / u ^ (N + 1)) (𝓝[≠] 0) (𝓝 (g 0)) :=
      by
      refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgG] with u hu h
      have hu' : u ≠ 0 := hu
      simp only [G, h]; field_simp
    have hG0 : Tendsto G (𝓝 0) (𝓝 0) :=
      by
      have h2 : Continuous G :=
        (((cont_iter c (p * q)).comp (by fun_prop : Continuous fun u : ℂ => α + u)).sub
              continuous_const).sub
          continuous_id
      have h3 : G 0 = 0 := by simp [G, (hs q).1]
      have := h2.tendsto 0; rwa [h3] at this
    have hcomm : ∀ u, G (F u) = F (u + G u) - F u := fun u =>
      by
      have h2 : (f c)^[p * q] ((f c)^[p] (α + u)) = (f c)^[p] ((f c)^[p * q] (α + u)) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
      have h3 : α + (u + G u) = (f c)^[p * q] (α + u) := by simp only [G]; ring
      simp only [F, h3]
      simp only [G, add_sub_cancel, h2]
    have hFu : Tendsto (fun u => F u / u) (𝓝[≠] 0) (𝓝 ξ) :=
      by
      have := hFd.hasDerivAt.tendsto_slope
      refine this.congr fun u => ?_
      rw [slope_def_field, hF0, sub_zero, sub_zero]
    have hFt : Tendsto F (𝓝[≠] 0) (𝓝 0) := by
      have := hFd.hasDerivAt.continuousAt.tendsto
      rw [hF0] at this; exact this.mono_left nhdsWithin_le_nhds
    have k1 : Tendsto (fun u => G (F u) / u ^ (N + 1)) (𝓝[≠] 0) (𝓝 (ξ ^ (N + 1) * g 0)) :=
      by
      refine ((hFu.pow (N + 1)).mul (hg.continuousAt.tendsto.comp hFt)).congr' ?_
      filter_upwards [self_mem_nhdsWithin, hFt.eventually hgG] with u hu h
      have hu' : u ≠ 0 := hu
      have h' : G (F u) = F u ^ (N + 1) * g (F u) := h
      simp only [Function.comp, h', _root_.div_pow]; field_simp
    have k2 : Tendsto (fun u => G (F u) / u ^ (N + 1)) (𝓝[≠] 0) (𝓝 (ξ * g 0)) :=
      by
      have o1 := hFd.isLittleO
      have o2 : Tendsto (fun u : ℂ => (u + G u, u)) (𝓝 0) (𝓝 ((0 : ℂ), (0 : ℂ))) :=
        by
        refine Tendsto.prodMk_nhds ?_ tendsto_id
        have := tendsto_id.add hG0; simpa using this
      have o3 := (o1.comp_tendsto o2).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
      have o4 : G =O[𝓝[≠] 0] fun u => u ^ (N + 1) :=
        by
        refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ hGt
        filter_upwards [self_mem_nhdsWithin] with u hu h
        exact absurd h (pow_ne_zero _ hu)
      have o5 :=
        (o3.trans_isBigO
            (o4.congr_left fun u => by simp [Function.comp])).tendsto_div_nhds_zero
      have o6 := o5.add (hGt.const_mul ξ)
      rw [zero_add] at o6
      refine o6.congr fun u => ?_
      simp only [Function.comp, hcomm, add_sub_cancel_left,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [← mul_div_assoc, ← add_div]; congr 1; ring
    have k3 := mul_right_cancel₀ hg0 (tendsto_nhds_unique k1 k2)
    refine hξ.dvd_of_pow_eq_one N ?_
    rw [pow_succ] at k3
    exact mul_right_cancel₀ hξ0 (k3.trans (one_mul _).symm)

end parabolic

/-! ## The new cycle -/

open MLC.FinOrb MLC.Quad

section quad

lemma isCycle_of_cycle {c : ℂ} {n : ℕ} [NeZero n] (B : Cycle c n) (i : ZMod n) :
    IsCycle c n (B.b i) B.mult := by
  have hn := NeZero.pos n
  have h1 : Function.IsPeriodicPt (f c) n (B.b i) := B.iterate_period i
  refine ⟨hn, Nat.dvd_antisymm h1.minimalPeriod_dvd ?_, (B.hasDerivAt_return i).deriv⟩
  have h2 := Function.iterate_minimalPeriod (f := f c) (x := B.b i)
  rw [B.iterate_b] at h2
  exact (ZMod.natCast_eq_zero_iff _ _).1 (by simpa using B.inj h2)

lemma iter_mod {c z : ℂ} {n : ℕ} (h : (f c)^[n] z = z) (a : ℕ) :
    (f c)^[a % n] z = (f c)^[a] z := by
  conv_rhs =>
    rw [← Nat.mod_add_div a n, Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed h]

lemma iter_inj {c z m : ℂ} {n : ℕ} (h : IsCycle c n z m) {a b : ℕ}
    (hab : (f c)^[a] z = (f c)^[b] z) : a ≡ b [MOD n] := by
  exact
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
          (by rw [h.per]; exact Nat.mod_lt _ h.pos)
          (by rw [h.per]; exact Nat.mod_lt _ h.pos)).1
      (by rw [iter_mod h.fix, iter_mod h.fix, hab])

lemma cycle_of_isCycle {c z m : ℂ} {n : ℕ} [NeZero n] (h : IsCycle c n z m) :
    ∃ B : Cycle c n, (∀ i, B.b i = (f c)^[i.val] z) ∧ B.mult = m ∧ range B.b = cyc c n z :=
  by
  let B : Cycle c n :=
    ⟨fun i => (f c)^[i.val] z, fun i j hij =>
      by
      have := iter_inj h hij
      exact
        ZMod.val_injective n
          (by
            rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt i),
              Nat.mod_eq_of_lt (ZMod.val_lt j)] at this),
      fun i => by
      rw [← Function.iterate_succ_apply' (f c), ZMod.val_add, ZMod.val_one_eq_one_mod,
        Nat.add_mod_mod, iter_mod h.fix]⟩
  have hB : ∀ i, B.b i = (f c)^[i.val] z := fun _ => rfl
  refine ⟨B, hB, ?_, ?_⟩
  · have := (B.hasDerivAt_return 0).deriv
    rw [hB, ZMod.val_zero, Function.iterate_zero, id, h.mult] at this; exact this.symm
  · ext w
    simp only [cyc, Finset.coe_image, mem_range, mem_image, Finset.coe_range, mem_Iio, hB]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.val, ZMod.val_lt i, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩

lemma cyc_eq_of_mem {c z m w : ℂ} {n : ℕ} (h : IsCycle c n z m) (hw : w ∈ cyc c n z) :
    cyc c n w = cyc c n z :=
  by
  obtain ⟨a, rfl⟩ := IsCycle.exists_of_mem hw
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨b, rfl⟩ := IsCycle.exists_of_mem hx
    rw [← Function.iterate_add_apply]; exact h.mem _
  · have hinj :
      ∀ i ∈ Finset.range n,
        ∀ j ∈ Finset.range n, (f c)^[i] ((f c)^[a] z) = (f c)^[j] ((f c)^[a] z) → i = j :=
      by
      intro i hi j hj hij
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hij
      have := Nat.ModEq.add_right_cancel' a (iter_inj h hij)
      rw [Finset.mem_range] at hi hj
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    rw [h.card, cyc,
      Finset.card_image_of_injOn
        (fun i hi j hj hij => hinj i (by simpa using hi) j (by simpa using hj) hij),
      Finset.card_range]

/-- every point of a cycle is on a cycle of the same period and multiplier -/
lemma isCycle_shift {c z m : ℂ} {n : ℕ} (h : IsCycle c n z m) (a : ℕ) :
    IsCycle c n ((f c)^[a] z) m :=
  by
  have : NeZero n := ⟨h.pos.ne'⟩
  obtain ⟨B, hB, hm, -⟩ := cycle_of_isCycle h
  have h1 := isCycle_of_cycle B (a : ZMod n)
  rwa [hB, ZMod.val_natCast, iter_mod h.fix, hm] at h1

lemma attracting_cyc {c z w m m' : ℂ} {n : ℕ} (h : IsCycle c n z m) (h' : IsCycle c n w m')
    (hm : ‖m‖ < 1) (hm' : ‖m'‖ < 1) : cyc c n z = cyc c n w ∧ m = m' :=
  by
  have : NeZero n := ⟨h.pos.ne'⟩
  obtain ⟨B, -, h1, h2⟩ := cycle_of_isCycle h
  obtain ⟨W, -, h3, h4⟩ := cycle_of_isCycle h'
  have h5 := attracting_unique B W (by rwa [h1]) (by rwa [h3])
  exact
    ⟨by exact_mod_cast h2.symm.trans (h5.trans h4), by rw [← h1, ← h3, mult_eq_of_range h5]⟩

/-- Two holomorphic families of parameters `u(l)`, `v(l)` such that `f_{u(l)}` and `f_{v(l)}` have
a cycle of period `n` and
multiplier `l`, `|l| < 1`, agree if they agree at one point. -/
lemma charts_agree {n : ℕ} {L : Set ℂ} (hL : IsOpen L) (hLc : IsPreconnected L)
    (hL1 : L ⊆ ball 0 1) {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u L) (hv : DifferentiableOn ℂ v L) (cu : ∀ l ∈ L, ∃ z,
        IsCycle (u l) n z l)
    (cv : ∀ l ∈ L, ∃ z, IsCycle (v l) n z l) {a : ℂ} (ha : a ∈ L) (hav : u a = v a)
        : EqOn u v L := by
  have hu' : ∀ z ∈ L, ContinuousAt u z := fun z hz => (hu.differentiableAt (hL.mem_nhds
      hz)).continuousAt
  have hv' : ∀ z ∈ L, ContinuousAt v z := fun z hz => (hv.differentiableAt (hL.mem_nhds
      hz)).continuousAt
  have h1 : IsOpen {z ∈ L | u z = v z} := by
    rw [isOpen_iff_mem_nhds]
    rintro l ⟨hl, hlv⟩
    obtain ⟨z, hz⟩ := cu l hl
    have : NeZero n := ⟨hz.pos.ne'⟩
    have hl1 : ‖l‖ < 1 := by simpa using hL1 hl
    obtain ⟨B, -, hBm, -⟩ := cycle_of_isCycle hz
    have hB1 : B.mult ≠ 1 := by rw [hBm]; rintro rfl; simp at hl1
    obtain ⟨γ, hγ, hinj⟩ := B.exists_continuation hB1
    set g : ℂ → ℂ := fun c' => ∏ i, 2 * γ c' i
    have hg : AnalyticAt ℂ g (u l) := Finset.analyticAt_fun_prod _ fun i _ =>
        analyticAt_const.mul (hγ.diff i)
    have hgc : g (u l) = l := by simp only [g, hγ.base]; exact hBm
    have h2 : ∀ᶠ c' in 𝓝 (u l), ∀ (l' z' : ℂ), ‖l'‖ < 1 → IsCycle c' n z' l' → g c' = l' := by
      have e1 : ∀ᶠ c' in 𝓝 (u l), ‖g c'‖ < 1 := hg.continuousAt.norm.eventually_lt_const (by
          simp only [hgc]; exact hl1)
      filter_upwards [hinj, hγ.step, e1] with c' a1 a2 a3 l' z' hl' hz'
      let B' : Cycle c' n := ⟨γ c', a1, a2⟩
      exact (attracting_cyc (isCycle_of_cycle B' 0) hz' a3 hl').2
    have key : ∀ x : ℂ → ℂ, ContinuousAt x l → (∀ l ∈ L, ∃ z, IsCycle (x l) n z l) → x l =
        u l → ∀ᶠ l' in 𝓝 l, g (x l') = l' := by
      intro x hx cx hxl
      have h2' := h2; rw [← hxl] at h2'
      filter_upwards [hx.eventually h2', hL.mem_nhds hl] with l' b1 b2
      obtain ⟨z', hz'⟩ := cx l' b2
      exact b1 l' z' (by simpa using hL1 b2) hz'
    have ku := key u (hu' l hl) cu rfl
    have kv := key v (hv' l hl) cv hlv.symm
    have hd : deriv g (u l) ≠ 0 := by
      intro h0
      have c1 := HasDerivAt.comp l hg.differentiableAt.hasDerivAt (hu.differentiableAt
          (hL.mem_nhds hl)).hasDerivAt
      rw [h0, zero_mul] at c1
      exact zero_ne_one (c1.unique ((hasDerivAt_id' l).congr_of_eventuallyEq ku))
    filter_upwards [hL.mem_nhds hl, near_unique hg.hasStrictDerivAt hd (hu' l hl) (hv' l hl)
        rfl hlv.symm
      (by filter_upwards [ku, kv] with l' b1 b2 using b1.trans b2.symm)] with l' b1 b2 using
          ⟨b1, b2⟩
  have h2 : IsOpen {z ∈ L | u z ≠ v z} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hzz⟩
    filter_upwards [hL.mem_nhds hz, ((hu' z hz).sub (hv' z hz)).eventually_ne (sub_ne_zero.2
        hzz)] with w h1 h2
      using ⟨h1, sub_ne_zero.1 h2⟩
  intro z hz
  by_contra hne
  obtain ⟨w, -, hw1, hw2⟩ := hLc _ _ h1 h2 (fun z hz => by
    by_cases h : u z = v z
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩) ⟨a, ha, ha, hav⟩ ⟨z, hz, hz, hne⟩
  exact hw2.2 hw1.2

/-! ### The cycle born at `c₀ = Ψ(ξ)` -/

/--
The cycle of period `pq` near `c₀ = Ψ(ξ)`. The parameter is `c = Ψ(μ)`, `μ` is the multiplier of
the point `α(μ)` of
period `p`, and `ζ(t)`, `t^q = μ - ξ`, is a point of the new cycle; its multiplier is `m(μ)`.
-/
structure NewCycle (Ψ : ℂ → ℂ) (p q : ℕ) (ξ : ℂ) (α ζ m : ℂ → ℂ) : Prop where
  α_an : AnalyticAt ℂ α ξ
  α_cyc : ∀ᶠ μ in 𝓝 ξ, IsCycle (Ψ μ) p (α μ) μ
  ζ_an : AnalyticAt ℂ ζ 0
  ζ0 : ζ 0 = α ξ
  m_an : AnalyticAt ℂ m ξ
  m_one : m ξ = 1
  dm : HasDerivAt m (-(q : ℂ) ^ 2 / ξ) ξ
  cyc : ∀ᶠ μ in 𝓝[≠] ξ, ∀ t, t ^ q = μ - ξ → IsCycle (Ψ μ) (p * q) (ζ t) (m μ)
  step : ∀ᶠ μ in 𝓝 ξ, ∀ t, t ^ q = μ - ξ → (f (Ψ μ))^[p] (ζ t) = ζ (ξ * t)
  only :
    ∀ᶠ v : ℂ × ℂ in 𝓝 (ξ, α ξ),
      (f (Ψ v.1))^[p * q] v.2 = v.2 → v.2 = α v.1 ∨ ∃ t, t ^ q = v.1 - ξ ∧ v.2 = ζ t

theorem LeauFatou.newCycle (hP : LeauFatou) {Ψ : ℂ → ℂ} {p q : ℕ} {ξ : ℂ} (hq : 2 ≤ q)
    (hξ : IsPrimitiveRoot ξ q) (hΨ : AnalyticAt ℂ Ψ ξ) (hG : Good Ψ p ξ) :
    ∃ α ζ m : ℂ → ℂ, NewCycle Ψ p q ξ α ζ m :=
  by
  have hq0 : 0 < q := by omega
  obtain ⟨α, hα, hαc⟩ := hG
  have hξ1 := hξ.pow_eq_one
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hq0.ne'
  have h0 := hαc.self_of_nhds
  have hp : 0 < p := h0.pos
  have hd0 : HasDerivAt (f (Ψ ξ))^[p] ξ (α ξ) := h0.hasDerivAt hξ0 (h0.mem 0)
  obtain ⟨β, hβ, hflat⟩ := hP.nondeg hp hq0 h0.per hξ hd0
  set F : ℂ → ℂ → ℂ := fun μ u => (f (Ψ μ))^[p] (α μ + u) - α μ
  have hFi : ∀ μ (s : ℕ) u, (F μ)^[s] u = (f (Ψ μ))^[p * s] (α μ + u) - α μ :=
    by
    intro μ s u
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [F, add_sub_cancel]
      rw [← Function.iterate_add_apply, show p * (s + 1) = p + p * s by ring]
  have hF : AnalyticAt ℂ (fun v : ℂ × ℂ => F v.1 v.2) (ξ, 0) :=
    by
    have a1 : AnalyticAt ℂ (fun v : ℂ × ℂ => Ψ v.1) (ξ, 0) :=
      AnalyticAt.comp (g := Ψ) (f := fun v : ℂ × ℂ => v.1) hΨ analyticAt_fst
    have a2 : AnalyticAt ℂ (fun v : ℂ × ℂ => α v.1) (ξ, 0) :=
      AnalyticAt.comp (g := α) (f := fun v : ℂ × ℂ => v.1) hα analyticAt_fst
    have a3 : AnalyticAt ℂ (fun v : ℂ × ℂ => (f v.1)^[p] v.2) (Ψ ξ, α ξ + 0) :=
      (FinOrb.contDiff_iter p).contDiffAt.analyticAt
    have a4 : AnalyticAt ℂ (fun v : ℂ × ℂ => (f (Ψ v.1))^[p] (α v.1 + v.2)) (ξ, 0) :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => (f v.1)^[p] v.2) (f := fun v : ℂ × ℂ =>
        (Ψ v.1, α v.1 + v.2)) a3 (AnalyticAt.prod a1 (a2.fun_add analyticAt_snd))
    exact a4.fun_sub a2
  have hF0 : ∀ᶠ μ in 𝓝 ξ, F μ 0 = 0 :=
    by
    filter_upwards [hαc] with μ hμ
    simp only [F, add_zero, hμ.fix, sub_self]
  have hF1 : ∀ᶠ μ in 𝓝 ξ, HasDerivAt (F μ) μ 0 :=
    by
    filter_upwards [hαc, isOpen_ne.mem_nhds hξ0] with μ hμ hμ0
    have : HasDerivAt (f (Ψ μ))^[p] μ (α μ + 0) := by rw [add_zero]; exact hμ.hasDerivAt hμ0 (hμ.mem
      0)
    exact (this.comp_const_add (α μ) 0).sub_const (α μ)
  obtain ⟨S, T, m, B⟩ :=
    local_born (F := F) hq0 hξ hF hF0 hF1 hβ (by simpa only [hFi] using hflat)
  set ζ : ℂ → ℂ := fun t => α (ξ + t ^ q) + S t
  have hpow : Tendsto (fun t : ℂ => ξ + t ^ q) (𝓝 0) (𝓝 ξ) :=
    by
    have := (by fun_prop : Continuous fun t : ℂ => ξ + t ^ q).tendsto 0
    simpa [hq0.ne'] using this
  have hζ0 : ζ 0 = α ξ := by simp [ζ, hq0.ne', B.S0]
  have hζ : AnalyticAt ℂ ζ 0 :=
    by
    have : AnalyticAt ℂ (fun t : ℂ => α (ξ + t ^ q)) 0 :=
      AnalyticAt.comp (g := α) (f := fun t : ℂ => ξ + t ^ q) (by simpa [hq0.ne'] using hα)
        (by fun_prop)
    exact this.add B.S_an
  have hζμ : ∀ μ t : ℂ, t ^ q = μ - ξ → ζ t = α μ + S t := fun μ t h => by
    simp only [ζ, h, add_sub_cancel]
  have hSt : Tendsto S (𝓝 0) (𝓝 0) := by
    have := B.S_an.continuousAt.tendsto
    rwa [B.S0] at this
  have hζt : Tendsto ζ (𝓝 0) (𝓝 (α ξ)) := by
    have := hζ.continuousAt.tendsto
    rwa [hζ0] at this
  have hstep : ∀ᶠ μ in 𝓝 ξ, ∀ t, t ^ q = μ - ξ → (f (Ψ μ))^[p] (ζ t) = ζ (ξ * t) :=
    by
    filter_upwards [ev_root B.step q ξ] with μ h t ht
    have h1 := h t ht
    rw [ht, add_sub_cancel] at h1
    have h2 : (ξ * t) ^ q = μ - ξ := by rw [mul_pow, hξ1, one_mul, ht]
    rw [hζμ μ t ht, hζμ μ _ h2, ← h1]; simp only [F]; ring
  refine ⟨α, ζ, m, hα, hαc, hζ, hζ0, B.m_an, B.m_one, B.dm, ?_, hstep, ?_⟩
  · -- exact period `pq`
    have hsmall :
      ∀ d ∈ Finset.Ioo 0 (p * q),
        ∀ᶠ μ in 𝓝[≠] ξ, ∀ t, t ^ q = μ - ξ → (f (Ψ μ))^[d] (ζ t) ≠ ζ t :=
      by
      intro d hd
      rw [Finset.mem_Ioo] at hd
      by_cases hpd : p ∣ d
      · obtain ⟨s, rfl⟩ := hpd
        have hs0 : 0 < s :=
          Nat.pos_of_mul_pos_left hd.1 |> fun h =>
            by
            rcases Nat.eq_zero_or_pos s with h | h
            · subst h; simp at hd
            · exact h
        have hsq : s < q := Nat.lt_of_mul_lt_mul_left hd.2
        have hall :
          ∀ᶠ μ in 𝓝 ξ, ∀ t, t ^ q = μ - ξ → (f (Ψ μ))^[p * s] (ζ t) = ζ (ξ ^ s * t) :=
          by
          filter_upwards [hstep] with μ h t ht
          have hj : ∀ j : ℕ, (ξ ^ j * t) ^ q = μ - ξ := fun j => by
            rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hξ1, one_pow, one_mul, ht]
          clear hs0 hsq hd
          induction s with
          | zero => simp
          | succ s ih =>
            rw [mul_add, mul_one, add_comm, Function.iterate_add_apply, ih, h _ (hj s),
              pow_succ', mul_assoc]
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hall,
          nhdsWithin_le_nhds (ev_root B.TS q ξ)] with μ hμ h1 h2 t ht he
        have ht' : (ξ ^ s * t) ^ q = μ - ξ := by
          rw [mul_pow, ← pow_mul, mul_comm s, pow_mul, hξ1, one_pow, one_mul, ht]
        rw [h1 t ht, hζμ μ t ht, hζμ μ _ ht'] at he
        have h3 := h2 _ ht'
        rw [add_left_cancel he, h2 t ht] at h3
        have ht0 : t ≠ 0 := by
          rintro rfl
          rw [zero_pow hq0.ne'] at ht
          exact hμ (sub_eq_zero.1 ht.symm)
        have h4 : ξ ^ s = 1 :=
          by
          have : (ξ ^ s - 1) * t = 0 := by linear_combination -h3
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ht0)
        exact absurd (Nat.le_of_dvd hs0 (hξ.dvd_of_pow_eq_one s h4)) (not_le.2 hsq)
      · have h1 : (f (Ψ ξ))^[d] (α ξ) ≠ α ξ := fun h =>
          hpd (by rw [← h0.per]; exact Function.IsPeriodicPt.minimalPeriod_dvd h)
        have h2 :
          Tendsto (fun t => (f (Ψ (ξ + t ^ q)))^[d] (ζ t) - ζ t) (𝓝 0)
            (𝓝 ((f (Ψ ξ))^[d] (α ξ) - α ξ)) :=
          (((FinOrb.contDiff_iter d).continuous.tendsto (Ψ ξ, α ξ)).comp
                ((hΨ.continuousAt.tendsto.comp hpow).prodMk_nhds hζt)).sub
            hζt
        filter_upwards [nhdsWithin_le_nhds
            (ev_root (h2.eventually_ne (sub_ne_zero.2 h1)) q ξ)] with
          μ h t ht
        have := h t ht
        rw [ht, add_sub_cancel] at this
        exact sub_ne_zero.1 this
    have h3 := (Filter.eventually_all_finset _).2 hsmall
    filter_upwards [h3, self_mem_nhdsWithin,
      nhdsWithin_le_nhds
        (ev_root (B.mult.and (B.TS.and ((hpow.prodMk_nhds hSt).eventually B.zeros))) q
          ξ)] with
      μ h1 hμ h2 t ht
    obtain ⟨a1, a2, a3⟩ := h2 t ht
    rw [ht, add_sub_cancel] at a1 a3
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_pow hq0.ne'] at ht
      exact hμ (sub_eq_zero.1 ht.symm)
    have hS0 : S t ≠ 0 := fun h => by rw [h, B.T0] at a2; exact ht0 a2.symm
    have hfix : (f (Ψ μ))^[p * q] (ζ t) = ζ t :=
      by
      have := (a3 hS0).2 (by rw [a2, ht])
      simp only [hFi] at this
      rw [hζμ μ t ht]; linear_combination this
    refine ⟨Nat.mul_pos hp hq0, ?_, ?_⟩
    · have h5 : Function.IsPeriodicPt (f (Ψ μ)) (p * q) (ζ t) := hfix
      have h6 := h5.minimalPeriod_pos (Nat.mul_pos hp hq0)
      have h7 := h5.minimalPeriod_le (Nat.mul_pos hp hq0)
      by_contra hcon
      exact
        h1 _ (Finset.mem_Ioo.2 ⟨h6, lt_of_le_of_ne h7 hcon⟩) t ht
          Function.iterate_minimalPeriod
    · have b1 : HasDerivAt (fun u => (F μ)^[q] u + α μ) (m μ) (S t) := a1.add_const _
      have b2 : (fun u => (F μ)^[q] u + α μ) = fun u => (f (Ψ μ))^[p * q] (α μ + u) := by
        funext u; rw [hFi]; ring
      rw [b2] at b1
      have b3 :=
        HasDerivAt.comp_const_add (f := fun u => (f (Ψ μ))^[p * q] (α μ + u)) (-α μ) (ζ t)
          (by rw [hζμ μ t ht, neg_add_cancel_left]; exact b1)
      simp only [add_neg_cancel_left] at b3
      exact b3.deriv
  · -- no other periodic points near `α ξ`
    have h1 : Tendsto (fun v : ℂ × ℂ => (v.1, v.2 - α v.1)) (𝓝 (ξ, α ξ)) (𝓝 (ξ, 0)) :=
      by
      have a1 : Tendsto (fun v : ℂ × ℂ => α v.1) (𝓝 (ξ, α ξ)) (𝓝 (α ξ)) :=
        hα.continuousAt.tendsto.comp continuousAt_fst
      have :=
        (continuousAt_fst (p := (ξ, α ξ))).tendsto.prodMk_nhds
          ((continuousAt_snd (p := (ξ, α ξ))).tendsto.sub a1)
      simpa using this
    have h2 : Tendsto (fun v : ℂ × ℂ => v.2 - α v.1) (𝓝 (ξ, α ξ)) (𝓝 0) :=
      (continuous_snd.tendsto _).comp h1
    filter_upwards [h1.eventually B.zeros, h2.eventually B.ST] with v a1 a2 hv
    by_cases hne : v.2 - α v.1 = 0
    · exact Or.inl (sub_eq_zero.1 hne)
    · right
      have b1 := (a1 hne).1 (by rw [hFi, add_sub_cancel, hv])
      exact ⟨_, b1, by rw [hζμ _ _ b1, a2]; ring⟩

end quad

/-! ## The attached component -/

open MLC.FinOrb MLC.Quad

/--
**The component `H'` attached at `c₀`**, described by its multiplier chart `ψ' = ψ_{H'} : 𝔻 → H'`;
`c₀ = ψ_H(ξ)`, `H` has
period `p`, and `ξ` is a primitive `q`-th root of unity.

* `chart`: ACCEPTED (Douady-Hubbard; [Mil00b, Theorem 6.5]). `H'` has period `pq`: `ψ'` is
  univalent on `𝔻` and `f_{ψ'(l)}`
  has a cycle of exact period `pq` and multiplier `l`.
* `root`: the definition of "attached at `c₀`" in [Jas26b, Section 2.1] (ACCEPTED,
  Douady-Hubbard): the root `ψ_{H'}(1)` of
  `H'` is `c₀`. The paper takes `ψ_{H'}` as a homeomorphism of the closed disk; here only this is
  asked: `c₀` is a cluster
  value of `ψ'(l)` as `l → 1` in `𝔻`.
PROVED where used (`SatRoot.exists_attached`); the labels give the origin. -/
structure Attached (p q : ℕ) [NeZero (p * q)] (c₀ : ℂ) (ψ' : ℂ → ℂ) : Prop where
  chart : MultChart (p * q) ψ'
  root : MapClusterPt c₀ (𝓝[ball (0 : ℂ) 1] 1) ψ'

section attached

instance nebot_disk : (𝓝[ball (0 : ℂ) 1] (1 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]; simp

variable {Ψ α ζ m : ℂ → ℂ} {p q : ℕ} {ξ : ℂ}

lemma NewCycle.step_pow (N : NewCycle Ψ p q ξ α ζ m) (hξ : IsPrimitiveRoot ξ q) :
    ∀ᶠ μ in 𝓝 ξ, ∀ t, t ^ q = μ - ξ → ∀ j : ℕ, ζ (ξ ^ j * t) = (f (Ψ μ))^[p * j] (ζ t) := by
  filter_upwards [N.step] with μ h2 t ht j
  induction j with
  | zero => simp
  | succ j ih =>
    have : (ξ ^ j * t) ^ q = μ - ξ := by
      rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hξ.pow_eq_one, one_pow, one_mul, ht]
    rw [pow_succ', mul_assoc, ← h2 _ this, ih, ← Function.iterate_add_apply]; congr 1; ring

/-- all choices of the root `t` give the same cycle -/
lemma NewCycle.cyc_eq (N : NewCycle Ψ p q ξ α ζ m) (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q) :
    ∀ᶠ μ in 𝓝[≠] ξ,
      ∀ t t',
        t ^ q = μ - ξ →
          t' ^ q = μ - ξ →
            FinOrb.cyc (Ψ μ) (p * q) (ζ t') = FinOrb.cyc (Ψ μ) (p * q) (ζ t) :=
  by
  filter_upwards [N.cyc, nhdsWithin_le_nhds (N.step_pow hξ), self_mem_nhdsWithin] with μ h1
    h2 hμ t t' ht ht'
  have : NeZero q := ⟨hq.ne'⟩
  have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow hq.ne'] at ht; exact hμ (sub_eq_zero.1 ht.symm)
  obtain ⟨j, -, hj⟩ :=
    hξ.eq_pow_of_pow_eq_one
      (show (t' / t) ^ q = 1 by rw [_root_.div_pow, ht, ht', div_self (sub_ne_zero.2 hμ)])
  have e : t' = ξ ^ j * t := by rw [hj]; field_simp
  subst e
  refine cyc_eq_of_mem (h1 t ht) ?_
  rw [h2 t ht]; exact (h1 t ht).mem _

/-- the inverse function `g` of the multiplier `m`, near `1` -/
lemma NewCycle.exists_inv (N : NewCycle Ψ p q ξ α ζ m) (hq : 0 < q)
    (hξ : IsPrimitiveRoot ξ q) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g 1 ∧
        g 1 = ξ ∧
          HasDerivAt g (-ξ / q ^ 2) 1 ∧
            (∀ᶠ μ in 𝓝 ξ, g (m μ) = μ) ∧ ∀ᶠ l in 𝓝 1, m (g l) = l :=
  by
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hq.ne'
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨g, h1, h2, h3, h4, h5⟩ :=
    exists_inverse N.m_an
      (by rw [N.dm.deriv]; exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hq0)) hξ0)
  rw [N.m_one] at h1 h2 h3 h5
  refine ⟨g, h1, h2, h3.congr_deriv ?_, h4, h5⟩
  rw [N.dm.deriv]; field_simp

lemma NewCycle.disk (N : NewCycle Ψ p q ξ α ζ m) (hq : 0 < q) (hΨ : AnalyticAt ℂ Ψ ξ)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) (hg1 : g 1 = ξ) (hmg : ∀ᶠ l in 𝓝 1, m (g l) = l) :
    ∃ r : ℝ,
      0 < r ∧
        ∀ l ∈ ball (1 : ℂ) r,
          (l ≠ 1 → ∃ z, IsCycle (Ψ (g l)) (p * q) z l) ∧
            DifferentiableAt ℂ (fun l => Ψ (g l)) l :=
  by
  have hgt : Tendsto g (𝓝 1) (𝓝 ξ) := by have := hg.continuousAt.tendsto; rwa [hg1] at this
  have hcyc : ∀ᶠ l in 𝓝 1, l ≠ 1 → ∃ z, IsCycle (Ψ (g l)) (p * q) z l :=
    by
    have h1 := hgt.eventually (eventually_nhdsWithin_iff.1 N.cyc)
    filter_upwards [h1, hmg] with l a1 a2 hl
    have hgl : g l ≠ ξ := fun h => hl (by rw [← a2, h, N.m_one])
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (g l - ξ) hq
    exact ⟨ζ t, by have := a1 hgl t ht; rwa [a2] at this⟩
  have hdiff : ∀ᶠ l in 𝓝 1, DifferentiableAt ℂ (fun l => Ψ (g l)) l :=
    by
    have : AnalyticAt ℂ (fun l => Ψ (g l)) 1 :=
      AnalyticAt.comp (g := Ψ) (f := g) (by rw [hg1]; exact hΨ) hg
    exact this.eventually_analyticAt.mono fun _ h => h.differentiableAt
  exact Metric.eventually_nhds_iff_ball.1 (hcyc.and hdiff)

/-- `ψ_{H'} = Ψ ∘ g` near `1`: the cycles of `H'` near its root are the new cycles. -/
theorem NewCycle.germ (hP : LeauFatou) (N : NewCycle Ψ p q ξ α ζ m) (hq : 2 ≤ q) (hξ :
    IsPrimitiveRoot ξ q) [NeZero (p * q)]
    (hΨ : AnalyticAt ℂ Ψ ξ) (hdΨ : deriv Ψ ξ ≠ 0) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) (hg1 : g 1 =
        ξ)
    (hgm : ∀ᶠ μ in 𝓝 ξ, g (m μ) = μ) (hmg : ∀ᶠ l in 𝓝 1, m (g l) = l) {ψ' : ℂ → ℂ}
        (hA : Attached p q (Ψ ξ) ψ') :
    ∀ᶠ l in 𝓝 1, l ∈ ball (0 : ℂ) 1 → ψ' l = Ψ (g l) := by
  have hq0 : 0 < q := by omega
  have hξ1 := hξ.pow_eq_one
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hq0.ne'
  have hn : 0 < p * q := NeZero.pos _
  have hα0 := N.α_cyc.self_of_nhds
  have hp : 0 < p := hα0.pos
  obtain ⟨r, hr, hrs⟩ := N.disk hq0 hΨ hg hg1 hmg
  set L := ball (0 : ℂ) 1 ∩ ball 1 r
  have hL : IsOpen L := isOpen_ball.inter isOpen_ball
  have hLc : IsPreconnected L := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hne1 : ∀ l ∈ ball (0 : ℂ) 1, l ≠ 1 := by rintro l hl rfl; simp at hl
  -- they agree at one point
  obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hA.root
  have hU1 : (U : Filter ℂ) ≤ 𝓝 1 := hU.trans nhdsWithin_le_nhds
  have hUD : ∀ᶠ l in (U : Filter ℂ), l ∈ ball (0 : ℂ) 1 := hU self_mem_nhdsWithin
  have hψc : ∀ l ∈ ball (0 : ℂ) 1, ∃ z, IsCycle (ψ' l) (p * q) z l := fun l hl => by
    obtain ⟨B, hB⟩ := hA.chart.mult l hl
    have := isCycle_of_cycle B 0; rw [hB] at this; exact ⟨_, this⟩
  choose! z hz using hψc
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, Tendsto z U (𝓝 z₀) := by
    have hb : ∀ᶠ l in (U : Filter ℂ), z l ∈ closedBall (0 : ℂ) (2 + ‖Ψ ξ‖) := by
      filter_upwards [hUD, hUt.norm.eventually_lt_const (show ‖Ψ ξ‖ < 1 + ‖Ψ ξ‖ by linarith)]
          with l h1 h2
      rw [mem_closedBall_zero_iff]
      linarith [(hz l h1).norm_le]
    obtain ⟨z₀, -, h⟩ := (isCompact_closedBall (0 : ℂ) (2 + ‖Ψ ξ‖)).ultrafilter_le_nhds (U.map z)
        (le_principal_iff.2 hb)
    exact ⟨z₀, h⟩
  have hit : ∀ j, Tendsto (fun l => (f (ψ' l))^[j] (z l)) U (𝓝 ((f (Ψ ξ))^[j] z₀)) := fun j =>
    ((FinOrb.contDiff_iter j).continuous.tendsto (Ψ ξ, z₀)).comp (hUt.prodMk_nhds hz₀)
  have hz1 : (f (Ψ ξ))^[p * q] z₀ = z₀ := by
    refine tendsto_nhds_unique (hit _) (hz₀.congr' ?_)
    filter_upwards [hUD] with l hl using (hz l hl).fix.symm
  have hz2 : HasDerivAt (f (Ψ ξ))^[p * q] 1 z₀ := by
    have h1 : Tendsto (fun l => ∏ j ∈ Finset.range (p * q), 2 * (f (ψ' l))^[j] (z l)) U
        (𝓝 (∏ j ∈ Finset.range (p * q), 2 * (f (Ψ ξ))^[j] z₀)) := tendsto_finsetProd _ fun j _ =>
            (hit j).const_mul 2
    have h2 : ∏ j ∈ Finset.range (p * q), 2 * (f (Ψ ξ))^[j] z₀ = 1 := by
      refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ (tendsto_id'.2 hU1))
      filter_upwards [hUD] with l hl
      have e1 := (hz l hl).mult
      rw [(FinOrb.iter_deriv _ _ _).deriv] at e1; exact e1.symm
    have h3 := FinOrb.iter_deriv (Ψ ξ) z₀ (p * q)
    rwa [h2] at h3
  have hαn : (f (Ψ ξ))^[p * q] (α ξ) = α ξ ∧ HasDerivAt (f (Ψ ξ))^[p * q] 1 (α ξ) := by
    have h1 := HasDerivAt.iterate (α ξ) (hα0.hasDerivAt hξ0 (hα0.mem 0)) hα0.fix q
    rw [hξ1] at h1
    rw [Function.iterate_mul]
    exact ⟨Function.iterate_fixed hα0.fix q, h1⟩
  obtain ⟨D, hD⟩ := hP.unique hn hz1 hz2 hαn.1 hαn.2
  -- the parameter `μ` of `ψ'(l)`
  obtain ⟨Φ, hΦ, hΦ1, -, hΦΨ, hΨΦ⟩ := exists_inverse hΨ hdΨ
  have hμt : Tendsto (fun l => Φ (ψ' l)) U (𝓝 ξ) := by
    have := hΦ.continuousAt.tendsto.comp hUt; rwa [hΦ1] at this
  have hw : Tendsto (fun l => (Φ (ψ' l), (f (ψ' l))^[D] (z l))) U (𝓝 (ξ, α ξ)) := by
    rw [hD]; exact hμt.prodMk_nhds (hit D)
  have hagree : ∀ᶠ l in (U : Filter ℂ), l ∈ L ∧ ψ' l = Ψ (g l) := by
    filter_upwards [hUD, hU1 (ball_mem_nhds 1 hr), hUt.eventually hΨΦ, hw.eventually N.only,
        hμt.eventually N.α_cyc,
      hμt.eventually (eventually_nhdsWithin_iff.1 N.cyc), hμt.eventually hgm, hU1
          (isOpen_ne.mem_nhds (one_ne_zero (α := ℂ)))]
      with l h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨⟨h1, h2⟩, ?_⟩
    simp only [h3] at h4 h5
    have hzl := isCycle_shift (hz l h1) D
    have hpq : p ≠ p * q := fun h => by nlinarith
    rcases h4 hzl.fix with h | ⟨t, ht, hzt⟩
    · rw [h] at hzl
      exact absurd (h5.per.symm.trans hzl.per) hpq
    · by_cases hμ : Φ (ψ' l) = ξ
      · rw [hμ, sub_self] at ht
        rw [pow_eq_zero_iff hq0.ne' |>.1 ht, N.ζ0, ← hμ] at hzt
        rw [hzt] at hzl
        exact absurd (h5.per.symm.trans hzl.per) hpq
      · have h9 := h6 hμ t ht
        rw [h3, ← hzt] at h9
        have h10 : l = m (Φ (ψ' l)) := hzl.mult.symm.trans h9.mult
        rw [← h10] at h7
        rw [h7, h3]
  obtain ⟨a, haL, ha⟩ := hagree.exists
  have key := charts_agree hL hLc inter_subset_left (hA.chart.diff.mono inter_subset_left)
    (fun l hl => (hrs l hl.2).2.differentiableWithinAt) (fun l hl => ⟨z l, hz l hl.1⟩)
    (fun l hl => (hrs l hl.2).1 (hne1 l hl.1)) haL ha
  filter_upwards [ball_mem_nhds (1 : ℂ) hr] with l h1 h2 using key ⟨h2, h1⟩

/--
The conclusion of **Proposition A.9**. `Ψ` is `ψ_H` (holomorphic near `ξ`), `c₀ = Ψ(ξ)`, `ψ' =
ψ_{H'}` on `𝔻`, `Z(c)` is the
continued cycle, `M(c)` its multiplier, `Ψ'` the extension of `ψ_{H'}`, `r` the radius of the
neighborhoods.
-/
structure A9 (Ψ : ℂ → ℂ) (p q : ℕ) [NeZero (p * q)] (ξ : ℂ) (ψ' : ℂ → ℂ) (Z : ℂ → Set ℂ)
    (M Ψ' : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  /--
  over `0 < |c - c₀| < r`, `Z(c)` is a cycle of exact period `pq` and multiplier `M(c)`. As `Z` is
  a function of `c`, the
    cycle returns to itself as a set when `c` goes around `c₀` -/
  cycle :
    ∀ c ∈ ball (Ψ ξ) r, c ≠ Ψ ξ → ∃ B : Cycle c (p * q), range B.b = Z c ∧ B.mult = M c
  /-- the points of `Z(c)` are locally holomorphic functions of `c` -/
  hol :
    ∀ c₁ ∈ ball (Ψ ξ) r,
      c₁ ≠ Ψ ξ →
        ∃ z : ZMod (p * q) → ℂ → ℂ,
          (∀ i, AnalyticAt ℂ (z i) c₁) ∧ ∀ᶠ c in 𝓝 c₁, Z c = range fun i => z i c
  /-- the multiplier extends holomorphically to `c₀` -/
  M_an : AnalyticAt ℂ M (Ψ ξ)
  M_one : M (Ψ ξ) = 1
  dM : HasDerivAt M (-(q : ℂ) ^ 2 / (ξ * deriv Ψ ξ)) (Ψ ξ)
  /-- it is a local coordinate -/
  dM_ne : deriv M (Ψ ξ) ≠ 0
  /-- `ψ_{H'}` extends holomorphically to a neighborhood of `1` -/
  diff : DifferentiableOn ℂ Ψ' (ball 0 1 ∪ ball 1 r)
  ext : EqOn Ψ' ψ' (ball 0 1)
  inj : InjOn Ψ' (ball 1 r)
  root : Ψ' 1 = Ψ ξ
  /-- `ψ_{H'}'(1) = - ξ ψ_H'(ξ) / q²` -/
  deriv_one : HasDerivAt Ψ' (-(ξ * deriv Ψ ξ) / q ^ 2) 1
  /-- the extension is the inverse of the multiplier -/
  M_ext : ∀ l ∈ ball (1 : ℂ) r, M (Ψ' l) = l
  /-- the cycle that is attracting in `H'` is `Z`, near the root -/
  attr :
    ∀ l ∈ ball (0 : ℂ) 1 ∩ ball 1 r,
      ∀ B : Cycle (ψ' l) (p * q), ‖B.mult‖ < 1 → range B.b = Z (ψ' l)

/-- **Proposition A.9** of [Jas26b], for a chart `Ψ` that is holomorphic near `ξ` with `Ψ'(ξ) ≠ 0`
and continues the cycle
of `H`. See `proposition_A_9` for the form with `ψ_H`. -/
theorem prop_A_9_core (hP : LeauFatou) (hq : 2 ≤ q) (hξ : IsPrimitiveRoot ξ q) [NeZero (p * q)]
    (hΨ : AnalyticAt ℂ Ψ ξ) (hdΨ : deriv Ψ ξ ≠ 0) (hG : Good Ψ p ξ) {ψ' : ℂ → ℂ}
        (hA : Attached p q (Ψ ξ) ψ') :
    ∃ (Z : ℂ → Set ℂ) (M Ψ' : ℂ → ℂ) (r : ℝ), A9 Ψ p q ξ ψ' Z M Ψ' r := by
  classical
  have hq0 : 0 < q := by omega
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hq0.ne'
  obtain ⟨α, ζ, m, N⟩ := hP.newCycle hq hξ hΨ hG
  obtain ⟨g, hg, hg1, hdg, hgm, hmg⟩ := N.exists_inv hq0 hξ
  have hgerm := N.germ hP hq hξ hΨ hdΨ hg hg1 hgm hmg hA
  obtain ⟨Φ, hΦ, hΦ1, hdΦ, hΦΨ, hΨΦ⟩ := exists_inverse hΨ hdΨ
  set c₀ := Ψ ξ
  have hΦt : Tendsto Φ (𝓝 c₀) (𝓝 ξ) := by have := hΦ.continuousAt.tendsto; rwa [hΦ1] at this
  have hgt : Tendsto g (𝓝 1) (𝓝 ξ) := by have := hg.continuousAt.tendsto; rwa [hg1] at this
  set rt : ℂ → ℂ := fun x => x ^ ((q : ℂ)⁻¹)
  have hrt : ∀ x, rt x ^ q = x := fun x => Complex.cpow_nat_inv_pow x hq0.ne'
  set Z : ℂ → Set ℂ := fun c => FinOrb.cyc c (p * q) (ζ (rt (Φ c - ξ)))
  set M : ℂ → ℂ := fun c => m (Φ c)
  have hM : AnalyticAt ℂ M c₀ := AnalyticAt.comp (g := m) (f := Φ) (by rw [hΦ1]; exact N.m_an) hΦ
  have hdM : HasDerivAt M (-(q : ℂ) ^ 2 / (ξ * deriv Ψ ξ)) c₀ := by
    have := HasDerivAt.comp (h₂ := m) (h := Φ) c₀ (by rw [hΦ1]; exact N.dm) hdΦ
    refine this.congr_deriv ?_
    field_simp
  set χ : ℂ → ℂ := fun l => Ψ (g l)
  have hχ : AnalyticAt ℂ χ 1 := AnalyticAt.comp (g := Ψ) (f := g) (by rw [hg1]; exact hΨ) hg
  have hdχ : HasDerivAt χ (-(ξ * deriv Ψ ξ) / q ^ 2) 1 := by
    have := HasDerivAt.comp (h₂ := Ψ) (h := g) 1 (by rw [hg1]; exact
        hΨ.differentiableAt.hasDerivAt) hdg
    refine this.congr_deriv ?_
    ring
  have hχ1 : χ 1 = c₀ := by simp only [χ, hg1, c₀]
  have hχt : Tendsto χ (𝓝 1) (𝓝 c₀) := by have := hχ.continuousAt.tendsto; rwa [hχ1] at this
  -- what holds near `c₀`
  have hc : ∀ᶠ c in 𝓝 c₀, AnalyticAt ℂ Φ c ∧ Ψ (Φ c) = c ∧ (c ≠ c₀ → Φ c ≠ ξ ∧ ∀ t,
      t ^ q = Φ c - ξ →
      AnalyticAt ℂ ζ t ∧ IsCycle c (p * q) (ζ t) (M c) ∧ Z c = FinOrb.cyc c (p * q) (ζ t)) := by
    filter_upwards [hΦ.eventually_analyticAt, hΨΦ, hΦt.eventually
        (eventually_nhdsWithin_iff.1 N.cyc),
      hΦt.eventually (eventually_nhdsWithin_iff.1 (N.cyc_eq hq0 hξ)), hΦt.eventually
          (ev_root N.ζ_an.eventually_analyticAt q ξ)]
      with c a1 a2 a3 a4 a5
    refine ⟨a1, a2, fun hcc => ?_⟩
    have hne : Φ c ≠ ξ := fun h => hcc (by rw [← a2, h])
    refine ⟨hne, fun t ht => ⟨a5 t ht, ?_, ?_⟩⟩
    · have := a3 hne t ht; rwa [a2] at this
    · have := a4 hne t _ ht (hrt _); rw [a2] at this; simp only [Z, this]
  -- what holds near `1`
  have hl : ∀ᶠ l in 𝓝 1, DifferentiableAt ℂ χ l ∧ M (χ l) = l ∧ (l ∈ ball (0 : ℂ)
      1 → ψ' l = χ l) := by
    filter_upwards [hχ.eventually_analyticAt, hmg, hgt.eventually hΦΨ, hgerm] with l a1 a2 a3 a4
    exact ⟨a1.differentiableAt, by simp only [M, χ, a3, a2], a4⟩
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 hc
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.eventually_nhds_iff_ball.1 (hl.and (hχt.eventually
      (ball_mem_nhds c₀ hr₁)))
  set r := min r₁ r₂
  have s1 : ball c₀ r ⊆ ball c₀ r₁ := ball_subset_ball (min_le_left _ _)
  have s2 : ball (1 : ℂ) r ⊆ ball 1 r₂ := ball_subset_ball (min_le_right _ _)
  set Ψ' : ℂ → ℂ := fun l => if l ∈ ball (0 : ℂ) 1 then ψ' l else χ l
  have e1 : EqOn Ψ' ψ' (ball 0 1) := fun l hl => ite_eq_left hl
  have e2 : EqOn Ψ' χ (ball 1 r) := fun l hl => by
    by_cases h : l ∈ ball (0 : ℂ) 1
    · rw [e1 h, (h₂ l (s2 hl)).1.2.2 h]
    · exact ite_eq_right h
  have hr : 0 < r := lt_min hr₁ hr₂
  have hMΨ : ∀ l ∈ ball (1 : ℂ) r, M (Ψ' l) = l := fun l hl => by rw [e2 hl]; exact (h₂ l
      (s2 hl)).1.2.1
  refine ⟨Z, M, Ψ', r, hr, fun c hcr hcc => ?_, fun c₁ hcr hcc => ?_, hM,
      by change m (Φ c₀) = 1; rw [hΦ1, N.m_one], hdM, ?_, ?_, e1,
    fun x hx y hy hxy => by rw [← hMΨ x hx, hxy, hMΨ y hy], ?_, ?_, hMΨ, ?_⟩
  · obtain ⟨-, a2, a3⟩ := h₁ c (s1 hcr)
    obtain ⟨-, b2, b3⟩ := (a3 hcc).2 _ (hrt _)
    obtain ⟨B, -, hB2, hB3⟩ := cycle_of_isCycle b2
    exact ⟨B, hB3, hB2⟩
  · obtain ⟨a1, a2, a3⟩ := h₁ c₁ (s1 hcr)
    obtain ⟨R, hR, -, hRq⟩ := exists_root (h := fun c => Φ c - ξ) (a1.fun_sub
        analyticAt_const) (sub_ne_zero.2 (a3 hcc).1) hq0
    have hζR : AnalyticAt ℂ (fun c => ζ (R c)) c₁ := AnalyticAt.comp (g := ζ) (f := R)
        ((a3 hcc).2 _ (hRq c₁)).1 hR
    refine ⟨fun i c => (f c)^[i.val] (ζ (R c)), fun i => ?_, ?_⟩
    · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => (f v.1)^[i.val] v.2) (f := fun c => (c, ζ (R c)))
        (FinOrb.contDiff_iter i.val).contDiffAt.analyticAt (AnalyticAt.prod analyticAt_id hζR)
    · filter_upwards [isOpen_ball.mem_nhds hcr, isOpen_ne.mem_nhds hcc] with c b1 b2
      obtain ⟨-, d2, d3⟩ := ((h₁ c (s1 b1)).2.2 b2).2 _ (hRq c)
      obtain ⟨B, hB1, -, hB3⟩ := cycle_of_isCycle d2
      rw [d3, ← hB3]; congr 1; funext i; exact hB1 i
  · rw [hdM.deriv]
    exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hqC)) (mul_ne_zero hξ0 hdΨ)
  · rintro l (hl | hl)
    · exact ((hA.chart.diff.differentiableAt (isOpen_ball.mem_nhds hl)).congr_of_eventuallyEq
        (e1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hl))).differentiableWithinAt
    · exact ((h₂ l (s2 hl)).1.1.congr_of_eventuallyEq (e2.eventuallyEq_of_mem
        (isOpen_ball.mem_nhds hl))).differentiableWithinAt
  · rw [e2 (mem_ball_self hr), hχ1]
  · exact hdχ.congr_of_eventuallyEq (e2.eventuallyEq_of_mem (ball_mem_nhds _ hr))
  · rintro l ⟨hl, hlr⟩ B hB
    have b1 := (h₂ l (s2 hlr)).1.2.2 hl
    have b2 := (h₂ l (s2 hlr)).2
    have b3 : χ l ≠ c₀ := fun h => by
      have h4 := (h₂ l (s2 hlr)).1.2.1
      rw [h] at h4; simp only [M, hΦ1, N.m_one] at h4
      rw [← h4] at hl; simp at hl
    rw [← b1] at b2 b3
    obtain ⟨-, d2, d3⟩ := ((h₁ _ b2).2.2 b3).2 _ (hrt _)
    obtain ⟨W, -, hW2, hW3⟩ := cycle_of_isCycle d2
    have h4 := (h₂ l (s2 hlr)).1.2.1
    rw [← b1] at h4
    rw [d3, ← hW3]
    exact attracting_unique B W hB (by rw [hW2, h4]; simpa using hl)

end attached

/-! ## Proposition A.9 -/

open MLC.FinOrb MLC.Quad

section final

variable {p q : ℕ} {ξ : ℂ} {ψ Ψ : ℂ → ℂ} {ρ : ℝ}

/-- what is used of the extension of `ψ_H` to `D(ξ, ρ)` -/
lemma ext_data [NeZero p] (hq : 2 ≤ q) (hξ : IsPrimitiveRoot ξ q) (hρ : 0 < ρ)
    (hE : Ext p ψ ξ ρ Ψ) : AnalyticAt ℂ Ψ ξ ∧ deriv Ψ ξ ≠ 0 ∧ Good Ψ p ξ :=
  by
  have h1 : DifferentiableOn ℂ Ψ (ball ξ ρ) := hE.diff.mono subset_union_right
  have h2 := h1.analyticAt (ball_mem_nhds ξ hρ)
  refine ⟨h2, Koebe.deriv_ne_zero_of_injOn isOpen_ball h1 hE.inj (mem_ball_self hρ), ?_⟩
  refine good_of_frequently h2 (hξ.ne_one (by omega)) (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds ξ hρ)] with y hy
  obtain ⟨B, hB⟩ := hE.mult y hy
  have := isCycle_of_cycle B 0; rw [hB] at this; exact ⟨_, this⟩

/--
**Proposition A.9** of [Jas26b], given the extension `Ψ` of `ψ_H` to `D(ξ, ρ)` ([Jas26d, Theorem
1.3(1)], proved in
`MLC/NoTwins.lean`). -/
theorem proposition_A_9_of_ext (hP : LeauFatou) [NeZero p] [NeZero (p * q)] (hq : 2 ≤ q)
    (hξ : IsPrimitiveRoot ξ q) (hρ : 0 < ρ) (hE : Ext p ψ ξ ρ Ψ) {ψ' : ℂ → ℂ}
    (hA : Attached p q (Ψ ξ) ψ') :
    ∃ (Z : ℂ → Set ℂ) (M Ψ' : ℂ → ℂ) (r : ℝ), A9 Ψ p q ξ ψ' Z M Ψ' r :=
  by
  obtain ⟨h1, h2, h3⟩ := ext_data hq hξ hρ hE
  exact prop_A_9_core hP hq hξ h1 h2 h3 hA

/-- the extension of `ψ_H` near a primitive `q`-th root of unity, from accepted results -/
lemma exists_ext (hU : Cusp.Uniformization) (hS : Near.Schottky) [NeZero p] (hq : 2 ≤ q)
    (hξ : IsPrimitiveRoot ξ q) (hψ : MultChart p ψ) :
    ∃ (ρ : ℝ) (Ψ : ℂ → ℂ), 0 < ρ ∧ Ext p ψ ξ ρ Ψ :=
  by
  have h1 : 0 < ‖ξ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (hξ.ne_one (by omega)))
  obtain ⟨ρ, hρ, -, h, -⟩ :=
    theorem_1_3 (Crit.prop26 hU) (Crit.cor42 hU hS) (Crit.prop44 hU hS) (Crit.prop51 hU)
      (Crit.prop52 hU) ‖ξ - 1‖ h1
  obtain ⟨Ψ, hΨ⟩ := h p ψ hψ ξ (norm_eq_one_of_pow_eq_one hξ.pow_eq_one (by omega)) le_rfl
  exact ⟨ρ, Ψ, hρ.1, hΨ⟩

/--
**Proposition A.9** of [Jas26b]. `H` is a hyperbolic component of period `p` with multiplier chart
`ψ = ψ_H`, `q ≥ 2`, `ξ`
a primitive `q`-th root of unity. `ψ_H` extends to a univalent function `Ψ` on a disk about `ξ`,
and for the component `H'`
of period `pq` attached to `H` at `c₀ = Ψ(ξ)` the conclusions `A9` hold. All hypotheses are
ACCEPTED: `hU` (uniformization
of plane domains), `hS` (Schottky), `hP` (Leau-Fatou), and the facts about `H` and `H'` in
`MultChart` and `Attached`.
-/
theorem proposition_A_9 (hU : Cusp.Uniformization) (hS : Near.Schottky) (hP : LeauFatou)
    [NeZero p] [NeZero (p * q)] (hq : 2 ≤ q) (hξ : IsPrimitiveRoot ξ q)
    (hψ : MultChart p ψ) :
    ∃ (ρ : ℝ) (Ψ : ℂ → ℂ),
      0 < ρ ∧
        Ext p ψ ξ ρ Ψ ∧
          ∀ ψ' : ℂ → ℂ,
            Attached p q (Ψ ξ) ψ' →
              ∃ (Z : ℂ → Set ℂ) (M Ψ' : ℂ → ℂ) (r : ℝ), A9 Ψ p q ξ ψ' Z M Ψ' r :=
  by
  obtain ⟨ρ, Ψ, hρ, hE⟩ := exists_ext hU hS hq hξ hψ
  exact ⟨ρ, Ψ, hρ, hE, fun ψ' hA => proposition_A_9_of_ext hP hq hξ hρ hE hA⟩

/--
The component attached to `H` at `Ψ(ξ)` exists and is unique, from Douady-Hubbard's charts
(`Charts`, ACCEPTED). So the
structure `Attached` is satisfiable whenever the other hypotheses hold. -/
theorem exists_attached (hP : LeauFatou) (hDH : Quad.Charts) [NeZero (p * q)] (hq : 2 ≤ q)
    (hξ : IsPrimitiveRoot ξ q) (hΨ : AnalyticAt ℂ Ψ ξ) (hdΨ : deriv Ψ ξ ≠ 0)
    (hG : Good Ψ p ξ) :
    (∃ ψ', Attached p q (Ψ ξ) ψ') ∧
      ∀ ψ₁ ψ₂, Attached p q (Ψ ξ) ψ₁ → Attached p q (Ψ ξ) ψ₂ → EqOn ψ₁ ψ₂ (ball 0 1) :=
  by
  have hq0 : 0 < q := by omega
  obtain ⟨α, ζ, m, N⟩ := hP.newCycle hq hξ hΨ hG
  obtain ⟨g, hg, hg1, hdg, hgm, hmg⟩ := N.exists_inv hq0 hξ
  have hcyc :
    ∀ ψ' : ℂ → ℂ,
      MultChart (p * q) ψ' → ∀ l ∈ ball (0 : ℂ) 1, ∃ z, IsCycle (ψ' l) (p * q) z l :=
    fun ψ' h l hl => by
    obtain ⟨B, hB⟩ := h.mult l hl
    have := isCycle_of_cycle B 0; rw [hB] at this; exact ⟨_, this⟩
  constructor
  · obtain ⟨r, hr, hrs⟩ := N.disk hq0 hΨ hg hg1 hmg
    set L := ball (0 : ℂ) 1 ∩ ball 1 r
    have hL : IsOpen L := isOpen_ball.inter isOpen_ball
    have hLc : IsPreconnected L :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hne1 : ∀ l ∈ ball (0 : ℂ) 1, l ≠ 1 := by rintro l hl rfl; simp at hl
    obtain ⟨a, ha⟩ : ∃ a, a ∈ L :=
      by
      have : ∀ᶠ l in 𝓝[ball (0 : ℂ) 1] 1, l ∈ L := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) hr)] with l h1 h2 using ⟨h1, h2⟩
      exact this.exists
    obtain ⟨z, hz⟩ := (hrs a ha.2).1 (hne1 a ha.1)
    obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle hz
    obtain ⟨ψ', hψ', hψa⟩ := hDH (p * q) _ B (by rw [hB]; simpa using ha.1)
    rw [hB] at hψa
    have key :=
      charts_agree hL hLc inter_subset_left (hψ'.diff.mono inter_subset_left)
        (fun l hl => (hrs l hl.2).2.differentiableWithinAt) (fun l hl => hcyc ψ' hψ' l hl.1)
        (fun l hl => (hrs l hl.2).1 (hne1 l hl.1)) ha hψa
    refine ⟨ψ', hψ', Tendsto.mapClusterPt ?_⟩
    have h1 : Tendsto (fun l => Ψ (g l)) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 (Ψ ξ)) :=
      by
      have := (hrs 1 (mem_ball_self hr)).2.continuousAt.tendsto
      rw [hg1] at this; exact this.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) hr)] with
      l h1 h2 using (key ⟨h1, h2⟩).symm
  · intro ψ₁ ψ₂ h₁ h₂
    have k1 := N.germ hP hq hξ hΨ hdΨ hg hg1 hgm hmg h₁
    have k2 := N.germ hP hq hξ hΨ hdΨ hg hg1 hgm hmg h₂
    have k3 : ∀ᶠ l in 𝓝[ball (0 : ℂ) 1] 1, l ∈ ball (0 : ℂ) 1 ∧ ψ₁ l = ψ₂ l :=
      by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds k1,
        nhdsWithin_le_nhds k2] with l a1 a2 a3
      exact ⟨a1, (a2 a1).trans (a3 a1).symm⟩
    obtain ⟨a, ha, hab⟩ := k3.exists
    exact
      charts_agree isOpen_ball (convex_ball _ _).isPreconnected subset_rfl h₁.chart.diff
        h₂.chart.diff (hcyc _ h₁.chart) (hcyc _ h₂.chart) ha hab

end final

/-! ## The monodromy at the root -/

open MLC.FinOrb MLC.Quad MLC.Near

section labels

/-- the points of the cycle of `z`, labelled by `ℤ`; the label `0` is `z` -/
noncomputable def lab (c : ℂ) (n : ℕ) (z : ℂ) (i : ℤ) : ℂ := (f c)^[(i % n).toNat] z

lemma lab_per (c : ℂ) (n : ℕ) (z : ℂ) (i : ℤ) : lab c n z (i + n) = lab c n z i := by simp [lab]

lemma lab_iter {c z : ℂ} {n : ℕ} (hn : 0 < n) (h : (f c)^[n] z = z) (i : ℤ) (k : ℕ) :
    (f c)^[k] (lab c n z i) = lab c n z (i + k) :=
  by
  rw [lab, lab, ← Function.iterate_add_apply, ← iter_mod h (k + _), ←
    iter_mod h ((i + k) % n).toNat]
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  suffices h2 : (k + (i % n).toNat) % n = ((i + k) % n).toNat % n by rw [h2]
  zify
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn')]
  simp [add_comm]

lemma lab_zero (c : ℂ) (n : ℕ) (z : ℂ) : lab c n z 0 = z := by simp [lab]

lemma lab_step {c z : ℂ} {n : ℕ} (hn : 0 < n) (h : (f c)^[n] z = z) (i : ℤ) :
    f c (lab c n z i) = lab c n z (i + 1) := by have := lab_iter hn h i 1; simpa using this

/-- a point of the cycle, `s` steps later, has the labels shifted by `s` -/
lemma lab_shift {c z : ℂ} {n : ℕ} (hn : 0 < n) (h : (f c)^[n] z = z) (i : ℤ) (s : ℕ) :
    lab c n ((f c)^[s] z) i = lab c n z (i + s) := by
  rw [← lab_iter hn h, lab, lab, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    add_comm]

lemma lab_inj {c z m : ℂ} {n : ℕ} (h : IsCycle c n z m) {i j : ℤ}
    (hij : lab c n z j = lab c n z i) : (n : ℤ) ∣ j - i :=
  by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have h1 := (Int.natCast_modEq_iff.2 (iter_inj h hij))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn')] at h1
  have h2 : j ≡ i [ZMOD n] := ((Int.mod_modEq j n).symm.trans h1).trans (Int.mod_modEq i n)
  exact h2.symm.dvd

lemma lab_isCycle {c z m : ℂ} {n : ℕ} (h : IsCycle c n z m) (i : ℤ) :
    IsCycle c n (lab c n z i) m :=
  isCycle_shift h _

variable {Ψ : ℂ → ℂ} {p q : ℕ} {ξ : ℂ}

/--
The cycle born at `c₀`, near `λ = 1`, labelled; `ψ₁` is `ψ_{H'}` near `1`, `λ = 1 + e^s`, `Re s <
Λ`. The point
`w i s` is a holomorphic function of `s`, and one turn around `λ = 1` shifts the labels by `ν' p`,
`ξ^ν' = e(1/q)`.
-/
structure Labelled (Ψ ψ₁ : ℂ → ℂ) (p q : ℕ) (ξ : ℂ) (α₀ : ℂ) (Λ : ℝ) (w : ℤ → ℂ → ℂ) :
    Prop where
  /--
  `α₀` is a point of the parabolic cycle of `f_{c₀}`, `c₀ = ψ₁(1) = Ψ(ξ)`, of period `p` and
  multiplier `ξ`
  -/
  base : ψ₁ 1 = Ψ ξ ∧ IsCycle (ψ₁ 1) p α₀ ξ
  per : ∀ i s, w (i + (p * q : ℕ)) s = w i s
  diff : ∀ i, ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ (w i) s
  dyn : ∀ i, ∀ s : ℂ, s.re < Λ → f (ψ₁ (1 + exp s)) (w i s) = w (i + 1) s
  mult :
    ∀ i, ∀ s : ℂ, s.re < Λ → HasDerivAt (f (ψ₁ (1 + exp s)))^[p * q] (1 + exp s) (w i s)
  cyc : ∀ i, ∀ s : ℂ, s.re < Λ → IsCycle (ψ₁ (1 + exp s)) (p * q) (w i s) (1 + exp s)
  ne : ∀ i j, ∀ s : ℂ, s.re < Λ → ¬((p * q : ℕ) : ℤ) ∣ j - i → w j s ≠ w i s
  /-- **the monodromy**: the cycle returns to itself, up to a cyclic shift of the labels -/
  turn :
    ∀ ν' : ℕ,
      ξ ^ ν' = exp (2 * π * I / q) →
        ∀ i, ∀ s : ℂ, s.re < Λ → w i (s + 2 * π * I) = w (i + (ν' * p : ℕ)) s
  /-- as `λ → 1` the cycle collapses onto the parabolic cycle, `q` points to one -/
  lim : ∀ i, Tendsto (w i) left (𝓝 (lab (ψ₁ 1) p α₀ i))

/-- the data near `λ = 1` that both `labelled_turn` and `exists_rootData` use -/
lemma germ_data (hP : LeauFatou) (hq : 2 ≤ q) (hξ : IsPrimitiveRoot ξ q) [NeZero (p * q)]
    (hΨ : AnalyticAt ℂ Ψ ξ) (hdΨ : deriv Ψ ξ ≠ 0) (hG : Good Ψ p ξ) {ψ' : ℂ → ℂ}
    (hA : Attached p q (Ψ ξ) ψ') {ψ₁ : ℂ → ℂ} (h₁ : AnalyticAt ℂ ψ₁ 1)
    (he : ∀ᶠ l in 𝓝[ball (0 : ℂ) 1] 1, ψ₁ l = ψ' l) :
    ∃ α ζ m g : ℂ → ℂ,
      NewCycle Ψ p q ξ α ζ m ∧
        AnalyticAt ℂ g 1 ∧
          g 1 = ξ ∧
            HasDerivAt g (-ξ / q ^ 2) 1 ∧
              (∀ᶠ l in 𝓝 1, m (g l) = l) ∧ ∀ᶠ l in 𝓝 1, ψ₁ l = Ψ (g l) :=
  by
  have hq0 : 0 < q := by omega
  obtain ⟨α, ζ, m, N⟩ := hP.newCycle hq hξ hΨ hG
  obtain ⟨g, hg, hg1, hdg, hgm, hmg⟩ := N.exists_inv hq0 hξ
  have hgerm := N.germ hP hq hξ hΨ hdΨ hg hg1 hgm hmg hA
  refine ⟨α, ζ, m, g, N, hg, hg1, hdg, hmg, ?_⟩
  have hχ : AnalyticAt ℂ (fun l => Ψ (g l)) 1 :=
    AnalyticAt.comp (g := Ψ) (f := g) (by rw [hg1]; exact hΨ) hg
  refine (h₁.frequently_eq_iff_eventually_eq hχ).1 ?_
  have h2 : ∀ᶠ l in 𝓝[ball (0 : ℂ) 1] 1, ψ₁ l = Ψ (g l) := by
    filter_upwards [he, nhdsWithin_le_nhds hgerm, self_mem_nhdsWithin] with l a1 a2 a3 using
      a1.trans (a2 a3)
  refine h2.frequently.filter_mono (nhdsWithin_mono _ ?_)
  rintro l hl rfl; simp at hl

/-- **The monodromy at the root of `H'`**, the part of Proposition A.9 that Lemma 4.1(c) and
Appendix A.8 of [Jas26b] use. The
cycle `W(λ)` of `H'`, continued along a small circle about `λ = 1`, returns to itself, and its
labels are shifted by
`ν' p`, where `ξ^ν' = e(1/q)`. (`|1 + e^s| < 1` gives the attracting cycle, by `attracting_cyc`.) -/
theorem labelled_turn (hP : LeauFatou) (hq : 2 ≤ q) (hξ : IsPrimitiveRoot ξ q) [NeZero (p * q)]
    (hΨ : AnalyticAt ℂ Ψ ξ) (hdΨ : deriv Ψ ξ ≠ 0) (hG : Good Ψ p ξ) {ψ' : ℂ → ℂ} (hA : Attached p
        q (Ψ ξ) ψ')
    {ψ₁ : ℂ → ℂ} (h₁ : AnalyticAt ℂ ψ₁ 1) (he : ∀ᶠ l in 𝓝[ball (0 : ℂ) 1] 1, ψ₁ l = ψ' l) :
    ∃ (α₀ : ℂ) (Λ : ℝ) (w : ℤ → ℂ → ℂ), Labelled Ψ ψ₁ p q ξ α₀ Λ w := by
  have hq0 : 0 < q := by omega
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hq0.ne'
  have hn : 0 < p * q := NeZero.pos _
  obtain ⟨α, ζ, m, g, N, hg, hg1, hdg, hmg, hψg⟩ := germ_data hP hq hξ hΨ hdΨ hG hA h₁ he
  have hα0 := N.α_cyc.self_of_nhds
  have hp : 0 < p := hα0.pos
  have h11 : ψ₁ 1 = Ψ ξ := by rw [hψg.self_of_nhds, hg1]
  have hl1 : Tendsto (fun x : ℂ => 1 + x) (𝓝 0) (𝓝 1) := by
    have := (by fun_prop : Continuous fun x : ℂ => 1 + x).tendsto 0; rwa [add_zero] at this
  have hgt : Tendsto g (𝓝 1) (𝓝 ξ) := by have := hg.continuousAt.tendsto; rwa [hg1] at this
  -- `g(1 + x) - ξ = x k(x)` and `R(x)^q = k(x)`
  obtain ⟨k, hk, hk0, hkE⟩ := div_pow (E := fun x => g (1 + x) - ξ) (q := 1) (c := -ξ / q ^ 2) (by
      refine AnalyticAt.fun_sub ?_ analyticAt_const
      exact AnalyticAt.comp (g := g) (f := fun x : ℂ => 1 + x) (by simpa using hg) (by fun_prop))
          (by
    have h2 : HasDerivAt g (-ξ / q ^ 2) (1 + 0) := by simpa using hdg
    have h3 := (h2.comp_const_add 1 0).tendsto_slope
    refine h3.congr fun x => ?_
    simp [slope_def_field, hg1])
  have hk0' : k 0 ≠ 0 := by rw [hk0]; exact div_ne_zero (neg_ne_zero.2 hξ0) (pow_ne_zero _ hqC)
  obtain ⟨R, hR, -, hRq⟩ := exists_root hk hk0' hq0
  set τ : ℂ → ℂ := fun s => exp (s / q) * R (exp s)
  have hτq : ∀ s, τ s ^ q = g (1 + exp s) - ξ := fun s => by
    simp only [τ]
    rw [mul_pow, hRq, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hqC, hkE _ (exp_ne_zero _),
        pow_one]
  -- what holds near `0` for `x = e^s`
  have hx : ∀ᶠ x in 𝓝 0, AnalyticAt ℂ R x ∧ AnalyticAt ℂ ψ₁ (1 + x) ∧ ψ₁ (1 + x) = Ψ (g (1 + x)) ∧
      (∀ t, t ^ q = g (1 + x) - ξ → AnalyticAt ℂ ζ t ∧ (∀ j : ℕ, ζ (ξ ^ j * t) = (f (Ψ (g (1 +
          x))))^[p * j] (ζ t))) ∧
      (x ≠ 0 → ∀ t, t ^ q = g (1 + x) - ξ → IsCycle (Ψ (g (1 + x))) (p * q) (ζ t) (1 + x)) := by
    filter_upwards [hR.eventually_analyticAt, hl1.eventually h₁.eventually_analyticAt,
        hl1.eventually hψg,
      (hgt.comp hl1).eventually (ev_root N.ζ_an.eventually_analyticAt q ξ), (hgt.comp
          hl1).eventually (N.step_pow hξ),
      (hgt.comp hl1).eventually (eventually_nhdsWithin_iff.1 N.cyc), hl1.eventually hmg]
          with x a1 a2 a3 a4 a5 a6 a7
    refine ⟨a1, a2, a3, fun t ht => ⟨a4 t ht, a5 t ht⟩, fun hx0 t ht => ?_⟩
    have hne : g (1 + x) ≠ ξ := fun h => hx0 (by rw [h, N.m_one] at a7; linear_combination -a7)
    have := a6 hne t ht
    simp only [Function.comp, a7] at this; exact this
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 hx
  have hball : ∀ s : ℂ, s.re < Real.log r → exp s ∈ ball (0 : ℂ) r := fun s hs => by
    rw [mem_ball_zero_iff, norm_exp]; exact (Real.lt_log_iff_exp_lt hr).1 hs
  have hcyc : ∀ s : ℂ, s.re < Real.log r → IsCycle (ψ₁ (1 + exp s)) (p * q) (ζ (τ s)) (1 + exp s)
      := fun s hs => by
    obtain ⟨-, -, a3, -, a5⟩ := hrs _ (hball s hs)
    rw [a3]; exact a5 (exp_ne_zero _) _ (hτq s)
  have hne : ∀ s : ℂ, s.re < Real.log r → IsCycle (ψ₁ (1 + exp s)) (p * q) (ζ (τ s)) (1 + exp s) →
      ∀ i, HasDerivAt (f (ψ₁ (1 + exp s)))^[p * q] (1 + exp s) (lab (ψ₁ (1 + exp s)) (p * q)
          (ζ (τ s)) i) := fun s hs h i => by
    have h2 := FinOrb.iter_deriv (ψ₁ (1 + exp s)) (lab (ψ₁ (1 + exp s)) (p * q) (ζ (τ s)) i) (p * q)
    rwa [← h2.deriv, (lab_isCycle h i).mult] at h2
  have hτ0 : Tendsto τ left (𝓝 0) := by
    have h2 : Tendsto (fun s : ℂ => exp (s / q)) left (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h3 : Tendsto (fun s : ℂ => s.re / q) left atBot := tendsto_comap.atBot_div_const (by
          positivity)
      refine (Real.tendsto_exp_atBot.comp h3).congr fun s => ?_
      rw [norm_exp, Function.comp, Complex.div_natCast_re]
    have h4 := h2.mul (hR.continuousAt.tendsto.comp exp_left)
    rwa [zero_mul] at h4
  refine ⟨α ξ, Real.log r, fun i s => lab (ψ₁ (1 + exp s)) (p * q) (ζ (τ s)) i, ⟨h11,
      by rw [h11]; exact hα0⟩,
    fun i s => lab_per _ _ _ i, fun i s hs => ?_, fun i s hs => lab_step hn (hcyc s hs).fix i,
    fun i s hs => hne s hs (hcyc s hs) i, fun i s hs => lab_isCycle (hcyc s hs) i,
    fun i j s hs hij h => hij (lab_inj (hcyc s hs) h), fun ν' hν' i s hs => ?_, fun i => ?_⟩
  · obtain ⟨a1, a2, -, a4, -⟩ := hrs _ (hball s hs)
    have b1 : DifferentiableAt ℂ (fun s => ψ₁ (1 + exp s)) s :=
      DifferentiableAt.comp (g := ψ₁) (f := fun s => 1 + exp s) s a2.differentiableAt (by fun_prop)
    have b2 : DifferentiableAt ℂ τ s :=
      DifferentiableAt.fun_mul (by fun_prop) (DifferentiableAt.comp (g := R) (f := exp)
          s a1.differentiableAt (by fun_prop))
    have b3 : DifferentiableAt ℂ (fun s => ζ (τ s)) s :=
      DifferentiableAt.comp (g := ζ) (f := τ) s (a4 _ (hτq s)).1.differentiableAt b2
    exact DifferentiableAt.comp (g := fun v : ℂ × ℂ => (f v.1)^[(i % (p * q : ℕ)).toNat] v.2)
      (f := fun s => (ψ₁ (1 + exp s), ζ (τ s))) s ((FinOrb.contDiff_iter _).differentiable (by
          simp) _) (b1.prodMk b3)
  · obtain ⟨-, -, a3, a4, -⟩ := hrs _ (hball s hs)
    have e1 : exp (s + 2 * π * I) = exp s := RootData.exp_turn s
    have e2 : τ (s + 2 * π * I) = ξ ^ ν' * τ s := by
      simp only [τ, e1]; rw [hν', add_div, Complex.exp_add]; ring
    simp only [e1, e2]
    rw [(a4 _ (hτq s)).2 ν', ← a3, lab_shift hn (hcyc s hs).fix, mul_comm p ν']
  · have b1 : Tendsto (fun s : ℂ => ψ₁ (1 + exp s)) left (𝓝 (ψ₁ 1)) :=
      h₁.continuousAt.tendsto.comp one_exp_left
    have b2 : Tendsto (fun s : ℂ => ζ (τ s)) left (𝓝 (α ξ)) := by
      have := N.ζ_an.continuousAt.tendsto.comp hτ0; rwa [N.ζ0] at this
    have b3 := ((FinOrb.contDiff_iter (i % (p * q : ℕ)).toNat).continuous.tendsto (ψ₁ 1,
        α ξ)).comp (b1.prodMk_nhds b2)
    have b4 : lab (ψ₁ 1) p (α ξ) i = (f (ψ₁ 1))^[(i % (p * q : ℕ)).toNat] (α ξ) := by
      have hfix : (f (ψ₁ 1))^[p] (α ξ) = α ξ := by rw [h11]; exact hα0.fix
      rw [lab, ← iter_mod hfix (i % (p * q : ℕ)).toNat]
      congr 1
      have hn' : (p : ℤ) * q ≠ 0 := by exact_mod_cast hn.ne'
      have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      zify
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'), Int.toNat_of_nonneg (Int.emod_nonneg _ hp')]
      exact (Int.emod_emod_of_dvd i (dvd_mul_right _ _)).symm
    rw [b4]; exact b3

end labels

/-! ## The structure `RootData` -/

open MLC.FinOrb MLC.Quad MLC.Near

section rootdata

lemma coef_zero (c α : ℂ) (n : ℕ) : coef c α n 0 = deriv (f c)^[n] α - 1 := by
  set P := Q c α n - Polynomial.X - Polynomial.C α
  have h1 : ∀ u, P.eval u = (f c)^[n] (α + u) - u - α := fun u => by simp [P, Q_eval]
  have h2 : HasDerivAt (fun u => P.eval u) (P.derivative.eval 0) 0 := P.hasDerivAt 0
  have h3 : HasDerivAt (fun u => P.eval u) (deriv (f c)^[n] α - 1) 0 := by
    rw [funext h1]
    have h4 : HasDerivAt (f c)^[n] (deriv (f c)^[n] α) (α + 0) := by
      rw [add_zero]; exact ((FinOrb.differentiable_f c).iterate n α).hasDerivAt
    exact ((h4.comp_const_add α 0).fun_sub (hasDerivAt_id' _)).sub_const α
  have h5 : P.derivative.eval 0 = P.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
  change P.coeff (0 + 1) = _
  rw [zero_add, ← h5]; exact h2.unique h3

/-- a polynomial that is `O(u^N)` at `0` has no terms of degree less than `N` -/
lemma coeff_of_isBigO {P : Polynomial ℂ} {N : ℕ}
    (h : (fun u => P.eval u) =O[𝓝 0] fun u => u ^ N) : ∀ m < N, P.coeff m = 0 :=
  by
  by_cases hP : P = 0
  · subst hP; simp
  obtain ⟨R, hR, hR0⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  set k := P.rootMultiplicity 0
  rw [Polynomial.C_0, sub_zero] at hR hR0
  have hR0' : R.eval 0 ≠ 0 := by
    rwa [← Polynomial.coeff_zero_eq_eval_zero, Ne, ← Polynomial.X_dvd_iff]
  have hk : N ≤ k := by
    by_contra hcon
    push Not at hcon
    have h1 : (fun u => R.eval u) =O[𝓝[≠] 0] fun u => u ^ (N - k) :=
      by
      have h2 :=
        (h.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).mul
          (Asymptotics.isBigO_refl (fun u : ℂ => (u ^ k)⁻¹) (𝓝[≠] 0))
      refine h2.congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : u ≠ 0 := hu
        rw [hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]; field_simp
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : u ≠ 0 := hu
        rw [pow_sub₀ _ hu' hcon.le]
    have h3 : Tendsto (fun u : ℂ => u ^ (N - k)) (𝓝[≠] 0) (𝓝 0) :=
      by
      have := (continuous_pow (M := ℂ) (N - k)).tendsto 0
      rw [zero_pow (by omega)] at this; exact this.mono_left nhdsWithin_le_nhds
    exact
      hR0'
        (tendsto_nhds_unique (R.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
          (h1.trans_tendsto h3))
  intro m hm
  have h4 : (Polynomial.X : Polynomial ℂ) ^ N ∣ P := (pow_dvd_pow _ hk).trans ⟨R, hR⟩
  exact Polynomial.X_pow_dvd_iff.1 h4 m hm

lemma coef_flat {c α β : ℂ} {n q : ℕ}
    (h :
      (fun u => (f c)^[n] (α + u) - α - u - β * u ^ (q + 1)) =O[𝓝 0] fun u => u ^ (q + 2)) :
    (∀ m < q, coef c α n m = 0) ∧ coef c α n q = β :=
  by
  set P := Q c α n - Polynomial.X - Polynomial.C α
  have h1 :=
    coeff_of_isBigO (P := P - Polynomial.C β * Polynomial.X ^ (q + 1)) (N := q + 2)
      (by
        refine h.congr_left fun u => ?_
        simp only [P, Polynomial.eval_sub, Q_eval, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_pow]
        ring)
  have h2 : ∀ m, coef c α n m = P.coeff (m + 1) := fun _ => rfl
  constructor
  · intro m hm
    have := h1 (m + 1) (by omega)
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right (by omega), mul_zero, sub_zero] at this
    rw [h2, this]
  · have := h1 (q + 1) (by omega)
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_left rfl, mul_one] at this
    rw [h2]; exact sub_eq_zero.1 this

variable {Ψ : ℂ → ℂ} {p q : ℕ} {ξ : ℂ}

/--
The structure `Near.RootData` of `MLC/RootCycle.lean`, the input of [Jas26b, Lemma 15.1], exists
for every attached
component. In particular its fields `dmult`, `flat`, `nonflat`, `only` (ACCEPTED there) and `set`
([Jas26b, Lemma 4.1(c)],
from Proposition A.9) are consequences of `LeauFatou`. -/
theorem rootData_of (hP : LeauFatou) (hq : 2 ≤ q) (hξ : IsPrimitiveRoot ξ q)
    [NeZero (p * q)] (hΨ : AnalyticAt ℂ Ψ ξ) (hdΨ : deriv Ψ ξ ≠ 0) (hG : Good Ψ p ξ)
    {ψ' : ℂ → ℂ} (hA : Attached p q (Ψ ξ) ψ') {ψ₁ : ℂ → ℂ} (h₁ : AnalyticAt ℂ ψ₁ 1)
    (he : ∀ᶠ l in 𝓝[ball (0 : ℂ) 1] 1, ψ₁ l = ψ' l) {α₀ : ℂ} {Λ : ℝ} {w : ℤ → ℂ → ℂ}
    (W : Labelled Ψ ψ₁ p q ξ α₀ Λ w) {ν' : ℕ} (hν' : ξ ^ ν' = exp (2 * π * I / q)) :
    ∃ D : RootData Λ, D.k = q ∧ D.nm = p ∧ D.c = ψ₁ ∧ D.ξ = ξ ∧ D.w = w ∧ D.ν' = ν' :=
  by
  have hq0 : 0 < q := by omega
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hξ1 := hξ.pow_eq_one
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hq0.ne'
  have hn : 0 < p * q := NeZero.pos _
  obtain ⟨α, ζ, m, g, N, hg, hg1, hdg, hmg, hψg⟩ := germ_data hP hq hξ hΨ hdΨ hG hA h₁ he
  have hgt : Tendsto g (𝓝 1) (𝓝 ξ) := by have := hg.continuousAt.tendsto; rwa [hg1] at this
  have hcyc : ∀ᶠ l in 𝓝 1, IsCycle (ψ₁ l) p (α (g l)) (g l) := by
    filter_upwards [hgt.eventually N.α_cyc, hψg] with l a1 a2; rw [a2]; exact a1
  have h0 : IsCycle (ψ₁ 1) p (α ξ) ξ := by have := hcyc.self_of_nhds; rwa [hg1] at this
  have hp : 0 < p := h0.pos
  have hqp : q * p = p * q :=
    mul_comm _
      _
        -- the points of the parabolic cycle
  set A : ℤ → ℂ → ℂ := fun i l => lab (ψ₁ l) p (α (g l)) i
  have hA1 : ∀ i, IsCycle (ψ₁ 1) p (A i 1) ξ := fun i => by
    simp only [A, hg1]
    exact lab_isCycle h0 i
  have hAd : ∀ i, HasDerivAt (f (ψ₁ 1))^[p] ξ (A i 1) := fun i =>
    (hA1 i).hasDerivAt hξ0 ((hA1 i).mem 0)
  have hAn :
    ∀ i, (f (ψ₁ 1))^[p * q] (A i 1) = A i 1 ∧ HasDerivAt (f (ψ₁ 1))^[p * q] 1 (A i 1) :=
    fun i => by
    have h2 := HasDerivAt.iterate (A i 1) (hAd i) (hA1 i).fix q
    rw [hξ1] at h2
    rw [Function.iterate_mul]
    exact ⟨Function.iterate_fixed (hA1 i).fix q, h2⟩
  have hflat :
    ∀ i,
      ∃ β : ℂ,
        β ≠ 0 ∧
          (∀ m < q, coef (ψ₁ 1) (A i 1) (q * p) m = 0) ∧
            coef (ψ₁ 1) (A i 1) (q * p) q = β :=
    fun i => by
    obtain ⟨β, hβ, h2⟩ := hP.nondeg hp hq0 (hA1 i).per hξ (hAd i)
    rw [hqp]
    exact ⟨β, hβ, coef_flat h2⟩
  refine
    ⟨{  k := q, nm := p, ν' := ν', c := ψ₁, α := A, ξ := ξ, w := w
        two_le := hq, nm_pos := hp, prim := hξ, hν := hν', c_an := h₁
        α_an := fun i => ?_
        α_per := fun i => funext fun l => lab_per _ _ _ i
        α_dyn := fun i => ?_
        α_inj := fun i j hij => ?_
        α_mult := fun i => ?_
        dmult := fun i => ?_
        flat := fun i m hm => ?_
        nonflat := fun i => ?_
        only := fun z h1 h2 => ?_
        w_per := fun i => funext fun s => by rw [hqp]; exact W.per i s
        w_diff := W.diff
        dyn := W.dyn
        mult := fun i s hs => by rw [hqp]; exact W.mult i s hs
        ne := fun i j s hs hij => W.ne i j s hs (by rwa [hqp] at hij)
        set := fun i s hs => ⟨_, W.turn ν' hν' i s hs⟩ }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have a1 : AnalyticAt ℂ (fun l => α (g l)) 1 :=
      AnalyticAt.comp (g := α) (f := g) (by rw [hg1]; exact N.α_an) hg
    exact
      AnalyticAt.comp (g := fun v : ℂ × ℂ => (f v.1)^[(i % p).toNat] v.2) (f := fun l =>
        (ψ₁ l, α (g l))) (FinOrb.contDiff_iter _).contDiffAt.analyticAt
        (AnalyticAt.prod h₁ a1)
  · filter_upwards [hcyc] with l hl using lab_step hp hl.fix i
  · simp only [A, hg1] at hij; exact lab_inj h0 hij
  · rw [coef_zero, (hAd i).deriv]; ring
  · have h2 : (fun μ => coef (ψ₁ μ) (A i μ) (q * p) 0) =ᶠ[𝓝 1] fun l => g l ^ q - 1 :=
      by
      filter_upwards [hcyc, hgt.eventually_ne hξ0] with l a1 a2
      have a3 := lab_isCycle a1 i
      have a4 := HasDerivAt.iterate (A i l) (a3.hasDerivAt a2 (a3.mem 0)) a3.fix q
      rw [← Function.iterate_mul, ← hqp] at a4
      rw [coef_zero, a4.deriv]
    rw [h2.deriv_eq]
    have h3 := (hdg.fun_pow q).sub_const 1
    rw [h3.deriv, hg1]
    have h4 : ξ ^ (q - 1) * ξ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hq0, hξ1]
    field_simp; linear_combination -h4
  · obtain ⟨β, -, h2, -⟩ := hflat i; exact h2 m hm
  · obtain ⟨β, hβ, -, h2⟩ := hflat i; rw [h2]; exact hβ
  · rw [hqp] at h1 h2
    obtain ⟨D, hD⟩ := hP.unique hn (hAn 0).1 (hAn 0).2 h1 h2
    refine ⟨D, ?_⟩
    rw [hD]
    have h3 :=
      lab_iter hp (by rw [hg1]; exact h0.fix : (f (ψ₁ 1))^[p] (α (g 1)) = α (g 1)) 0 D
    rw [zero_add] at h3; exact h3

end rootdata

/-! ## Lemma 4.1(c) -/

open MLC.FinOrb MLC.Quad MLC.Near

section global

variable {ψ : ℂ → ℂ} {n : ℕ} {μ₀ : ℂ}

lemma an_iter {w : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ μ₀) (hw : AnalyticAt ℂ w μ₀) (i : ℕ) :
    AnalyticAt ℂ (fun μ => (f (ψ μ))^[i] (w μ)) μ₀ :=
  AnalyticAt.comp (g := fun v : ℂ × ℂ => (f v.1)^[i] v.2) (f := fun μ => (ψ μ, w μ))
    (FinOrb.contDiff_iter _).contDiffAt.analyticAt (AnalyticAt.prod hψ hw)

/--
a holomorphic fixed point of `f^n` that is often on a cycle of period `n` and multiplier `μ` is
always, except perhaps
at `μ₀` -/
lemma ev_cycle {w : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ μ₀) (hw : AnalyticAt ℂ w μ₀)
    (hfix : ∀ᶠ μ in 𝓝 μ₀, (f (ψ μ))^[n] (w μ) = w μ)
    (h : ∃ᶠ μ in 𝓝[≠] μ₀, IsCycle (ψ μ) n (w μ) μ) :
    ∀ᶠ μ in 𝓝[≠] μ₀, IsCycle (ψ μ) n (w μ) μ :=
  by
  have hn : 0 < n := h.exists.choose_spec.pos
  have hg : AnalyticAt ℂ (fun μ => ∏ j ∈ Finset.range n, 2 * (f (ψ μ))^[j] (w μ)) μ₀ :=
    Finset.analyticAt_fun_prod _ fun j _ => analyticAt_const.mul (an_iter hψ hw j)
  have h1 : ∀ᶠ μ in 𝓝 μ₀, ∏ j ∈ Finset.range n, 2 * (f (ψ μ))^[j] (w μ) = μ :=
    (hg.frequently_eq_iff_eventually_eq analyticAt_id).1
      (h.mono fun μ hc => by rw [← (FinOrb.iter_deriv _ _ n).deriv]; exact hc.mult)
  have h2 : ∀ᶠ μ in 𝓝[≠] μ₀, ∀ i ∈ Finset.Ioo 0 n, (f (ψ μ))^[i] (w μ) ≠ w μ :=
    by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Finset.mem_Ioo] at hi
    rcases (an_iter hψ hw i).eventually_eq_or_eventually_ne hw with h3 | h3
    · obtain ⟨μ, hc, h4⟩ := (h.and_eventually (nhdsWithin_le_nhds h3)).exists
      have := (show Function.IsPeriodicPt (f (ψ μ)) i (w μ) from h4).minimalPeriod_le hi.1
      rw [hc.per] at this; omega
    · exact h3
  filter_upwards [nhdsWithin_le_nhds h1, h2, nhdsWithin_le_nhds hfix] with μ a1 a2 a3
  refine ⟨hn, ?_, by rw [(FinOrb.iter_deriv _ _ n).deriv]; exact a1⟩
  have h5 : Function.IsPeriodicPt (f (ψ μ)) n (w μ) := a3
  by_contra hcon
  exact
    a2 _
      (Finset.mem_Ioo.2
        ⟨h5.minimalPeriod_pos hn, lt_of_le_of_ne (h5.minimalPeriod_le hn) hcon⟩)
      Function.iterate_minimalPeriod

/-- if `w'(μ)` is often on the cycle of `w(μ)`, it is `f^i(w(μ))` for a fixed `i` -/
lemma ev_mem {w w' : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ μ₀) (hw : AnalyticAt ℂ w μ₀)
    (hw' : AnalyticAt ℂ w' μ₀) (h : ∃ᶠ μ in 𝓝[≠] μ₀, w' μ ∈ cyc (ψ μ) n (w μ)) :
    ∃ i, ∀ᶠ μ in 𝓝 μ₀, w' μ = (f (ψ μ))^[i] (w μ) :=
  by
  have h1 : ∃ᶠ μ in 𝓝[≠] μ₀, ∃ i ∈ Finset.range n, (f (ψ μ))^[i] (w μ) = w' μ :=
    h.mono fun μ h => by simpa [cyc] using h
  by_contra hcon
  rw [not_exists] at hcon
  refine h1 ?_
  have h2 : ∀ᶠ μ in 𝓝[≠] μ₀, ∀ i ∈ Finset.range n, (f (ψ μ))^[i] (w μ) ≠ w' μ :=
    by
    rw [Filter.eventually_all_finset]
    intro i _
    rcases (an_iter hψ hw i).eventually_eq_or_eventually_ne hw' with h3 | h3
    · exact (hcon i (h3.mono fun _ h => h.symm)).elim
    · exact h3
  filter_upwards [h2] with μ h3; push Not; exact h3

/-- all points of period `n` and multiplier `μ` are on one cycle -/
def One (ψ : ℂ → ℂ) (n : ℕ) (μ : ℂ) : Prop :=
  ∀ z z', IsCycle (ψ μ) n z μ → IsCycle (ψ μ) n z' μ → z' ∈ cyc (ψ μ) n z

/-- uniqueness of the cycle propagates -/
lemma one_of_frequently (hψ : AnalyticAt ℂ ψ μ₀) (h1 : μ₀ ≠ 1) (hG : Good ψ n μ₀)
    (h : ∃ᶠ μ in 𝓝[≠] μ₀, One ψ n μ) : ∀ᶠ μ in 𝓝[≠] μ₀, One ψ n μ :=
  by
  obtain ⟨w, hw, hc⟩ := hG
  suffices h2 : ∀ᶠ μ in 𝓝[≠] μ₀, ∀ z, IsCycle (ψ μ) n z μ → z ∈ cyc (ψ μ) n (w μ)
    by
    filter_upwards [h2, nhdsWithin_le_nhds hc] with μ a1 a2 z z' hz hz'
    rw [cyc_eq_of_mem a2 (a1 z hz)]; exact a1 z' hz'
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ν, hν, hb⟩ := exists_seq_forall_of_frequently hcon
  push Not at hb
  choose ζ hζ hζ' using hb
  have hν' : Tendsto ν atTop (𝓝 μ₀) := hν.mono_right nhdsWithin_le_nhds
  have hψν : Tendsto (fun k => ψ (ν k)) atTop (𝓝 (ψ μ₀)) := hψ.continuousAt.tendsto.comp hν'
  obtain ⟨B, hB⟩ := (isBounded_range_of_tendsto _ hψν).exists_norm_le
  obtain ⟨z, -, φ, hφ, hz⟩ :=
    tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + B)) (x := ζ)
      (fun k => by
        rw [mem_closedBall_zero_iff]
        have := (hζ k).norm_le; have := hB _ ⟨k, rfl⟩
        linarith)
  have hp : Tendsto (fun k => (ψ (ν (φ k)), ζ (φ k))) atTop (𝓝 (ψ μ₀, z)) :=
    (hψν.comp hφ.tendsto_atTop).prodMk_nhds hz
  have hit :
    ∀ j, Tendsto (fun k => (f (ψ (ν (φ k))))^[j] (ζ (φ k))) atTop (𝓝 ((f (ψ μ₀))^[j] z)) :=
    fun j => ((FinOrb.contDiff_iter j).continuous.tendsto (ψ μ₀, z)).comp hp
  have hfix : (f (ψ μ₀))^[n] z = z :=
    tendsto_nhds_unique (hit n) (hz.congr fun k => ((hζ (φ k)).fix).symm)
  have hd : HasDerivAt (f (ψ μ₀))^[n] μ₀ z :=
    by
    have h2 :
      Tendsto (fun k => ∏ j ∈ Finset.range n, 2 * (f (ψ (ν (φ k))))^[j] (ζ (φ k))) atTop
        (𝓝 (∏ j ∈ Finset.range n, 2 * (f (ψ μ₀))^[j] z)) :=
      tendsto_finsetProd _ fun j _ => (hit j).const_mul 2
    have h3 : Tendsto (fun k => ν (φ k)) atTop (𝓝 μ₀) := hν'.comp hφ.tendsto_atTop
    have h5 := FinOrb.iter_deriv (ψ μ₀) z n
    rwa [tendsto_nhds_unique
        (h2.congr fun k => by rw [← (FinOrb.iter_deriv _ _ n).deriv]; exact (hζ (φ k)).mult)
        h3] at
      h5
  obtain ⟨γ, hγ, -, hγf, hγu⟩ := exists_cont hfix hd h1
  have hw' : AnalyticAt ℂ (fun μ => γ (ψ μ)) μ₀ := AnalyticAt.comp (g := γ) (f := ψ) hγ hψ
  have e1 : ∀ᶠ k in atTop, ζ (φ k) = γ (ψ (ν (φ k))) := by
    filter_upwards [hp.eventually hγu] with k hk; exact hk (hζ (φ k)).fix
  have hνφ : Tendsto (fun k => ν (φ k)) atTop (𝓝[≠] μ₀) := hν.comp hφ.tendsto_atTop
  have h3 :=
    ev_cycle hψ hw' (hψ.continuousAt.eventually hγf)
      (hνφ.frequently
        (Eventually.frequently (e1.mono fun k hk => by rw [← hk]; exact hζ (φ k))))
  obtain ⟨i, hi⟩ :=
    ev_mem (n := n) hψ hw hw'
      ((h.and_eventually (h3.and (nhdsWithin_le_nhds hc))).mono fun μ hμ =>
        hμ.1 _ _ hμ.2.2 hμ.2.1)
  obtain ⟨k, k1, k2, k3⟩ :=
    (e1.and
        ((hνφ.eventually (nhdsWithin_le_nhds hi)).and
          (hνφ.eventually (nhdsWithin_le_nhds hc)))).exists
  exact hζ' (φ k) (by rw [k1, k2]; exact k3.mem i)

/--
**The cycle `W(μ)` of Lemma 4.1(c)**, as a set: the points that continue holomorphically near `μ`
on cycles of exact
period `n` and multiplier `μ`. -/
def W (ψ : ℂ → ℂ) (n : ℕ) (μ : ℂ) : Set ℂ :=
  {z | ∃ w : ℂ → ℂ, AnalyticAt ℂ w μ ∧ w μ = z ∧ ∀ᶠ ν in 𝓝 μ, IsCycle (ψ ν) n (w ν) ν}

variable {κ : ℝ}

lemma one_punctured (h : Comp κ ψ n) (hκ : 0 < κ) {μ : ℂ} (hμ : ‖μ‖ < 1 + κ) (h1 : μ ≠ 1) :
    ∀ᶠ ν in 𝓝[≠] μ, One ψ n ν :=
  by
  have hopen : IsOpen {μ | ∀ᶠ ν in 𝓝[≠] μ, One ψ n ν} :=
    by
    rw [isOpen_iff_mem_nhds]
    intro μ (h2 : ∀ᶠ ν in 𝓝[≠] μ, One ψ n ν)
    have h3 : ∀ᶠ y in 𝓝 μ, y ≠ μ → One ψ n y := eventually_nhdsWithin_iff.1 h2
    filter_upwards [h3.eventually_nhds] with ν h4
    rcases eq_or_ne ν μ with rfl | hne
    · exact h2
    · filter_upwards [nhdsWithin_le_nhds h4,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with x a1 a2 using a1 a2
  have hconn : IsPreconnected (ball (0 : ℂ) (1 + κ) \ (({ 1 } : Finset ℂ) : Set ℂ)) :=
    (isConnected_ball_diff { 1 } (by linarith)).isPreconnected
  have h0 : ∀ᶠ ν in 𝓝[≠] (0 : ℂ), One ψ n ν :=
    by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with μ hμ z z' hz
      hz'
    have hμ' : ‖μ‖ < 1 := by simpa using hμ
    rw [(attracting_cyc hz hz' hμ' hμ').1]; exact hz'.mem 0
  refine
    hconn.subset_of_closure_inter_subset hopen ⟨0, ⟨by simp; linarith, by simp⟩, h0⟩ ?_
      (show μ ∈ _ from ⟨by simpa using hμ, by simpa using h1⟩)
  rintro μ ⟨hcl, hμ, hμ1⟩
  have hμ' : ‖μ‖ < 1 + κ := by simpa using hμ
  have hμ1' : μ ≠ 1 := by simpa using hμ1
  refine one_of_frequently (h.analytic hμ') hμ1' (h.continues hκ hμ' hμ1') ?_
  have h2 : ∃ᶠ ν in 𝓝 μ, ∀ᶠ x in 𝓝[≠] ν, One ψ n x := mem_closure_iff_frequently.1 hcl
  intro h3
  have h4 : ∀ᶠ y in 𝓝 μ, y ≠ μ → ¬One ψ n y := eventually_nhdsWithin_iff.1 h3
  obtain ⟨ν, h5, h6⟩ := (h2.and_eventually h4.eventually_nhds).exists
  rcases eq_or_ne ν μ with rfl | hne
  · obtain ⟨x, a1, a2⟩ := (h5.and h3).exists; exact a2 a1
  · have h7 : ∀ᶠ x in 𝓝[≠] ν, x ≠ μ → ¬One ψ n x := nhdsWithin_le_nhds h6
    have h8 : ∀ᶠ x in 𝓝[≠] ν, x ≠ μ := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)
    obtain ⟨x, a1, a2, a3⟩ := (h5.and (h7.and h8)).exists
    exact a2 a3 a1

/-- the germs of the cycle at `μ` are the cycle of one of them -/
lemma W_eq (hψ : AnalyticAt ℂ ψ μ₀) (h1 : ∀ᶠ ν in 𝓝[≠] μ₀, One ψ n ν) {w : ℂ → ℂ}
    (hw : AnalyticAt ℂ w μ₀) (hc : ∀ᶠ ν in 𝓝 μ₀, IsCycle (ψ ν) n (w ν) ν) :
    W ψ n μ₀ = cyc (ψ μ₀) n (w μ₀) := by
  ext z
  constructor
  · rintro ⟨w', hw', rfl, hc'⟩
    obtain ⟨i, hi⟩ :=
      ev_mem (n := n) hψ hw hw'
        (Eventually.frequently
          (by
            filter_upwards [h1, nhdsWithin_le_nhds hc, nhdsWithin_le_nhds hc'] with ν a1 a2
              a3 using a1 _ _ a2 a3))
    rw [hi.self_of_nhds]; exact hc.self_of_nhds.mem i
  · intro hz
    obtain ⟨i, rfl⟩ := IsCycle.exists_of_mem hz
    exact ⟨_, an_iter hψ hw i, rfl, hc.mono fun ν h => isCycle_shift h i⟩

/-- **Lemma 4.1(c)** of [Jas26b], complete: on the whole of `D(0, 1+κ) \ {1}` the attracting cycle
of `H` continues to a cycle
`W(μ)` of exact period `n` and multiplier `μ`, which is a function of `μ` *as a set*, so that a
loop around `μ = 1` returns it
to itself, and it is locally given by holomorphic points. The proof does not use Proposition A.9:
the loop can be taken
through `𝔻`, where there is only one attracting cycle. -/
theorem lemma_4_1_c (h : Comp κ ψ n) (hκ : 0 < κ) :
    (∀ μ : ℂ, ‖μ‖ < 1 + κ → μ ≠ 1 → ∃ w : ℂ → ℂ, AnalyticAt ℂ w μ ∧
      ∀ᶠ ν in 𝓝 μ, IsCycle (ψ ν) n (w ν) ν ∧ W ψ n ν = cyc (ψ ν) n (w ν)) ∧
    ∀ μ : ℂ, ‖μ‖ < 1 → ∀ z, IsCycle (ψ μ) n z μ → W ψ n μ = cyc (ψ μ) n z := by
  have h1 : ∀ μ : ℂ, ‖μ‖ < 1 + κ → μ ≠ 1 → ∃ w : ℂ → ℂ, AnalyticAt ℂ w μ ∧
      ∀ᶠ ν in 𝓝 μ, IsCycle (ψ ν) n (w ν) ν ∧ W ψ n ν = cyc (ψ ν) n (w ν) := fun μ hμ hμ1 => by
    obtain ⟨w, hw, hc⟩ := h.continues hκ hμ hμ1
    refine ⟨w, hw, ?_⟩
    filter_upwards [hc.eventually_nhds, hw.eventually_analyticAt, isOpen_ne.mem_nhds hμ1,
      isOpen_ball.mem_nhds (show μ ∈ ball (0 : ℂ) (1 + κ) by simpa using hμ)] with ν a1 a2 a3 a4
    have a4' : ‖ν‖ < 1 + κ := by simpa using a4
    exact ⟨a1.self_of_nhds, W_eq (h.analytic a4') (one_punctured h hκ a4' a3) a2 a1⟩
  refine ⟨h1, fun μ hμ z hz => ?_⟩
  obtain ⟨w, -, hw⟩ := h1 μ (by linarith) (by rintro rfl; simp at hμ)
  rw [hw.self_of_nhds.2, (attracting_cyc hw.self_of_nhds.1 hz hμ hμ).1]

/--
Near `μ = 1` the cycle `W` is the labelled cycle of `labelled_turn`: all points of the labelled
cycle are on `W(1 + e^s)`.
-/
theorem labelled_eq_W {Ψ : ℂ → ℂ} {p q : ℕ} {ξ α₀ : ℂ} {Λ : ℝ} {w : ℤ → ℂ → ℂ}
    (L : Labelled Ψ ψ p q ξ α₀ Λ w) (h : Comp κ ψ (p * q)) (hκ : 0 < κ) {s : ℂ}
    (hs : s.re < Λ) (hs' : ‖1 + exp s‖ < 1 + κ) :
    W ψ (p * q) (1 + exp s) = range fun i => w i s :=
  by
  have hs1 : 1 + exp s ≠ 1 := by simp
  obtain ⟨v, hv, hvc⟩ := (lemma_4_1_c h hκ).1 _ hs' hs1
  have hT : AnalyticAt ℂ (fun s => 1 + exp s) s := by fun_prop
  have hopen : ∀ᶠ t in 𝓝 s, t.re < Λ :=
    (isOpen_lt continuous_re continuous_const).mem_nhds hs
  have hne : Tendsto (fun t => 1 + exp t) (𝓝[≠] s) (𝓝[≠] (1 + exp s)) :=
    by
    have hd : HasDerivAt (fun t => 1 + exp t) (exp s) s :=
      (Complex.hasDerivAt_exp s).const_add 1
    exact hd.tendsto_nhdsNE (exp_ne_zero s)
  have hmem : w 0 s ∈ cyc (ψ (1 + exp s)) (p * q) (v (1 + exp s)) :=
    by
    have hw0 : AnalyticAt ℂ (w 0) s :=
      by
      have : DifferentiableOn ℂ (w 0) {t | t.re < Λ} := fun t ht =>
        (L.diff 0 t ht).differentiableWithinAt
      exact this.analyticAt hopen
    have hvs : AnalyticAt ℂ (fun t => v (1 + exp t)) s :=
      AnalyticAt.comp (g := v) (f := fun t => 1 + exp t) hv hT
    have hψs : AnalyticAt ℂ (fun t => ψ (1 + exp t)) s :=
      AnalyticAt.comp (g := ψ) (f := fun t => 1 + exp t) (h.analytic hs') hT
    obtain ⟨i, hi⟩ :=
      ev_mem (ψ := fun t => ψ (1 + exp t)) (n := p * q) hψs hvs hw0
        (Eventually.frequently
          (by
            filter_upwards [hne.eventually (one_punctured h hκ hs' hs1),
              nhdsWithin_le_nhds hopen,
              nhdsWithin_le_nhds (hT.continuousAt.eventually hvc)] with t a1 a2 a3 using
              a1 _ _ a3.1 (L.cyc 0 t a2)))
    rw [hi.self_of_nhds]; exact hvc.self_of_nhds.1.mem i
  have hw := L.cyc 0 s hs
  have hit : ∀ j : ℕ, (f (ψ (1 + exp s)))^[j] (w 0 s) = w j s := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, L.dyn _ _ hs]; push_cast; rfl
  have hper : ∀ (i : ℤ) (k : ℕ), w (i + k * (p * q : ℕ)) s = w i s := fun i k => by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← L.per (i + k * (p * q : ℕ))]; congr 1; push_cast; ring
  rw [hvc.self_of_nhds.2, ← cyc_eq_of_mem hvc.self_of_nhds.1 hmem]
  ext z
  constructor
  · intro hz
    obtain ⟨j, rfl⟩ := IsCycle.exists_of_mem hz
    exact ⟨j, (hit j).symm⟩
  · rintro ⟨i, rfl⟩
    have hn : (1 : ℤ) ≤ (p * q : ℕ) := by exact_mod_cast hw.pos
    have h2 : 0 ≤ i + i.natAbs * (p * q : ℕ) :=
      by
      have : -(i.natAbs : ℤ) ≤ i := by omega
      nlinarith [Int.natCast_nonneg i.natAbs]
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h2
    change w i s ∈ _
    rw [← hper i i.natAbs, hj, ← hit j]; exact hw.mem j

/-- `Comp` gives the chart of `Attached` -/
lemma attached_of_comp {Ψ : ℂ → ℂ} {p q : ℕ} {ξ : ℂ} [NeZero (p * q)] (h : Comp κ ψ (p * q))
    (hκ : 0 < κ) (hi : InjOn ψ (ball 0 1)) (h1 : ψ 1 = Ψ ξ) : Attached p q (Ψ ξ) ψ :=
  by
  refine
    ⟨⟨h.chart.diff.mono (ball_subset_ball (by linarith)), hi, fun l hl => ?_⟩,
      Tendsto.mapClusterPt ?_⟩
  · obtain ⟨z, hz⟩ := h.att l (by simpa using hl)
    obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle hz
    exact ⟨B, hB⟩
  · have h2 := (h.analytic (μ := 1) (by simp; linarith)).continuousAt.tendsto
    rw [h1] at h2; exact h2.mono_left nhdsWithin_le_nhds

/--
**Lemma 4.1(c) with its labels at `μ = 1`** (used in Appendix A.8 and Section 15 of [Jas26b]). `ψ
= ψ_{H'}` is the chart of
the satellite component of period `pq` attached to `H` at `ψ(1) = Ψ(ξ)`, `Ψ = ψ_H`. Then `W(1 +
e^s)`, `Re s < Λ`, is labelled
by points `w i s` holomorphic in `s`, and `w i (s + 2πi) = w (i + ν'p) s`, `ξ^ν' = e(1/q)`.
-/
theorem lemma_4_1_c_labelled (hP : LeauFatou) {Ψ : ℂ → ℂ} {p q : ℕ} {ξ : ℂ} [NeZero (p * q)]
    (hq : 2 ≤ q) (hξ : IsPrimitiveRoot ξ q) (hΨ : AnalyticAt ℂ Ψ ξ) (hdΨ : deriv Ψ ξ ≠ 0)
    (hG : Good Ψ p ξ) (h : Comp κ ψ (p * q)) (hκ : 0 < κ) (hi : InjOn ψ (ball 0 1))
    (h1 : ψ 1 = Ψ ξ) :
    ∃ (α₀ : ℂ) (Λ : ℝ) (w : ℤ → ℂ → ℂ),
      Labelled Ψ ψ p q ξ α₀ Λ w ∧
        ∀ s : ℂ,
          s.re < Λ → ‖1 + exp s‖ < 1 + κ → W ψ (p * q) (1 + exp s) = range fun i => w i s :=
  by
  obtain ⟨α₀, Λ, w, L⟩ :=
    labelled_turn hP hq hξ hΨ hdΨ hG (attached_of_comp h hκ hi h1)
      (h.analytic (by simp; linarith)) (Eventually.of_forall fun _ => rfl)
  exact ⟨α₀, Λ, w, L, fun s hs hs' => labelled_eq_W L h hκ hs hs'⟩

end global

end MLC.SatRoot
