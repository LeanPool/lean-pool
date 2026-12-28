/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PullA
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-! # Continuity of the straightening, I: parameters and fixed points

Paper proof: `notes-review/TunCont-proof.md`, sections 3 and 5.
* `hull`: a connected unbounded set that does not meet the frontier of a compact set does not meet
  the set;
* `mis`: a parameter whose critical orbit ends at a repelling fixed point is not in the interior
  of `M`; `quart`: neither is `1/4`;
* `rep_top`: a topological conjugacy takes repelling fixed points to repelling fixed points;
* `fixed`: for `y ≠ 1/4` the polynomial `f_y` has a repelling fixed point. -/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnE

/--
a connected unbounded set that does not meet the frontier of a compact set does not meet the set
-/
lemma hull {K Z : Set ℂ} (hK : IsCompact K) (hZ : IsPreconnected Z)
    (hu : ¬Bornology.IsBounded Z) (h : Disjoint Z (frontier K)) : Disjoint Z K :=
  by
  rw [disjoint_left]
  intro z hz hzK
  have hs : Z ⊆ interior K ∪ Kᶜ := fun w hw =>
    by
    by_cases hwK : w ∈ K
    · exact .inl (by_contra fun hi => disjoint_left.1 h hw ⟨subset_closure hwK, hi⟩)
    · exact .inr hwK
  have h1 :=
    hZ.subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hs
      ⟨z, hz, (hs hz).resolve_right fun h => h hzK⟩
  exact hu (hK.isBounded.subset (h1.trans interior_subset))

/-- `1/4` is not in the interior of `M` -/
theorem quart : (1 / 4 : ℂ) ∉ interior M := fun h =>
  by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 isOpen_interior _ h
  set e : ℝ := ε / 2 with he
  have he0 : 0 < e := by positivity
  have h2 : ((1 / 4 + e : ℝ) : ℂ) ∈ M := interior_subset (h1 (by
    rw [mem_ball_iff_norm]; push_cast;
          rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg he0.le]; linarith))
  have h3 : ∀ n : ℕ, ∃ x : ℝ, n * e ≤ x ∧ (f ((1 / 4 + e : ℝ) : ℂ))^[n] 0 = x := fun n => by
    induction n with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, hx'⟩ := ih
      refine ⟨x ^ 2 + (1 / 4 + e), by push_cast; nlinarith [sq_nonneg (x - 1 / 2)], ?_⟩
      rw [Function.iterate_succ_apply', hx', f]; push_cast; ring
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / e)
  obtain ⟨x, hx, hx'⟩ := h3 n
  have h4 := mem_M_iff.1 h2 n
  rw [hx', norm_real] at h4
  rw [div_lt_iff₀ he0] at hn
  linarith [le_abs_self x, Real.norm_eq_abs x]

/-- for `y ≠ 1/4` there is a repelling fixed point -/
lemma fixed (y : ℂ) (h : y ≠ 1 / 4) : ∃ b, f y b = b ∧ 1 < ‖2 * b‖ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * y) two_pos
  have hs0 : s ≠ 0 := fun h0 => h (by rw [h0] at hs; linear_combination hs / 4)
  by_contra! hc
  have a1 := hc ((1 + s) / 2) (by simp only [f]; linear_combination hs / 4)
  have a2 := hc ((1 - s) / 2) (by simp only [f]; linear_combination hs / 4)
  rw [mul_div_cancel₀ _ two_ne_zero] at a1 a2
  have e := parallelogram_law_with_norm ℝ (1 : ℂ) s
  rw [norm_one] at e
  have := norm_pos_iff.2 hs0
  nlinarith [norm_nonneg (1 + s), norm_nonneg (1 - s)]

/-- a fixed point of modulus at least `1/2` -/
lemma fixed_half (y : ℂ) : ∃ b, f y b = b ∧ 1 / 2 ≤ ‖b‖ := by
  by_cases h : y = 1 / 4
  · exact ⟨1 / 2, by rw [h, f]; norm_num, by norm_num⟩
  · obtain ⟨b, h1, h2⟩ := fixed y h
    refine ⟨b, h1, ?_⟩
    rw [norm_mul, Complex.norm_ofNat] at h2; linarith

/-- the polynomials `c ↦ f_c^j (0)` -/
lemma orb_diff (j : ℕ) : Differentiable ℂ fun c : ℂ => (f c)^[j] 0 := by
  induction j with
  | zero => simp
  | succ n
    ih =>
    have : (fun c : ℂ => (f c)^[n + 1] 0) = fun c => ((f c)^[n] 0) ^ 2 + c := by
      funext c; rw [Function.iterate_succ_apply']; rfl
    rw [this]; exact (ih.pow 2).add differentiable_id

/-- the orbit of `0` under `f_1` is strictly increasing -/
lemma orb_one (j : ℕ) : (f 1)^[j + 1] (0 : ℂ) ≠ (f 1)^[j] 0 := by
  have h : ∀ n : ℕ, ∃ x : ℝ, 0 ≤ x ∧ (f 1)^[n] (0 : ℂ) = x := fun n => by
    induction n with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, e⟩ := ih
      exact ⟨x ^ 2 + 1, by positivity, by rw [Function.iterate_succ_apply', e, f]; push_cast; ring⟩
  obtain ⟨x, hx, e⟩ := h j
  rw [Function.iterate_succ_apply', e, f]
  intro h
  have h' : x ^ 2 + 1 = x := by exact_mod_cast h
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- the maximum principle for `g (w) / w^m` -/
lemma quot_le {g : ℂ → ℂ} {r B : ℝ} {m : ℕ} {l : ℂ} (hr : 0 < r) (hr1 : r < 1)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hB : ∀ w ∈ closedBall (0 : ℂ) r, ‖g w‖ ≤ B)
    (hl : Tendsto (fun w => g w / w ^ m) (𝓝[≠] 0) (𝓝 l)) : ‖l‖ ≤ B / r ^ m := by
  classical
  set F : ℂ → ℂ := Function.update (fun w => g w / w ^ m) 0 l with hF
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have hFe : ∀ w, w ≠ 0 → F w = g w / w ^ m := fun w hw => Function.update_of_ne hw _ _
  have hd : DifferentiableOn ℂ F (ball 0 1) :=
    by
    refine
      (differentiableOn_compl_singleton_and_continuousAt_iff h0).1
        ⟨?_, continuousAt_update_same.2 hl⟩
    exact
      ((hg.mono sdiff_subset).div (by fun_prop) fun w hw => pow_ne_zero m hw.2).congr
        fun w hw => hFe w hw.2
  have h1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
      ((hd.mono (closedBall_subset_ball hr1)).diffContOnCl_ball subset_rfl) (C := B / r ^ m)
      (fun w hw => by
        rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hw
        rw [hFe w (norm_pos_iff.1 (hw ▸ hr)), norm_div, norm_pow, hw]
        exact
          div_le_div_of_nonneg_right (hB w (mem_closedBall_zero_iff.2 hw.le))
            (by positivity))
      (subset_closure (mem_ball_self hr))
  rwa [hF, Function.update_self] at h1

/-- **Misiurewicz parameters are not in the interior of `M`** (here: the critical orbit ends at a
fixed point) -/
theorem mis {c₀ b : ℂ} {j : ℕ} (hj : (f c₀)^[j] 0 = b) (hb : f c₀ b = b) (hr : 1 < ‖2 * b‖)
    : c₀ ∉ interior M := fun hc => by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 isOpen_interior _ hc
  have hb2 : (2 * b - 1) ^ 2 = 1 - 4 * c₀ := by have : b ^ 2 + c₀ = b := hb; linear_combination 4
      * this
  have hb1 : 2 * b - 1 ≠ 0 := fun h => by rw [sub_eq_zero.1 h, norm_one] at hr; exact lt_irrefl _ hr
  have hc4 : 1 - 4 * c₀ ≠ 0 := by rw [← hb2]; exact pow_ne_zero 2 hb1
  -- a disk without `1/4`
  obtain ⟨ε', hε', h2⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun (f := fun c : ℂ => 1 - 4 * c) (g :=
      fun _ => 0) (by fun_prop) continuous_const) _ hc4
  set r := min ε ε' with hr'
  have hr0 : 0 < r := lt_min hε hε'
  have hin : ∀ w ∈ ball (0 : ℂ) 1, c₀ + r * w ∈ ball c₀ r := fun w hw => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.1 hw)
  obtain ⟨s, s1, s2⟩ := LitRen.Mod.sqrt_ball (h := fun w => 1 - 4 * (c₀ + r * w)) (by fun_prop)
      fun w hw => h2 (ball_subset_ball (min_le_right _ _) (hin w hw))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨s, s1, s2, s3⟩ : ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1,
      s w ^ 2 = 1 - 4 * (c₀ + r * w)) ∧ s 0 = 2 * b - 1 := by
    have := s2 0 h0
    rw [mul_zero, add_zero, ← hb2] at this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · exact ⟨s, s1, s2, h⟩
    · exact ⟨-s, s1.neg, fun w hw => by rw [Pi.neg_apply, neg_sq]; exact s2 w hw,
        by rw [Pi.neg_apply, h, neg_neg]⟩
  -- the functions `u i`
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ → ℂ, ∀ i w, u i w = (f (c₀ + r * w))^[j + i] 0 - (1 + s w) / 2 :=
      ⟨_, fun _ _ => rfl⟩
  have hud : ∀ i, DifferentiableOn ℂ (u i) (ball 0 1) := fun i => by
    rw [show u i = _ from funext (hu i)]
    exact (((orb_diff (j + i)).comp (by fun_prop : Differentiable ℂ fun w : ℂ => c₀ + r *
        w)).differentiableOn).sub ((s1.const_add 1).div_const 2)
  have hstep : ∀ i, ∀ w ∈ ball (0 : ℂ) 1, u (i + 1) w = u i w * (u i w + (1 + s w)) :=
      fun i w hw => by
    rw [hu, hu, ← add_assoc, Function.iterate_succ_apply']
    simp only [f]
    linear_combination (1 / 4 : ℂ) * s2 w hw
  have hu0 : ∀ i, u i 0 = 0 := fun i => by
    induction i with
    | zero => rw [hu, s3]; simp only [mul_zero, add_zero, hj]; ring
    | succ i ih => rw [hstep i 0 h0, ih, zero_mul]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
      (s1.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  have hub : ∀ i, ∀ w ∈ closedBall (0 : ℂ) (1 / 2), ‖u i w‖ ≤ 2 + (1 + C) / 2 := fun i w hw => by
    have hw1 : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hw
    have h3 := mem_M_iff.1 (interior_subset (h1 (ball_subset_ball (min_le_left _ _) (hin w hw1))))
        (j + i)
    rw [hu]
    refine (norm_sub_le _ _).trans (add_le_add h3 ?_)
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (by rw [norm_one]; linarith [hC w hw])) two_pos.le
  -- `u 0` is not constant
  have hne : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), u 0 w = 0 := fun h => by
    have e1 : ∀ᶠ w in 𝓝 (0 : ℂ), (f (c₀ + r * w))^[j + 1] 0 = (f (c₀ + r * w))^[j] 0 := by
      filter_upwards [h, isOpen_ball.mem_nhds h0] with w hw hw1
      have h4 := hstep 0 w hw1
      rw [hw, zero_mul, hu] at h4
      rw [hu] at hw
      rw [add_zero] at hw
      exact (sub_eq_zero.1 h4).trans (sub_eq_zero.1 hw).symm
    have hl : Differentiable ℂ fun w : ℂ => c₀ + r * w := by fun_prop
    have h5 := (((orb_diff (j + 1)).comp hl).differentiableOn.analyticOnNhd
        isOpen_univ).eqOn_of_preconnected_of_eventuallyEq (((orb_diff j).comp
        hl).differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ 0) e1
    have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
    have h6 := h5 (mem_univ ((1 - c₀) / r))
    simp only [Function.comp] at h6
    rw [mul_div_cancel₀ _ hrc, add_sub_cancel] at h6
    exact orb_one j h6
  obtain ⟨m, q, q1, q2, q3⟩ := ((hud 0).analyticAt (isOpen_ball.mem_nhds
      h0)).exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  -- the derivatives at `0` along the sequence
  have hlim : ∀ i, Tendsto (fun w => u i w / w ^ m) (𝓝[≠] 0) (𝓝 ((2 * b) ^ i * q 0)) := fun i => by
    induction i with
    | zero =>
      rw [pow_zero, one_mul]
      refine (q1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds q3, self_mem_nhdsWithin] with w hw hw0
      rw [hw, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero m hw0)]
    | succ i ih =>
      have hb0 := isOpen_ball.mem_nhds h0
      have c1 : Tendsto (fun w => u i w + (1 + s w)) (𝓝[≠] 0) (𝓝 (2 * b)) := by
        have := (((hud i).continuousOn.continuousAt hb0).tendsto.add
            ((s1.continuousOn.continuousAt hb0).tendsto.const_add 1)).mono_left
            (nhdsWithin_le_nhds (s := {0}ᶜ))
        rwa [hu0, s3, zero_add, add_sub_cancel] at this
      have := ih.mul c1
      rw [show (2 * b) ^ (i + 1) * q 0 = (2 * b) ^ i * q 0 * (2 * b) by ring]
      refine this.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hb0] with w hw
      rw [hstep i w hw]; ring
  -- the bound by the maximum principle
  have hbd : ∀ i, ‖(2 * b) ^ i * q 0‖ ≤ (2 + (1 + C) / 2) / (1 / 2) ^ m := fun i => by
    exact quot_le (by norm_num) (by norm_num) (hud i) (hub i) (hlim i)
  have hq : 0 < ‖q 0‖ := norm_pos_iff.2 q2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 + (1 + C) / 2) / (1 / 2) ^ m / ‖q 0‖) hr
  rw [div_lt_iff₀ hq] at hn
  have := hbd n
  rw [norm_mul, norm_pow] at this
  linarith

/--
a holomorphic map of a bounded open set into a compact subset of it contracts at a fixed point
-/
lemma contr {O K : Set ℂ} {t : ℂ → ℂ} {a : ℂ} (hO : IsOpen O) (hOb : Bornology.IsBounded O)
    (ha : a ∈ O) (ht : DifferentiableOn ℂ t O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hm : MapsTo t O K) (hfix : t a = a) : ‖deriv t a‖ < 1 :=
  by
  have h1 : ∀ᶠ e : ℝ in 𝓝 0, ∀ y ∈ K, a + (1 + e) * (y - a) ∈ O :=
    by
    refine
      hK.eventually_forall_of_forall_eventually (P := fun (e : ℝ) y =>
        a + (1 + e) * (y - a) ∈ O) fun y hy => ?_
    have hc : Continuous fun q : ℝ × ℂ => a + (1 + (q.1 : ℂ)) * (q.2 - a) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa using hKO hy))
  obtain ⟨e, he, he0⟩ :=
    ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have he0 : 0 < e := he0
  set T : ℂ → ℂ := fun z => a + (1 + e) * (t z - a) with hT
  have hTm : MapsTo T O O := fun z hz => he _ (hm hz)
  have hTd : DifferentiableOn ℂ T O := ((ht.sub_const a).const_mul _).const_add a
  have hTa : T a = a := by simp [hT, hfix]
  have hd : HasDerivAt T ((1 + e) * deriv t a) a :=
    (((ht.differentiableAt (hO.mem_nhds ha)).hasDerivAt.sub_const a).const_mul _).const_add
      a
  have hit : ∀ n : ℕ, DifferentiableOn ℂ T^[n] O := fun n => by
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih => rw [Function.iterate_succ]; exact ih.comp hTd hTm
  obtain ⟨R, hR⟩ := hOb.exists_norm_le
  obtain ⟨δ, hδ, hδO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds ha)
  have h2 : ∀ n : ℕ, ‖(1 + e) * deriv t a‖ ^ n ≤ R / δ := fun n =>
    by
    have h3 :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := T^[n]) hδ
        (((hit n).mono hδO).diffContOnCl_ball subset_rfl) fun z hz =>
        hR _ (hTm.iterate n (hδO (sphere_subset_closedBall hz)))
    rwa [(HasDerivAt.iterate a hd hTa n).deriv, norm_pow] at h3
  have h4 : ‖(1 + e) * deriv t a‖ ≤ 1 :=
    by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / δ) h
    exact absurd (h2 n) (not_le.2 hn)
  rw [norm_mul, show (1 + (e : ℂ)) = ((1 + e : ℝ) : ℂ) by push_cast; rfl, norm_real,
    Real.norm_of_nonneg (by linarith)] at h4
  nlinarith [norm_nonneg (deriv t a)]

/-- **A topological conjugacy takes repelling fixed points to repelling fixed points.** `F`, `G`
are holomorphic near `x`, `h x`; `h` is continuous and injective near `x`. -/
theorem rep_top {F G h : ℂ → ℂ} {N N' : Set ℂ} {x : ℂ} (hN : IsOpen N) (hx : x ∈ N)
    (hF : DifferentiableOn ℂ F N) (hN' : IsOpen N') (hx' : h x ∈ N') (hG : DifferentiableOn ℂ G
    N') (hc : ContinuousOn h N) (hi : InjOn h N)
    (hfix : F x = x) (hr : 1 < ‖deriv F x‖) (hdyn : ∀ᶠ z in 𝓝 x, h (F z) = G (h z))
        : 1 < ‖deriv G (h x)‖ := by
  have hF0 : deriv F x ≠ 0 := norm_pos_iff.1 (one_pos.trans hr)
  have hst : HasStrictDerivAt F (deriv F x) x := (hF.analyticAt (hN.mem_nhds hx)).hasStrictDerivAt
  set s := hst.localInverse F (deriv F x) x hF0 with hs
  have s1 : ∀ᶠ w in 𝓝 x, F (s w) = w := by have := hst.eventually_right_inverse hF0; rwa [hfix]
      at this
  have s0 : s x = x := by have := (hst.eventually_left_inverse hF0).self_of_nhds; rwa [hfix] at this
  have s2 : HasDerivAt s (deriv F x)⁻¹ x := by have := (hst.to_localInverse hF0).hasDerivAt; rwa
      [hfix] at this
  -- a contraction
  obtain ⟨ν, v1, v2⟩ := exists_between (inv_lt_one_of_one_lt₀ hr)
  have hν : 0 < ν := (inv_pos.2 (one_pos.trans hr)).trans v1
  have s3 : ∀ᶠ w in 𝓝 x, ‖s w - x‖ ≤ ν * ‖w - x‖ := by
    have h1 := s2.isLittleO.def (sub_pos.2 v1)
    filter_upwards [h1] with w hw
    rw [s0, smul_eq_mul] at hw
    have h2 := norm_add_le (s w - x - (w - x) * (deriv F x)⁻¹) ((w - x) * (deriv F x)⁻¹)
    rw [sub_add_cancel, norm_mul, norm_inv] at h2
    nlinarith [norm_nonneg (w - x)]
  obtain ⟨L, S, hS, hL⟩ := (hst.to_localInverse hF0).hasStrictFDerivAt.exists_lipschitzOnWith
  rw [hfix] at hS
  have hsx : Tendsto s (𝓝 x) (𝓝 x) := by have := s2.continuousAt.tendsto; rwa [s0] at this
  have hhx : ContinuousAt h x := hc.continuousAt (hN.mem_nhds hx)
  have hall : ∀ᶠ w in 𝓝 x, F (s w) = w ∧ ‖s w - x‖ ≤ ν * ‖w - x‖ ∧ w ∈ S ∧ w ∈ N ∧ h (F (s w)) =
      G (h (s w)) ∧ h (s w) ∈ N' := by
    filter_upwards [s1, s3, hS, hN.mem_nhds hx, hsx.eventually hdyn, hsx.eventually
        (hhx.eventually (hN'.mem_nhds hx'))] with w a1 a2 a3 a4 a5 a6 using ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨ρ, hρ, hall⟩ := nhds_basis_closedBall.eventually_iff.1 hall
  have hbN : closedBall x ρ ⊆ N := fun w hw => (hall hw).2.2.2.1
  have hbN' : ball x ρ ⊆ N := ball_subset_closedBall.trans hbN
  have hsm : MapsTo s (ball x ρ) (closedBall x (ν * ρ)) := fun w hw => by
    rw [mem_closedBall_iff_norm]
    exact (hall (ball_subset_closedBall hw)).2.1.trans (mul_le_mul_of_nonneg_left
        (mem_ball_iff_norm.1 hw).le hν.le)
  have hsb : closedBall x (ν * ρ) ⊆ ball x ρ := closedBall_subset_ball (by nlinarith)
  have hsi : InjOn s (ball x ρ) := fun a ha b hb e => by rw [← (hall (ball_subset_closedBall
      ha)).1, ← (hall (ball_subset_closedBall hb)).1, e]
  have hsc : ContinuousOn s (ball x ρ) := hL.continuousOn.mono fun w hw => (hall
      (ball_subset_closedBall hw)).2.2.1
  -- the inverse branch of `G`
  have hOo : ∀ B ⊆ N, IsOpen B → IsOpen (h '' B) := fun B hB hBo =>
      IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hBo (hc.mono hB) (hi.mono hB) rfl
  set O := h '' ball x ρ with hO
  have hO' : IsOpen O := hOo _ hbN' isOpen_ball
  set j := Function.invFunOn h (ball x ρ) with hj
  have hjh : ∀ w ∈ ball x ρ, j (h w) = w := fun w hw => (hi.mono hbN').leftInvOn_invFunOn hw
  have hjm : MapsTo j O (ball x ρ) := by rintro _ ⟨w, hw, rfl⟩; rwa [hjh w hw]
  have hjc : ContinuousOn j O := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := hy
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hjh w hw]
    refine tendsto_def.2 fun B hB => ?_
    obtain ⟨B', hB', hBo, hwB⟩ := _root_.mem_nhds_iff.1 (inter_mem hB (isOpen_ball.mem_nhds hw))
    filter_upwards [(hOo B' (fun z hz => hbN' (hB' hz).2) hBo).mem_nhds ⟨w, hwB, rfl⟩] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [mem_preimage, hjh z (hB' hz).2]; exact (hB' hz).1
  set t : ℂ → ℂ := fun y => h (s (j y)) with ht
  have hth : ∀ w ∈ ball x ρ, t (h w) = h (s w) := fun w hw => by rw [ht]; simp only [hjh w hw]
  have hGt : ∀ y ∈ O, G (t y) = y := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a1, -, -, -, a5, -⟩ := hall (ball_subset_closedBall hw)
    rw [hth w hw, ← a5, a1]
  have htc : ContinuousOn t O := (hc.mono hbN').comp (hsc.comp hjc hjm) fun y hy => hsb (hsm (hjm
      hy))
  have hti : InjOn t O := fun a ha b hb e => by rw [← hGt a ha, ← hGt b hb, e]
  have htO : IsOpen (t '' O) := IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      hO' htc hti rfl
  have htN' : t '' O ⊆ N' := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [hth w hw]; exact (hall (ball_subset_closedBall hw)).2.2.2.2.2
  have hGi : InjOn G (t '' O) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hGt a ha, hGt b hb] at e; rw [e]
  have hd : ∀ y ∈ O, HasDerivAt t (deriv G (t y))⁻¹ y := fun y hy => by
    have h1 : t y ∈ t '' O := mem_image_of_mem t hy
    refine HasDerivAt.of_local_left_inverse (htc.continuousAt (hO'.mem_nhds hy))
        (hG.differentiableAt (hN'.mem_nhds (htN' h1))).hasDerivAt (Koebe.deriv_ne_zero_of_injOn
        htO (hG.mono htN') hGi h1) ?_
    filter_upwards [hO'.mem_nhds hy] with z hz using hGt z hz
  have hxb : x ∈ ball x ρ := mem_ball_self hρ
  have hxO : h x ∈ O := mem_image_of_mem h hxb
  have htx : t (h x) = h x := by rw [hth x hxb, s0]
  have hKc : IsCompact (h '' closedBall x (ν * ρ)) := (isCompact_closedBall x
      _).image_of_continuousOn (hc.mono (hsb.trans hbN'))
  have hOb : Bornology.IsBounded O := (((isCompact_closedBall x ρ).image_of_continuousOn (hc.mono
      hbN)).isBounded).subset (image_mono ball_subset_closedBall)
  have h5 := contr hO' hOb hxO (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      hKc (image_mono hsb) (by
    rintro _ ⟨w, hw, rfl⟩; rw [hth w hw]; exact mem_image_of_mem h (hsm hw)) htx
  have h6 := Koebe.deriv_ne_zero_of_injOn htO (hG.mono htN') hGi (htx ▸ mem_image_of_mem t hxO : h
      x ∈ t '' O)
  rw [(hd _ hxO).deriv, htx, norm_inv] at h5
  exact (inv_lt_one₀ (norm_pos_iff.2 h6)).1 h5

end MLC.TnE
