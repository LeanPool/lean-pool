/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RenRedC
public import LeanPool.MandelbrotLocalConnectivity.NoTwins

/-! # The Douady-Hubbard charts of the hyperbolic components: `Quad.Charts` is a theorem

* `dmult_ne`: the derivative of the multiplier of an attracting cycle with multiplier `≠ 0` is not
  `0`: by the area identity `Cycle.lemma_6_2_single`, `0 ≤ ∫ ϑ = 2π log |λ| < 0` otherwise.
* `gleason`, `strict_zero`: the same at the centers, `λ = 0`, by reduction modulo `2`.
* `covering`: so the multiplier map from the parameters with an attracting cycle of exact period
  `p` to the unit disk is a local homeomorphism; it is proper by `Quad.cycle_compact`, and thus a
  covering.
* `charts : Quad.Charts`: its inverse branches are the charts. They are injective, since the
  attracting cycle is unique. -/

@[expose] public section

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Qch
open MLC.Quad

lemma Zz_deriv (n : ℕ) :
    Polynomial.derivative (LitRen.Zz (n + 1)) =
      2 * (LitRen.Zz n * Polynomial.derivative (LitRen.Zz n)) + 1 :=
  by
  rw [LitRen.Zz, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_sq];
  simp; ring

/-- **Gleason**: the zeros of `c ↦ f_c^(n+1)(0)` are simple. -/
lemma gleason (n : ℕ) {c : ℂ} (hc : (f c)^[n + 1] 0 = 0) :
    Polynomial.aeval c (Polynomial.derivative (LitRen.Zz (n + 1))) ≠ 0 :=
  by
  intro h6
  have hi : IsIntegral ℤ c :=
    ⟨LitRen.Zz (n + 1), (LitRen.Zz_deg n).1, by
      rw [← Polynomial.aeval_def, LitRen.Zz_eval]; exact hc⟩
  rw [Zz_deriv, map_add, map_mul, map_one, map_ofNat] at h6
  have h8 :
    Polynomial.aeval c (LitRen.Zz n * Polynomial.derivative (LitRen.Zz n)) =
      -(1 / 2) :=
    by linear_combination (1 / 2 : ℂ) * h6
  have h9 :
    IsIntegral ℤ
      (Polynomial.aeval c (LitRen.Zz n * Polynomial.derivative (LitRen.Zz n))) :=
    by
    rw [Polynomial.aeval_eq_sum_range]
    exact IsIntegral.sum _ fun i _ => (hi.pow i).smul _
  rw [h8] at h9
  exact LitRen.half_not_integral h9

variable {p : ℕ} [NeZero p]

/-- **The multiplier of an attracting cycle is a local coordinate**, `λ ≠ 0`. -/
theorem dmult_ne {c : ℂ} (B : Cycle c p) (h0 : B.mult ≠ 0) (h1 : ‖B.mult‖ < 1) :
    B.dmult ≠ 0 := fun hd =>
  by
  have hne : B.mult ≠ 1 := fun h => by rw [h, norm_one] at h1; exact lt_irrefl _ h1
  have hr : (1 : ℂ) * (B.dmult / B.mult) = 0 := by rw [hd]; simp
  have h2 := (B.lemma_6_2_single h0 hne hr).2.2
  have h3 : 0 ≤ ∫ z, Quad.theta c (B.levin h0 hne 1 hr).Q z :=
    MeasureTheory.integral_nonneg_of_ae (B.levin h0 hne 1 hr).theta_nonneg_ae
  rw [B.levin_Q h0 hne 1 hr, h2, norm_one, one_mul] at h3
  have h4 := Real.log_neg (norm_pos_iff.2 h0) h1
  nlinarith [Real.pi_pos]

/-- the derivative of the multiplier along a continuation at a center -/
lemma deriv_center {c : ℂ} (B : Cycle c p) (h0 : B.mult = 0) {γ : ℂ → ZMod p → ℂ}
    (hγ : B.Continuation γ) : deriv (fun c' => ∏ i, 2 * γ c' i) c ≠ 0 := by
  classical
  obtain ⟨i₀, -, hi⟩ := Finset.prod_eq_zero_iff.1 (show ∏ i, 2 * B.b i = 0 from h0)
  have hb0 : B.b i₀ = 0 := (mul_eq_zero.1 hi).resolve_left two_ne_zero
  set b' : ZMod p → ℂ := fun i => deriv (fun c' => γ c' i) c with hb'd
  have hb' : ∀ i, HasDerivAt (fun c' => γ c' i) (b' i) c := fun i =>
    (hγ.diff i).differentiableAt.hasDerivAt
  have hrec : ∀ i, b' (i + 1) = 2 * B.b i * b' i + 1 := fun i =>
    by
    have d1 : HasDerivAt (fun c' => γ c' i ^ 2 + c') (2 * γ c i * b' i + 1) c :=
      by
      have := ((hb' i).fun_pow 2).add (hasDerivAt_id' c)
      convert! this using 1; simp
    have h2 :=
      d1.congr_of_eventuallyEq (f₁ := fun c' => γ c' (i + 1)) (hγ.step.mono fun c' h => h i)
    rw [(hb' (i + 1)).unique h2, hγ.base]
      -- `b'` along the critical orbit is the derivative of the polynomial `f_c^n(0)`
  have horb : ∀ n : ℕ, B.b (i₀ + n) = (f c)^[n] 0 := fun n => by rw [← B.iterate_b, hb0]
  have key :
    ∀ n : ℕ,
      b' (i₀ + (n + 1 : ℕ)) =
        Polynomial.aeval c (Polynomial.derivative (LitRen.Zz (n + 1))) :=
    fun n => by
    induction n with
    | zero => simp [hrec, hb0, LitRen.Zz]
    | succ n
      ih =>
      rw [show i₀ + ((n + 1 + 1 : ℕ) : ZMod p) = (i₀ + ((n + 1 : ℕ) : ZMod p)) + 1 by
          push_cast; ring,
        hrec, ih, horb]
      rw [Zz_deriv (n + 1), map_add, map_mul, map_mul, map_one, map_ofNat, LitRen.Zz_eval];
      ring
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := NeZero.one_le (n := p); omega⟩
  have hper : ((q + 1 : ℕ) : ZMod p) = 0 := by rw [← hq]; exact ZMod.natCast_self p
  have h1 : b' i₀ ≠ 0 := by
    have h2 := key q
    rw [hper, add_zero] at h2
    rw [h2]
    refine gleason q ?_
    rw [← horb, hper, add_zero, hb0]
  have hd := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => (hb' i).const_mul 2
  rw [hd.deriv, Finset.sum_eq_single i₀]
  · refine
      smul_ne_zero (Finset.prod_ne_zero_iff.2 fun j hj => ?_) (mul_ne_zero two_ne_zero h1)
    rw [hγ.base]
    exact
      mul_ne_zero two_ne_zero fun h => (Finset.mem_erase.1 hj).1 (B.inj (h.trans hb0.symm))
  · intro j _ hj
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i₀⟩)
        (by rw [hγ.base, hb0, mul_zero]),
      zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ## The covering -/

/-- the attracting cycle is unique -/
lemma mfun_eq {c : ℂ} (B : Cycle c p) (h : B.mult ∈ ball (0 : ℂ) 1) :
    mfun p (ball 0 1) c = B.mult :=
  by
  have H : ∃ B : Cycle c p, B.mult ∈ ball (0 : ℂ) 1 := ⟨B, h⟩
  rw [mfun, dite_eq_left H]
  exact
    mult_eq_of_range
      (attracting_unique _ _ (mem_ball_zero_iff.1 H.choose_spec) (mem_ball_zero_iff.1 h))

lemma ne_one {c : ℂ} (B : Cycle c p) (h : B.mult ∈ ball (0 : ℂ) 1) : B.mult ≠ 1 := fun h1 => by
  rw [h1, mem_ball_zero_iff, norm_one] at h; exact lt_irrefl _ h

/--
**`c` is a local coordinate** in the open set of the parameters with an attracting cycle of period
`p`
-/
theorem strict {c : ℂ} (h : c ∈ par p (ball 0 1)) :
    par p (ball 0 1) ∈ 𝓝 c ∧ ∃ d ≠ 0, HasStrictDerivAt (mfun p (ball 0 1)) d c :=
  by
  obtain ⟨B, hB⟩ := h
  obtain ⟨γ, hγ, hinj⟩ := B.exists_continuation (ne_one B hB)
  set g : ℂ → ℂ := fun c' => ∏ i, 2 * γ c' i
  have hg : AnalyticAt ℂ g c :=
    Finset.analyticAt_fun_prod _ fun i _ => analyticAt_const.mul (hγ.diff i)
  have hgc : g c = B.mult := by simp only [g, hγ.base]; rfl
  have h2 : ∀ᶠ c' in 𝓝 c, c' ∈ par p (ball 0 1) ∧ mfun p (ball 0 1) c' = g c' :=
    by
    filter_upwards [hinj, hγ.step,
      hg.continuousAt.eventually
        (isOpen_ball.mem_nhds (hgc ▸ hB : g c ∈ ball (0 : ℂ) 1))] with
      c' a1 a2 a3
    let B' : Cycle c' p := ⟨γ c', a1, a2⟩
    exact ⟨⟨B', a3⟩, mfun_eq B' a3⟩
  refine
    ⟨h2.mono fun _ h => h.1, deriv g c, ?_,
      hg.hasStrictDerivAt.congr_of_eventuallyEq (h2.mono fun _ h => h.2.symm)⟩
  by_cases h0 : B.mult = 0
  · exact deriv_center B h0 hγ
  · rw [← B.dmult_eq h0 (ne_one B hB) hγ]; exact dmult_ne B h0 (mem_ball_zero_iff.1 hB)

lemma mfun_mem {c : ℂ} (h : c ∈ par p (ball 0 1)) : mfun p (ball 0 1) c ∈ ball (0 : ℂ) 1 := by
  obtain ⟨B, hB⟩ := h; rwa [mfun_eq B hB]

/-- the multiplier map -/
def mm (p : ℕ) [NeZero p] (c : par p (ball 0 1)) : ball (0 : ℂ) 1 :=
  ⟨mfun p (ball 0 1) c, mfun_mem c.property⟩

/--
**The multiplier map is proper**, in sequences: `cycle_compact`, since the multipliers stay away
from `1`
-/
lemma mm_cpt (u : ℕ → par p (ball 0 1)) (y : ball (0 : ℂ) 1)
    (hy : Tendsto (fun n => mm p (u n)) atTop (𝓝 y)) :
    ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ ∃ x : par p (ball 0 1), Tendsto (u ∘ φ) atTop (𝓝 x) ∧ mm p x = y :=
  by
  have hy' : Tendsto (fun n => (mm p (u n) : ℂ)) atTop (𝓝 y) :=
    (continuous_subtypeVal.tendsto y).comp hy
  have hy1 : ‖(y : ℂ)‖ < 1 := mem_ball_zero_iff.1 y.property
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1
      (hy'.norm.eventually (gt_mem_nhds (show ‖(y : ℂ)‖ < (1 + ‖(y : ℂ)‖) / 2 by linarith)))
  choose B hB using fun n => (u n).property
  have hBm : ∀ n, (mm p (u n) : ℂ) = (B n).mult := fun n => mfun_eq (B n) (hB n)
  obtain ⟨φ, hφ, c₀, B₀, h1, h2⟩ :=
    cycle_compact (δ := (1 - ‖(y : ℂ)‖) / 2) (by linarith) (fun n => B (n + N))
      (fun n => (mem_ball_zero_iff.1 (hB _)).trans one_lt_two) fun n =>
      by
      have h3 := hN (n + N) (Nat.le_add_left _ _)
      rw [hBm] at h3
      have h4 := norm_sub_norm_le (1 : ℂ) (B (n + N)).mult
      rw [norm_one, norm_sub_rev] at h4; linarith
  have hs : StrictMono fun n => φ n + N := fun a b hab => Nat.add_lt_add_right (hφ hab) N
  have h4 : B₀.mult = y :=
    tendsto_nhds_unique h2 ((hy'.comp hs.tendsto_atTop).congr fun n => hBm _)
  have h5 : B₀.mult ∈ ball (0 : ℂ) 1 := h4 ▸ y.property
  exact
    ⟨_, hs, ⟨c₀, B₀, h5⟩, tendsto_subtype_rng.2 h1, Subtype.ext ((mfun_eq B₀ h5).trans h4)⟩

/-- **The multiplier map is a covering of the disk.** -/
theorem covering : IsCoveringMap (mm p) :=
  by
  have hFc : Continuous (mm p) :=
    Continuous.subtype_mk
      (continuous_iff_continuousAt.2 fun c =>
        by
        obtain ⟨-, d, -, hd⟩ := strict c.property
        exact hd.hasDerivAt.continuousAt.comp continuousAt_subtypeVal)
      _
  have ho : IsOpen (par p (ball 0 1)) := isOpen_iff_mem_nhds.2 fun _ h => (strict h).1
  have hloc : IsLocalHomeomorph (mm p) :=
    by
    refine
      IsLocalHomeomorph.of_comp (g := ((↑) : ball (0 : ℂ) 1 → ℂ)) ?_
        isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph hFc
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    refine
      IsLocalHomeomorphOn.comp (g := mfun p (ball 0 1)) (t := par p (ball 0 1)) (f :=
        ((↑) : par p (ball 0 1) → ℂ)) ?_
        (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
          ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        fun c _ => c.property
    refine IsLocalHomeomorphOn.mk _ _ fun c hc => ?_
    obtain ⟨-, d, hd0, hd⟩ := strict hc
    have hs := hd.hasStrictFDerivAt_equiv hd0
    exact
      ⟨hs.toOpenPartialHomeomorph _, hs.mem_toOpenPartialHomeomorph_source, fun x _ => rfl⟩
  have hclosed : IsClosedMap (mm p) := fun C hC =>
    IsSeqClosed.isClosed fun u y hu hy =>
      by
      choose v hv hvu using hu
      obtain ⟨φ, hφ, x, h1, h2⟩ := mm_cpt v y (hy.congr fun n => (hvu n).symm)
      exact ⟨x, hC.mem_of_tendsto h1 (.of_forall fun n => hv _), h2⟩
  have hfib : ∀ y ∈ (univ : Set (ball (0 : ℂ) 1)), (mm p ⁻¹' { y }).Finite := fun y _ =>
    by
    have h1 : IsCompact (mm p ⁻¹' { y }) :=
      IsSeqCompact.isCompact fun u hu =>
        by
        obtain ⟨φ, hφ, x, h1, h2⟩ :=
          mm_cpt u y (tendsto_const_nhds.congr fun n => (hu n).symm)
        exact ⟨x, h2, φ, hφ, h1⟩
    refine h1.finite (IsDiscrete.of_openPartialHomeomorph (mm p) subset_rfl fun e he => ?_)
    obtain ⟨φ, hφ, h⟩ := hloc e
    exact ⟨φ, hφ, h.symm⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact
    hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfib
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hloc).mono (subset_univ _))

/--
**Douady-Hubbard**, [Mil00, Theorem 6.5]: PROVED, without hypotheses. Every parameter with an
attracting cycle of period `p` is in the image of a multiplier chart of period `p`.
-/
theorem charts : Quad.Charts := by
  classical
  intro p _ c B hB
  have hB' : B.mult ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hB
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨_, hB'⟩
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ :=
    (covering (p := p)).existsUnique_continuousMap_lifts (ContinuousMap.id _) ⟨_, hB'⟩
      ⟨c, B, hB'⟩ (Subtype.ext (mfun_eq B hB'))
  let Ψ : ℂ → ℂ := fun y =>
    if h : y ∈ ball (0 : ℂ) 1 then ((g ⟨y, h⟩ : par p (ball 0 1)) : ℂ) else 0
  have hΨ : ∀ y (h : y ∈ ball (0 : ℂ) 1), Ψ y = (g ⟨y, h⟩ : par p (ball 0 1)) := fun y h =>
    dite_eq_left h
  have hr : ∀ y ∈ ball (0 : ℂ) 1, Ψ y ∈ par p (ball 0 1) ∧ mfun p (ball 0 1) (Ψ y) = y :=
    fun y h => by
    rw [hΨ y h]
    exact ⟨(g ⟨y, h⟩).property, congrArg Subtype.val (congrFun hg ⟨y, h⟩)⟩
  have hc : ContinuousOn Ψ (ball 0 1) :=
    by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp g.continuous).congr fun y => ?_
    rw [domRestrict_apply, hΨ _ y.property]; rfl
  refine
    ⟨Ψ,
      ⟨fun y hy => ?_, fun x hx y hy h => by rw [← (hr x hx).2, h, (hr y hy).2], fun y hy =>
        ?_⟩,
      by rw [hΨ _ hB', hg0]⟩
  · obtain ⟨-, d, hd0, hd⟩ := strict (hr y hy).1
    exact
      (HasDerivAt.of_local_left_inverse (hc.continuousAt (isOpen_ball.mem_nhds hy))
          hd.hasDerivAt hd0
          (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz =>
            (hr z hz).2)).differentiableAt.differentiableWithinAt
  · obtain ⟨⟨W, hW⟩, h5⟩ := hr y hy
    exact ⟨W, by rw [← mfun_eq W hW, h5]⟩

end MLC.Qch
