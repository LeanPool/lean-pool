/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import LeanPool.MandelbrotLocalConnectivity.Annulus
public import LeanPool.MandelbrotLocalConnectivity.Cylinder
public import LeanPool.MandelbrotLocalConnectivity.SatRoot

/-! # The containment argument [Jas26b, Section 12.4]

At `c = ψ_H(μ)` in the copy `N_H`, not the root, the small filled Julia set `K` of `F = f_c^n`
lies in the closed bounded side of the transported curve `h(Γ_l)`, without any assumption of
local connectivity. The curve enters as abstract data, `Marked`, which Section 12.3 has to supply.

The correspondence with [Jas26b, Section 12.4, p. 62] is:
* `fixed_unique` is the unique fixed point of `A` on the circle (Section 3.3).
* `direction` gives the common direction of the two rays of `Γ₀` at `α` (Lemma 3.5(a)).
* `length_area` and `short_arc` give `∫ σ(r)² dr/r < ∞` and a sequence of lengths tending to zero.
* `detour_dir` joins the rays outside `K` in every neighborhood of `α`.
* `detour_lift` and `Marked.detour` lift these connecting arcs to `x`.
* `wind_repl` and `wind_detours` replace the neighborhoods while preserving winding numbers.
* `containment` puts `K` in the closed bounded side of `h(Γ_l)`.
* `loopLen_mono` and `loop_bound` use containment to obtain `L(c) ≤ B_δ^C`.

Remarks.
* The closed bounded side is `side J`, the curve together with the points of nonzero winding
  number. For a simple closed curve it is the image of the closed disk under a homeomorphism of
  the
  plane (`side_eq`, `side_facts`). `containment` itself does not use that the curve is simple.
* The argument does not need that the two rays at `α` are different, that only one ray lands at a
  point, or that a sector between the rays is free of `K`: since both rays have the same direction
  in the exterior coordinate, short arcs join them outside `K`, and a detour changes the curve
  only in a small disk.
* The paper takes "a sequence of lengths tending to `0`"; here, for all `ε` and `r₁`, some `r <
  r₁` has an arc of length less than `ε`, and the rays meet it by the intermediate value theorem.
* The paper keeps the winding number about `z₁`; that it is not `0` for the transported curve is
  derived from the center (`wind_homeo`).

Hypotheses that are ACCEPTED (textbook): `Annul.ExtRiemann` (a theorem from the Riemann mapping
theorem, `MLC.extRiemann`), `Annul.Schoenflies`, `FinOrb.CuspUniformization`; the last two are
used only in Sections 8 to 10. The hypotheses of `loop_bound` that come from other parts of the
paper, NEW: `M : Marked ...` (Section 12.3), `hT` (Lemma 3.3 for the marked motion), `hB`
(Proposition 11.6). -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Contain
open MLC.Annul MLC.ArmLoop MLC.Harnack

/-! ## 1. The circle map has only one fixed point -/

/-- a function that crosses the level `l` only upwards stays above it -/
lemma above {g : ℝ → ℝ} {l a b : ℝ} (hc : Continuous g) (hp : ∀ y, g y = l → 0 < deriv g y)
    (ha : g a = l) (hab : a < b) : l < g b :=
  by
  by_contra! hb
  have hs : ∀ y, g y = l → ∀ᶠ x in 𝓝 y, SignType.sign (g x - l) = SignType.sign (x - y) :=
    fun y hy =>
    by
    refine
      eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun x => g x - l) ?_ (by simp [hy])
    rw [deriv_sub_const]; exact hp y hy
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hs a ha)
  obtain ⟨a', ha', ha2⟩ :=
    exists_between (show a < min b (a + δ) from lt_min hab (by linarith))
  have hS : IsCompact (Icc a' b ∩ {y | g y ≤ l}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨s, ⟨hs1, hs2⟩, hmin⟩ :=
    hS.exists_isLeast ⟨b, ⟨(ha2.trans_le (min_le_left _ _)).le, le_rfl⟩, hb⟩
  have hpos : ∀ y, a < y → y < a + δ → l < g y := fun y h2 h3 =>
    by
    have h4 := h1 y (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rw [sign_pos (show 0 < y - a by linarith), sign_eq_one_iff] at h4; linarith
  have hbelow : ∀ y, a < y → y < s → l < g y := fun y h2 h3 =>
    by
    by_contra! h4
    rcases lt_or_ge y a' with h5 | h5
    · exact absurd (hpos y h2 (h5.trans (ha2.trans_le (min_le_right _ _)))) (not_lt.2 h4)
    · exact absurd (hmin ⟨⟨h5, h3.le.trans hs1.2⟩, h4⟩) (not_le.2 h3)
  have has : a < s := ha'.trans_le hs1.1
  have hsl : g s = l :=
    by
    refine
      le_antisymm hs2
        (ge_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s)))
          ?_)
    filter_upwards [Ioo_mem_nhdsLT has] with y hy using (hbelow y hy.1 hy.2).le
  have h2 := (hs s hsl).filter_mono (nhdsWithin_le_nhds (s := Iio s))
  obtain ⟨y, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT has)).exists
  rw [sign_neg (show y - s < 0 by linarith [h4.2]), sign_eq_neg_one_iff] at h3
  linarith [hbelow y h4.1 h4.2]

lemma hasDeriv_vert {G : ℂ → ℂ} {e : ℂ} {y : ℝ} (h : HasDerivAt G e (y * I)) :
    HasDerivAt (fun x : ℝ => G (x * I)) (e * I) y :=
  by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * I) (1 * I) y :=
    (ofRealCLM.hasDerivAt (x := y)).mul_const I
  rw [one_mul] at h1
  exact HasDerivAt.comp y h h1

lemma hasDeriv_re {g : ℝ → ℂ} {e : ℂ} {y : ℝ} (h : HasDerivAt g e y) :
    HasDerivAt (fun x => (g x).re) e.re y :=
  reCLM.hasFDerivAt.comp_hasDerivAt y h

lemma hasDeriv_im {g : ℝ → ℂ} {e : ℂ} {y : ℝ} (h : HasDerivAt g e y) :
    HasDerivAt (fun x => (g x).im) e.im y :=
  imCLM.hasFDerivAt.comp_hasDerivAt y h

lemma hasDeriv_horiz {G : ℂ → ℂ} {e s : ℂ} (h : HasDerivAt G e s) :
    HasDerivAt (fun x : ℝ => G (s + x)) e 0 :=
  by
  have h1 : HasDerivAt (fun x : ℝ => s + (x : ℂ)) 1 0 :=
    (ofRealCLM.hasDerivAt (x := 0)).const_add s
  have h0 : HasDerivAt G e (s + ((0 : ℝ) : ℂ)) := by rw [ofReal_zero, add_zero]; exact h
  have := HasDerivAt.comp (0 : ℝ) h0 h1
  rwa [mul_one] at this

variable {F φ Θ A B : ℂ → ℂ} {K D D' : Set ℂ} {ρ c : ℝ} {d : ℕ}

lemma axis_abs (C : Circ F K φ Θ A B ρ c d) (y : ℝ) : |((y : ℂ) * I).re| < ρ := by
  simpa using C.ρ_pos

/-- on the axis the derivative of the lift is real and positive -/
lemma deriv_axis (C : Circ F K φ Θ A B ρ c d) (y : ℝ) :
    (deriv B (y * I)).im = 0 ∧ 0 < (deriv B (y * I)).re :=
  by
  have h0 := (C.diff _ (axis_abs C y)).hasDerivAt
  constructor
  · have h2 := hasDeriv_re (hasDeriv_vert h0)
    have h3 : (fun x : ℝ => (B (x * I)).re) = fun _ => 0 :=
      funext fun x => C.axis _ (by simp)
    rw [h3] at h2
    have h4 := h2.unique (hasDerivAt_const y (0 : ℝ))
    simpa using h4
  · have h2 := hasDeriv_re (hasDeriv_horiz h0)
    have h3 :=
      (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
        (h2.hasDerivWithinAt (s := Ioi (0 : ℝ)))
    refine C.c_pos.trans_le (ge_of_tendsto h3 ?_)
    filter_upwards [Ioo_mem_nhdsGT C.ρ_pos] with x hx
    have h4 := C.low ((y : ℂ) * I + x) (by simpa using hx.1.le) (by simpa using hx.2)
    have h5 : (B ((y : ℂ) * I)).re = 0 := C.axis _ (by simp)
    have h6 : ((y : ℂ) * I + x).re = x := by simp
    rw [h6] at h4
    rw [slope_def_field, le_div_iff₀ (by rw [sub_zero]; exact hx.1), ofReal_zero, add_zero,
      h5, sub_zero, sub_zero]
    exact h4

lemma deriv_A (C : Circ F K φ Θ A B ρ c d) {y : ℝ} (h : A (exp (y * I)) = exp (y * I)) :
    deriv A (exp (y * I)) = deriv B (y * I) :=
  by
  have hn : ‖exp ((y : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I y
  have h1 :
    HasDerivAt (fun s => A (exp s)) (deriv A (exp (y * I)) * exp (y * I)) ((y : ℂ) * I) :=
    HasDerivAt.comp ((y : ℂ) * I) (C.A_an hn).differentiableAt.hasDerivAt
      (Complex.hasDerivAt_exp _)
  have h2 :
    HasDerivAt (fun s => exp (B s)) (exp (B (y * I)) * deriv B (y * I)) ((y : ℂ) * I) :=
    HasDerivAt.comp ((y : ℂ) * I) (Complex.hasDerivAt_exp _)
      (C.diff _ (axis_abs C y)).hasDerivAt
  have hS : IsOpen {s : ℂ | |s.re| < ρ} := isOpen_lt (by fun_prop) continuous_const
  have h3 : (fun s => A (exp s)) =ᶠ[𝓝 ((y : ℂ) * I)] fun s => exp (B s) := by
    filter_upwards [hS.mem_nhds (axis_abs C y)] with s hs using C.A_exp s hs
  have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
  rw [← C.A_exp _ (axis_abs C y), h, mul_comm] at h4
  exact mul_left_cancel₀ (exp_ne_zero _) h4

/--
**The circle map has at most one fixed point** [Jas26b, Section 3.3]: "its real lift minus the
identity gains 1 per period and crosses the integers only upwards".
-/
theorem fixed_unique (C : Circ F K φ Θ A B ρ c d) (X : Ext K φ Θ) (Y : Dyn F K D D')
    (hs : Wn K Θ ρ ⊆ D') {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) (h : A w = w)
    (h' : A w' = w') : w = w' :=
  by
  obtain ⟨N, hN⟩ := C.expands X Y hs
  have hd2 := C.two X Y hs
  subst hd2
  have hexp : ∀ {w : ℂ}, ‖w‖ = 1 → A w = w → 1 < ‖deriv A w‖ := fun {w} hw h =>
    by
    have h1 := (HasDerivAt.iterate w (C.A_an hw).differentiableAt.hasDerivAt h N).deriv
    have h2 := hN w hw
    rw [h1, norm_pow] at h2
    by_contra! h3
    exact absurd h2 (not_lt.2 (pow_le_one₀ (norm_nonneg _) h3))
  set g : ℝ → ℝ := fun y => (B (y * I)).im - y with hg
  have hgd : ∀ y : ℝ, HasDerivAt g ((deriv B (y * I)).re - 1) y := fun y =>
    by
    have h2 := hasDeriv_im (hasDeriv_vert (C.diff _ (axis_abs C y)).hasDerivAt)
    have h3 : (deriv B (y * I) * I).im = (deriv B (y * I)).re := by simp
    rw [h3] at h2
    exact h2.sub (hasDerivAt_id' y)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hgd y).continuousAt
  have hfix : ∀ y : ℝ, A (exp (y * I)) = exp (y * I) ↔ ∃ k : ℤ, g y = 2 * π * k := fun y =>
    by
    rw [C.A_exp _ (axis_abs C y), exp_eq_exp_iff_exists_int]
    have h0 : (B ((y : ℂ) * I)).re = 0 := C.axis _ (by simp)
    refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg Complex.im h
      simp only [hg]; rw [this]; simp; ring
    · apply Complex.ext
      · rw [h0]; simp
      · simp only [hg] at h; simp; linarith
  have hp : ∀ (k : ℤ) (y : ℝ), g y = 2 * π * k → 0 < deriv g y := fun k y hy =>
    by
    have h1 := (hfix y).2 ⟨k, hy⟩
    have h2 := hexp (norm_exp_ofReal_mul_I y) h1
    obtain ⟨h3, h4⟩ := deriv_axis C y
    rw [deriv_A C h1, ← Complex.re_add_im (deriv B (y * I)), h3, ofReal_zero, zero_mul,
      add_zero, Complex.norm_real, Real.norm_of_nonneg h4.le] at h2
    rw [(hgd y).deriv]; linarith
  have key :
    ∀ y₁ y₂ : ℝ,
      y₁ < y₂ →
        y₂ < y₁ + 2 * π →
          A (exp (y₁ * I)) = exp (y₁ * I) → A (exp (y₂ * I)) = exp (y₂ * I) → False :=
    by
    intro y₁ y₂ h12 h21 e1 e2
    obtain ⟨k₁, hk₁⟩ := (hfix y₁).1 e1
    obtain ⟨k₂, hk₂⟩ := (hfix y₂).1 e2
    have h1 := above hgc (hp k₁) hk₁ h12
    have h2 := above hgc (hp k₂) hk₂ h21
    have h3 : g (y₁ + 2 * π) = g y₁ + 2 * π :=
      by
      have := C.per _ (axis_abs C y₁)
      have e : ((y₁ + 2 * π : ℝ) : ℂ) * I = y₁ * I + 2 * π * I := by push_cast; ring
      simp only [hg]; rw [e, this]; simp; ring
    rw [h3, hk₁] at h2
    rw [hk₂] at h1
    have hpi := Real.two_pi_pos
    have h4 : (k₁ : ℝ) < k₂ := lt_of_mul_lt_mul_left h1 hpi.le
    have h5 : (k₂ : ℝ) < k₁ + 1 := lt_of_mul_lt_mul_left (by linarith) hpi.le
    have h6 : k₁ < k₂ := by exact_mod_cast h4
    have h7 : k₂ < k₁ + 1 := by exact_mod_cast h5
    omega
  have harg : ∀ {w : ℂ}, ‖w‖ = 1 → exp ((arg w : ℝ) * I) = w := fun {w} hw => by
    have := Complex.norm_mul_exp_arg_mul_I w; rwa [hw, ofReal_one, one_mul] at this
  have b1 := Complex.arg_mem_Ioc w
  have b2 := Complex.arg_mem_Ioc w'
  rcases lt_trichotomy (arg w) (arg w') with h1 | h1 | h1
  · exact
      (key _ _ h1 (by linarith [b1.1, b2.2]) (by rw [harg hw, h])
          (by rw [harg hw', h'])).elim
  · rw [← harg hw, h1, harg hw']
  · exact
      (key _ _ h1 (by linarith [b2.1, b1.2]) (by rw [harg hw', h'])
          (by rw [harg hw, h])).elim

/-! ## 2. Lemma 3.5(a) for a ray fixed by `F` -/

/-- near `K` the circle map is `F` in the exterior coordinate -/
lemma conj_near (C : Circ F K φ Θ A B ρ c d) (X : Ext K φ Θ) {u : ℂ} (hu : u ∉ K)
    (hu' : u ∈ Wn K Θ ρ) : A (Θ u) = Θ (F u) :=
  by
  obtain ⟨ζ, h1, h2, h3⟩ := X.exists_log_coord hu
  have h4 : ζ ∈ vstrip ρ := ⟨h1, by rw [← h2] at hu'; exact (X.mem_Wn h1).1 hu'⟩
  rw [← h3, C.A_exp _ (vstrip_abs h4), C.exp_B _ h4, h2]

/--
**[Jas26b, Lemma 3.5(a)] for rays fixed by `F`**: all curves off `K` that are fixed by `F` and
land in `K` have the same direction `v` in the exterior coordinate of `K`,
the only fixed point of the circle map. -/
theorem direction (X : Ext K φ Θ) (Y : Dyn F K D D') :
    ∃ v : ℂ,
      ‖v‖ = 1 ∧
        ∀ (α : ℂ) (R : ℝ → ℂ),
          α ∈ K →
            ContinuousOn R (Ici 0) →
              (∀ t ≥ 0, R t ∉ K) →
                (∀ t ≥ 0, F (R (t + 1)) = R t) →
                  Tendsto R atTop (𝓝 α) → Tendsto (fun t => Θ (R t)) atTop (𝓝 v) :=
  by
  obtain ⟨A, B, ρ, c, d, C, hs⟩ := exists_circ Y X
  obtain ⟨N, hN⟩ := C.expands X Y hs
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have := hN 1 (by simp); simp at this
    · exact h
  have hAN := fun (w : ℂ) (hw : ‖w‖ = 1) =>
    MLC.Lin.iterate_circle (fun w hw => C.A_an hw) (fun w hw => C.A_circle hw) N (w := w) hw
  obtain ⟨q, hq, r, hr, hG⟩ :=
    MLC.Bound.expanding_near_circle (G := A^[N]) (fun w hw => (hAN w hw).1) hN
  have ts : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have key :
    ∀ (α : ℂ) (R : ℝ → ℂ),
      α ∈ K →
        ContinuousOn R (Ici 0) →
          (∀ t ≥ 0, R t ∉ K) →
            (∀ t ≥ 0, F (R (t + 1)) = R t) →
              Tendsto R atTop (𝓝 α) →
                ∃ y : ℂ, ‖y‖ = 1 ∧ A y = y ∧ Tendsto (fun t => Θ (R t)) atTop (𝓝 y) :=
    by
    intro α R hα hRc hRK hRd hRl
    have hW : ∀ᶠ u in 𝓝 α, u ∈ Wn K Θ ρ := (X.isOpen_Wn C.ρ_pos).mem_nhds (sub_Wn ρ hα)
    obtain ⟨T, hT⟩ :=
      eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and ((hRl.comp ts).eventually hW))
    have hT0 : 0 ≤ T := (hT T le_rfl).1
    have hstep : ∀ t ≥ T, A (Θ (R (t + 1))) = Θ (R t) := fun t ht =>
      by
      obtain ⟨h0, h1⟩ := hT t ht
      rw [conj_near C X (hRK _ (by linarith)) h1, hRd t h0]
    have hstepk : ∀ k : ℕ, ∀ t ≥ T, A^[k] (Θ (R (t + k))) = Θ (R t) :=
      by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro t ht
        have hk : (0 : ℝ) ≤ k := k.cast_nonneg
        rw [Function.iterate_succ_apply,
          show t + ((k + 1 : ℕ) : ℝ) = t + k + 1 by push_cast; ring, hstep _ (by linarith),
          ih t ht]
    have hcont : ContinuousOn (fun t => Θ (R t)) (Ici T) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt (g := Θ) (X.Θ_cont (hRK t (hT0.trans ht)))
        ((hRc t (hT0.trans ht)).mono (Ici_subset_Ici.2 hT0))
    have hnorm : Tendsto (fun t => ‖Θ (R t)‖) atTop (𝓝 1) :=
      by
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨T', hT'⟩ :=
        eventually_atTop.1
          ((eventually_ge_atTop (0 : ℝ)).and (hRl.eventually (X.near hα hε)))
      refine ⟨T', fun t ht => ?_⟩
      obtain ⟨h1, h2⟩ := hT' t ht.le
      have h3 := h2 (hRK t h1)
      have h4 := X.Θ_norm _ (hRK t h1)
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    obtain ⟨y, hy, hlim⟩ :=
      MLC.Bound.converges_of_expanding hq hr hG hcont hnorm (τ := N) (by exact_mod_cast hN0)
        fun t ht => hstepk N t ht
    refine ⟨y, hy, ?_, hlim⟩
    have h1 := (C.A_an hy).continuousAt.tendsto.comp (hlim.comp ts)
    refine tendsto_nhds_unique h1 (hlim.congr' ?_)
    filter_upwards [eventually_ge_atTop T] with t ht using (hstep t ht).symm
  by_cases hex :
    ∃ (α : ℂ) (R : ℝ → ℂ),
      α ∈ K ∧
        ContinuousOn R (Ici 0) ∧
          (∀ t ≥ 0, R t ∉ K) ∧ (∀ t ≥ 0, F (R (t + 1)) = R t) ∧ Tendsto R atTop (𝓝 α)
  · obtain ⟨α, R, h1, h2, h3, h4, h5⟩ := hex
    obtain ⟨v, hv, hAv, -⟩ := key α R h1 h2 h3 h4 h5
    refine ⟨v, hv, fun α' R' k1 k2 k3 k4 k5 => ?_⟩
    obtain ⟨y, hy, hAy, hl⟩ := key α' R' k1 k2 k3 k4 k5
    rwa [fixed_unique C X Y hs hv hy hAv hAy]
  · exact ⟨1, by simp, fun α R h1 h2 h3 h4 h5 => absurd ⟨α, R, h1, h2, h3, h4, h5⟩ hex⟩

/-! ## 3. Short arcs around a direction (length-area) -/

/-- the point of the circle of radius `r` about `0` with angle `θ` -/
noncomputable def cp (r θ : ℝ) : ℂ := r * exp (θ * I)

lemma norm_cp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖cp r θ‖ = r := by
  rw [cp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

lemma cp_cont : Continuous fun x : ℝ × ℝ => cp x.1 x.2 := by unfold cp; fun_prop

lemma one_lt_cp {r : ℝ} (hr : 0 < r) (θ : ℝ) : 1 < ‖1 + cp r θ‖ ↔ -(r / 2) < Real.cos θ :=
  by
  have h1 : ‖1 + cp r θ‖ ^ 2 = 1 + r * (r + 2 * Real.cos θ) :=
    by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cp, Complex.exp_mul_I, ←
      Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [ofReal_cos, ofReal_sin, add_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
      sin_ofReal_im, I_im, mul_one, sub_self, add_zero, ofReal_im, add_im, cos_ofReal_im,
      mul_im, zero_add, zero_mul, sub_zero, one_im]
    have e1 : (Complex.cos θ).re = Real.cos θ := Complex.cos_ofReal_re θ
    have e2 : (Complex.sin θ).re = Real.sin θ := Complex.sin_ofReal_re θ
    rw [e1]
    rw [e2]
    have := Real.sin_sq_add_cos_sq θ
    linear_combination r ^ 2 * this
  rw [← one_lt_sq_iff₀ (norm_nonneg _), h1]
  constructor
  · intro h
    have : 0 < r + 2 * Real.cos θ := by
      by_contra! h2
      nlinarith
    linarith
  · intro h
    have : 0 < r * (r + 2 * Real.cos θ) := mul_pos hr (by linarith)
    linarith

/-- the angles of the arc outside the unit disk -/
def Ar (r : ℝ) : Set ℝ := {θ | θ ∈ Ioo (-π) π ∧ 1 < ‖1 + cp r θ‖}

lemma Ar_open (r : ℝ) : IsOpen (Ar r) := by
  have h : IsOpen {θ : ℝ | 1 < ‖1 + cp r θ‖} := isOpen_lt continuous_const (by unfold cp; fun_prop)
  exact isOpen_Ioo.inter h

lemma Ar_conn {r : ℝ} (hr : 0 < r) : (Ar r).OrdConnected :=
  by
  refine ⟨fun a ha b hb θ hθ => ⟨⟨ha.1.1.trans_le hθ.1, hθ.2.trans_lt hb.1.2⟩, ?_⟩⟩
  rw [one_lt_cp hr]
  have h1 := (one_lt_cp hr a).1 ha.2
  have h2 := (one_lt_cp hr b).1 hb.2
  rw [← Real.cos_abs] at h1 h2 ⊢
  have ha' : |a| ≤ π := abs_le.2 ⟨ha.1.1.le, ha.1.2.le⟩
  have hb' : |b| ≤ π := abs_le.2 ⟨hb.1.1.le, hb.1.2.le⟩
  rcases le_total |a| |b| with h | h
  · exact
      h2.trans_le
        (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hb'
          ((abs_le_max_abs_abs hθ.1 hθ.2).trans (max_le h le_rfl)))
  · exact
      h1.trans_le
        (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ha'
          ((abs_le_max_abs_abs hθ.1 hθ.2).trans (max_le le_rfl h)))

/-- the outside of the unit disk, seen from the point `1` of the circle -/
def Os : Set ℂ := {z | 1 < ‖1 + z‖}

lemma Os_open : IsOpen Os := isOpen_lt continuous_const (by fun_prop)

lemma lint_inv {r₁ c : ℝ} (hr : 0 < r₁) (hc : 0 < c) :
    ∫⁻ r in Ioo 0 r₁, ENNReal.ofReal (c / r) = ⊤ :=
  by
  by_contra h
  have hm : AEStronglyMeasurable (fun r : ℝ => c / r) (volume.restrict (Ioo 0 r₁)) :=
    (measurable_const.div measurable_id).aestronglyMeasurable
  have h1 : IntegrableOn (fun r : ℝ => c / r) (Ioo 0 r₁) :=
    by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => (div_pos hc hr.1).le)]
    exact lt_top_iff_ne_top.2 h
  have h2 : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo 0 r₁) :=
    by
    have := h1.const_mul c⁻¹
    refine this.congr (Eventually.of_forall fun r => ?_)
    simp only; field_simp
  have h3 : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 0 r₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le]; exact h2
  rw [intervalIntegrable_inv_iff] at h3
  rcases h3 with h3 | h3
  · exact hr.ne h3
  · exact h3 left_mem_uIcc

/-- Cauchy-Schwarz on a set of measure at most `2π` -/
lemma cs {f : ℝ → ℝ≥0∞} (hf : Measurable f) {ε : ℝ≥0∞} {S : Set ℝ} (hS : S ⊆ Ioo (-π) π)
    (h : ε ≤ ∫⁻ θ in S, f θ) : ε ^ 2 ≤ ENNReal.ofReal (2 * π) * ∫⁻ θ in S, f θ ^ 2 :=
  by
  have h1 :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two
      hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at h1
  have h2 : volume S ≤ ENNReal.ofReal (2 * π) :=
    (measure_mono hS).trans
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have h3 := h.trans h1
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / (2 : ℝ))) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc
    ε ^ 2 ≤ ((∫⁻ θ in S, f θ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * volume S ^ (1 / (2 : ℝ))) ^ 2 :=
      by gcongr
    _ = (∫⁻ θ in S, f θ ^ (2 : ℝ)) * volume S := by rw [mul_pow, hsq, hsq]
    _ ≤ (∫⁻ θ in S, f θ ^ (2 : ℝ)) * ENNReal.ofReal (2 * π) := by gcongr
    _ = _ := by
      rw [mul_comm]; congr 1
      refine lintegral_congr fun θ => ?_
      rw [← ENNReal.rpow_natCast]; norm_num

variable {ψ : ℂ → ℂ}

open Classical in
/-- `|ψ'|` outside the disk, `0` elsewhere -/
noncomputable def dn (ψ : ℂ → ℂ) (z : ℂ) : ℝ := if z ∈ Os then ‖deriv ψ z‖ else 0

lemma dn_meas (hψ : DifferentiableOn ℂ ψ Os) : Measurable (dn ψ) := by
  classical
  have h1 : ContinuousOn (fun z => ‖deriv ψ z‖) Os := (hψ.deriv Os_open).continuousOn.norm
  exact h1.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const Os_open.measurableSet

/-- **Length-area** [Jas26b, Section 12.4]: "by the Cauchy-Schwarz inequality and the finite area
of the image near the circle, we may take a sequence of lengths tending to `0`". -/
theorem length_area (hψ : DifferentiableOn ℂ ψ Os) (hi : InjOn ψ Os) {r₁ M : ℝ} (hr₁ : 0 < r₁)
    (hM : ∀ z ∈ Os, ‖z‖ < r₁ → ‖ψ z‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r < r₁ ∧ ∫⁻ θ in Ar r, ENNReal.ofReal (r * dn ψ (cp r θ)) < ENNReal.ofReal ε := by
  by_contra! hcon
  have hm := dn_meas hψ
  -- the area
  set g : ℂ → ℝ≥0∞ := (ball (0 : ℂ) r₁).indicator fun z => ENNReal.ofReal (dn ψ z ^ 2) with hg
  have hgm : Measurable g := (ENNReal.measurable_ofReal.comp (hm.pow_const 2)).indicator
      measurableSet_ball
  have harea : ∫⁻ z, g z ≠ ⊤ := by
    have hO : IsOpen (Os ∩ ball 0 r₁) := Os_open.inter isOpen_ball
    have h1 := MLC.Cyl.volume_image hO (hψ.mono inter_subset_left) (hi.mono inter_subset_left)
    have h2 : ∫⁻ z, g z = ∫⁻ z in Os ∩ ball 0 r₁, ENNReal.ofReal (‖deriv ψ z‖ ^ 2) := by
      rw [← lintegral_indicator hO.measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases h3 : z ∈ ball (0 : ℂ) r₁ <;> by_cases h4 : z ∈ Os <;> simp [hg, dn, h3, h4,
          indicator, -mem_ball]
    rw [h2, ← h1]
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : ℂ)) (r := M)).ne
        (measure_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 (hM z hz.1 (mem_ball_zero_iff.1 hz.2))
  -- polar coordinates
  have hpol := Complex.lintegral_comp_polarCoord_symm g
  have hsub : Ioo (0 : ℝ) r₁ ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact prod_mono Ioo_subset_Ioi_self subset_rfl
  have hpt : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = cp p.1 p.2 := fun p => by
    rw [Complex.polarCoord_symm_apply, cp, Complex.exp_mul_I]; push_cast; ring
  have h1 : ∫⁻ p in Ioo (0 : ℝ) r₁ ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * g (cp p.1 p.2) ≤ ∫⁻ z,
      g z := by
    rw [← hpol]
    refine (lintegral_mono_set hsub).trans (le_of_eq (lintegral_congr fun p => ?_))
    rw [hpt, smul_eq_mul]
  have hmp : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (cp p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hgm.comp cp_cont.measurable)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmp.aemeasurable] at h1
  refine harea (top_le_iff.1 (le_trans ?_ h1))
  rw [← lint_inv hr₁ (show 0 < ε ^ 2 / (2 * π) by positivity)]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hr.1
  have hfm : Measurable fun θ : ℝ => ENNReal.ofReal (r * dn ψ (cp r θ)) :=
    ENNReal.measurable_ofReal.comp ((hm.comp (by unfold cp; fun_prop : Continuous fun θ : ℝ => cp
        r θ).measurable).const_mul r)
  have h2 := cs hfm (S := Ar r) (fun θ hθ => hθ.1) (hcon r hr0 hr.2)
  have h3 : ∫⁻ θ in Ar r, ENNReal.ofReal (r * dn ψ (cp r θ)) ^ 2 ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo
      (-π) π, ENNReal.ofReal r * g (cp r θ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_set (fun θ hθ => hθ.1 : Ar r ⊆ Ioo (-π) π)).trans (le_of_eq
        (lintegral_congr fun θ => ?_))
    have h4 : cp r θ ∈ ball (0 : ℂ) r₁ := by rw [mem_ball_zero_iff, norm_cp hr0.le]; exact hr.2
    rw [hg, indicator_of_mem h4, ENNReal.ofReal_mul hr0.le, mul_pow, sq (ENNReal.ofReal r),
        mul_assoc]
    congr 2
    rw [ENNReal.ofReal_pow]
    unfold dn; split_ifs <;> simp
  have h4 := h2.trans (mul_le_mul_right h3 _)
  have e1 : ENNReal.ofReal (ε ^ 2 / (2 * π) / r) = (ENNReal.ofReal (2 * π * r))⁻¹ * ENNReal.ofReal
      ε ^ 2 := by
    rw [← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_inv_of_pos (by positivity), ←
        ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [e1]
  have e2 : ENNReal.ofReal (2 * π * r) ≠ 0 := by simp only
        [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  calc (ENNReal.ofReal (2 * π * r))⁻¹ * ENNReal.ofReal ε ^ 2
      ≤ (ENNReal.ofReal (2 * π * r))⁻¹ * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * ∫⁻ θ in Ioo
          (-π) π, ENNReal.ofReal r * g (cp r θ))) := by gcongr
    _ = _ := by
      rw [← mul_assoc (ENNReal.ofReal (2 * π)), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
          ENNReal.inv_mul_cancel e2 ENNReal.ofReal_ne_top, one_mul]

/-! ## 4. The connecting arcs -/

variable {K : Set ℂ} {φ Θ : ℂ → ℂ} {v : ℂ}

lemma mul_one_add_norm (hv : ‖v‖ = 1) (z : ℂ) : ‖v * (1 + z)‖ = ‖1 + z‖ := by
  rw [norm_mul, hv, one_mul]

lemma out_diff (X : Ext K φ Θ) (hv : ‖v‖ = 1) : DifferentiableOn ℂ (fun z => φ (v * (1 + z))) Os :=
  X.φ_diff.comp (by fun_prop) fun z hz => by
    change 1 < ‖v * (1 + z)‖; rw [mul_one_add_norm hv]; exact hz

lemma out_inj (X : Ext K φ Θ) (hv : ‖v‖ = 1) : InjOn (fun z => φ (v * (1 + z))) Os :=
  fun x hx y hy h =>
  by
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by rw [hv]; exact one_pos)
  have h1 :=
    X.inj' (by rw [mul_one_add_norm hv]; exact hx) (by rw [mul_one_add_norm hv]; exact hy) h
  exact add_left_cancel (mul_left_cancel₀ hv0 h1)

/-- the angle of a point of the circle of radius `r` about `v`, outside the disk -/
lemma exists_angle (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {p : ℂ} (hp : 1 < ‖p‖)
    (h : ‖p - v‖ = r) : ∃ a ∈ Ar r, p = v * (1 + cp r a) :=
  by
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by rw [hv]; exact one_pos)
  have h1 : ‖(p - v) / v‖ = r := by rw [norm_div, hv, div_one, h]
  have h2 : cp r (arg ((p - v) / v)) = (p - v) / v := by
    have := Complex.norm_mul_exp_arg_mul_I ((p - v) / v); rwa [h1] at this
  have h3 : p = v * (1 + cp r (arg ((p - v) / v))) := by rw [h2]; field_simp; ring
  have h4 := Complex.arg_mem_Ioc ((p - v) / v)
  have h5 : 1 < ‖1 + cp r (arg ((p - v) / v))‖ := by rw [← mul_one_add_norm hv, ← h3]; exact hp
  refine ⟨_, ⟨⟨h4.1, lt_of_le_of_ne h4.2 fun he => ?_⟩, h5⟩, h3⟩
  rw [one_lt_cp hr, he, Real.cos_pi] at h5; linarith

/-- the distance on an arc is at most its length -/
lemma arc_dist {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ Os) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hl : ∫⁻ θ in Ar r, ENNReal.ofReal (r * dn ψ (cp r θ)) < ENNReal.ofReal ε)
    {x b : ℝ} (hx : x ∈ Ar r) (hb : b ∈ Ar r) : ‖ψ (cp r x) - ψ (cp r b)‖ ≤ ε :=
  by
  have hsub : uIcc b x ⊆ Ar r := (Ar_conn hr).uIcc_subset hb hx
  have hO : ∀ θ ∈ Ar r, cp r θ ∈ Os := fun θ hθ => hθ.2
  have hcp : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => cp r θ) (cp r θ * I) θ := fun θ =>
    by
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) (1 * I) θ :=
      (ofRealCLM.hasDerivAt (x := θ)).mul_const I
    have h2 := (HasDerivAt.comp θ (Complex.hasDerivAt_exp _) h1).const_mul (r : ℂ)
    rw [one_mul, ← mul_assoc] at h2; exact h2
  have hd :
    ∀ θ ∈ Ar r, HasDerivAt (fun θ : ℝ => ψ (cp r θ)) (deriv ψ (cp r θ) * (cp r θ * I)) θ :=
    fun θ hθ =>
    HasDerivAt.comp θ (hψ.differentiableAt (Os_open.mem_nhds (hO θ hθ))).hasDerivAt (hcp θ)
  have hcc : Continuous fun θ : ℝ => cp r θ := by unfold cp; fun_prop
  have hdc : ContinuousOn (fun θ : ℝ => deriv ψ (cp r θ) * (cp r θ * I)) (Ar r) :=
    ((hψ.deriv Os_open).continuousOn.comp hcc.continuousOn hO).mul
      (hcc.mul continuous_const).continuousOn
  have h1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := x)
      (fun θ hθ => hd θ (hsub hθ)) (hdc.mono hsub).intervalIntegrable
  rw [← h1, intervalIntegral.norm_intervalIntegral_eq]
  have h2 :=
    eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (uIoc b x)) fun θ : ℝ =>
      deriv ψ (cp r θ) * (cp r θ * I)
  have h3 :
    ∫⁻ θ in uIoc b x, ‖deriv ψ (cp r θ) * (cp r θ * I)‖ₑ ≤
      ∫⁻ θ in Ar r, ENNReal.ofReal (r * dn ψ (cp r θ)) :=
    by
    refine
      le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_uIoc fun θ hθ => ?_))
        (lintegral_mono_set (uIoc_subset_uIcc.trans hsub))
    have h4 := hO θ (hsub (uIoc_subset_uIcc hθ))
    rw [← ofReal_norm, norm_mul, norm_mul, norm_cp hr.le, norm_I, mul_one, dn,
      ite_eq_left h4, mul_comm]
  have h4 := (h2.trans h3).trans hl.le
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at h4

lemma seg_mem {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ uIcc a b := by
  rw [← segment_eq_uIcc, segment_eq_image']
  exact ⟨t, ht, by simp⟩

/--
**The connecting arcs** [Jas26b, Section 12.4]: arbitrarily small circles about the direction `v`
have an outer arc whose image is short.
-/
theorem short_arc (X : Ext K φ Θ) (hv : ‖v‖ = 1) {r₁ ε : ℝ} (hr₁ : 0 < r₁) (hε : 0 < ε) :
    ∃ r,
      0 < r ∧
        r < r₁ ∧
          ∀ p q : ℂ,
            1 < ‖p‖ →
              1 < ‖q‖ →
                ‖p - v‖ = r →
                  ‖q - v‖ = r →
                    ∃ γ : ℝ → ℂ,
                      ContinuousOn γ (Icc 0 1) ∧
                        γ 0 = φ p ∧
                          γ 1 = φ q ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K ∧ ‖γ t - φ q‖ ≤ ε :=
  by
  obtain ⟨M, hM⟩ := X.bdd 3
  have hd := out_diff X hv
  obtain ⟨r, hr, hr2, hl⟩ :=
    length_area hd (out_inj X hv) (r₁ := min r₁ 1) (M := M) (by positivity)
      (fun z hz h =>
        hM _ (by rw [mul_one_add_norm hv]; exact hz)
          (by
            rw [mul_one_add_norm hv]
            have := norm_add_le 1 z
            rw [norm_one] at this
            linarith [h.trans_le (min_le_right _ _)]))
      hε
  refine ⟨r, hr, hr2.trans_le (min_le_left _ _), fun p q hp hq hpv hqv => ?_⟩
  have hr1 := hr2.trans_le (min_le_right _ _)
  obtain ⟨a, ha, rfl⟩ := exists_angle hv hr hr1 hp hpv
  obtain ⟨b, hb, rfl⟩ := exists_angle hv hr hr1 hq hqv
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Ar r := fun t ht =>
    (Ar_conn hr).uIcc_subset ha hb (seg_mem ht)
  have hcc : Continuous fun t : ℝ => cp r (a + t * (b - a)) := by unfold cp; fun_prop
  refine
    ⟨fun t => φ (v * (1 + cp r (a + t * (b - a)))),
      hd.continuousOn.comp hcc.continuousOn fun t ht => (hseg t ht).2, by simp, by simp,
      fun t ht => ⟨?_, ?_⟩⟩
  · exact X.φ_notMem _ (by rw [mul_one_add_norm hv]; exact (hseg t ht).2)
  · exact arc_dist hd hr hε hl (hseg t ht) hb

/-! ## 5. Detours -/

/-- Near the parameter `t` the curve can be replaced by a curve near `J t` that avoids `K`.
-/
def DetourAt (K : Set ℂ) (J : ℝ → ℂ) (t : ℝ) : Prop :=
  ∀ ε > 0,
    ∃ a b : ℝ,
      t - ε < a ∧
        a < t ∧
          t < b ∧
            b < t + ε ∧
              ∃ δ : ℝ → ℂ,
                ContinuousOn δ (Icc a b) ∧
                  δ a = J a ∧ δ b = J b ∧ ∀ u ∈ Icc a b, δ u ∉ K ∧ ‖δ u - J t‖ < ε

/-- both sides of the curve at `t` have the direction `v`: there is a detour ("they can be joined
outside `K` in every neighborhood of `α`") -/
theorem detour_dir (X : Ext K φ Θ) (hv : ‖v‖ = 1) {C : ℝ → ℂ} {t : ℝ} (hc : ∀ᶠ s in 𝓝 t,
    ContinuousAt C s) (hK : ∀ᶠ s in 𝓝[≠] t, C s ∉ K)
    (hd : Tendsto (fun s => Θ (C s)) (𝓝[≠] t) (𝓝 v)) : DetourAt K C t := by
  intro ε hε
  rw [eventually_nhdsWithin_iff] at hK
  have hnear : ∀ᶠ s in 𝓝 t, ‖C s - C t‖ < ε / 2 := by
    have := (hc.self_of_nhds.sub continuousAt_const).norm.eventually_lt_const (u := ε / 2) (v :=
        ‖C t - C t‖) (by simpa using half_pos hε)
    exact this
  obtain ⟨η₀, hη₀, H⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and (hK.and hnear))
  obtain ⟨η, hη, hη2⟩ := exists_between (show 0 < min η₀ ε by positivity)
  have hηη := hη2.trans_le (min_le_left _ _)
  have hηε := hη2.trans_le (min_le_right _ _)
  have hin : ∀ s, |s - t| ≤ η → s ∈ ball t η₀ :=
    fun s hs => by rw [mem_ball, Real.dist_eq]; linarith
  have hD : ∀ s, |s - t| ≤ η → s ≠ t → ContinuousAt (fun s => ‖Θ (C s) - v‖) s ∧ 0 < ‖Θ (C s)
      - v‖ := fun s hs hst => by
    obtain ⟨h1, h2, -⟩ := H s (hin s hs)
    have h3 := h2 hst
    refine ⟨((ContinuousAt.comp (g := Θ) (X.Θ_cont h3) h1).sub continuousAt_const).norm,
        norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)⟩
    have := X.Θ_norm _ h3
    rw [h, hv] at this; exact lt_irrefl _ this
  have hηp : |t + η - t| ≤ η := by rw [add_sub_cancel_left, abs_of_pos hη]
  have hηm : |t - η - t| ≤ η := by rw [show t - η - t = -η by ring, abs_neg, abs_of_pos hη]
  obtain ⟨r, hr, hr2, harc⟩ := short_arc X hv (r₁ := min ‖Θ (C (t + η)) - v‖ ‖Θ (C (t - η)) - v‖)
      (ε := ε / 4)
    (lt_min (hD _ hηp (by linarith)).2 (hD _ hηm (by linarith)).2) (by positivity)
  have hr3 := hr2.trans_le (min_le_left _ _)
  have hr4 := hr2.trans_le (min_le_right _ _)
  have hsm : ∀ᶠ s in 𝓝[≠] t, ‖Θ (C s) - v‖ < r := by
    have := (hd.sub_const v).norm; rw [sub_self, norm_zero] at this
    exact this.eventually_lt_const hr
  -- the crossings
  obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b, t < b ∧ b ≤ t + η ∧ ‖Θ (C b) - v‖ = r := by
    obtain ⟨s, h1, h2⟩ := ((hsm.filter_mono (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ from fun x hx =>
        (ne_of_gt hx : x ≠ t)))).and (Ioo_mem_nhdsGT (show t < t + η by linarith))).exists
    have hcont : ContinuousOn (fun s => ‖Θ (C s) - v‖) (Icc s (t + η)) := fun u hu =>
      (hD u (by rw [abs_of_pos (by linarith [hu.1, h2.1])]; linarith [hu.2]) (by linarith [hu.1,
          h2.1])).1.continuousWithinAt
    obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc h2.2.le hcont ⟨h1.le, hr3.le⟩
    exact ⟨b, h2.1.trans_le hb.1, hb.2, hb'⟩
  obtain ⟨a, ha1, ha2, ha3⟩ : ∃ a, a < t ∧ t - η ≤ a ∧ ‖Θ (C a) - v‖ = r := by
    obtain ⟨s, h1, h2⟩ := ((hsm.filter_mono (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun x hx =>
        (ne_of_lt hx : x ≠ t)))).and (Ioo_mem_nhdsLT (show t - η < t by linarith))).exists
    have hcont : ContinuousOn (fun s => ‖Θ (C s) - v‖) (Icc (t - η) s) := fun u hu =>
      (hD u (by rw [abs_of_neg (by linarith [hu.2, h2.2])]; linarith [hu.1]) (by linarith [hu.2,
          h2.2])).1.continuousWithinAt
    obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc' h2.1.le hcont ⟨h1.le, hr4.le⟩
    exact ⟨a, ha.2.trans_lt h2.2, ha.1, ha'⟩
  have hbη : |b - t| ≤ η := by rw [abs_of_pos (by linarith)]; linarith
  have haη : |a - t| ≤ η := by rw [abs_of_neg (by linarith)]; linarith
  have hbK := (H b (hin b hbη)).2.1 hb1.ne'
  have haK := (H a (hin a haη)).2.1 ha1.ne
  obtain ⟨γ, g1, g2, g3, g4⟩ := harc _ _ (X.Θ_norm _ haK) (X.Θ_norm _ hbK) ha3 hb3
  rw [X.φ_Θ _ haK] at g2
  rw [X.φ_Θ _ hbK] at g3 g4
  have hab : 0 < b - a := by linarith
  have hm : ∀ u ∈ Icc a b, (u - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨div_nonneg (by linarith [hu.1]) hab.le, (div_le_one hab).2 (by linarith [hu.2])⟩
  refine ⟨a, b, by linarith, ha1, hb1, by linarith, fun u => γ ((u - a)
      / (b - a)), g1.comp (by fun_prop) hm, by simpa using g2,
      by change γ ((b - a) / (b - a)) = C b; rw [div_self hab.ne']; exact g3,
    fun u hu => ⟨(g4 _ (hm u hu)).1, ?_⟩⟩
  have h1 := (g4 _ (hm u hu)).2
  have h2 := (H b (hin b hbη)).2.2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (γ ((u - a) / (b - a))) (C b) (C t)
  simp only; linarith

/--
**Lifting a detour** by a local inverse of `G = F^l` ("Lifting these connecting arcs to `x` gives
the same at `x`, by invariance")
-/
theorem detour_lift {G : ℂ → ℂ} {J : ℝ → ℂ} {t : ℝ} (hG : AnalyticAt ℂ G (J t))
    (hG' : deriv G (J t) ≠ 0) (hGK : ∀ z ∈ K, G z ∈ K) (hJ : ContinuousAt J t)
    (h : DetourAt K (fun s => G (J s)) t) : DetourAt K J t :=
  by
  intro ε hε
  obtain ⟨S, s1, s2, -, s3, s4⟩ := MLC.SatRoot.exists_inverse hG hG'
  have hSc : ∀ᶠ w in 𝓝 (G (J t)), ContinuousAt S w :=
    s1.eventually_analyticAt.mono fun w hw => hw.continuousAt
  have hSn : ∀ᶠ w in 𝓝 (G (J t)), ‖S w - J t‖ < ε :=
    by
    have :=
      (s1.continuousAt.sub continuousAt_const).norm.eventually_lt_const (u := ε) (v :=
        ‖S (G (J t)) - J t‖) (by rw [s2, sub_self, norm_zero]; exact hε)
    exact this
  obtain ⟨ε₁, hε₁, H1⟩ := Metric.eventually_nhds_iff_ball.1 (s4.and (hSc.and hSn))
  obtain ⟨ε₂, hε₂, H2⟩ := Metric.eventually_nhds_iff_ball.1 (hJ.eventually s3)
  obtain ⟨a, b, h1, h2, h3, h4, δ, d1, d2, d3, d4⟩ := h (min ε (min ε₁ ε₂)) (by positivity)
  have e0 := min_le_left ε (min ε₁ ε₂)
  have e1 := (min_le_right ε (min ε₁ ε₂)).trans (min_le_left _ _)
  have e2 := (min_le_right ε (min ε₁ ε₂)).trans (min_le_right _ _)
  have hin : ∀ u ∈ Icc a b, δ u ∈ ball (G (J t)) ε₁ := fun u hu => by
    rw [mem_ball_iff_norm]; exact (d4 u hu).2.trans_le e1
  refine
    ⟨a, b, by linarith, h2, h3, by linarith, fun u => S (δ u), fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := S) (H1 _ (hin u hu)).2.1 (d1 u hu), ?_, ?_,
      fun u hu => ⟨fun hk => (d4 u hu).1 ?_, (H1 _ (hin u hu)).2.2⟩⟩
  · simp only [d2];
    exact H2 a (by rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  · simp only [d3];
    exact H2 b (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  · have := hGK _ hk
    rwa [(H1 _ (hin u hu)).1] at this

/-! ## 6. Replacing the meeting points by detours -/

variable {F φ Θ : ℂ → ℂ} {K D D' : Set ℂ}

lemma DetourAt.congr {J J' : ℝ → ℂ} {t : ℝ} (h : DetourAt K J t) (he : J =ᶠ[𝓝 t] J') :
    DetourAt K J' t := by
  intro ε hε
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff_ball.1 he
  obtain ⟨a, b, h1, h2, h3, h4, δ, d1, d2, d3, d4⟩ := h (min ε η) (lt_min hε hη)
  have e1 := min_le_left ε η
  have e2 := min_le_right ε η
  refine
    ⟨a, b, by linarith, h2, h3, by linarith, δ, d1, ?_, ?_, fun u hu => ⟨(d4 u hu).1, ?_⟩⟩
  · rw [d2]; exact H a (by rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  · rw [d3]; exact H b (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  · rw [← H t (mem_ball_self hη)]; exact (d4 u hu).2.trans_le e1

open Classical in
/-- `J` with the part on `[a,b]` replaced by `δ` -/
noncomputable def repl (J δ : ℝ → ℂ) (a b : ℝ) (u : ℝ) : ℂ := if u ∈ Icc a b then δ u else J u

lemma repl_cont {J δ : ℝ → ℂ} {a b : ℝ} (hJ : ContinuousOn J (Icc 0 1))
    (hδ : ContinuousOn δ (Icc a b)) (h1 : δ a = J a) (h2 : δ b = J b) (hab : a < b) :
    ContinuousOn (repl J δ a b) (Icc 0 1) := by
  classical
  have hfr : frontier (Icc a b) = { a, b } := frontier_Icc hab.le
  refine
    ContinuousOn.if (p := fun u => u ∈ Icc a b) (f := δ) (g := J) (fun u hu => ?_)
      (hδ.mono fun u hu => ?_) (hJ.mono inter_subset_left)
  · have h3 : u ∈ frontier (Icc a b) := hu.2
    rw [hfr] at h3
    rcases h3 with h | h
    · rw [h, h1]
    · rw [mem_singleton_iff.1 h, h2]
  · have h3 : u ∈ closure (Icc a b) := hu.2
    rwa [isClosed_Icc.closure_eq] at h3

/--
a change of the curve inside a ball does not change the winding number about the points outside
the ball
-/
lemma wind_repl {J δ : ℝ → ℂ} {a b η : ℝ} {p x : ℂ} (hJ : ContinuousOn J (Icc 0 1))
    (h01 : J 0 = J 1) (hδ : ContinuousOn δ (Icc a b)) (h1 : δ a = J a) (h2 : δ b = J b)
    (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) (hJb : ∀ u ∈ Icc a b, J u ∈ ball p η)
    (hδb : ∀ u ∈ Icc a b, δ u ∈ ball p η) (hx : x ∉ ball p η)
    (hxJ : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ x) : wind (repl J δ a b) x = wind J x :=
  by
  have hc := repl_cont hJ hδ h1 h2 hab
  have h5 :
    ∀ {f : ℝ → ℂ},
      ContinuousOn f (Icc 0 1) → ContinuousOn (fun z : ℂ => f z.im) (Icc 0 1 ×ℂ Icc 0 1) :=
    fun hf => hf.comp continuous_im.continuousOn fun _ hz => hz.2
  have e0 : repl J δ a b 0 = J 0 := by
    rw [repl, ite_eq_right (fun h => absurd h.1 (not_le.2 h0a))]
  have e1 : repl J δ a b 1 = J 1 := by
    rw [repl, ite_eq_right (fun h => absurd h.2 (not_le.2 hb1))]
  refine (FreeHtpy.wind_eq (Y := { x }ᶜ) ?_ (by simp)).symm
  refine
    ⟨fun z => J z.im + (z.re : ℂ) * (repl J δ a b z.im - J z.im), ?_, fun z hz => ?_,
      fun t ht => by simp, fun t ht => by simp, fun s hs => by simp [e0, e1, h01]⟩
  · exact
      (h5 hJ).add
        ((by fun_prop : Continuous fun z : ℂ => (z.re : ℂ)).continuousOn.mul
          ((h5 hc).sub (h5 hJ)))
  · obtain ⟨hz1, hz2⟩ := hz
    have hz1' : z.re ∈ Icc (0 : ℝ) 1 := hz1
    have hz2' : z.im ∈ Icc (0 : ℝ) 1 := hz2
    simp only [mem_compl_iff, mem_singleton_iff]
    by_cases h : z.im ∈ Icc a b
    · intro he
      refine hx (he ▸ ?_)
      rw [repl, ite_eq_left h]
      have := (convex_ball p η).add_smul_sub_mem (hJb _ h) (hδb _ h) hz1'
      rwa [Complex.real_smul] at this
    · rw [repl, ite_eq_right h, sub_self, mul_zero, add_zero]; exact hxJ _ hz2'

/--
**The winding argument** [Jas26b, Section 12.4]: "If a point of `K` lay outside, we would replace
small neighborhoods of all the meeting points on the curve by these detours,
keeping the winding numbers about this point and about `z₁`. These are different, which
contradicts the connectedness of `K`."
-/
theorem wind_detours (hK : IsPreconnected K) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (T : Finset ℝ) :
    ∀ J : ℝ → ℂ,
      ContinuousOn J (Icc 0 1) →
        J 0 = J 1 →
          (∀ t ∈ T, t ∈ Ioo (0 : ℝ) 1) →
            (∀ t ∈ Icc (0 : ℝ) 1, J t ∈ K → t ∈ T) →
              (∀ t ∈ T, DetourAt K J t) →
                (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ x) →
                  (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ y) → wind J x = wind J y :=
  by
  classical
    induction T using Finset.induction_on with
  | empty =>
    exact fun J hJ h01 _ h _ _ _ =>
      wind_const hJ h01 hK (fun q hq t ht he => by simpa using h t ht (he ▸ hq)) hx hy
  | insert t T htT ih =>
    intro J hJ h01 hT hm hd hJx hJy
    have ht := hT t (Finset.mem_insert_self t T)
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    set η := min ‖x - J t‖ ‖y - J t‖ with hη
    have hη0 : 0 < η :=
      lt_min (norm_pos_iff.2 (sub_ne_zero.2 (hJx t htI).symm))
        (norm_pos_iff.2 (sub_ne_zero.2 (hJy t htI).symm))
    have hxb : x ∉ ball (J t) η := fun h =>
      absurd (mem_ball_iff_norm.1 h) (not_lt.2 (min_le_left _ _))
    have hyb : y ∉ ball (J t) η := fun h =>
      absurd (mem_ball_iff_norm.1 h) (not_lt.2 (min_le_right _ _))
    have h1 : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 ∧ J s ∈ ball (J t) η ∧ s ∈ ((T : Set ℝ))ᶜ :=
      (show ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhds ht.1 ht.2).and
        (((hJ.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually (ball_mem_nhds _ hη0)).and
          (show ∀ᶠ s in 𝓝 t, s ∈ ((T : Set ℝ))ᶜ from
            T.finite_toSet.isClosed.isOpen_compl.mem_nhds htT))
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨a, b, a1, a2, b1, b2, δ, d1, d2, d3, d4⟩ :=
      hd t (Finset.mem_insert_self t T) (min r η) (lt_min hr hη0)
    have er := min_le_left r η
    have eη := min_le_right r η
    have hin : ∀ u ∈ Icc a b, u ∈ ball t r := fun u hu => by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hab := a2.trans b1
    have ha0 := (H a (hin a ⟨le_rfl, hab.le⟩)).1.1
    have hb1 := (H b (hin b ⟨hab.le, le_rfl⟩)).1.2
    have hJb : ∀ u ∈ Icc a b, J u ∈ ball (J t) η := fun u hu => (H u (hin u hu)).2.1
    have hδb : ∀ u ∈ Icc a b, δ u ∈ ball (J t) η := fun u hu =>
      mem_ball_iff_norm.2 ((d4 u hu).2.trans_le eη)
    have hoff :
      ∀ z ∈ K, (∀ s ∈ Icc (0 : ℝ) 1, J s ≠ z) → ∀ s ∈ Icc (0 : ℝ) 1, repl J δ a b s ≠ z :=
      fun z hz hJz s hs => by
      rw [repl]; split_ifs with h
      · exact fun he => (d4 s h).1 (he ▸ hz)
      · exact hJz s hs
    rw [← wind_repl hJ h01 d1 d2 d3 ha0 hab hb1 hJb hδb hxb hJx, ←
      wind_repl hJ h01 d1 d2 d3 ha0 hab hb1 hJb hδb hyb hJy]
    refine
      ih _ (repl_cont hJ d1 d2 d3 hab) ?_ (fun s hs => hT s (Finset.mem_insert_of_mem hs))
        (fun s hs hk => ?_) (fun s hs => ?_) (hoff x hx hJx) (hoff y hy hJy)
    · rw [repl, repl, ite_eq_right (fun h => absurd h.1 (not_le.2 ha0)),
        ite_eq_right (fun h => absurd h.2 (not_le.2 hb1)), h01]
    · rw [repl] at hk
      split_ifs at hk with h
      · exact absurd hk (d4 s h).1
      · rcases Finset.mem_insert.1 (hm s hs hk) with rfl | h2
        · exact absurd ⟨a2.le, b1.le⟩ h
        · exact h2
    · have hsn : s ∉ Icc a b := fun h => (H s (hin s h)).2.2 hs
      refine (hd s (Finset.mem_insert_of_mem hs)).congr ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hsn] with u hu
      rw [repl, ite_eq_right hu]

/-! ## 7. The data of Section 12.3, and the containment -/

/--
the closed bounded side of the closed curve `J`: the curve with the points about which it winds
-/
def side (J : ℝ → ℂ) : Set ℂ :=
  {x | x ∈ J '' Icc 0 1 ∨ wind J x ≠ 0}

/-- **What Section 12.3 has to supply about the transported curve** `J = h(Γ_l)` at `c = ψ_H(μ)`,
`F = f_c^n`. `R false`, `R true` are the two rays of `h(Γ₀)` at `α`, with the parameter
`t` such that `F` lowers it by `1` (potential `G₀ 2^{-nt}`). `T` is a finite set that contains the
parameters at which `J` meets `K`. The conditions at the points of `T` are only asked for the
points in `K`. -/
structure Marked (F : ℂ → ℂ) (K : Set ℂ) (α : ℂ) (R : Bool → ℝ → ℂ) (l : ℕ) (J : ℝ → ℂ)
    (T : Set ℝ) : Prop where
  /-- the vertex is in `K` -/
  vertex : α ∈ K
  ray_cont : ∀ b, ContinuousOn (R b) (Ici 0)
  /-- the rays avoid `K` -/
  ray_off : ∀ b, ∀ t ≥ 0, R b t ∉ K
  /-- the rays are fixed by `F` -/
  ray_fix : ∀ b, ∀ t ≥ 0, F (R b (t + 1)) = R b t
  /-- the rays land at `α` -/
  ray_land : ∀ b, Tendsto (R b) atTop (𝓝 α)
  cont : ContinuousOn J (Icc 0 1)
  closed : J 0 = J 1
  fin : T.Finite
  /-- the base point of the curve is on a cap or inside a ray -/
  base : T ⊆ Ioo 0 1
  /-- `K` meets the curve only at the landing points -/
  meet : ∀ t ∈ Icc (0 : ℝ) 1, J t ∈ K → t ∈ T
  /-- `F^l` maps the landing points to `α` -/
  land : ∀ t ∈ T, J t ∈ K → F^[l] (J t) = α
  /-- `F^l` is univalent near the landing points -/
  univ : ∀ t ∈ T, J t ∈ K → deriv F^[l] (J t) ≠ 0
  /-- before a landing point the curve runs in a lift of one of the rays -/
  left : ∀ t ∈ T, J t ∈ K → ∃ b, ∀ᶠ s in 𝓝[<] t, F^[l] (J s) ∈ R b '' Ici 0
  /-- after a landing point the curve runs in a lift of one of the rays -/
  right : ∀ t ∈ T, J t ∈ K → ∃ b, ∀ᶠ s in 𝓝[>] t, F^[l] (J s) ∈ R b '' Ici 0

/--
a curve that runs in the ray `R` and tends to its landing point has the direction of the ray
-/
lemma dir_of_ray {α v : ℂ} {R C : ℝ → ℂ} (hα : α ∈ K) (hR : ContinuousOn R (Ici 0))
    (hRK : ∀ t ≥ 0, R t ∉ K) (hv : Tendsto (fun t => Θ (R t)) atTop (𝓝 v)) {l : Filter ℝ}
    (hC : Tendsto C l (𝓝 α)) (hCR : ∀ᶠ s in l, C s ∈ R '' Ici 0) :
    Tendsto (fun s => Θ (C s)) l (𝓝 v) :=
  by
  intro U hU
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hv hU)
  have hc : IsCompact (R '' Icc 0 M) :=
    isCompact_Icc.image_of_continuousOn (hR.mono Icc_subset_Ici_self)
  have hn : α ∉ R '' Icc 0 M := by rintro ⟨t, ht, h⟩; exact hRK t ht.1 (h ▸ hα)
  change ∀ᶠ s in l, Θ (C s) ∈ U
  filter_upwards [hC (hc.isClosed.isOpen_compl.mem_nhds hn), hCR] with s h1 h2
  obtain ⟨t, ht, he⟩ := h2
  rw [← he]
  refine hM t (le_of_not_ge fun h => h1 ⟨t, ⟨ht, h⟩, he⟩)

/--
"**They can be joined outside `K` in every neighborhood of `α`** ... Lifting these connecting arcs
to `x` gives the same at `x`, by invariance."
-/
theorem Marked.detour {α : ℂ} {R : Bool → ℝ → ℂ} {l : ℕ} {J : ℝ → ℂ} {T : Set ℝ}
    (M : Marked F K α R l J T) (Y : Dyn F K D D') (X : Ext K φ Θ) {t : ℝ} (ht : t ∈ T)
    (hK : J t ∈ K) : DetourAt K J t :=
  by
  obtain ⟨v, hv, hdir⟩ := direction X Y
  have hF : Differentiable ℂ F^[l] := Y.F_diff.iterate l
  have ht01 := M.base ht
  have hJt := M.cont.continuousAt (Icc_mem_nhds ht01.1 ht01.2)
  have hKl : ∀ z ∈ K, F^[l] z ∈ K := fun z hz =>
    (show MapsTo F K K from Y.K_inv).iterate l hz
  refine detour_lift (hF.analyticAt _) (M.univ t ht hK) hKl hJt ?_
  have hC : Tendsto (fun s => F^[l] (J s)) (𝓝 t) (𝓝 α) := by
    rw [← M.land t ht hK]; exact ContinuousAt.comp (g := F^[l]) hF.continuous.continuousAt hJt
  obtain ⟨b, hb⟩ := M.left t ht hK
  obtain ⟨b', hb'⟩ := M.right t ht hK
  have hD := fun b =>
    hdir α (R b) M.vertex (M.ray_cont b) (M.ray_off b) (M.ray_fix b) (M.ray_land b)
  have hsp : 𝓝[≠] t = 𝓝[<] t ⊔ 𝓝[>] t := by rw [← nhdsWithin_union, Iio_union_Ioi]
  refine detour_dir X hv ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhds ht01.1 ht01.2] with s hs
    exact
      ContinuousAt.comp (g := F^[l]) hF.continuous.continuousAt
        (M.cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
  · rw [hsp, eventually_sup]
    refine ⟨hb.mono ?_, hb'.mono ?_⟩ <;>
      · rintro s ⟨τ, hτ, he⟩
        simp only [← he]; exact M.ray_off _ τ hτ
  · rw [hsp, tendsto_sup]
    exact
      ⟨dir_of_ray M.vertex (M.ray_cont b) (M.ray_off b) (hD b)
          (hC.mono_left nhdsWithin_le_nhds) hb,
        dir_of_ray M.vertex (M.ray_cont b') (M.ray_off b') (hD b')
          (hC.mono_left nhdsWithin_le_nhds) hb'⟩

/--
**Containment** [Jas26b, Section 12.4]: "the small filled Julia set `K` lies in the closed bounded
side of `h(Γ_l)`, without any assumption of local connectivity." `z₁` is the critical value.
-/
theorem containment {α : ℂ} {R : Bool → ℝ → ℂ} {l : ℕ} {J : ℝ → ℂ} {T : Set ℝ}
    (M : Marked F K α R l J T) (Y : Dyn F K D D') (X : Ext K φ Θ) {z₁ : ℂ} (hz : z₁ ∈ K)
    (hzJ : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z₁) (hw : wind J z₁ ≠ 0) : K ⊆ side J := by
  classical
  intro x hx
  by_cases h : x ∈ J '' Icc 0 1
  · exact Or.inl h
  refine Or.inr ?_
  have hfin : {t | t ∈ T ∧ J t ∈ K}.Finite := M.fin.subset fun t ht => ht.1
  rw [wind_detours Y.conn.isPreconnected hx hz hfin.toFinset J M.cont M.closed
      (fun t ht => M.base (by simpa using ht : t ∈ T ∧ J t ∈ K).1)
      (fun t ht hk => by simpa using ⟨M.meet t ht hk, hk⟩) (fun t ht => ?_)
      (fun t ht he => h ⟨t, ht, he⟩) hzJ]
  · exact hw
  · obtain ⟨h1, h2⟩ : t ∈ T ∧ J t ∈ K := by simpa using ht
    exact M.detour Y X h1 h2

/-! ## 8. The closed side of a simple closed curve -/

/-- a homeomorphism of the plane keeps a nonzero winding number nonzero -/
theorem wind_homeo (H : ℂ ≃ₜ ℂ) {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) {z : ℂ}
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z) (hw : wind J z ≠ 0) :
    wind (fun t => H (J t)) (H z) ≠ 0 := by
  intro h0
  have hJ' : ContinuousOn (fun t => H (J t)) (Icc 0 1) := H.continuous.comp_continuousOn hJ
  obtain ⟨L, h1, h2⟩ := exists_log_path hJ' (q := H z) fun t ht h => hz t ht (H.injective h)
  have h3 := wind_eq h1 h2
  rw [h0, mul_zero, sub_eq_zero] at h3
  have h4 : FreeHtpy {H z}ᶜ (fun t => H (J t)) (fun _ => H z + 1) :=
    by
    refine
      ⟨fun w => H z + exp ((1 - (w.re : ℂ)) * L w.im), ?_, fun w _ => by simp, fun t ht =>
        by simp [h2 t ht], fun t ht => by simp, fun s hs => by simp [h3]⟩
    have h5 : ContinuousOn (fun w : ℂ => L w.im) (Icc 0 1 ×ℂ Icc 0 1) :=
      h1.comp continuous_im.continuousOn fun _ hw => hw.2
    exact
      continuousOn_const.add
        (((by fun_prop : Continuous fun w : ℂ => 1 - (w.re : ℂ)).continuousOn.mul h5).cexp)
  have h5 :=
    h4.map (f := H.symm) (Y' := { z }ᶜ) H.symm.continuous fun w hw hc =>
      hw (by rw [mem_singleton_iff] at hc ⊢; rw [← hc, H.apply_symm_apply])
  have h6 := h5.wind_eq (x := z) (by simp)
  simp only [H.symm_apply_apply] at h6
  refine hw (h6.trans ?_)
  set q := H.symm (H z + 1) with hq
  have hqz : q - z ≠ 0 :=
    sub_ne_zero.2 fun h =>
      by
      have h7 : H z + 1 = H z := by have := congrArg H h; rwa [hq, H.apply_symm_apply] at this
      simp at h7
  have h7 :=
    wind_eq (J := fun _ => q) (q := z) (L := fun _ => log (q - z)) continuousOn_const
      fun t _ => exp_log hqz
  rw [sub_self] at h7
  exact (mul_eq_zero.1 h7.symm).resolve_left two_pi_I_ne_zero

lemma isPreconnected_out : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  have h1 : {w : ℂ | 1 < ‖w‖} = exp '' {z : ℂ | 0 < z.re} := by
    ext w; constructor
    · intro hw
      have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
      exact ⟨log w, by rw [mem_ofPred_eq, log_re]; exact Real.log_pos hw, exp_log h0⟩
    · rintro ⟨z, hz, rfl⟩; rw [mem_ofPred_eq, Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hz
  rw [h1]
  exact (convex_halfSpace_re_gt 0).isPreconnected.image _ continuous_exp.continuousOn

/--
the closed bounded side is the image of the closed disk under a homeomorphism of the plane that
maps the circle to the curve
-/
theorem side_eq {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) (g : ℂ ≃ₜ ℂ)
    (hg : g '' sphere 0 1 = J '' Icc 0 1) {z : ℂ} (hz : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z)
    (hw : wind J z ≠ 0) : side J = g '' closedBall 0 1 :=
  by
  have hoff : ∀ q : ℂ, ‖q‖ ≠ 1 → ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ g q := fun q hq t ht he =>
    by
    obtain ⟨y, hy, hy'⟩ : J t ∈ g '' sphere 0 1 := hg ▸ mem_image_of_mem J ht
    rw [he] at hy'
    rw [g.injective hy', mem_sphere_zero_iff_norm] at hy; exact hq hy
  have hext : ∀ q : ℂ, 1 < ‖q‖ → wind J (g q) = 0 :=
    by
    have hc : IsPreconnected (g '' {w : ℂ | 1 < ‖w‖}) :=
      isPreconnected_out.image _ g.continuous.continuousOn
    obtain ⟨B, hB⟩ :=
      ((isCompact_closedBall (0 : ℂ) 1).image g.continuous).isBounded.exists_norm_le
    obtain ⟨B', hB'⟩ := (isCompact_Icc.image_of_continuousOn hJ).isBounded.exists_norm_le
    set p : ℂ := ((|B| + |B'| + 1 : ℝ) : ℂ) with hp
    have hpn : ‖p‖ = |B| + |B'| + 1 := by
      rw [hp, norm_real, Real.norm_of_nonneg (by positivity)]
    have hp1 : 1 < ‖g.symm p‖ := by
      by_contra! hc'
      have := hB (g (g.symm p)) (mem_image_of_mem g (by simpa using hc'))
      rw [g.apply_symm_apply, hpn] at this
      linarith [le_abs_self B, abs_nonneg B']
    have h2 : wind J p = 0 :=
      wind_far hJ h01 fun t ht =>
        by
        have := hB' _ (mem_image_of_mem J ht)
        rw [hpn]; linarith [le_abs_self B', abs_nonneg B]
    intro q hq
    rw [← h2]
    refine
      wind_const hJ h01 hc ?_ (mem_image_of_mem g hq) ⟨g.symm p, hp1, g.apply_symm_apply p⟩
    rintro _ ⟨q', hq', rfl⟩ t ht
    exact hoff q' (ne_of_gt hq') t ht
  have hzb : ‖g.symm z‖ < 1 := by
    by_contra! h
    rcases h.lt_or_eq with h | h
    · exact hw (by have := hext _ h; rwa [g.apply_symm_apply] at this)
    · obtain ⟨t, ht, he⟩ : z ∈ J '' Icc 0 1 :=
        hg ▸ ⟨g.symm z, by simpa using h.symm, g.apply_symm_apply z⟩
      exact hz t ht he
  have hint : ∀ q : ℂ, ‖q‖ < 1 → wind J (g q) = wind J z := fun q hq =>
    by
    refine
      wind_const hJ h01
        (((convex_ball (0 : ℂ) 1).isPreconnected).image g g.continuous.continuousOn) ?_
        (mem_image_of_mem g (by simpa using hq))
        ⟨g.symm z, by simpa using hzb, g.apply_symm_apply z⟩
    rintro _ ⟨q', hq', rfl⟩ t ht
    exact hoff q' (ne_of_lt (by simpa using hq')) t ht
  ext x
  constructor
  · rintro (h | h)
    · rw [← hg] at h; exact image_mono sphere_subset_closedBall h
    · refine ⟨g.symm x, ?_, g.apply_symm_apply x⟩
      rw [mem_closedBall_zero_iff]
      by_contra! hc
      have := hext _ hc
      rw [g.apply_symm_apply] at this; exact h this
  · rintro ⟨q, hq, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h | h
    · exact Or.inr (by rw [hint q h]; exact hw)
    · exact Or.inl (hg ▸ mem_image_of_mem g (by simpa using h))

/-- the closed side is a full continuum -/
theorem side_facts (hS : Schoenflies) {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1))
    (h01 : J 0 = J 1) (hi : InjOn J (Ico 0 1)) {z : ℂ} (hz : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z)
    (hw : wind J z ≠ 0) :
    IsCompact (side J) ∧
      IsConnected (side J) ∧ IsPreconnected (side J)ᶜ ∧ (side J).Nontrivial :=
  by
  obtain ⟨g, hg⟩ := hS J hJ h01 hi
  rw [side_eq hJ h01 g hg hz hw]
  refine
    ⟨(isCompact_closedBall _ _).image g.continuous,
      ⟨(nonempty_closedBall.2 zero_le_one).image g,
        (convex_closedBall (0 : ℂ) 1).isPreconnected.image g g.continuous.continuousOn⟩,
      ?_, ?_⟩
  · rw [← image_compl_eq g.bijective]
    have : (closedBall (0 : ℂ) 1)ᶜ = {w : ℂ | 1 < ‖w‖} := by ext w; simp
    rw [this]; exact isPreconnected_out.image g g.continuous.continuousOn
  · exact
      (show (closedBall (0 : ℂ) 1).Nontrivial from ⟨0, by simp, 1, by simp, by simp⟩).image
        g.injective

/-- the closed side is transported by homeomorphisms of the plane -/
theorem side_homeo (hS : Schoenflies) (H : ℂ ≃ₜ ℂ) {J : ℝ → ℂ}
    (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) (hi : InjOn J (Ico 0 1)) {z : ℂ}
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z) (hw : wind J z ≠ 0) :
    side (fun t => H (J t)) = H '' side J :=
  by
  obtain ⟨g, hg⟩ := hS J hJ h01 hi
  rw [side_eq hJ h01 g hg hz hw,
    side_eq (J := fun t => H (J t)) (H.continuous.comp_continuousOn hJ) (by simp only [h01])
      (g.trans H) ?_ (z := H z) (fun t ht h => hz t ht (H.injective h))
      (wind_homeo H hJ hz hw),
    ← image_comp]
  · rfl
  · rw [show (fun t => H (J t)) = H ∘ J from rfl, image_comp, ← hg, ← image_comp]; rfl

/-! ## 9. Inclusion decreases the loop length -/

lemma encl_mono {K P E : Set ℂ} {J : ℝ → ℂ} (hKP : K ⊆ P) (h : Encl P E J) : Encl K E J :=
  ⟨h.cont, h.closed, h.inj, fun t ht hx => h.avoid t ht (union_subset_union_left E hKP hx),
    fun x hx => h.inside x (hKP hx), h.outside⟩

lemma around_mono {K P E : Set ℂ} {γ : ℝ → ℂ} (hKP : K ⊆ P) (h : Around P E γ) :
    Around K E γ :=
  by
  have hs : (P ∪ E)ᶜ ⊆ (K ∪ E)ᶜ := compl_subset_compl.2 (union_subset_union_left E hKP)
  obtain ⟨J, h1, H, a1, a2, a3⟩ := h.htpy
  exact
    ⟨h.smooth, h.closed, fun t ht => hs (h.avoid t ht), J, encl_mono hKP h1, H, a1,
      a2.mono_right hs, a3⟩

/-- the infimum in the definition of the loop length is finite -/
theorem inf_ne_top (hU : MLC.FinOrb.CuspUniformization) (hR : ExtRiemann) {P E : Set ℂ}
    (hPc : IsCompact P) (hPn : IsConnected P) (hPf : IsPreconnected Pᶜ)
    (hPt : P.Nontrivial) (hE : E.Finite) (hPE : Disjoint P E) : (⨅ γ ∈ {γ | Around P E γ},
        len (P ∪ E)ᶜ γ) ≠ ⊤ := by
  obtain ⟨φ, Θ, X⟩ := hR P hPc hPn hPf hPt
  obtain ⟨x, hx⟩ := hPn.nonempty
  -- one more puncture
  obtain ⟨w, hw⟩ : ∃ w, w ∉ P := by
    by_contra! h
    exact (NormedSpace.unbounded_univ ℝ ℂ) (hPc.isBounded.subset fun z _ => h z)
  set E' := insert w E with hE'
  have hE'f : E'.Finite := hE.insert w
  have hPE' : Disjoint P E' := by rw [hE', disjoint_insert_right]; exact ⟨hw, hPE⟩
  have hY : IsOpen (P ∪ E')ᶜ := (hPc.isClosed.union hE'f.isClosed).isOpen_compl
  have hYc := isConnected_Y X hE'f hPE'
  have hxw : x ≠ w := fun h => hw (h ▸ hx)
  obtain ⟨p, hp⟩ := hU _ w hY hYc (fun h => h (Or.inr (mem_insert w E))) (by
    have h1 : (P ∪ E' \ {w})ᶜ ∈ 𝓝 w := (hPc.isClosed.union (hE'f.subset
        sdiff_subset).isClosed).isOpen_compl.mem_nhds (by
      rintro (h | h)
      · exact hw h
      · exact h.2 rfl)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z h2 h3
    rintro (h | h)
    · exact h2 (Or.inl h)
    · exact h2 (Or.inr ⟨h, h3⟩)) ⟨x, hxw, fun h => h (Or.inl hx)⟩
  have hP := hp.toCov.univ UpperHalfPlane.I
  obtain ⟨ρ, hρ, hfar⟩ := X.far hE'f.isClosed.isOpen_compl fun y hy h => Set.disjoint_left.1 hPE'
      hy h
  have hEρ : ∀ ζ ∈ vstrip ρ, φ (exp ζ) ∉ E' := fun ζ hζ => hfar _ (one_lt_exp_of hζ) (exp_lt_of hζ)
  have hρ2 : 0 < ρ / 2 := by positivity
  have he := core_encl X hρ2 (by linarith) hPE' hEρ
  have he0 := core_encl X hρ2 (by linarith) hPE fun ζ hζ h => hEρ ζ hζ (mem_insert_of_mem w h)
  have h1 := core_len X hY hYc.isPreconnected hP hρ2 he.avoid
  have hsub : (P ∪ E')ᶜ ⊆ (P ∪ E)ᶜ := compl_subset_compl.2 (union_subset_union_right P
      (subset_insert w E))
  have h2 : len (P ∪ E)ᶜ (core φ (ρ / 2)) ≤ len (P ∪ E')ᶜ (core φ (ρ / 2)) := setLIntegral_mono'
      measurableSet_Icc fun t ht =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (MLC.Cusp.lam_anti hY hsub (he.avoid t
        ht)) (norm_nonneg _))
  exact ne_top_of_le_ne_top h1 ((iInf₂_le (core φ (ρ / 2)) ⟨core_pw X hρ2, he0.closed, he0.avoid,
      _, he0, FreeHtpy.refl he0.cont he0.avoid he0.closed⟩).trans h2)

/--
**Inclusion decreases the loop length** [Jas26b, Section 12.4]: "a further inclusion, using the
containment".
-/
theorem loopLen_mono (hU : MLC.FinOrb.CuspUniformization) (hR : ExtRiemann) {K P E : Set ℂ}
    (hKP : K ⊆ P) (hPc : IsCompact P) (hPn : IsConnected P) (hPf : IsPreconnected Pᶜ)
    (hPt : P.Nontrivial) (hE : E.Finite) (hPE : Disjoint P E) : loopLen K E ≤ loopLen P E :=
  by
  refine
    ENNReal.toReal_mono (inf_ne_top hU hR hPc hPn hPf hPt hE hPE) (le_iInf₂ fun γ hγ => ?_)
  have hY : IsOpen (P ∪ E)ᶜ := (hPc.isClosed.union hE.isClosed).isOpen_compl
  refine
    (iInf₂_le γ (around_mono hKP hγ)).trans
      (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
  exact
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (MLC.Cusp.lam_anti hY (compl_subset_compl.2 (union_subset_union_left E hKP))
          (hγ.avoid t ht))
        (norm_nonneg _))

/-! ## 10. The bound at `c` -/

/--
**The end of the proof of Proposition 12.1** [Jas26b, Section 12.4]: `L(c) ≤ κ B`. `J₀` is `Γ_l`
at the center, `H` the marked motion (a homeomorphism of the plane), `E₀ = {H⁻¹(z_i), i ≠ 1}`,
`z₀ = H⁻¹(z₁)`; `hT` is the generalised Lemma 3.3 for `H`, `hB` the bound of Proposition 11.6.
-/
theorem loop_bound (hU : MLC.FinOrb.CuspUniformization) (hR : ExtRiemann) (hS : Schoenflies)
    {F : ℂ → ℂ} {K D D' : Set ℂ} (Y : Dyn F K D D') {α : ℂ} {R : Bool → ℝ → ℂ} {l : ℕ}
    {T : Set ℝ} {J₀ : ℝ → ℂ} (H : ℂ ≃ₜ ℂ) (M : Marked F K α R l (fun t => H (J₀ t)) T)
    (hc : ContinuousOn J₀ (Icc 0 1)) (hi : InjOn J₀ (Ico 0 1)) {z₀ : ℂ}
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, J₀ t ≠ z₀) (hw : wind J₀ z₀ ≠ 0) (hzK : H z₀ ∈ K)
    {E₀ : Set ℂ} (hE : E₀.Finite) (hE₀ : Disjoint (side J₀) E₀) {κ B : ℝ} (hκ : 0 ≤ κ)
    (hT : loopLen (H '' side J₀) (H '' E₀) ≤ κ * loopLen (side J₀) E₀)
    (hB : loopLen (side J₀) E₀ ≤ B) : loopLen K (H '' E₀) ≤ κ * B :=
  by
  obtain ⟨φ, Θ, X⟩ := hR K Y.isCompact_K Y.conn Y.full Y.nontriv
  have h01 : J₀ 0 = J₀ 1 := H.injective M.closed
  have h1 :=
    containment M Y X hzK (fun t ht h => hz t ht (H.injective h)) (wind_homeo H hc hz hw)
  rw [side_homeo hS H hc h01 hi hz hw] at h1
  obtain ⟨p1, p2, p3, p4⟩ := side_facts hS hc h01 hi hz hw
  refine
    (loopLen_mono hU hR h1 (p1.image H.continuous) (p2.image H H.continuous.continuousOn) ?_
          (p4.image H.injective) (hE.image H)
          ((disjoint_image_iff H.injective).2 hE₀)).trans
      (hT.trans (mul_le_mul_of_nonneg_left hB hκ))
  rw [← image_compl_eq H.bijective]; exact p3.image H H.continuous.continuousOn

/-! ## 11. The hypotheses are satisfiable: `F = w²`, `K` the closed unit disk, `α = 1` -/

end MLC.Contain
