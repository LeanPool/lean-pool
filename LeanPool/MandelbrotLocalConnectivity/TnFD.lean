/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrH
public import LeanPool.MandelbrotLocalConnectivity.StrD

/-!
# A conjugacy that preserves orientation, in the logarithmic coordinate

`h` is a homeomorphism near the fixed point `x` of `F` that preserves orientation and conjugates
`F` to `g` near `x' = h x` (`Loc`).
* `Loc.lift`: `h` has a lift `H` to the logarithmic coordinates, `exp (H u) = h (x + exp u) - x'`,
  and `H (u + 2πi) = H u + 2πi`.
* `Loc.comm`: if `G` is the lift of `F`, then `H (G u) - H u` tends to ONE logarithm of the
  multiplier of `g`.
So the rotation number of a cycle of arcs is the same for `F` and `g` (`rep_transfer` in
`MLC/TnFE.lean`).
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.TnF
open MLC.ArcOrder MLC.Str

variable {F g h : ℂ → ℂ} {x x' μ μ' : ℂ}

/-- `h` is a conjugacy from `F` near `x` to `g` near `x'` that preserves orientation -/
structure Loc (h F g : ℂ → ℂ) (x x' : ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  cont : ContinuousOn h (ball x ρ)
  inj : InjOn h (ball x ρ)
  val : h x = x'
  conj : ∀ z ∈ ball x ρ, F z ∈ ball x ρ → h (F z) = g (h z)
  ori : ∀ ε > 0, ∃ a ∈ ball x ε, DifferentiableAt ℝ h a ∧ 0 < (fderiv ℝ h a).det

/--
a holomorphic map with derivative `μ ≠ 0` is nearly the translation by a logarithm of `μ` -/
lemma log_near {ρ : ℝ} {G : ℂ → ℂ} (hG : LogForm F x x ρ G) (hx : F x = x)
    (hd : HasDerivAt F μ x) (hμ : μ ≠ 0) :
    ∃ L : ℂ, exp L = μ ∧ Tendsto (fun z => G z - z) (comap re atBot) (𝓝 L) :=
  by
  have h1 : Tendsto (fun z : ℂ => (F (x + exp z) - x) / exp z / μ) (comap re atBot) (𝓝 1) :=
    by
    have h2 : Tendsto (fun h : ℂ => h⁻¹ • (F (x + h) - F x)) (𝓝[≠] 0) (𝓝 μ) :=
      hasDerivAt_iff_tendsto_slope_zero.1 hd
    have h3 : Tendsto (fun z : ℂ => exp z) (comap re atBot) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨tendsto_exp_comap_re_atBot, Eventually.of_forall fun z => exp_ne_zero z⟩
    have h4 := (h2.comp h3).div_const μ
    rw [div_self hμ] at h4
    refine h4.congr fun z => ?_
    simp only [Function.comp_apply, smul_eq_mul, hx];
    rw [div_eq_inv_mul (F (x + exp z) - x)]
  obtain ⟨ρ', hρ'⟩ :
    ∃ ρ', ∀ z : ℂ, z.re < ρ' → (F (x + exp z) - x) / exp z / μ ∈ slitPlane :=
    by
    have := h1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
    obtain ⟨S, hS, h2⟩ := Filter.mem_comap.1 this
    obtain ⟨a, ha⟩ := mem_atBot_sets.1 hS
    exact ⟨a, fun z hz => h2 (ha _ hz.le)⟩
  set σ := min ρ ρ' with hσ
  let H : Set ℂ := {z | z.re < σ}
  have hHp : IsPreconnected H := (convex_halfSpace_re_lt σ).isPreconnected
  have hHρ : ∀ z ∈ H, z.re < ρ := fun z hz => lt_of_lt_of_le hz (min_le_left _ _)
  have he : ∀ z ∈ H, exp (G z - z) = μ * ((F (x + exp z) - x) / exp z / μ) := fun z hz => by
    rw [exp_sub, hG.eq z (hHρ z hz)]; field_simp
  have hGc : ContinuousOn (fun z => G z - z) H := (hG.cont.mono hHρ).sub continuousOn_id
  have hvc : ContinuousOn (fun z => (F (x + exp z) - x) / exp z / μ) H :=
    by
    refine ((continuous_exp.comp_continuousOn hGc).div_const μ).congr fun z hz => ?_
    simp only [Function.comp_apply]; rw [he z hz, mul_div_cancel_left₀ _ hμ]
  have hcst :
    ∀ z ∈ H,
      ∀ w ∈ H,
        (G z - z) - log ((F (x + exp z) - x) / exp z / μ) =
          (G w - w) - log ((F (x + exp w) - x) / exp w / μ) :=
    fun z hz w hw =>
    Lin.lift_sub_log hHp hGc hvc (fun z hz => hρ' z (lt_of_lt_of_le hz (min_le_right _ _)))
      he hz hw
  set o : ℂ := ((σ - 1 : ℝ) : ℂ) with ho
  have hoH : o ∈ H := by change ((σ - 1 : ℝ) : ℂ).re < σ; rw [ofReal_re]; linarith
  set L₀ : ℂ := (G o - o) - log ((F (x + exp o) - x) / exp o / μ) with hL₀
  have h5 : Tendsto (fun z => G z - z) (comap re atBot) (𝓝 L₀) :=
    by
    have h6 := (h1.clog one_mem_slitPlane).const_add L₀
    rw [log_one, add_zero] at h6
    refine h6.congr' ?_
    filter_upwards [preimage_mem_comap (Iio_mem_atBot σ)] with z hz
    rw [hL₀, ← hcst z hz o hoH]; ring
  refine ⟨L₀, ?_, h5⟩
  have hoe : exp (G o - o) = μ * exp (log ((F (x + exp o) - x) / exp o / μ)) := by
    rw [exp_log (slitPlane_ne_zero (hρ' o (lt_of_lt_of_le hoH (min_le_right _ _)))),
      he o hoH]
  rw [hL₀, exp_sub, hoe, mul_div_cancel_right₀ _ (exp_ne_zero _)]

/-- a scaling of the plane -/
lemma scale_det {h : ℂ → ℂ} {a : ℂ} {k : ℝ} (hk : 0 < k) (hd : DifferentiableAt ℝ h a)
    (hdet : 0 < (fderiv ℝ h a).det) :
    DifferentiableAt ℝ (fun z : ℂ => h (a + k * z)) 0 ∧
      0 < (fderiv ℝ (fun z : ℂ => h (a + k * z)) 0).det :=
  by
  have h0 : a + (k : ℂ) * 0 = a := by simp
  have hG : HasDerivAt (fun z : ℂ => a + (k : ℂ) * z) (k : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (k : ℂ)).const_add a
  have hF : DifferentiableAt ℝ h ((fun z : ℂ => a + (k : ℂ) * z) 0) := by
    change DifferentiableAt ℝ h (a + (k : ℂ) * 0); rw [h0]; exact hd
  obtain ⟨e1, e2⟩ := comp_right (F := h) (G := fun z : ℂ => a + (k : ℂ) * z) (z := 0) hF hG
  refine ⟨hF.comp (0 : ℂ) (hG.differentiableAt.restrictScalars ℝ), ?_⟩
  rw [BersR.det_eq] at hdet ⊢
  rw [e1, e2, norm_mul, norm_mul, RCLike.norm_conj, norm_real, Real.norm_of_nonneg hk.le]
  simp only [h0]
  rw [mul_pow, mul_pow, ← sub_mul]; positivity

/-- a circle about a point `a` near `x` at which the Jacobian is positive -/
lemma wind_center {h : ℂ → ℂ} {x a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ContinuousOn h (ball x ρ)) (hi : InjOn h (ball x ρ)) (hd : DifferentiableAt ℝ h a)
    (hdet : 0 < (fderiv ℝ h a).det) (ha' : ‖a - x‖ < ρ / 8) :
    W1 fun u : Circle => h (a + (ρ / 4 : ℝ) * u) - h x :=
  by
  have hA : MapsTo (fun z : ℂ => a + ((ρ / 2 : ℝ) : ℂ) * z) (ball 0 1) (ball x ρ) :=
    fun z hz =>
    by
    rw [mem_ball_iff_norm,
      show a + ((ρ / 2 : ℝ) : ℂ) * z - x = (a - x) + (ρ / 2 : ℝ) * z by ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    have := mem_ball_zero_iff.1 hz; nlinarith
  have h2ρ : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < ρ / 2).ne'
  obtain ⟨d1, d2⟩ := scale_det (k := ρ / 2) (by linarith) hd hdet
  have w1 :=
    wind_of_diff (hc.comp (by fun_prop) hA)
      (fun z hz w hw hzw => mul_left_cancel₀ h2ρ (add_left_cancel (hi (hA hz) (hA hw) hzw)))
      d1 d2 (r := 1 / 2) ⟨by norm_num, by norm_num⟩ (b := (x - a) / (ρ / 2 : ℝ))
      (by
        rw [norm_div, norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev,
          div_lt_iff₀ (by linarith)];
        linarith)
  have hb : a + ((ρ / 2 : ℝ) : ℂ) * ((x - a) / (ρ / 2 : ℝ)) = x := by
    rw [mul_div_cancel₀ _ h2ρ]; ring
  have e :
    (fun u : Circle =>
        (h ∘ fun z : ℂ => a + ((ρ / 2 : ℝ) : ℂ) * z) (((1 / 2 : ℝ) : ℂ) * u) -
          (h ∘ fun z : ℂ => a + ((ρ / 2 : ℝ) : ℂ) * z) ((x - a) / (ρ / 2 : ℝ))) =
      fun u : Circle => h (a + (ρ / 4 : ℝ) * u) - h x :=
    by
    funext u
    simp only [Function.comp_apply, hb]
    rw [show a + ((ρ / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * u) = a + ((ρ / 4 : ℝ) : ℂ) * u by
        push_cast; ring]
  exact e ▸ w1

namespace Loc
variable {ρ : ℝ} (Q : Loc h F g x x' ρ)
include Q

/-- small circles about `x` have images that wind once around `x'` -/
lemma wind : W1 fun u : Circle => h (x + (ρ / 4 : ℝ) * u) - x' := by
  have hρ := Q.pos
  obtain ⟨a, ha, hd, hdet⟩ := Q.ori (ρ / 8) (by linarith)
  have ha' : ‖a - x‖ < ρ / 8 := mem_ball_iff_norm.1 ha
  -- the circle about `a`
  have w1 := wind_center hρ Q.cont Q.inj hd hdet ha'
  rw [Q.val] at w1
  -- move the center to `x`
  have p1 : PreconnectedSpace (ball x (ρ / 8)) := Subtype.preconnectedSpace (convex_ball _
      _).isPreconnected
  have hin : ∀ p : ball x (ρ / 8) × Circle, (p.1 : ℂ) + (ρ / 4 : ℝ) * p.2 ∈ ball x ρ := fun p => by
    rw [mem_ball_iff_norm, show (p.1 : ℂ) + (ρ / 4 : ℝ) * p.2 - x = (p.1 - x) + (ρ / 4 : ℝ)
        * p.2 by ring]
    refine (norm_add_le _ _).trans_lt ?_
    have h1 := mem_ball_iff_norm.1 p.1.property
    rw [norm_circle (by linarith)]; linarith
  have c1 : Continuous fun p : ball x (ρ / 8) × Circle => h ((p.1 : ℂ) + (ρ / 4 : ℝ) * p.2)
      - x' := (Q.cont.comp_continuous (by fun_prop) hin).sub continuous_const
  have c2 : ∀ p : ball x (ρ / 8) × Circle, h ((p.1 : ℂ) + (ρ / 4 : ℝ) * p.2) - x' ≠ 0 :=
      fun p h0 => by
    rw [← Q.val, sub_eq_zero] at h0
    have h1 := Q.inj (hin p) (mem_ball_self hρ) h0
    have h2 := mem_ball_iff_norm.1 p.1.property
    have h3 := norm_circle (r := ρ / 4) (by linarith) p.2
    rw [show ((ρ / 4 : ℝ) : ℂ) * p.2 = -(p.1 - x) by linear_combination h1, norm_neg] at h3
    linarith
  exact W1.family c1 c2 (q := ⟨a, ha⟩) w1 ⟨x, mem_ball_self (by linarith)⟩

/-- **The lift to the logarithmic coordinates** -/
theorem lift :
    ∃ (σ : ℝ) (H : ℂ → ℂ),
      (∀ u : ℂ, u.re < σ → x + exp u ∈ ball x ρ) ∧
        ContinuousOn H {u | u.re < σ} ∧
          (∀ u : ℂ, u.re < σ → exp (H u) = h (x + exp u) - x') ∧
            ∀ u : ℂ,
              u.re < σ → ∀ n : ℤ, H (u + (2 * π * n : ℝ) * I) = H u + (2 * π * n : ℝ) * I :=
  by
  have hρ := Q.pos
  set σ := Real.log ρ with hσ
  have hin : ∀ u : ℂ, u.re < σ → x + exp u ∈ ball x ρ := fun u hu => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_exp];
    exact (Real.lt_log_iff_exp_lt hρ).1 hu
  let O : Set ℂ := {u | u.re < σ}
  have hO : IsOpen O := isOpen_lt continuous_re continuous_const
  have hOc : Convex ℝ O := convex_halfSpace_re_lt σ
  have h1 : ContinuousOn (fun u => h (x + exp u) - x') O :=
    (Q.cont.comp (by fun_prop) fun u hu => hin u hu).sub continuousOn_const
  have h2 : (0 : ℂ) ∉ (fun u => h (x + exp u) - x') '' O :=
    by
    rintro ⟨u, hu, h0⟩
    rw [← Q.val] at h0
    have := Q.inj (hin u hu) (mem_ball_self hρ) (sub_eq_zero.1 h0)
    simp at this
  have hsc : IsSimplyConnected O :=
    isSimplyConnected_of_convex hOc
      ⟨((σ - 1 : ℝ) : ℂ), by change ((σ - 1 : ℝ) : ℂ).re < σ; rw [ofReal_re]; linarith⟩
  obtain ⟨H, H1, H2⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hO h1 h2
  have H3 : ∀ u ∈ O, exp (H u) = h (x + exp u) - x' := fun u hu => H2 hu
  have hsh : ∀ u : ℂ, (u + 2 * π * I).re = u.re := fun u => by
    simp
      -- one turn
  have hone : ∀ u ∈ O, H (u + 2 * π * I) = H u + 2 * π * I :=
    by
    obtain ⟨θ, t1, t2, t3⟩ := Q.wind
    have hr : ∀ t : ℝ, ((Real.log (ρ / 4) : ℝ) + t * I : ℂ) ∈ O := fun t =>
      by
      change ((Real.log (ρ / 4) : ℝ) + t * I : ℂ).re < σ
      have : ((Real.log (ρ / 4) : ℝ) + t * I : ℂ).re = Real.log (ρ / 4) := by simp
      rw [this]; exact Real.log_lt_log (by linarith) (by linarith)
    obtain ⟨n, hn⟩ :=
      log_unique isPreconnected_univ univ_nonempty (L := fun t : ℝ =>
        H ((Real.log (ρ / 4) : ℝ) + t * I)) (M := θ)
        (H1.comp_continuous (by fun_prop) hr).continuousOn t1.continuousOn fun t _ => by
        rw [H3 _ (hr t), ← t2 t, Complex.exp_add, ← ofReal_exp, Real.exp_log (by linarith)];
        simp only [Circle.coe_exp]
    have h5 := hn (2 * π) (mem_univ _); have h6 := hn 0 (mem_univ _)
    set o : ℂ := (Real.log (ρ / 4) : ℝ) + (0 : ℝ) * I with ho
    have h7 : H (o + 2 * π * I) = H o + 2 * π * I := by
      rw [show o + 2 * π * I = (Real.log (ρ / 4) : ℝ) + ((2 * π : ℝ) : ℂ)
          * I by rw [ho]; push_cast; ring,
        h5, h6, t3];
      ring
    have h8 : ContinuousOn (fun u => H (u + 2 * π * I)) O :=
      H1.comp (by fun_prop) fun u hu => by change (u + 2 * π * I).re < σ; rw [hsh]; exact hu
    intro u hu
    have h9 :=
      Lin.lift_sub_log hOc.isPreconnected (L := fun u => H (u + 2 * π * I) - H u) (v :=
        fun _ => 1) (κ := 1) (h8.sub H1) continuousOn_const (fun _ _ => one_mem_slitPlane)
        (fun u hu => by
          rw [exp_sub, H3 _ (by change (u + 2 * π * I).re < σ; rw [hsh]; exact hu),
            exp_periodic, ← H3 u hu, div_self (exp_ne_zero _), one_mul])
        hu (hr 0)
    simp only [← ho, h7] at h9
    linear_combination h9
  refine ⟨σ, H, hin, H1, H3, fun u hu n => ?_⟩
  have hsn : ∀ n : ℤ, (u + (2 * π * n : ℝ) * I).re = u.re := fun n => by simp
  induction n using Int.induction_on with
  | zero => simp
  | succ n
    ih =>
    have := hone (u + (2 * π * ((n : ℕ) : ℤ) : ℝ) * I) (lt_of_eq_of_lt (hsn _) hu)
    rw [ih] at this
    rw [show
        u + (2 * π * ((n + 1 : ℤ) : ℝ) : ℝ) * I =
          u + (2 * π * (((n : ℕ) : ℤ) : ℝ) : ℝ) * I + 2 * π * I
        by push_cast; ring,
      this];
    push_cast; ring
  | pred n
    ih =>
    have :=
      hone (u + (2 * π * ((-(n : ℤ) - 1 : ℤ) : ℝ) : ℝ) * I) (lt_of_eq_of_lt (hsn _) hu)
    rw [show
        u + (2 * π * ((-(n : ℤ) - 1 : ℤ) : ℝ) : ℝ) * I + 2 * π * I =
          u + (2 * π * ((-(n : ℤ) : ℤ) : ℝ) : ℝ) * I
        by push_cast; ring,
      ih] at this
    push_cast at this ⊢; linear_combination -this

/-- **The lift commutes with the dynamics**: `H` takes the lift `G` of `F` to the translation by
ONE logarithm `L` of the multiplier of `g`, up to a small error. -/
theorem comm (hx : F x = x) (hd : HasDerivAt F μ x) (hμ : μ ≠ 0) (hg : AnalyticAt ℂ g x')
    (hx' : g x' = x') (hd' : HasDerivAt g μ' x') (hμ' : μ' ≠ 0) {ρ₁ : ℝ} {G : ℂ → ℂ}
    (hG : LogForm F x x ρ₁ G)
    {σ : ℝ} {H : ℂ → ℂ} (H0 : ∀ u : ℂ, u.re < σ → x + exp u ∈ ball x ρ) (H1 : ContinuousOn
        H {u | u.re < σ}) (H2 : ∀ u : ℂ, u.re < σ → exp (H u) = h (x + exp u) - x') :
    ∃ L : ℂ, exp L = μ' ∧ Tendsto (fun u => H (G u) - H u) (comap re atBot) (𝓝 L) := by
  obtain ⟨ρ₂, G', hG'⟩ := exists_logForm hg hx' hd' hμ'
  obtain ⟨l, -, hl⟩ := log_near hG hx hd hμ
  obtain ⟨l', hl'e, hl'⟩ := log_near hG' hx' hd' hμ'
  -- `H` goes to the left end
  have hHre : Tendsto (fun u => (H u).re) (comap re atBot) atBot := by
    have h1 : Tendsto (fun u : ℂ => ‖h (x + exp u) - x'‖) (comap re atBot) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Tendsto (fun u : ℂ => x + exp u) (comap re atBot) (𝓝 x) :=
          by simpa using tendsto_exp_comap_re_atBot.const_add x
        have h3 := ((Q.cont.continuousAt (ball_mem_nhds x Q.pos)).tendsto.comp h2).sub_const x'
        rw [Q.val, sub_self] at h3
        simpa using h3.norm
      · filter_upwards [preimage_mem_comap (Iio_mem_atBot σ)] with u hu
        rw [← H2 u hu, mem_Ioi, norm_exp]; exact Real.exp_pos _
    refine (Real.tendsto_log_nhdsGT_zero.comp h1).congr' ?_
    filter_upwards [preimage_mem_comap (Iio_mem_atBot σ)] with u hu
    rw [Function.comp_apply, ← H2 u hu, norm_exp, Real.log_exp]
  have hGre : ∀ᶠ u : ℂ in comap re atBot, (G u).re < σ := by
    filter_upwards [preimage_mem_comap (Iio_mem_atBot (σ - l.re - 1)), hl.eventually
        (ball_mem_nhds l one_pos)] with u h1 h2
    have h3 : |(G u - u - l).re| < 1 := (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 h2)
    have h4 : u.re < σ - l.re - 1 := h1
    rw [sub_re, sub_re, abs_lt] at h3; linarith [h3.2]
  -- a half-plane on which everything is defined
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ u : ℂ, u.re < T → u.re < σ ∧ u.re < ρ₁ ∧ (G u).re < σ ∧ (H
      u).re < ρ₂ := by
    have h1 : ∀ᶠ u : ℂ in comap re atBot, u.re < σ ∧ u.re < ρ₁ ∧ (G u).re < σ ∧ (H u).re < ρ₂ := by
      filter_upwards [preimage_mem_comap (Iio_mem_atBot σ), preimage_mem_comap
          (Iio_mem_atBot ρ₁), hGre, hHre.eventually_lt_atBot ρ₂] with u a1 a2 a3 a4 using
          ⟨a1, a2, a3, a4⟩
    obtain ⟨S, hS, h2⟩ := Filter.mem_comap.1 h1
    obtain ⟨a, ha⟩ := mem_atBot_sets.1 hS
    exact ⟨a, fun z hz => h2 (ha _ hz.le)⟩
  let O : Set ℂ := {u | u.re < T}
  have hOp : IsPreconnected O := (convex_halfSpace_re_lt T).isPreconnected
  have c1 : ContinuousOn (fun u => H (G u)) O := H1.comp (hG.cont.mono fun u hu => (hT u
      hu).2.1) fun u hu => (hT u hu).2.2.1
  have c2 : ContinuousOn (fun u => G' (H u)) O := hG'.cont.comp (H1.mono fun u hu => (hT u
      hu).1) fun u hu => (hT u hu).2.2.2
  have he : ∀ u ∈ O, exp (H (G u)) = exp (G' (H u)) := fun u hu => by
    obtain ⟨a1, a2, a3, a4⟩ := hT u hu
    have b1 : x + exp (G u) = F (x + exp u) := by rw [hG.eq u a2]; ring
    have b2 := H0 _ a3
    rw [b1] at b2
    rw [H2 _ a3, hG'.eq _ a4, H2 u a1, b1, Q.conj _ (H0 u a1) b2, add_sub_cancel]
  have hoO : ((T - 1 : ℝ) : ℂ) ∈ O := by change ((T - 1 : ℝ) : ℂ).re < T; rw [ofReal_re]; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ u ∈ O, H (G u) = G' (H u) + m * (2 * π * I) := by
    have e1 : ∀ u ∈ O, exp (H (G u) - G' (H u)) = 1 := fun u hu => by rw [exp_sub,
        he u hu, div_self (exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (e1 _ hoO)
    refine ⟨m, fun u hu => ?_⟩
    have := Lin.lift_sub_log hOp (L := fun u => H (G u) - G' (H u)) (v := fun _ => 1)
        (κ := 1) (c1.sub c2) continuousOn_const (fun _ _ => one_mem_slitPlane)
        (fun u hu => by rw [e1 u hu, one_mul]) hu hoO
    simp only [log_one, sub_zero] at this
    rw [hm] at this; linear_combination this
  refine ⟨l' + m * (2 * π * I), by rw [exp_add, hl'e, exp_int_mul_two_pi_mul_I, mul_one], ?_⟩
  have h2 : Tendsto (fun u => G' (H u) - H u) (comap re atBot) (𝓝 l') := hl'.comp
      (tendsto_comap_iff.2 hHre)
  refine (h2.add_const (m * (2 * π * I))).congr' ?_
  filter_upwards [preimage_mem_comap (Iio_mem_atBot T)] with u hu
  rw [hm u hu]; ring

end Loc

end MLC.TnF
