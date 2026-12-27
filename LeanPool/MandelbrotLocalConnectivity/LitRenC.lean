/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB

/-! # Rays fixed by a quadratic-like restriction land at one point only

Third part of the proof of `Lit.LitRen` (notes-review/LitRen-proof.md, section 1). Let `h`
conjugate `F = f_c^p` near `K = Kf F U` to `f_y` near `K(f_y)`. A ray of `f_c` that is fixed by
`F` and lands at `w ∈ K` is mapped to an arc `γ` outside `K(f_y)`
with `f_y(γ(t)) = γ(2^p t)`. In the logarithmic Böttcher coordinate `ζ` of `f_y`, after a change
by a multiple of `2πi`, `2 ζ(t) = ζ(2^p t)`. The maps `ζ ↦ Y(exp(ζ/2^j))` are locally bounded, and
on the positive axis they converge to the landing
point `b` of the ray `0` of `f_y`; so they converge to `b`, and `h(w) = b`.
* `arc_lands`: the statement for an arc `γ`;
* the application to rays is `Hyps.one_point` in `MLC/LitRenF.lean`. -/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Near
open MLC.FinOrb (Gr)

/-- the inverse of an injective holomorphic function is continuous on the image -/
lemma inv_cont {D : Set ℂ} (hD : IsOpen D) {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B D)
    (hi : InjOn B D) : ∃ W : ℂ → ℂ, ContinuousOn W (B '' D) ∧ ∀ w ∈ D, W (B w) = w :=
  by
  refine ⟨Function.invFunOn B D, ?_, fun w hw => hi.leftInvOn_invFunOn hw⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [ContinuousWithinAt, hi.leftInvOn_invFunOn hw]
  intro N hN
  have h1 : N ∩ D ∈ 𝓝 w := inter_mem hN (hD.mem_nhds hw)
  have h2 :=
    (hB.analyticAt (hD.mem_nhds hw)).hasStrictDerivAt.map_nhds_eq
      (Koebe.deriv_ne_zero_of_injOn hD hB hi hw)
  have h3 : B '' (N ∩ D) ∈ 𝓝 (B w) := by rw [← h2]; exact image_mem_map h1
  refine mem_map.2 (mem_of_superset (nhdsWithin_le_nhds h3) ?_)
  rintro _ ⟨v, hv, rfl⟩
  change Function.invFunOn B D (B v) ∈ N
  rw [hi.leftInvOn_invFunOn hv.2]; exact hv.1

private lemma positive_interval_simplyConnected {T : ℝ} (hT : 0 < T) :
    IsSimplyConnected (Ioo (0 : ℝ) T) := by
  have : ContractibleSpace (Ioo (0 : ℝ) T) :=
    (convex_Ioo 0 T).contractibleSpace ⟨T / 2, by linarith, by linarith⟩
  exact (inferInstance : SimplyConnectedSpace (Ioo (0 : ℝ) T))

/-- **An arc outside the filled Julia set that is mapped into itself lands at the landing point of
the ray `0`.** -/
theorem arc_lands {Y : ℂ → ℂ → ℂ} (hY : RecordWire.Boe Y) {y b v : ℂ} (h0 : Gr y 0 = 0)
    (hb : Tendsto (Crossing.rayG (fun w => Y w y) 0) (𝓝[>] 0) (𝓝 b))
    {γ : ℝ → ℂ} {T q : ℝ} (hT : 0 < T) (hq : 2 ≤ q) (hc : ContinuousOn γ (Ioo 0 T))
        (hpos : ∀ t ∈ Ioo 0 T, 0 < Gr y (γ t)) (hinv : ∀ t, 0 < t → q * t < T → f y (γ t) =
        γ (q * t))
    (hv : Tendsto γ (𝓝[>] 0) (𝓝 v)) : v = b := by
  set B : ℂ → ℂ := fun w => Y w y with hB
  set D : Set ℂ := {w | 1 < ‖w‖} with hD
  have hDo : IsOpen D := isOpen_lt continuous_const continuous_norm
  have hgr : ∀ w ∈ D, Gr y 0 < Real.log ‖w‖ := fun w hw => by rw [h0]; exact Real.log_pos hw
  have hBd : DifferentiableOn ℂ B D := fun w hw => by
    have h1 : AnalyticAt ℂ (fun w : ℂ => (w, y)) w := analyticAt_id.prod analyticAt_const
    exact (AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun w : ℂ => (w, y))
        (hY.an w y hw (hgr w hw)) h1).differentiableAt.differentiableWithinAt
  have hBi : InjOn B D := fun w hw w' hw' he => hY.inj w w' y hw (hgr w hw) hw' (hgr w' hw') he
  obtain ⟨W, hW, hWB⟩ := inv_cont hDo hBd hBi
  have him : ∀ z, 0 < Gr y z → ∃ w ∈ D, B w = z := fun z hz => by
    obtain ⟨w, h1, -, h2⟩ := ParamFacts.boe_surj hY y z (by rwa [h0]); exact ⟨w, h1, h2⟩
  set w : ℝ → ℂ := fun t => W (γ t) with hw
  have hwD : ∀ t ∈ Ioo 0 T, w t ∈ D ∧ B (w t) = γ t := fun t ht => by
    obtain ⟨x, hx, he⟩ := him _ (hpos t ht)
    have : w t = x := by rw [hw]; simp only; rw [← he, hWB x hx]
    rw [this]; exact ⟨hx, he⟩
  have hwc : ContinuousOn w (Ioo 0 T) := hW.comp hc fun t ht => by
    obtain ⟨x, hx, he⟩ := him _ (hpos t ht); exact ⟨x, hx, he⟩
  have hw2 : ∀ t, 0 < t → q * t < T → w (q * t) = w t ^ 2 := fun t ht h1 => by
    have ht' : t ∈ Ioo 0 T := ⟨ht, by nlinarith⟩
    obtain ⟨a1, a2⟩ := hwD t ht'
    obtain ⟨a3, a4⟩ := hwD (q * t) ⟨by positivity, h1⟩
    have a5 : w t ^ 2 ∈ D := by
      change 1 < ‖w t ^ 2‖
      rw [norm_pow]
      exact one_lt_pow₀ a1 two_ne_zero
    refine hBi a3 a5 ?_
    rw [a4, ← hinv t ht h1, ← a2]; exact hY.dyn _ y a1 (hgr _ a1)
  -- the logarithm
  obtain ⟨ζ, hζ, hζe⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp (positive_interval_simplyConnected hT) isOpen_Ioo hwc
    (by
    rintro ⟨t, ht, h1⟩
    have h2 : 1 < ‖w t‖ := (hwD t ht).1
    rw [h1, norm_zero] at h2; linarith)
  have hζe' : ∀ t ∈ Ioo 0 T, exp (ζ t) = w t := fun t ht => hζe ht
  have hq0 : 0 < q := by linarith
  -- `2 ζ(t) - ζ(q t)` is constant
  have hsub : ∀ t ∈ Ioo 0 (T / q), t ∈ Ioo 0 T ∧ q * t ∈ Ioo 0 T := fun t ht => by
    have h1 : q * t < T := by have := ht.2; rw [lt_div_iff₀ hq0] at this; linarith
    have h2 : 0 < t := ht.1
    exact ⟨⟨h2, by nlinarith⟩, by positivity, h1⟩
  have hTq : 0 < T / q := div_pos hT hq0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ t ∈ Ioo 0 (T / q), 2 * ζ t - ζ (q * t) = m * (2 * π * I) := by
    have h1 : ∀ t ∈ Ioo 0 (T / q), ∃ m : ℤ, 2 * ζ t - ζ (q * t) = m * (2 * π * I) := fun t ht => by
      obtain ⟨a1, a2⟩ := hsub t ht
      have h2 : exp (2 * ζ t) = exp (ζ (q * t)) := by
        rw [hζe' _ a2, hw2 t a1.1 a2.2, ← hζe' t a1, ← Complex.exp_nat_mul]; norm_num
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      exact ⟨m, by rw [hm]; ring⟩
    have hcont : ContinuousOn (fun t => ((2 * ζ t - ζ (q * t)) / (2 * π * I)).re) (Ioo 0 (T / q))
        := by
      refine Complex.continuous_re.comp_continuousOn (ContinuousOn.div_const (ContinuousOn.sub
          (continuousOn_const.mul (hζ.mono fun t ht => (hsub t ht).1)) ?_) _)
      exact hζ.comp (by fun_prop) fun t ht => (hsub t ht).2
    have hval : ∀ t ∈ Ioo 0 (T / q), ∃ m : ℤ, ((2 * ζ t - ζ (q * t)) / (2 * π * I)).re =
        m ∧ 2 * ζ t - ζ (q * t) = m * (2 * π * I) := fun t ht => by
      obtain ⟨m, hm⟩ := h1 t ht
      exact ⟨m, by rw [hm, mul_div_assoc, div_self Complex.two_pi_I_ne_zero, mul_one,
          Complex.intCast_re], hm⟩
    have t0 : T / q / 2 ∈ Ioo 0 (T / q) := ⟨by linarith, by linarith⟩
    obtain ⟨m, hm1, -⟩ := hval _ t0
    refine ⟨m, fun t ht => ?_⟩
    obtain ⟨m', hm1', hm2'⟩ := hval t ht
    have h3 := (isPreconnected_Ioo.image _ hcont)
    have h4 : (m : ℝ) = m' := by
      by_contra hne
      have key : ∀ a b : ℤ, a < b → (a : ℝ) ∈ (fun t => ((2 * ζ t - ζ (q * t)) / (2 * π * I)).re)
          '' Ioo 0 (T / q) → (b : ℝ) ∈ (fun t => ((2 * ζ t - ζ (q * t)) / (2 * π * I)).re)
          '' Ioo 0 (T / q) → False := by
        intro a b hab ha hb
        have h5 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
        obtain ⟨s, hs, h6⟩ := h3.Icc_subset ha hb (show (a : ℝ) + 1 / 2 ∈ Icc (a : ℝ)
            b from ⟨by linarith, by linarith⟩)
        obtain ⟨k, hk, -⟩ := hval s hs
        simp only at h6
        rw [hk] at h6
        have h7 : ((2 * k : ℤ) : ℝ) = ((2 * a + 1 : ℤ) : ℝ) := by push_cast; linarith
        have : 2 * k = 2 * a + 1 := by exact_mod_cast h7
        omega
      have i1 : (m : ℝ) ∈ (fun t => ((2 * ζ t - ζ (q * t)) / (2 * π * I)).re) '' Ioo 0 (T / q) :=
          ⟨_, t0, hm1⟩
      have i2 : (m' : ℝ) ∈ (fun t => ((2 * ζ t - ζ (q * t)) / (2 * π * I)).re) '' Ioo 0 (T / q) :=
          ⟨_, ht, hm1'⟩
      rcases lt_trichotomy m m' with h | h | h
      · exact key _ _ h i1 i2
      · exact hne (by rw [h])
      · exact key _ _ h i2 i1
    rw [hm2']; congr 1; exact_mod_cast h4.symm
  -- the normalized logarithm at `t₀ / q^j`
  set t₀ := T / q / 2 with ht₀
  have ht0 : t₀ ∈ Ioo 0 (T / q) := ⟨by rw [ht₀]; linarith, by rw [ht₀]; linarith⟩
  set κ : ℂ := m * (2 * π * I) with hκ
  set ζ₀ : ℂ := ζ t₀ - κ with hζ₀
  have hexpκ : exp κ = 1 := Complex.exp_eq_one_iff.2 ⟨m, rfl⟩
  have hj : ∀ j : ℕ, t₀ / q ^ j ∈ Ioo 0 (T / q) ∧ ζ (t₀ / q ^ j) - κ = ζ₀ / 2 ^ j := fun j => by
    induction j with
    | zero => exact ⟨by simpa using ht0, by simp [hζ₀]⟩
    | succ j ih =>
      obtain ⟨i1, i2⟩ := ih
      have e : t₀ / q ^ j = q * (t₀ / q ^ (j + 1)) := by rw [pow_succ]; field_simp
      have p1 : 0 < t₀ / q ^ (j + 1) := div_pos ht0.1 (by positivity)
      have p2 : t₀ / q ^ (j + 1) ∈ Ioo 0 (T / q) := ⟨p1, by have := i1.2; rw [e] at this; nlinarith⟩
      refine ⟨p2, ?_⟩
      have h5 := hm _ p2
      rw [← e] at h5
      have h6 : 2 * (ζ (t₀ / q ^ (j + 1)) - κ) = ζ₀ / 2 ^ j := by rw [← i2]; linear_combination h5
      rw [pow_succ (2 : ℂ), ← div_div, ← h6]; ring
  have hγ : ∀ j : ℕ, γ (t₀ / q ^ j) = B (exp (ζ₀ / 2 ^ j)) := fun j => by
    obtain ⟨i1, i2⟩ := hj j
    have i3 := (hsub _ i1).1
    rw [← i2, Complex.exp_sub, hexpκ, div_one, hζe' _ i3, (hwD _ i3).2]
  have hre : 0 < ζ₀.re := by
    have i3 := (hsub _ ht0).1
    have h1 : 1 < ‖w t₀‖ := (hwD _ i3).1
    rw [← hζe' _ i3, Complex.norm_exp, Real.one_lt_exp_iff] at h1
    have h2 : κ.re = 0 := by rw [hκ]; simp
    rw [hζ₀, sub_re, h2, sub_zero]; exact h1
  -- the maps `ζ ↦ B(exp(ζ/2^j))`
  set H : Set ℂ := {z | 0 < z.re} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hHc : IsPreconnected H := (convex_halfSpace_re_gt 0).isPreconnected
  set E : ℕ → ℂ → ℂ := fun j z => B (exp (z / 2 ^ j)) with hE
  have hdre : ∀ (j : ℕ) (z : ℂ), (z / 2 ^ j).re = z.re / 2 ^ j := fun j z => by
    rw [show (2 : ℂ) ^ j = ((2 ^ j : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  have hED : ∀ j, MapsTo (fun z : ℂ => exp (z / 2 ^ j)) H D := fun j z hz => by
    change 1 < ‖exp (z / 2 ^ j)‖
    rw [Complex.norm_exp, Real.one_lt_exp_iff, hdre]; exact div_pos hz (by positivity)
  have hEd : ∀ j, DifferentiableOn ℂ (E j) H := fun j => hBd.comp (by fun_prop) (hED j)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨g, hg, hgl⟩ := Ident.montel (𝒰 := 𝒰) hHo (F := E) fun x hx => by
    refine ⟨x.re / 2, half_pos hx, 2 * (1 + ‖y‖), ?_⟩
    have hsub' : ball x (x.re / 2) ⊆ H := fun z hz => by
      have h1 : |(z - x).re| ≤ ‖z - x‖ := Complex.abs_re_le_norm _
      rw [mem_ball, dist_eq_norm] at hz
      rw [sub_re] at h1
      have := (abs_le.1 h1).1
      change 0 < z.re
      have hx' : 0 < x.re := hx
      linarith
    have h2 : ∀ᶠ j : ℕ in atTop, 2 * x.re ≤ 2 ^ j * Real.log 2 := by
      have h3 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j * Real.log 2) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (Real.log_pos one_lt_two)
      exact h3.eventually_ge_atTop _
    refine h𝒰 ?_
    filter_upwards [h2] with j h3
    refine ⟨(hEd j).mono hsub', fun z hz => ?_⟩
    have hzH := hsub' hz
    have hwz := hED j hzH
    have hz2 : z.re ≤ 2 * x.re := by
      have h1 : |(z - x).re| ≤ ‖z - x‖ := Complex.abs_re_le_norm _
      rw [mem_ball, dist_eq_norm] at hz
      rw [sub_re] at h1
      have hx' : 0 < x.re := hx
      linarith [(abs_le.1 h1).2]
    have h5 : Gr y (E j z) ≤ Real.log 2 := by
      have h6 := hY.gr _ y hwz (hgr _ hwz)
      simp only at h6
      rw [Complex.norm_exp, Real.log_exp, hdre] at h6
      change Gr y (Y (exp (z / 2 ^ j)) y) ≤ _
      rw [h6, div_le_iff₀ (by positivity)]; linarith
    have h8 := (abs_le.1 (ParamFacts.Lp_near y (E j z))).2
    have h9 : Real.log (max 1 ‖E j z‖) ≤ Real.log (2 * (1 + ‖y‖)) := by
      rw [Real.log_mul two_ne_zero (by positivity)]
      have : FinOrb.Lp (E j z) = Real.log (max 1 ‖E j z‖) := rfl
      linarith
    exact (le_max_right _ _).trans ((Real.log_le_log_iff (lt_of_lt_of_le one_pos (le_max_left _
        _)) (by positivity)).1 h9)
  -- on the positive axis they converge to `b`
  have hray : ∀ s : ℝ, 0 < s → Tendsto (fun j : ℕ => E j (s : ℂ)) atTop (𝓝 b) := fun s hs => by
    have h1 : Tendsto (fun j : ℕ => s / 2 ^ j) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => mem_Ioi.2 (by positivity)⟩
      have h2 := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α :=
          ℝ))).inv_tendsto_atTop.const_mul s
      rw [mul_zero] at h2; exact h2.congr fun j => by simp only [Pi.inv_apply]; rw [div_eq_mul_inv]
    refine (hb.comp h1).congr fun j => ?_
    simp only [Function.comp, Crossing.rayG, hE]
    congr 2; push_cast; ring
  have hgb : ∀ s : ℝ, 0 < s → g (s : ℂ) = b := fun s hs => by
    have h1 : (s : ℂ) ∈ H := by change 0 < (s : ℂ).re; rwa [ofReal_re]
    exact tendsto_nhds_unique (hgl.tendsto_at h1) ((hray s hs).mono_left h𝒰)
  have hgc : EqOn g (fun _ => b) H := by
    have h1 : (1 : ℂ) ∈ H := by change 0 < (1 : ℂ).re; simp
    refine (hg.analyticOnNhd hHo).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hHc h1
        ?_
    have h2 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s :=
          {1}ᶜ)); rwa [ofReal_one] at this
      · filter_upwards [self_mem_nhdsWithin] with s hs h3
        exact hs (by simpa using h3)
    refine h2.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with s hs using hgb s hs
  have hζH : ζ₀ ∈ H := hre
  have h1 : Tendsto (fun j => E j ζ₀) 𝒰 (𝓝 b) := by have := hgl.tendsto_at hζH; rwa [hgc hζH]
      at this
  have h2 : Tendsto (fun j : ℕ => γ (t₀ / q ^ j)) atTop (𝓝 v) := by
    refine hv.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => (hj j).1.1⟩)
    have h3 := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < q by
        linarith)).inv_tendsto_atTop.const_mul t₀
    rw [mul_zero] at h3; exact h3.congr fun j => by simp only [Pi.inv_apply]; rw [div_eq_mul_inv]
  exact tendsto_nhds_unique ((h2.mono_left h𝒰).congr fun j => hγ j) h1

end MLC.LitRen
