/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DynRB
public import LeanPool.MandelbrotLocalConnectivity.RayLD
public import LeanPool.MandelbrotLocalConnectivity.FlowD

/-!
# Dynamic rays for all parameters, III: periodic rays land

`Strip c m α p`: `p` is the inverse of the Böttcher coordinate near a periodic ray, in the
logarithmic coordinate `w`, `exp w = ζ`, on a strip `|Im w| < α`; the ray is the real line. For `c
∈ M` the strip can have the width `π`
(`MLC/RayLC.lean`); for `c ∉ M` it is narrow. The proofs of `MLC/RayLC.lean` need only a strip.

* `Strip.koebe`, `Strip.small`: the Koebe estimate along the ray;
* `harm`: Green's function is harmonic where it is positive, for every `c`;
* `Strip.lands`, `Strip.snail`: the ray lands at a fixed point of the return map, where the
  derivative is `1` or the point is repelling;
* `SRay.inj`, `SRay.strip`: a sector around a periodic ray gives a strip;
* `lands`: **a periodic ray that exists down to the potential `0` lands at a repelling point, or
  at a point where the return map has derivative `1`**, for every `c`; `lands_rep`: at a repelling
  point, if `c ∉ M`; `lands_pre`: preperiodic
  rays land.
-/

@[expose] public section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped Real

namespace MLC.DynR
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire MLC.ParamRays
open MLC.RayL (KJ KJ_closed KJ_nonempty near_K str_convex tendsto_of_finite
  exists_pow_near_one harnack exp_inj_str Str)

variable {Y : ℂ → ℂ → ℂ} {c : ℂ} {θ κ s : ℝ} {Ψ : ℂ → ℂ}

/-! ## 1. Strips -/

/--
**The Böttcher coordinate on a strip around a ray that `f_c^m` maps to itself**, in the
logarithmic coordinate
-/
structure Strip (c : ℂ) (m : ℕ) (α : ℝ) (p : ℂ → ℂ) : Prop where
  pos : 0 < α
  le : α ≤ 1
  diff : DifferentiableOn ℂ p {w | |w.im| < α}
  inj :
    ∀ w ∈ {w : ℂ | |w.im| < α},
      ∀ w' ∈ {w : ℂ | |w.im| < α},
        ‖exp w‖ < Real.exp 1 → ‖exp w'‖ < Real.exp 1 → p w = p w' → w = w'
  gr : ∀ w ∈ {w : ℂ | |w.im| < α}, Gr c (p w) = (exp w).re
  per : ∀ s : ℝ, (f c)^[m] (p s) = p ((s + m * Real.log 2 : ℝ) : ℂ)

lemma strip_open (α : ℝ) : IsOpen {w : ℂ | |w.im| < α} := isOpen_lt (by fun_prop) continuous_const

/-- **Green's function is harmonic where it is positive**, for every parameter. -/
theorem harm (hY : Boe Y) (c : ℂ) : HarmonicOnNhd (Gr c) {z | 0 < Gr c z} := fun z hz =>
  by
  let D : Set ℂ := {w | 1 < ‖w‖ ∧ Gr c 0 < Real.log ‖w‖}
  let Φ : ℂ → ℂ := fun w => Y w c
  have hD : IsOpen D :=
    by
    have e : D = {w | 1 < ‖w‖} ∩ {w | Real.exp (Gr c 0) < ‖w‖} :=
      by
      ext w; constructor
      · exact fun h => ⟨h.1, (Real.lt_log_iff_exp_lt (one_pos.trans h.1)).1 h.2⟩
      · exact fun h => ⟨h.1, (Real.lt_log_iff_exp_lt (one_pos.trans h.1)).2 h.2⟩
    rw [e]
    exact
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_const continuous_norm)
  have hΦ : DifferentiableOn ℂ Φ D := fun w hw =>
    ((ParamFacts.ext_of_boe hY).diffw w c hw.1 hw.2).differentiableWithinAt
  have hi : InjOn Φ D := fun w hw w' hw' e => hY.inj w w' c hw.1 hw.2 hw'.1 hw'.2 e
  obtain ⟨k, hk⟩ := exists_pow (show 0 < Gr c z from hz) (Gr c 0)
  rw [← Gr_iter] at hk
  obtain ⟨w, h1, h2, hw⟩ := ParamFacts.boe_surj hY c _ hk
  have hwD : w ∈ D := ⟨h1, h2⟩
  have hO : IsOpen (Φ '' D) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨v, hv, rfl⟩
    rw [←
      ((hΦ.analyticAt (hD.mem_nhds hv)).hasStrictDerivAt).map_nhds_eq
        (Koebe.deriv_ne_zero_of_injOn hD hΦ hi hv)]
    exact image_mem_map (hD.mem_nhds hv)
  have hinv : ∀ v ∈ D, Function.invFunOn Φ D (Φ v) = v := fun v hv =>
    hi.leftInvOn_invFunOn hv
  have hA : AnalyticAt ℂ (Function.invFunOn Φ D) (Φ w) :=
    DifferentiableOn.analyticAt (s := Φ '' D)
      (by
        rintro _ ⟨v, hv, rfl⟩
        exact
          (Chart.hasDerivAt_invFunOn hD hΦ hi hv
              (Koebe.deriv_ne_zero_of_injOn hD hΦ hi
                hv)).differentiableAt.differentiableWithinAt)
      (hO.mem_nhds ⟨w, hwD, rfl⟩)
  have hw' : Φ w = (f c)^[k] z := hw
  have hB : AnalyticAt ℂ (fun x => Function.invFunOn Φ D ((f c)^[k] x)) z :=
    (hw' ▸ hA).comp ((iter_diff c k).analyticAt z)
  have h0 : Function.invFunOn Φ D ((f c)^[k] z) ≠ 0 := by
    rw [← hw', hinv w hwD]; exact norm_pos_iff.1 (one_pos.trans h1)
  have h3 := (hB.harmonicAt_log_norm h0).const_smul (c := ((2 : ℝ) ^ k)⁻¹)
  refine (harmonicAt_congr_nhds ?_).1 h3
  filter_upwards [((f_cont c).iterate k).continuousAt.preimage_mem_nhds
      (hO.mem_nhds ⟨w, hwD, hw'⟩)] with
    x hx
  obtain ⟨v, hv, h4⟩ := hx
  have h5 := Gr_iter c x k
  rw [← h4, hY.gr v c hv.1 hv.2] at h5
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← h4, hinv v hv, h5]; field_simp

namespace Strip
variable {m : ℕ} {α : ℝ} {p : ℂ → ℂ} (P : Strip c m α p)
include P

lemma real_mem (s : ℝ) : (s : ℂ) ∈ {w : ℂ | |w.im| < α} := by
  change |(s : ℂ).im| < α; rw [ofReal_im, abs_zero]; exact P.pos

lemma cont : Continuous fun s : ℝ => p s :=
  P.diff.continuousOn.comp_continuous continuous_ofReal P.real_mem

lemma gr_real (s : ℝ) : Gr c (p s) = Real.exp s := by
  rw [P.gr s (P.real_mem s), ← ofReal_exp, ofReal_re]

/-- **The Koebe estimate along the ray.** -/
theorem koebe (s : ℝ) (hs0 : s ≤ 0) : α * ‖deriv p s‖ ≤ 4 * infDist (p s) (KJ c) :=
  by
  have hs : ball (s : ℂ) α ⊆ {w : ℂ | |w.im| < α} := fun v hv =>
    by
    have h1 := (abs_im_le_norm (v - s)).trans_lt (mem_ball_iff_norm.1 hv)
    rwa [sub_im, ofReal_im, sub_zero] at h1
  have hn : ∀ v ∈ ball (s : ℂ) α, ‖exp v‖ < Real.exp 1 := fun v hv =>
    by
    have h1 := (re_le_norm (v - s)).trans_lt (mem_ball_iff_norm.1 hv)
    rw [sub_re, ofReal_re] at h1
    rw [norm_exp]; exact Real.exp_lt_exp.2 (by linarith [P.le])
  have hi : InjOn p (ball (s : ℂ) α) := fun v hv v' hv' e =>
    P.inj v (hs hv) v' (hs hv') (hn v hv) (hn v' hv') e
  have hq := Cusp.quarter' P.pos (P.diff.mono hs) hi
  have h1 : α * ‖deriv p s‖ / 4 ≤ infDist (p s) (KJ c) :=
    (le_infDist (KJ_nonempty c)).2 fun y hy =>
      by
      by_contra! h
      obtain ⟨v, hv, h2⟩ := hq (mem_ball'.2 h)
      have h3 := P.gr v (hs hv)
      rw [h2, show Gr c y = 0 from hy, exp_re] at h3
      have h4 := abs_lt.1 (show |v.im| < α from hs hv)
      have h5 : 0 < Real.cos v.im :=
        Real.cos_pos_of_mem_Ioo
          ⟨by linarith [P.le, Real.pi_gt_three], by linarith [P.le, Real.pi_gt_three]⟩
      linarith [mul_pos (Real.exp_pos v.re) h5]
  linarith

/-- the length of a piece of the ray, from a bound of the derivative -/
lemma step {a b C : ℝ} (hC : ∀ u ∈ Icc a b, ‖deriv p u‖ ≤ C) {u v : ℝ} (hu : u ∈ Icc a b)
    (hv : v ∈ Icc a b) : ‖p v - p u‖ ≤ C * |v - u| :=
  by
  have h :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun u : ℝ => p u)
      (f' := fun u : ℝ => deriv p u) (s := Icc a b) (C := C)
      (fun u _ =>
        ((P.diff.differentiableAt
              ((strip_open α).mem_nhds
                (P.real_mem u))).hasDerivAt.comp_ofReal).hasDerivWithinAt)
      hC (convex_Icc a b) hu hv
  rwa [Real.norm_eq_abs] at h

/-- near `K` a step of bounded length on the ray is small in the plane -/
theorem small {ε : ℝ} (hε : 0 < ε) :
    ∃ S ≤ (0 : ℝ), ∀ u v : ℝ, u ≤ S → v ≤ S → ‖p v - p u‖ ≤ ε * |v - u| :=
  by
  have hα := P.pos
  obtain ⟨τ, hτ, h1⟩ := near_K c (ε := α * ε / 4) (by positivity)
  refine ⟨min 0 (Real.log τ - 1), min_le_left _ _, fun u v hu hv => ?_⟩
  refine
    P.step (a := min u v) (b := max u v) (fun x hx => ?_) ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩
  have hx1 : x ≤ min 0 (Real.log τ - 1) := hx.2.trans (max_le hu hv)
  have h2 : Gr c (p x) < τ := by
    rw [P.gr_real]
    calc
      _ < Real.exp (Real.log τ) :=
        Real.exp_lt_exp.2 (by linarith [min_le_right 0 (Real.log τ - 1)])
      _ = τ := Real.exp_log hτ
  have h3 := P.koebe x (hx1.trans (min_le_left _ _))
  have h4 := h1 _ h2
  exact le_of_mul_le_mul_left (by linarith : α * ‖deriv p x‖ ≤ α * ε) hα

/-- **A periodic ray lands**, at a fixed point of the return map. -/
theorem lands (hm : 0 < m) :
    ∃ x, (f c)^[m] x = x ∧ Tendsto (fun s : ℝ => p s) atBot (𝓝 x) :=
  by
  have hL : 0 < m * Real.log 2 := mul_pos (by exact_mod_cast hm) (Real.log_pos one_lt_two)
  have hc : Continuous fun z => ‖(f c)^[m] z - z‖ :=
    (((f_cont c).iterate m).sub continuous_id).norm
  refine tendsto_of_finite P.cont (AMap.finite_fix hm c) fun ε hε => ?_
  let D : Set ℂ := {z | Gr c z ≤ 1} ∩ {z | ∀ y ∈ {z | (f c)^[m] z = z}, ε ≤ ‖z - y‖}
  have hD : IsCompact D :=
    by
    refine
      Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le (Delay.Gr_continuous c) continuous_const).inter ?_) ?_
    · simp only [ofPred_forall]
      exact
        isClosed_iInter fun y =>
          isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
    · exact
        (isBounded_iff_forall_norm_le.2
              ⟨_, fun z (hz : Gr c z ≤ 1) =>
                (norm_le_exp_Lp z).trans
                  (Real.exp_le_exp.2 ((Lp_le c z).trans (add_le_add_left hz _)))⟩).subset
          inter_subset_left
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ z ∈ D, δ ≤ ‖(f c)^[m] z - z‖ :=
    by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => absurd (h ▸ hz : z ∈ (∅ : Set ℂ)) (notMem_empty z)⟩
    · obtain ⟨z₀, h1, h2⟩ := hD.exists_isMinOn h hc.continuousOn
      refine ⟨_, norm_pos_iff.2 fun h => ?_, h2⟩
      have := h1.2 z₀ (sub_eq_zero.1 h); rw [sub_self, norm_zero] at this; linarith
  obtain ⟨S, hS0, hS⟩ := P.small (ε := δ / (2 * (m * Real.log 2))) (by positivity)
  filter_upwards [eventually_le_atBot (S - m * Real.log 2)] with s hs
  by_contra! h2
  have h3 : p s ∈ D := by
    refine ⟨?_, h2⟩
    change Gr c _ ≤ 1
    rw [P.gr_real]
    exact Real.exp_le_one_iff.2 (by linarith)
  have h4 := h1 _ h3
  rw [P.per] at h4
  have h5 := hS s (s + m * Real.log 2) (by linarith) (by linarith)
  rw [add_sub_cancel_left, abs_of_pos hL] at h5
  have h6 : δ / (2 * (m * Real.log 2)) * (m * Real.log 2) = δ / 2 := by field_simp
  rw [h6] at h5; linarith

/-- **The snail lemma for rays**: if the ray, fixed by `f^m`, lands at `x`, then `f^m` has
derivative `1` at `x`, or `x` is repelling. Koebe's theorem gives points `q` of the ray,
arbitrarily near `x`, whose distance to `K` is comparable to
`|q - x|`; if the multiplier is `λ ≠ 1`, `|λ| = 1`, some iterate of `f^m` moves `q` by a small
part of this distance, but multiplies the potential by at least `2`, against Harnack's inequality.
-/
theorem snail (hY : Boe Y) (hm : 0 < m) {x : ℂ} (hlim : Tendsto (fun s : ℝ => p s) atBot (𝓝 x))
    : deriv (f c)^[m] x = 1 ∨ 1 < ‖deriv (f c)^[m] x‖ := by
  set l := deriv (f c)^[m] x with hld
  have hx : (f c)^[m] x = x := by
    have h1 := (((f_cont c).iterate m).tendsto x).comp hlim
    refine tendsto_nhds_unique h1 (Tendsto.congr (fun s => (P.per s).symm) ?_)
    exact hlim.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  by_contra! hcon
  obtain ⟨hl1, hl2⟩ := hcon
  have hln : ‖l‖ = 1 := by
    refine le_antisymm hl2 (not_lt.1 fun h => ?_)
    obtain ⟨s, h2⟩ := (hlim.eventually ((Centers.isOpen_intK c).mem_nhds (attr_intK hm hx
        h))).exists
    have h4 : Gr c (p s) = 0 := interior_subset h2
    rw [P.gr_real] at h4
    exact absurd h4 (Real.exp_pos s).ne'
  have hK : (KJ c).Nonempty := KJ_nonempty c
  have hα := P.pos
  set κ := ‖l - 1‖ with hκ
  have hκ0 : 0 < κ := norm_pos_iff.2 (sub_ne_zero.2 hl1)
  set L := m * Real.log 2 with hL'
  have hL : 0 < L := mul_pos (by exact_mod_cast hm) (Real.log_pos one_lt_two)
  let C := 4 * L / α + 8 * L / α / κ
  have hC : 0 < C := by positivity
  obtain ⟨n, hn, hn1⟩ := exists_pow_near_one hln (ε := 1 / (8 * C)) (by positivity)
  have hd : HasDerivAt (f c)^[m] l x := (iter_diff c m x).hasDerivAt
  have hdn : HasDerivAt ((f c)^[m])^[n] (l ^ n) x := HasDerivAt.iterate x hd hx n
  -- the return map and its iterate near `x`
  have e1 : ∀ᶠ z in 𝓝 x, κ / 2 * ‖z - x‖ ≤ ‖(f c)^[m] z - z‖ := by
    filter_upwards [(hasDerivAt_iff_isLittleO.1 hd).def (half_pos hκ0)] with z hz
    rw [hx, smul_eq_mul] at hz
    have h1 : (z - x) * (l - 1) = ((f c)^[m] z - z) - ((f c)^[m] z - x - (z - x) * l) := by ring
    have h2 := norm_sub_le ((f c)^[m] z - z) ((f c)^[m] z - x - (z - x) * l)
    rw [← h1, norm_mul] at h2; linarith
  have e2 : ∀ᶠ z in 𝓝 x, ‖((f c)^[m])^[n] z - z‖ ≤ 1 / (4 * C) * ‖z - x‖ := by
    filter_upwards [(hasDerivAt_iff_isLittleO.1 hdn).def (by positivity : 0 < 1 / (8 * C))]
        with z hz
    rw [Function.iterate_fixed hx, smul_eq_mul] at hz
    have h1 : ((f c)^[m])^[n] z - z = (((f c)^[m])^[n] z - x - (z - x) * l ^ n) + (z - x)
        * (l ^ n - 1) := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc _ ≤ 1 / (8 * C) * ‖z - x‖ + ‖z - x‖ * (1 / (8 * C)) := by gcongr
      _ = _ := by field_simp; ring
  obtain ⟨S, hS⟩ := eventually_atBot.1 ((hlim.eventually (e1.and e2)).and (eventually_le_atBot (0
      : ℝ)))
  set s := S - L with hs
  -- the point of the step that is farthest from `K`
  have hdc : Continuous fun u : ℝ => infDist (p u) (KJ c) := (continuous_infDist_pt _).comp P.cont
  obtain ⟨u, hu, hmax⟩ := (isCompact_Icc (a := s) (b := s + L)).exists_isMaxOn ⟨s, le_rfl,
      by linarith⟩ hdc.continuousOn
  set q := p u with hq
  set d := infDist q (KJ c) with hd'
  have hstep : ∀ v ∈ Icc s (s + L), ‖p v - p s‖ ≤ 4 * d / α * L := fun v hv => by
    have h1 := P.step (a := s) (b := s + L) (C := 4 * d / α) (fun x hx => by
      have h2 := P.koebe x (hx.2.trans (by simp only [hs, sub_add_cancel]; exact (hS S le_rfl).2))
      have h3 : infDist (p x) (KJ c) ≤ d := hmax hx
      rw [le_div_iff₀ hα]; linarith) (u := s) (v := v) ⟨le_rfl, by linarith⟩ hv
    refine h1.trans ?_
    rw [abs_of_nonneg (by linarith [hv.1])]
    exact mul_le_mul_of_nonneg_left (by linarith [hv.2]) (div_nonneg (mul_nonneg (by norm_num)
        infDist_nonneg) hα.le)
  have hsx := (hS s (by linarith)).1.1
  have huS : u ≤ S := by have := hu.2; rwa [hs, sub_add_cancel] at this
  have hqx := (hS u huS).1.2
  rw [P.per] at hsx
  have h1 : κ / 2 * ‖p s - x‖ ≤ 4 * d / α * L := hsx.trans (hstep (s + L) ⟨by linarith, le_rfl⟩)
  have h2 : ‖q - x‖ ≤ C * d := by
    have h3 := norm_add_le (q - p s) (p s - x)
    rw [sub_add_sub_cancel] at h3
    have h4 : ‖p s - x‖ ≤ 8 * L / α / κ * d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
      have : 4 * d / α * L = 4 * L / α * d := by ring
      have : 8 * L / α * d = 2 * (4 * L / α * d) := by ring
      linarith
    have h5 := hstep u hu
    calc _ ≤ 4 * d / α * L + 8 * L / α / κ * d := by linarith
      _ = C * d := by simp only [C]; ring
  have hGq : 0 < Gr c q := by rw [hq, P.gr_real]; exact Real.exp_pos u
  have hd0 : 0 < d := ((KJ_closed c).notMem_iff_infDist_pos hK).1 fun h => hGq.ne' h
  have h6 : ‖((f c)^[m])^[n] q - q‖ ≤ d / 4 := by
    refine hqx.trans ?_
    calc _ ≤ 1 / (4 * C) * (C * d) := by gcongr
      _ = d / 4 := by field_simp
  have hB : ball q d ⊆ {z | 0 < Gr c z} := fun z hz => lt_of_le_of_ne (Gr_nonneg _ _) fun h => by
    have h7 := infDist_le_dist_of_mem (x := q) (show z ∈ KJ c from h.symm)
    rw [mem_ball'] at hz; linarith
  have h8 := (harnack (fun z hz => harm hY c z (hB hz)) hB (mem_ball_iff_norm.2 (h6.trans_lt (by
      linarith)))).1
  rw [show ((f c)^[m])^[n] q = (f c)^[m * n] q by rw [Function.iterate_mul]] at h8 h6
  rw [Gr_iter] at h8
  set e := ‖(f c)^[m * n] q - q‖
  have h9 : (2 : ℝ) ≤ 2 ^ (m * n) := le_self_pow₀ one_le_two (Nat.mul_pos hm hn).ne'
  have h10 : 0 < d - e := by linarith
  have h11 : (d - e) * (2 * Gr c q) ≤ (d - e) * (2 ^ (m * n) * Gr c q) := by gcongr
  have h12 : (d - e) * (2 * Gr c q) ≤ (d + e) * Gr c q := h11.trans h8
  nlinarith [mul_nonneg (sub_nonneg.2 h6) hGq.le, mul_pos hd0 hGq]

end Strip

/-! ## 2. From a sector to a strip -/

section
variable (hY : Boe Y)
include hY

lemma SRay.gr (h : SRay Y c θ κ s Ψ) (hs : 0 ≤ s) {ζ : ℂ} (hζ : ζ ∈ Sec κ s) :
    Gr c (Ψ ζ) = ζ.re :=
  by
  obtain ⟨k, hk⟩ := exists_pow (hs.trans_lt hζ.1) (Gr c 0)
  have h1 := Gr_iter c (Ψ ζ) k
  rw [h.dyn ζ hζ k hk, E_gr hY (by rwa [pow_re]), pow_re] at h1
  exact (mul_left_cancel₀ (by positivity) h1).symm

/--
the continued coordinate is injective up to full turns: two points with the same value lie on two
lifts of one ray, which agree up to `∞`
-/
theorem SRay.inj (h : SRay Y c θ κ 0 Ψ) (hκ : 0 < κ) {ζ ζ' : ℂ} (hζ : ζ ∈ Sec κ 0)
    (hζ' : ζ' ∈ Sec κ 0) (e : Ψ ζ = Ψ ζ') : ∃ m : ℤ, ζ' = ζ + m * (2 * π * I) :=
  by
  have hre : ζ.re = ζ'.re := by rw [← h.gr hY le_rfl hζ, ← h.gr hY le_rfl hζ', e]
  have hup : ∀ {ζ : ℂ}, ζ ∈ Sec κ 0 → ∀ u : ℝ, 0 ≤ u → ζ + u ∈ Sec κ 0 := fun {ζ} hζ u hu =>
    by
    have h1 : (ζ + u).re = ζ.re + u := by simp
    have h2 : (ζ + u).im = ζ.im := by simp
    refine ⟨by rw [h1]; linarith [hζ.1], ?_⟩
    rw [h1, h2]; nlinarith [hζ.2, mul_nonneg hκ.le hu]
  have hEE :
    ∀ {φ : ℝ} {x x' : ℂ} (m : ℤ), x' = x + m * (2 * π * I) → E Y c φ x' = E Y c φ x :=
    fun {φ x x'} m hm => by
      rw [E, E]
      congr 1
      exact exp_eq_exp_iff_exists_int.2 ⟨m, by rw [hm]; ring⟩
  obtain ⟨k, hk⟩ := exists_pow hζ.1 (Gr c 0)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (2 : ℂ) ^ k * ζ' = 2 ^ k * ζ + m * (2 * π * I) :=
    by
    have h1 : E Y c (2 ^ k * θ) (2 ^ k * ζ) = E Y c (2 ^ k * θ) (2 ^ k * ζ') := by
      rw [← h.dyn ζ hζ k hk, ← h.dyn ζ' hζ' k (by rwa [← hre]), e]
    obtain ⟨m, hm⟩ :=
      (hY.bot c).inj _ _ (by rwa [E_re, pow_re]) (by rwa [E_re, pow_re, ← hre]) h1
    exact ⟨m, by linear_combination hm⟩
  have hc : ∀ {ζ : ℂ}, ζ ∈ Sec κ 0 → ContinuousOn (fun u : ℝ => Ψ (ζ + u)) (Ici 0) :=
    fun {ζ} hζ => h.diff.continuousOn.comp (by fun_prop) fun u hu => hup hζ u hu
  have hkey : EqOn (fun u : ℝ => Ψ (ζ + u)) (fun u : ℝ => Ψ (ζ' + u)) (Ici 0) :=
    by
    refine
      lift_unique (c := c) isPreconnected_Ici (hc hζ) (hc hζ')
        (fun u hu => ⟨k, fun i _ => h.ne _ (hup hζ u hu) i, ?_⟩) (x₀ := 0) self_mem_Ici
        (by simpa using e)
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : (0 : ℝ) ≤ v := hv
    have h1 : ∀ x : ℂ, (x + v).re = x.re + v := fun x => by simp
    have h2 : Gr c 0 < 2 ^ k * (ζ.re + v) := hk.trans_le (by gcongr; linarith)
    rw [h.dyn _ (hup hζ v hv) k (by rwa [h1]),
      h.dyn _ (hup hζ' v hv) k (by rwa [h1, ← hre])]
    exact (hEE m (by rw [mul_add, hm]; ring)).symm
  have hG := Gr_nonneg c 0
  have h3 := hkey (show (Gr c 0 : ℝ) ∈ Ici 0 from hG)
  have h4 : ∀ x : ℂ, (x + (Gr c 0 : ℝ)).re = x.re + Gr c 0 := fun x => by simp
  have h5 : Gr c 0 < (ζ + (Gr c 0 : ℝ)).re := by rw [h4]; linarith [hζ.1]
  have h6 : Gr c 0 < (ζ' + (Gr c 0 : ℝ)).re := by rw [h4]; linarith [hζ'.1]
  simp only at h3
  rw [h.top (hup hζ _ hG) h5, h.top (hup hζ' _ hG) h6] at h3
  obtain ⟨m', hm'⟩ := (hY.bot c).inj _ _ (by rwa [E_re]) (by rwa [E_re]) h3
  exact ⟨m', by linear_combination hm'⟩

/-- **A sector around a periodic ray gives a strip.** -/
theorem SRay.strip (h : SRay Y c θ κ 0 Ψ) (hκ : 0 < κ) {m : ℕ}
    (hθ : ∃ a : ℤ, 2 ^ m * θ = θ + a) : Strip c m (min 1 (κ / 2)) fun w => Ψ (exp w) :=
  by
  have hmem : ∀ w ∈ {w : ℂ | |w.im| < min 1 (κ / 2)}, exp w ∈ Sec κ 0 := fun w hw =>
    by
    have h0 : |w.im| < min 1 (κ / 2) := hw
    have h1 : |w.im| < 1 := h0.trans_le (min_le_left _ _)
    have h2 : |w.im| < κ / 2 := h0.trans_le (min_le_right _ _)
    have h3 : 1 / 2 < Real.cos w.im :=
      by
      have h4 := Real.one_sub_sq_div_two_le_cos (x := w.im)
      have h5 : w.im ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 h1
      linarith
    have h6 := Real.exp_pos w.re
    refine ⟨by rw [exp_re]; exact mul_pos h6 (by linarith), ?_⟩
    rw [Complex.exp_im, exp_re, abs_mul, abs_of_pos h6, mul_left_comm]
    refine
      mul_lt_mul_of_pos_left ((Real.abs_sin_le_abs (x := w.im)).trans_lt (h2.trans ?_)) h6
    nlinarith
  have hstr : ∀ w ∈ {w : ℂ | |w.im| < min 1 (κ / 2)}, w ∈ Str := fun w hw =>
    by
    have h0 : |w.im| < min 1 (κ / 2) := hw
    change |w.im| < π / 2
    linarith [min_le_left 1 (κ / 2), Real.pi_gt_three]
  obtain ⟨a, ha⟩ := hθ
  refine
    { pos := lt_min one_pos (half_pos hκ), le := min_le_left _ _,
      diff := h.diff.comp (by fun_prop) hmem, inj := fun w hw w' hw' h1 h2 e => ?_,
      gr := fun w hw => h.gr hY le_rfl (hmem w hw), per := fun s => ?_ }
  · obtain ⟨n, hn⟩ := h.inj hY hκ (hmem w hw) (hmem w' hw') e
    have h3 : (n : ℂ) * (2 * π * I) = exp w' - exp w := by linear_combination -hn
    have h4 : |(n : ℝ)| * (2 * π) < 2 * Real.exp 1 :=
      by
      have h5 := norm_sub_le (exp w') (exp w)
      rw [← h3, norm_mul, norm_mul, norm_mul, norm_I, norm_intCast, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le] at h5
      simp only [Complex.norm_ofNat, mul_one] at h5
      linarith
    have h5 := Real.exp_one_lt_d9; have h6 := Real.pi_gt_three
    have h7 : |(n : ℝ)| < 1 := by by_contra! h; nlinarith
    have h8 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
    refine exp_inj_str (hstr w hw) (hstr w' hw') ?_
    rw [h8] at h3; push_cast at h3; linear_combination h3
  · have hd := (⟨_, h.ray hκ le_rfl⟩ : Def Y c θ 0)
    have e1 : ∀ u : ℝ, Ψ (exp u) = dyr Y c θ (Real.exp u) := fun u => by
      rw [(h.ray hκ le_rfl).eq le_rfl (Real.exp_pos u), ofReal_exp]
    have e2 : Real.exp (s + m * Real.log 2) = 2 ^ m * Real.exp s := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log two_pos]; ring
    rw [e1, e1, e2, dyr_per hd le_rfl (Real.exp_pos s) ⟨a, ha⟩]

/-! ## 3. The landing theorem -/

omit hY in
lemma lands_iff {R : ℝ → ℂ} {x : ℂ} :
    Tendsto R (𝓝[>] 0) (𝓝 x) ↔ Tendsto (fun s : ℝ => R (Real.exp s)) atBot (𝓝 x) :=
  by
  constructor
  · exact fun h => h.comp Real.tendsto_exp_atBot_nhdsGT
  · intro h
    refine Tendsto.congr' ?_ (h.comp Real.tendsto_log_nhdsGT_zero)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp]; rw [Real.exp_log ht]

/-- a preperiodic ray that exists down to the potential `0` has a sector around it -/
theorem exists_sray (h : Def Y c θ 0) {l n : ℕ} (hn : 0 < n)
    (hθ : ∃ m : ℤ, 2 ^ (l + n) * θ = 2 ^ l * θ + m) : ∃ κ > 0, ∃ Ψ, SRay Y c θ κ 0 Ψ :=
  by
  rcases (Gr_nonneg c 0).eq_or_lt with h0 | h0
  · exact ⟨1, one_pos, _, sector_conn hY h0.symm θ 1⟩
  · have h1 : Gr c c = 2 * Gr c 0 := by
      have := Gr_iter c 0 1
      rwa [pow_one, Function.iterate_one, show f c 0 = c by simp [f]] at this
    obtain ⟨w, hw1, hw2, hw⟩ := ParamFacts.boe_surj hY c c (by linarith)
    have e : exp ((Real.log ‖w‖ : ℝ) + 2 * π * I * (arg w / (2 * π) : ℝ)) = w :=
      by
      have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2 :
        ((Real.log ‖w‖ : ℝ) + 2 * π * I * (arg w / (2 * π) : ℝ) : ℂ) = Complex.log w := by
        rw [Complex.log]; push_cast; field_simp
      rw [h2, exp_log (norm_pos_iff.1 (one_pos.trans hw1))]
    have hc : top Y c (arg w / (2 * π)) (Real.log ‖w‖) = c := by
      rw [top, Crossing.rayG, e]; exact hw
    exact sector_of_ne hY hw2 hc hn hθ ((def_iff hY hw2 hc).1 h)

/--
**Periodic rays land, for every parameter.** A periodic ray that exists down to the potential `0`
lands at a fixed point `x` of the return map `f_c^n`; `x` is repelling, or `f_c^n` has the
derivative `1` at `x`.
-/
theorem lands (h : Def Y c θ 0) {n : ℕ} (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) :
    ∃ x,
      Pseudo.Lands (dyr Y) c θ x ∧
        (f c)^[n] x = x ∧ (1 < ‖deriv (f c)^[n] x‖ ∨ deriv (f c)^[n] x = 1) :=
  by
  obtain ⟨κ, hκ, Ψ, hΨ⟩ := exists_sray hY h (l := 0) hn (by simpa using hθ)
  have P := hΨ.strip hY hκ hθ
  obtain ⟨x, h1, h2⟩ := P.lands hn
  refine ⟨x, lands_iff.2 (h2.congr fun s => ?_), h1, (P.snail hY hn h2).symm⟩
  rw [(hΨ.ray hκ le_rfl).eq le_rfl (Real.exp_pos s), ofReal_exp]

omit hY in
/--
**A cycle of multiplier `1` attracts the critical point**, so it exists only if the Julia set is
connected.
-/
theorem Gr_of_parabolic {n : ℕ} (hn : 0 < n) {x : ℂ} (hx : (f c)^[n] x = x)
    (hd : deriv (f c)^[n] x = 1) : Gr c 0 = 0 :=
  by
  have hd' : HasDerivAt (f c)^[n] 1 x := hd ▸ (iter_diff c n x).hasDerivAt
  obtain ⟨N, g, hN, -, hg0, -, hO⟩ := SatRoot.exists_expansion hn hx hd'
  obtain ⟨v, -, hv⟩ := SatRoot.exists_attr hN hg0
  obtain ⟨χ, R, -, -, -, -, k, hk, hk0⟩ :=
    (Flw.flower c x n N (g 0) hn hN hg0 hO).petal v hv
  have h1 : Gr c k = 0 :=
    RootMap.Gr_of_lim hn hx (RootMap.Dir.lim (connectedComponentIn_subset _ _ hk) hN)
  obtain ⟨i, h2⟩ : ∃ i, (f c)^[i] k = 0 :=
    by
    by_contra! h
    obtain ⟨l, hl, h3⟩ := iter_deriv_ne (k := n) fun i _ => h i
    exact hl (h3.deriv ▸ hk0)
  have h3 := Gr_iter c k i
  rwa [h2, h1, mul_zero] at h3

/-- for a disconnected Julia set periodic rays land at repelling points -/
theorem lands_rep (h0 : Gr c 0 ≠ 0) (h : Def Y c θ 0) {n : ℕ} (hn : 0 < n)
    (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) :
    ∃ x, Pseudo.Lands (dyr Y) c θ x ∧ (f c)^[n] x = x ∧ 1 < ‖deriv (f c)^[n] x‖ :=
  by
  obtain ⟨x, h1, h2, h3⟩ := lands hY h hn hθ
  exact ⟨x, h1, h2, h3.resolve_right fun h => h0 (Gr_of_parabolic hn h2 h)⟩

/-- if the image under `f_c^l` of a ray lands, the ray lands -/
theorem lands_pull (h : Def Y c θ 0) {l : ℕ} {x : ℂ}
    (hx : Pseudo.Lands (dyr Y) c (2 ^ l * θ) x) :
    ∃ z, Pseudo.Lands (dyr Y) c θ z ∧ (f c)^[l] z = x :=
  by
  have hR := h.ray le_rfl
  have hcont : Continuous fun s : ℝ => dyr Y c θ (Real.exp s) :=
    hR.cont.comp_continuous Real.continuous_exp Real.exp_pos
  have hc : Continuous fun z => ‖(f c)^[l] z - x‖ :=
    (((f_cont c).iterate l).sub continuous_const).norm
  have hfin : {z | (f c)^[l] z = x}.Finite := RayL.finite_pre c l (finite_singleton x)
  obtain ⟨z, h1, h2⟩ :=
    tendsto_of_finite hcont hfin fun ε hε =>
      by
      let D : Set ℂ := {z | Gr c z ≤ 1} ∩ {z | ∀ y ∈ {z | (f c)^[l] z = x}, ε ≤ ‖z - y‖}
      have hD : IsCompact D :=
        by
        refine
          Metric.isCompact_of_isClosed_isBounded
            ((isClosed_le (Delay.Gr_continuous c) continuous_const).inter ?_) ?_
        · simp only [ofPred_forall]
          exact
            isClosed_iInter fun y =>
              isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
        · exact
            (isBounded_iff_forall_norm_le.2
                  ⟨_, fun z (hz : Gr c z ≤ 1) =>
                    (norm_le_exp_Lp z).trans
                      (Real.exp_le_exp.2
                        ((Lp_le c z).trans (add_le_add_left hz _)))⟩).subset
              inter_subset_left
      obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ z ∈ D, δ ≤ ‖(f c)^[l] z - x‖ :=
        by
        rcases D.eq_empty_or_nonempty with h | h
        · exact ⟨1, one_pos, fun z hz => absurd (h ▸ hz : z ∈ (∅ : Set ℂ)) (notMem_empty z)⟩
        · obtain ⟨z₀, h1, h2⟩ := hD.exists_isMinOn h hc.continuousOn
          refine ⟨_, norm_pos_iff.2 fun h => ?_, h2⟩
          have := h1.2 z₀ (sub_eq_zero.1 h); rw [sub_self, norm_zero] at this; linarith
      have h2 : Tendsto (fun s : ℝ => (f c)^[l] (dyr Y c θ (Real.exp s))) atBot (𝓝 x) :=
        by
        refine
          Tendsto.congr (fun s => ?_)
            ((lands_iff.1 hx).comp
              (tendsto_atBot_add_const_right atBot (l * Real.log 2) tendsto_id))
        have e2 : Real.exp (s + l * Real.log 2) = 2 ^ l * Real.exp s := by
          rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log two_pos]; ring
        rw [dyr_iter h le_rfl (Real.exp_pos s)]; simp only [Function.comp, id]; rw [e2]
      filter_upwards [(Metric.tendsto_nhds.1 h2) δ hδ, eventually_le_atBot 0] with s h3 h4
      by_contra! h5
      refine
        absurd (h1 (dyr Y c θ (Real.exp s)) ⟨?_, h5⟩)
          (not_le.2 (by rwa [dist_eq_norm] at h3))
      change Gr c _ ≤ 1
      rw [dyr_gr hY h le_rfl (Real.exp_pos s)]
      exact Real.exp_le_one_iff.2 h4
  exact ⟨z, lands_iff.2 h2, h1⟩

end

end MLC.DynR
