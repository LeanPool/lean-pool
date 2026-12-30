/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import LeanPool.MandelbrotLocalConnectivity.JulExtB
public import LeanPool.MandelbrotLocalConnectivity.RayLA
public import LeanPool.MandelbrotLocalConnectivity.ArmTen

/-!
# Periodic external rays land at repelling or parabolic points

`Φ` is the inverse of the Böttcher coordinate of `f_c` at `∞`, `K = {Gr c = 0}`. In the
logarithmic coordinate `w` with `exp w = t (1 + i a)`, `t` the potential, the rays near the ray of
angle `b` are
`psi Φ b w = Φ(exp(exp w + 2πib))`, `|Im w| < π/2`; the ray itself is the real line.
* `koebe_ray`: **the Koebe estimate along rays**, `r |psi'(w)| ≤ 4 dist(psi(w), K)`;
* `small_step`: near `K` a step of bounded length in the coordinate `w` is small in the plane;
* `Gr_harmonic`: Green's function is harmonic outside `K`;
* `ray_lands`: a periodic ray lands at a fixed point of the return map;
* `snail`: there the return map has derivative `1`, or the point is repelling;
* `raysLand_first`: the first half of `Centers.RaysLand`.
No hypotheses other than the Böttcher map.
-/

@[expose] public section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped Real

namespace MLC.RayL
open MLC.StarRot MLC.FinOrb MLC.ArcOrder MLC.CoverFacts MLC.HypJ

variable {c : ℂ} {Φ : ℂ → ℂ}

/-! ## 1. The logarithmic coordinate -/

/-- the points near the ray of angle `b` in the logarithmic coordinate -/
noncomputable def psi (Φ : ℂ → ℂ) (b : ℝ) (w : ℂ) : ℂ := Φ (exp (exp w + 2 * π * I * b))

/-- the strip in which `psi` is defined -/
def Str : Set ℂ := {w | |w.im| < π / 2}

lemma str_open : IsOpen Str := isOpen_lt (by fun_prop) continuous_const

lemma str_convex {α : ℝ} : Convex ℝ {w : ℂ | |w.im| ≤ α} := by
  have : {w : ℂ | |w.im| ≤ α} = imLm ⁻¹' Icc (-α) α := by ext w; simp [abs_le]
  rw [this]; exact (convex_Icc _ _).linear_preimage _

lemma re_exp_pos {w : ℂ} (h : w ∈ Str) : 0 < (exp w).re := by
  rw [exp_re]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 h))

lemma norm_arg (b : ℝ) (w : ℂ) : ‖exp (exp w + 2 * π * I * b)‖ = Real.exp (exp w).re := by
  rw [norm_exp]; congr 1; simp

lemma one_lt_arg (b : ℝ) {w : ℂ} (h : w ∈ Str) : 1 < ‖exp (exp w + 2 * π * I * b)‖ := by
  rw [norm_arg]; exact Real.one_lt_exp_iff.2 (re_exp_pos h)

lemma psi_real (b s : ℝ) : psi Φ b s = Crossing.rayG Φ b (Real.exp s) := by
  rw [psi, Crossing.rayG, ofReal_exp]

lemma psi_diff (hΦ : Boettcher c Φ) (b : ℝ) : DifferentiableOn ℂ (psi Φ b) Str :=
  hΦ.diff.comp (f := fun w => exp (exp w + 2 * π * I * b)) (by fun_prop) fun _ hw => one_lt_arg b hw

lemma psi_Gr (hΦ : Boettcher c Φ) (b : ℝ) {w : ℂ} (h : w ∈ Str) :
    Gr c (psi Φ b w) = (exp w).re := by
  rw [psi, Gr_boettcher hΦ (one_lt_arg b h), norm_arg, Real.log_exp]

lemma psi_add (b : ℝ) (m : ℤ) (w : ℂ) : psi Φ (b + m) w = psi Φ b w := by
  rw [psi, psi]; congr 1; exact exp_eq_exp_iff_exists_int.2 ⟨m, by push_cast; ring⟩

lemma psi_step (hΦ : Boettcher c Φ) (l : ℕ) (b : ℝ) {w : ℂ} (h : w ∈ Str) :
    (f c)^[l] (psi Φ b w) = psi Φ (2 ^ l * b) (w + ((l * Real.log 2 : ℝ) : ℂ)) :=
  by
  rw [psi, psi, hΦ.iter l _ (one_lt_arg b h), ← exp_natCast_mul]
  congr 2
  have h2 : exp ((l * Real.log 2 : ℝ) : ℂ) = 2 ^ l := by
    rw [← ofReal_exp, Real.exp_natCast_mul, Real.exp_log two_pos]; push_cast; rfl
  rw [exp_add, h2]; push_cast; ring

lemma psi_eq (hΦ : Boettcher c Φ) {b b' : ℝ} {w w' : ℂ} (h : w ∈ Str) (h' : w' ∈ Str)
    (e : psi Φ b w = psi Φ b' w') :
    ∃ m : ℤ, exp w + 2 * π * I * b = exp w' + 2 * π * I * b' + m * (2 * π * I) :=
  exp_eq_exp_iff_exists_int.1 (hΦ.inj (one_lt_arg b h) (one_lt_arg b' h') e)

lemma exp_inj_str {w w' : ℂ} (h : w ∈ Str) (h' : w' ∈ Str) (e : exp w = exp w') : w = w' :=
  by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 e
  have h1 := congrArg im hm
  simp only [add_im, mul_im, intCast_re, intCast_im, mul_re, re_ofNat, im_ofNat, ofReal_re,
    ofReal_im, I_re, I_im] at h1
  have h2 := abs_lt.1 (show |w.im| < π / 2 from h);
  have h3 := abs_lt.1 (show |w'.im| < π / 2 from h')
  have hp := Real.pi_pos
  have h4 : |(m : ℝ)| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  have h5 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [hm, h5]; simp

/-! ## 2. The Koebe estimate -/

/-- the filled Julia set -/
def KJ (c : ℂ) : Set ℂ := {z | Gr c z = 0}

lemma KJ_closed (c : ℂ) : IsClosed (KJ c) := isClosed_eq (Delay.Gr_continuous c) continuous_const

/-- **The Koebe estimate along rays.** -/
theorem koebe_ray (hΦ : Boettcher c Φ) (hK : (KJ c).Nonempty) (b : ℝ) {w : ℂ} {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hw : |w.im| + r ≤ π / 2) (hw0 : w.re ≤ 0) :
    r * ‖deriv (psi Φ b) w‖ ≤ 4 * infDist (psi Φ b w) (KJ c) :=
  by
  have hs : ball w r ⊆ Str := fun v hv =>
    by
    have h1 := (abs_im_le_norm (v - w)).trans_lt (mem_ball_iff_norm.1 hv)
    have h2 := abs_add_le (v - w).im w.im
    rw [sub_im, sub_add_cancel] at h2
    change |v.im| < π / 2
    rw [sub_im] at h1; linarith
  have hn : ∀ v ∈ ball w r, ‖exp v‖ < Real.exp 1 := fun v hv =>
    by
    have h1 := (re_le_norm (v - w)).trans_lt (mem_ball_iff_norm.1 hv)
    rw [sub_re] at h1
    rw [norm_exp]; exact Real.exp_lt_exp.2 (by linarith)
  have hi : InjOn (psi Φ b) (ball w r) := fun v hv v' hv' e =>
    by
    obtain ⟨m, hm⟩ := psi_eq hΦ (hs hv) (hs hv') e
    have h1 : (m : ℂ) * (2 * π * I) = exp v - exp v' := by linear_combination -hm
    have h2 : |(m : ℝ)| * (2 * π) < 2 * Real.exp 1 :=
      by
      have h3 := norm_sub_le (exp v) (exp v')
      rw [← h1, norm_mul, norm_mul, norm_mul, norm_I, norm_intCast, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le] at h3
      simp only [Complex.norm_ofNat, mul_one] at h3
      linarith [hn v hv, hn v' hv']
    have h4 := Real.exp_one_lt_d9; have h5 := Real.pi_gt_three
    have h6 : |(m : ℝ)| < 1 := by by_contra! h; nlinarith
    have h7 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    refine exp_inj_str (hs hv) (hs hv') ?_
    rw [h7] at h1; push_cast at h1; linear_combination -h1
  have hq := Cusp.quarter' hr ((psi_diff hΦ b).mono hs) hi
  have h1 : r * ‖deriv (psi Φ b) w‖ / 4 ≤ infDist (psi Φ b w) (KJ c) :=
    (le_infDist hK).2 fun y hy => by
      by_contra! h
      obtain ⟨v, hv, h2⟩ := hq (mem_ball'.2 h)
      have h3 := psi_Gr hΦ b (hs hv)
      rw [h2, show Gr c y = 0 from hy] at h3
      linarith [re_exp_pos (hs hv)]
  linarith

/-- a point of small potential is near to `K` -/
lemma near_K (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ z, Gr c z < τ → infDist z (KJ c) < ε :=
  by
  let D : Set ℂ := {z | Gr c z ≤ 1} ∩ {z | ε ≤ infDist z (KJ c)}
  have hD : IsCompact D :=
    by
    refine
      Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le (Delay.Gr_continuous c) continuous_const).inter
          (isClosed_le continuous_const (continuous_infDist_pt _)))
        ?_
    exact
      (isBounded_iff_forall_norm_le.2
            ⟨_, fun z (hz : Gr c z ≤ 1) =>
              (norm_le_exp_Lp z).trans
                (Real.exp_le_exp.2 ((Lp_le c z).trans (add_le_add_left hz _)))⟩).subset
        inter_subset_left
  rcases D.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    by_contra! h1
    exact (h ▸ (⟨hz.le, h1⟩ : z ∈ D) : z ∈ (∅ : Set ℂ))
  · obtain ⟨z₀, h1, h2⟩ := hD.exists_isMinOn h (Delay.Gr_continuous c).continuousOn
    have h3 : 0 < Gr c z₀ :=
      lt_of_le_of_ne (Gr_nonneg _ _) fun h =>
        by
        have h4 := h1.2
        rw [mem_ofPred_eq, infDist_zero_of_mem (show z₀ ∈ KJ c from h.symm)] at h4; linarith
    refine ⟨min 1 (Gr c z₀), lt_min one_pos h3, fun z hz => ?_⟩
    by_contra! h4
    exact
      absurd (h2 (show z ∈ D from ⟨(hz.trans_le (min_le_left _ _)).le, h4⟩))
        (not_le.2 (hz.trans_le (min_le_right _ _)))

/--
**Near `K` a step of bounded length in the coordinate `w` is small**, uniformly for all rays.
-/
theorem small_step (hΦ : Boettcher c Φ) (hK : (KJ c).Nonempty) {α : ℝ} (hα : α < π / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S ≤ (0 : ℝ),
      ∀ b : ℝ,
        ∀ w w' : ℂ,
          |w.im| ≤ α →
            |w'.im| ≤ α → w.re ≤ S → w'.re ≤ S → ‖psi Φ b w - psi Φ b w'‖ ≤ ε * ‖w - w'‖ :=
  by
  set r := min (π / 2 - α) 1 with hr
  have hr0 : 0 < r := lt_min (by linarith) one_pos
  obtain ⟨τ, hτ, h1⟩ := near_K c (ε := r * ε / 4) (by positivity)
  refine ⟨min 0 (Real.log τ - 1), min_le_left _ _, fun b w w' h h' hs hs' => ?_⟩
  let V : Set ℂ := {v | |v.im| ≤ α} ∩ {v | v.re ≤ min 0 (Real.log τ - 1)}
  have hV : Convex ℝ V := str_convex.inter ((convex_Iic _).linear_preimage reLm)
  have hVS : V ⊆ Str := fun v hv => lt_of_le_of_lt hv.1 hα
  refine
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := V)
      (fun v hv => (psi_diff hΦ b).differentiableAt (str_open.mem_nhds (hVS hv)))
      (fun v hv => ?_) hV ⟨h', hs'⟩ ⟨h, hs⟩
  have h2 : Gr c (psi Φ b v) < τ :=
    by
    rw [psi_Gr hΦ b (hVS hv)]
    refine (re_le_norm _).trans_lt ?_
    rw [norm_exp]
    have : v.re ≤ Real.log τ - 1 := le_trans hv.2 (min_le_right _ _)
    calc
      _ < Real.exp (Real.log τ) := Real.exp_lt_exp.2 (by linarith)
      _ = τ := Real.exp_log hτ
  have h3 :=
    koebe_ray hΦ hK b hr0 (min_le_right _ _) (w := v)
      (by have : |v.im| ≤ α := hv.1; have := min_le_left (π / 2 - α) 1; linarith)
      (le_trans hv.2 (min_le_left _ _))
  have h4 := h1 _ h2
  have h5 : r * ‖deriv (psi Φ b) v‖ ≤ r * ε := by linarith
  exact le_of_mul_le_mul_left h5 hr0

/-- Green's function is harmonic outside the filled Julia set. -/
theorem Gr_harmonic (hΦ : Boettcher c Φ) : HarmonicOnNhd (Gr c) {z | 0 < Gr c z} :=
  fun z hz => by
  obtain ⟨w, hw, rfl⟩ := boettcher_onto hΦ hz
  let D : Set ℂ := {w | 1 < ‖w‖}
  have hd : ∀ v ∈ D, DifferentiableAt ℂ (Function.invFunOn Φ D) (Φ v) := fun v hv =>
    (Chart.hasDerivAt_invFunOn isOpen_out hΦ.diff hΦ.inj hv
        (Koebe.deriv_ne_zero_of_injOn isOpen_out hΦ.diff hΦ.inj hv)).differentiableAt
  have hinv : ∀ v ∈ D, Function.invFunOn Φ D (Φ v) = v := fun v hv =>
    hΦ.inj.leftInvOn_invFunOn hv
  have hO : IsOpen (Φ '' D) := boe_open hΦ isOpen_out fun _ h => h
  have hA : AnalyticAt ℂ (Function.invFunOn Φ D) (Φ w) :=
    DifferentiableOn.analyticAt (s := Φ '' D)
      (by rintro _ ⟨v, hv, rfl⟩; exact (hd v hv).differentiableWithinAt)
      (hO.mem_nhds ⟨w, hw, rfl⟩)
  have h0 : Function.invFunOn Φ D (Φ w) ≠ 0 := by
    rw [hinv w hw]; exact norm_pos_iff.1 (one_pos.trans hw)
  refine (harmonicAt_congr_nhds ?_).1 (hA.harmonicAt_log_norm h0)
  filter_upwards [hO.mem_nhds ⟨w, hw, rfl⟩] with x hx
  obtain ⟨v, hv, rfl⟩ := hx
  rw [hinv v hv, Gr_boettcher hΦ hv]

/-! ## 3. Landing -/

lemma real_str (s : ℝ) : (s : ℂ) ∈ Str := by
  change |(s : ℂ).im| < π / 2
  rw [ofReal_im, abs_zero]
  positivity

lemma ld_iff {b : ℝ} {x : ℂ} :
    Ld (Crossing.rayG Φ) b x ↔ Tendsto (fun s : ℝ => psi Φ b s) atBot (𝓝 x) :=
  by
  simp only [psi_real]
  constructor
  · exact fun h => Tendsto.comp (g := Crossing.rayG Φ b) h Real.tendsto_exp_atBot_nhdsGT
  · intro h
    refine Tendsto.congr' ?_ (h.comp Real.tendsto_log_nhdsGT_zero)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp]; rw [Real.exp_log ht]

/-- the return map on a periodic ray is a translation in the logarithmic coordinate -/
lemma psi_per (hΦ : Boettcher c Φ) {m : ℕ} {θ : ℝ} (hθ : ∃ a : ℤ, 2 ^ m * θ = θ + a)
    (s : ℝ) : (f c)^[m] (psi Φ θ s) = psi Φ θ ((s + m * Real.log 2 : ℝ) : ℂ) :=
  by
  obtain ⟨a, ha⟩ := hθ
  rw [psi_step hΦ m θ (real_str s), ha, psi_add]; push_cast; rfl

lemma psi_cont (hΦ : Boettcher c Φ) (b : ℝ) : Continuous fun s : ℝ => psi Φ b s :=
  (psi_diff hΦ b).continuousOn.comp_continuous continuous_ofReal real_str

/-- a curve that tends to a finite set tends to a point of it -/
lemma tendsto_of_finite {p : ℝ → ℂ} (hp : Continuous p) {Z : Set ℂ} (hZ : Z.Finite)
    (h : ∀ ε > 0, ∀ᶠ s in atBot, ∃ z ∈ Z, ‖p s - z‖ < ε) : ∃ z ∈ Z, Tendsto p atBot (𝓝 z) :=
  by
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 2 * ε < ‖z - z'‖ :=
    by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 2 * ε < ‖z - z'‖ :=
      by
      refine
        (Filter.eventually_all_finite hZ).2 fun z _ =>
          (Filter.eventually_all_finite hZ).2 fun z' _ => ?_
      by_cases hne : z = z'
      · exact Eventually.of_forall fun _ h => absurd hne h
      · have h2 : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos h2))] with ε h3 _;
        linarith
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  obtain ⟨S, hS⟩ := eventually_atBot.1 (h ε hε)
  obtain ⟨z, hz, h1⟩ := hS S le_rfl
  have hall : ∀ s ≤ S, ‖p s - z‖ < ε :=
    by
    have h2 : p '' Iic S ⊆ ball z ε :=
      by
      refine
        (isPreconnected_Iic.image _ hp.continuousOn).subset_left_of_subset_union (v :=
          ⋃ z' ∈ Z \ { z }, ball z' ε) isOpen_ball (isOpen_biUnion fun _ _ => isOpen_ball)
          ?_ ?_ ⟨p S, ⟨S, self_mem_Iic, rfl⟩, mem_ball_iff_norm.2 h1⟩
      · refine disjoint_iUnion₂_right.2 fun z' hz' => ball_disjoint_ball ?_
        rw [dist_eq_norm]; linarith [hsep z hz z' hz'.1 (fun h => hz'.2 h.symm)]
      · rintro _ ⟨s, hs, rfl⟩
        obtain ⟨z', h3, h4⟩ := hS s hs
        by_cases h5 : z' = z
        · exact Or.inl (by rw [← h5]; exact mem_ball_iff_norm.2 h4)
        · exact Or.inr (mem_iUnion₂.2 ⟨z', ⟨h3, h5⟩, mem_ball_iff_norm.2 h4⟩)
    exact fun s hs => mem_ball_iff_norm.1 (h2 ⟨s, hs, rfl⟩)
  refine ⟨z, hz, Metric.tendsto_nhds.2 fun δ hδ => ?_⟩
  filter_upwards [h (min δ ε) (lt_min hδ hε), eventually_le_atBot S] with s h2 h3
  obtain ⟨z', h4, h5⟩ := h2
  have h6 : z = z' := by
    by_contra hne
    have h7 := hsep z hz z' h4 hne
    have h8 := norm_sub_le (p s - z') (p s - z)
    rw [sub_sub_sub_cancel_left] at h8
    linarith [hall s h3, h5.trans_le (min_le_right _ _)]
  rw [dist_eq_norm, h6]; exact h5.trans_le (min_le_left _ _)

lemma KJ_nonempty (c : ℂ) : (KJ c).Nonempty := by
  obtain ⟨z, hz⟩ : ∃ z, f c z = z := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * c) two_pos
    exact ⟨(1 + u) / 2, by simp only [f]; linear_combination hu / 4⟩
  exact ⟨z, Gr_zero_of one_pos (B := ‖z‖) fun j => by rw [one_mul, Function.iterate_fixed hz]⟩

/-- **A periodic ray lands**, at a fixed point of the return map. -/
theorem ray_lands (hΦ : Boettcher c Φ) {m : ℕ} (hm : 0 < m) {θ : ℝ}
    (hθ : ∃ a : ℤ, 2 ^ m * θ = θ + a) : ∃ x, (f c)^[m] x = x ∧ Ld (Crossing.rayG Φ) θ x :=
  by
  have hL : 0 < m * Real.log 2 := mul_pos (by exact_mod_cast hm) (Real.log_pos one_lt_two)
  have hc : Continuous fun z => ‖(f c)^[m] z - z‖ :=
    (((f_cont c).iterate m).sub continuous_id).norm
  refine
    (tendsto_of_finite (psi_cont hΦ θ) (AMap.finite_fix hm c) fun ε hε => ?_).imp fun x h =>
      ⟨h.1, ld_iff.2 h.2⟩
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
  obtain ⟨S, hS0, hS⟩ :=
    small_step hΦ (KJ_nonempty c) (α := 0) (by positivity) (ε := δ / (2 * (m * Real.log 2)))
      (by positivity)
  filter_upwards [eventually_le_atBot (S - m * Real.log 2)] with s hs
  by_contra! h2
  have h3 : psi Φ θ s ∈ D := by
    refine ⟨?_, h2⟩
    change Gr c _ ≤ 1
    rw [psi_Gr hΦ θ (real_str s), ← ofReal_exp, ofReal_re]
    exact Real.exp_le_one_iff.2 (by linarith)
  have h4 := h1 _ h3
  rw [psi_per hΦ hθ] at h4
  have h5 :=
    hS θ ((s + m * Real.log 2 : ℝ) : ℂ) s (by rw [ofReal_im, abs_zero])
      (by rw [ofReal_im, abs_zero]) (by rw [ofReal_re]; linarith)
      (by rw [ofReal_re]; linarith)
  rw [← ofReal_sub, add_sub_cancel_left, norm_real, Real.norm_of_nonneg hL.le] at h5
  have h6 : δ / (2 * (m * Real.log 2)) * (m * Real.log 2) = δ / 2 := by field_simp
  rw [h6] at h5; linarith

/-! ## 4. The multiplier -/

/-- the landing point of a ray is not in the interior of the filled Julia set -/
lemma ld_notMem (hΦ : Boettcher c Φ) {θ : ℝ} {x : ℂ} (hl : Ld (Crossing.rayG Φ) θ x) :
    x ∉ Centers.intK c := fun h =>
  by
  obtain ⟨t, h2, h3⟩ :=
    ((hl.eventually ((Centers.isOpen_intK c).mem_nhds h)).and self_mem_nhdsWithin).exists
  have h4 : Gr c (Crossing.rayG Φ θ t) = 0 := interior_subset h2
  rw [(boe_dyn hΦ).gr θ t h3] at h4
  exact absurd h4 (ne_of_gt h3)

lemma ld_mem (hΦ : Boettcher c Φ) {θ : ℝ} {x : ℂ} (hl : Ld (Crossing.rayG Φ) θ x) :
    Gr c x = 0 :=
  by
  have h1 : Tendsto (fun t => Gr c (Crossing.rayG Φ θ t)) (𝓝[>] 0) (𝓝 (Gr c x)) :=
    ((Delay.Gr_continuous c).tendsto x).comp hl
  refine
    tendsto_nhds_unique h1 (Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with t ht using ((boe_dyn hΦ).gr θ t ht).symm

/-- **The snail lemma for rays**: if the ray `θ`, fixed by `f^m`, lands at `x`, then `f^m` has
derivative `1` at `x`, or `x` is repelling. Koebe's theorem gives points `q` of the ray,
arbitrarily near `x`, whose distance to `K` is comparable to
`|q - x|`; if the multiplier is `λ ≠ 1`, `|λ| = 1`, some iterate of `f^m` moves `q` by a small
part of this distance, but multiplies the potential by at least `2`, against Harnack's inequality.
-/
theorem snail (hΦ : Boettcher c Φ) {m : ℕ} (hm : 0 < m) {θ : ℝ} (hθ : ∃ a : ℤ, 2 ^ m * θ = θ + a)
    {x : ℂ} (hl : Ld (Crossing.rayG Φ) θ x) :
    deriv (f c)^[m] x = 1 ∨ 1 < ‖deriv (f c)^[m] x‖ := by
  set l := deriv (f c)^[m] x with hld
  have hlim := ld_iff.1 hl
  have hx : (f c)^[m] x = x := by
    have h1 := (((f_cont c).iterate m).tendsto x).comp hlim
    refine tendsto_nhds_unique h1 (Tendsto.congr (fun s => (psi_per hΦ hθ s).symm) ?_)
    exact hlim.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  by_contra! hcon
  obtain ⟨hl1, hl2⟩ := hcon
  have hln : ‖l‖ = 1 := by
    refine le_antisymm hl2 (not_lt.1 fun h => ld_notMem hΦ hl (attr_intK hm hx h))
  have hK : (KJ c).Nonempty := ⟨x, ld_mem hΦ hl⟩
  set κ := ‖l - 1‖ with hκ
  have hκ0 : 0 < κ := norm_pos_iff.2 (sub_ne_zero.2 hl1)
  set L := m * Real.log 2 with hL'
  have hL : 0 < L := mul_pos (by exact_mod_cast hm) (Real.log_pos one_lt_two)
  let C := 4 * L + 8 * L / κ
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
  have hdc : Continuous fun u : ℝ => infDist (psi Φ θ u) (KJ c) := (continuous_infDist_pt _).comp
      (psi_cont hΦ θ)
  obtain ⟨u, hu, hmax⟩ := (isCompact_Icc (a := s) (b := s + L)).exists_isMaxOn ⟨s, le_rfl,
      by linarith⟩ hdc.continuousOn
  set q := psi Φ θ u with hq
  set d := infDist q (KJ c) with hd'
  have hstep : ∀ v ∈ Icc s (s + L), ‖psi Φ θ v - psi Φ θ s‖ ≤ 4 * d * L := fun v hv => by
    let V : Set ℂ := {z | |z.im| ≤ 0} ∩ {z | z.re ∈ Icc s (s + L)}
    have hV : Convex ℝ V := str_convex.inter ((convex_Icc _ _).linear_preimage reLm)
    have hVr : ∀ z ∈ V, z = (z.re : ℂ) := fun z hz => Complex.ext (by simp)
        (by have : |z.im| ≤ 0 := hz.1; simpa using this)
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := V) (f := psi Φ θ) (C :=
        4 * d) (x := (s : ℂ)) (y := (v : ℂ))
      (fun z hz => (psi_diff hΦ θ).differentiableAt (str_open.mem_nhds
        (by rw [hVr z hz]; exact real_str _))) (fun z hz => by
        have him : |z.im| + 1 ≤ π / 2 := by
          have hz0 : |z.im| ≤ 0 := hz.1
          linarith only [hz0, Real.pi_gt_three]
        have hre := hz.2.2.trans (by simpa only [hs, sub_add_cancel] using (hS S le_rfl).2)
        have h2 := koebe_ray hΦ hK θ (w := z) one_pos le_rfl him hre
        rw [one_mul] at h2
        refine h2.trans ?_
        have h3 := hmax hz.2
        rw [hVr z hz]
        exact mul_le_mul_of_nonneg_left h3 (by norm_num)) hV ⟨by simp, by
      simpa only [mem_Icc, mem_ofPred_eq, ofReal_re, Std.le_refl, le_add_iff_nonneg_right,
        true_and] using hL.le⟩
            ⟨by simp, by simpa using hv⟩
    refine h1.trans ?_
    rw [← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith [hv.1])]
    exact mul_le_mul_of_nonneg_left (by linarith [hv.2]) (mul_nonneg (by norm_num) infDist_nonneg)
  have hsx := (hS s (by linarith)).1.1
  have huS : u ≤ S := by have := hu.2; rwa [hs, sub_add_cancel] at this
  have hqx := (hS u huS).1.2
  rw [psi_per hΦ hθ] at hsx
  have h1 : κ / 2 * ‖psi Φ θ s - x‖ ≤ 4 * d * L := hsx.trans (hstep (s + L) ⟨by linarith, le_rfl⟩)
  have h2 : ‖q - x‖ ≤ C * d := by
    have h3 := norm_add_le (q - psi Φ θ s) (psi Φ θ s - x)
    rw [sub_add_sub_cancel] at h3
    have h4 : ‖psi Φ θ s - x‖ ≤ 8 * L / κ * d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]; linarith
    have h5 := hstep u hu
    calc _ ≤ 4 * d * L + 8 * L / κ * d := by linarith
      _ = C * d := by simp only [C]; ring
  have hGq : 0 < Gr c q := by rw [hq, psi_Gr hΦ θ (real_str u)]; exact re_exp_pos (real_str u)
  have hd0 : 0 < d := ((KJ_closed c).notMem_iff_infDist_pos hK).1 fun h => hGq.ne' h
  have h6 : ‖((f c)^[m])^[n] q - q‖ ≤ d / 4 := by
    refine hqx.trans ?_
    calc _ ≤ 1 / (4 * C) * (C * d) := by gcongr
      _ = d / 4 := by field_simp
  have hB : ball q d ⊆ {z | 0 < Gr c z} := fun z hz => lt_of_le_of_ne (Gr_nonneg _ _) fun h => by
    have h7 := infDist_le_dist_of_mem (x := q) (show z ∈ KJ c from h.symm)
    rw [mem_ball'] at hz; linarith
  have h8 := (harnack (fun z hz => Gr_harmonic hΦ z (hB hz)) hB (mem_ball_iff_norm.2 (h6.trans_lt
      (by linarith)))).1
  rw [show ((f c)^[m])^[n] q = (f c)^[m * n] q by rw [Function.iterate_mul]] at h8 h6
  rw [Gr_iter] at h8
  set e := ‖(f c)^[m * n] q - q‖
  have h9 : (2 : ℝ) ≤ 2 ^ (m * n) := le_self_pow₀ one_le_two (Nat.mul_pos hm hn).ne'
  have h10 : 0 < d - e := by linarith
  have h11 : (d - e) * (2 * Gr c q) ≤ (d - e) * (2 ^ (m * n) * Gr c q) := by gcongr
  have h12 : (d - e) * (2 * Gr c q) ≤ (d + e) * Gr c q := h11.trans h8
  nlinarith [mul_nonneg (sub_nonneg.2 h6) hGq.le, mul_pos hd0 hGq]

/-! ## 5. The first half of `Centers.RaysLand` -/

lemma lands_iff {Y : ℂ → ℂ → ℂ} {θ : ℝ} {x : ℂ} :
    Centers.Lands Y c θ x ↔ Ld (Crossing.rayG fun w => Y w c) θ x :=
  by
  have hr :
    ∀ d : ℝ, Centers.ray Y c θ d = Crossing.rayG (fun w => Y w c) θ ((2 : ℝ) ^ (-d)) :=
    fun d => by
    rw [Centers.ray, Crossing.rayG, Centers.wd, Centers.uc, ofReal_exp, ← exp_add]
  have h1 : Tendsto (fun d : ℝ => (2 : ℝ) ^ (-d)) atTop (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨?_, Eventually.of_forall fun d => Real.rpow_pos_of_pos two_pos _⟩
    exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp tendsto_neg_atTop_atBot
  constructor
  · intro h
    have h2 : Tendsto (fun t : ℝ => -Real.logb 2 t) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_logb_nhdsGT_zero one_lt_two)
    refine Tendsto.congr' ?_ (Tendsto.comp h h2)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp]
    rw [hr, neg_neg, Real.rpow_logb two_pos (by norm_num) ht]
  · intro h
    exact (Tendsto.comp h h1).congr fun d => (hr d).symm

/--
**The first half of `Centers.RaysLand`**, with the stronger conclusion of the snail lemma.
-/
theorem raysLand_first {Y : ℂ → ℂ → ℂ} (hY : Centers.Ext Y) (h0 : Gr c 0 = 0) {θ : ℝ}
    {m : ℕ} (hm : 0 < m) (hθ : ∃ a : ℤ, 2 ^ m * θ - θ = a) :
    ∃ x,
      Centers.Lands Y c θ x ∧
        (f c)^[m] x = x ∧ (1 < ‖deriv (f c)^[m] x‖ ∨ deriv (f c)^[m] x = 1) :=
  by
  have hΦ := ArmTen.ext_boettcher hY h0
  obtain ⟨a, ha⟩ := hθ
  have hθ' : ∃ a : ℤ, 2 ^ m * θ = θ + a := ⟨a, by linarith⟩
  obtain ⟨x, hx, hl⟩ := ray_lands hΦ hm hθ'
  exact ⟨x, lands_iff.2 hl, hx, (snail hΦ hm hθ' hl).symm⟩

end MLC.RayL
