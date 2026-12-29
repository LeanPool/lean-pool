/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.MandelbrotLocalConnectivity.QuadDiff
public import LeanPool.MandelbrotLocalConnectivity.NearTools
public import LeanPool.MandelbrotLocalConnectivity.Return

/-! # Sections 7 to 10 of the nearly-neutral paper [Jas26d], for `P_c(z) = z² + c`

| paper | here |
|---|---|
| 7.1 | `prop_7_1` (`L` bounded: `prop_7_2_single`; `L → ∞`: `prop_7_1_unbounded`) |
| 7.2 | `prop_7_2`, `prop_7_2_single` (`W = ∅`) |
| 8.1 | `prop_8_1` |
| 8.2 | `ratio_bounded`, `spacing_le`, `separation`, `crit_near` (quantitative pieces) |
| Theorem 1.1 | `no_twins` |
| 9.1 | `cycle_compact` |
| 9.2 | `prop_9_2`; covering property `Reg.covering`, sheets `Reg.sheet` |
| Theorem 1.3 | `theorem_1_3`, for all sheets `sheets_shrink` |
| Theorem 1.4 and the area bound | `theorem_1_4`, `Rad.limb` |
| Corollary 10.1 | `corollary_10_1` |
| form asked for by the satellite paper | `chart_extension` |

Hypotheses, NEW (statements of [Jas26d], Sections 2 to 5; PROVED: `Quad.prop26`, `Crit.cor42`,
`Crit.prop44`, `Crit.prop51`, `Crit.prop52`): `Prop26` (only (2.6)), `Cor42`, `Prop44`,
`Prop51`, `Prop52`. NEW: in `corollary_10_1`, local connectivity once `M_∞ = {c}` ([Jas26c, Lemma
B.16]).
ACCEPTED: `Charts` (Douady-Hubbard; only in `prop_9_2`); the fields of `LimbData` (Yoccoz's
inequality, limbs), and that
limbs are open in `M` and contain `c` (only in Theorem 1.4).

Differences from the paper.
* A hyperbolic component enters only through its chart, `MultChart p ψ`: `ψ` is injective and
  holomorphic on the unit
  disk and `z² + ψ(l)` has a cycle of exact period `p` and multiplier `l`. That `ψ_H` has these
  properties is
  Douady-Hubbard. Nothing says that the image is a whole component, so the theorems are for more
  maps.
* Theorem 1.3(1) gives an extension holomorphic on `𝔻 ∪ D(ξ, ρ)` and injective on `D(ξ, ρ)`.
  Injectivity on the union is not
  claimed in the paper and is not proved here. `chart_extension` has more than the paper: for
  every `κ > 0`, injectivity on
  `D(ξ, r) ∪ {λ ∈ 𝔻 : |λ - 1| ≥ κ}`, `r = r(δ, κ)`. Points of `𝔻` near `1` remain open.
* Constants differ: the area estimates in 1.3(3) and 1.4 use a disk in `H` given by the quarter
  theorem.
* Infinitely renormalizable parameters are not defined here; the facts used about their levels are
  hypotheses of
  `theorem_1_4`(2) and `corollary_10_1`.
* Limits are taken along ultrafilters, with subsequences only where a hypothesis needs them.
* That a quadratic polynomial has at most one attracting cycle (Fatou) is proved:
  `attracting_unique`. -/

@[expose] public section

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad.NT

/-! ## Tools from complex analysis -/

/-- Montel's theorem along an ultrafilter: no extraction is needed. -/
theorem montel {𝒰 : Ultrafilter ℕ} {V : Set ℂ} (hV : IsOpen V) {h : ℕ → ℂ → ℂ} {M : ℝ}
    (hh : ∀ᶠ n in (𝒰 : Filter ℕ), DifferentiableOn ℂ (h n) V ∧ ∀ z ∈ V, ‖h n z‖ ≤ M) :
    ∃ g, TendstoLocallyUniformlyOn h g 𝒰 V ∧ DifferentiableOn ℂ g V ∧ ∀ z ∈ V, ‖g z‖ ≤ M := by
  have H : ∀ z, ∃ x, z ∈ V → Tendsto (fun n => h n z) 𝒰 (𝓝 x) := fun z => by
    by_cases hz : z ∈ V
    · obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds (𝒰.map fun n => h
        n z)
        (by
          rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
          filter_upwards [hh] with n hn
          simpa using hn.2 z hz)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose g hg using H
  have hgM : ∀ z ∈ V, ‖g z‖ ≤ M := fun z hz =>
    le_of_tendsto (hg z hz).norm (hh.mono fun n hn => hn.2 z hz)
  have hl : TendstoLocallyUniformlyOn h g 𝒰 V := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hV x hx
    have hM : 0 ≤ M := (norm_nonneg _).trans (hgM x hx)
    set A := 2 * M / ρ
    have hA : 0 ≤ A := by positivity
    have key : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ y ∈ ball x ρ, ‖h n y - h n x‖ ≤ A * ‖y - x‖ := by
      filter_upwards [hh] with n hn y hy
      exact Near.osc (hn.1.mono hρV) (fun z hz => hn.2 z (hρV hz)) hy
    have key' : ∀ y ∈ ball x ρ, ‖g y - g x‖ ≤ A * ‖y - x‖ := fun y hy =>
      le_of_tendsto ((hg y (hρV hy)).sub (hg x hx)).norm (key.mono fun n hn => hn y hy)
    set η := min ρ (ε / (4 * (A + 1)))
    have hη : 0 < η := by positivity
    refine ⟨ball x η, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hη), ?_⟩
    have hx' := (Metric.tendsto_nhds.1 (hg x hx)) (ε / 4) (by positivity)
    filter_upwards [key, hx'] with n hn hnx y hy
    have hy' : y ∈ ball x ρ := ball_subset_ball (min_le_left _ _) hy
    have h3 : A * ‖y - x‖ ≤ ε / 4 := by
      have h4 : ‖y - x‖ ≤ ε / (4 * (A + 1)) := (mem_ball_iff_norm.1 hy).le.trans (min_le_right _ _)
      calc A * ‖y - x‖ ≤ (A + 1) * (ε / (4 * (A + 1))) := by gcongr; linarith
        _ = ε / 4 := by field_simp
    have h1 := (key' y hy').trans h3
    have h2 := (hn y hy').trans h3
    rw [dist_eq_norm] at hnx ⊢
    have e : g y - h n y = (g y - g x) - (h n y - h n x) - (h n x - g x) := by ring
    rw [e]
    linarith [norm_sub_le ((g y - g x) - (h n y - h n x)) (h n x - g x),
      norm_sub_le (g y - g x) (h n y - h n x)]
  -- change the sequence on a null set of indices
  refine ⟨g, hl, hl.differentiableOn (hh.mono fun n hn => hn.1) hV, hgM⟩

/-- A subsequence with prescribed properties. -/
lemma exists_subseq {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {P : ℕ → ℕ → Prop}
    (h : ∀ m, ∀ᶠ n in F, P m n) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, P m (ψ m) :=
  extraction_forall_of_frequently fun m => (h m).frequently.filter_mono hF

lemma tendstoUniformlyOn_of_lt {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {S : Set ℂ}
    (H : ∀ m : ℕ, ∀ y ∈ S, dist (g y) (h m y) < 1 / ((m : ℝ) + 1)) : TendstoUniformlyOn h g atTop
        S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
      with m hm y hy
  exact (H m y hy).trans hm

/-- Locally uniform convergence is uniform on compact sets. -/
lemma unif_of_compact {F : Filter ℕ} {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {V K : Set ℂ} (hV : IsOpen V)
    (hl : TendstoLocallyUniformlyOn h g F V) (hK : IsCompact K) (hKV : K ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in F, ∀ y ∈ K, dist (g y) (h n y) < ε :=
  Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact hV).1 hl K hKV
      hK) ε hε

/-- Hurwitz's theorem in the form used: values of the limit are taken, on a fixed disk about them.
-/
theorem hurwitz {F : Filter ℕ} [F.NeBot] {V : Set ℂ} (hV : IsOpen V) {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hd : ∀ᶠ n in F, DifferentiableOn ℂ (h n) V) (hl : TendstoLocallyUniformlyOn h g F V)
    {x : ℂ} (hx : x ∈ V) (hne : deriv g x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in F, ball (g x) η ⊆ h n '' (closedBall x ε ∩ V) := by
  have hg := hl.differentiableOn hd hV
  have hgx : HasDerivAt g (deriv g x) x := (hg.differentiableAt (hV.mem_nhds hx)).hasDerivAt
  have h1 : ∀ᶠ z in 𝓝 x, z ∈ V ∧ (z ≠ x → g z ≠ g x) :=
    Filter.Eventually.and (hV.mem_nhds hx) (eventually_nhdsWithin_iff.1 (hgx.eventually_ne hne))
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set t := min (r / 2) ε
  have ht : 0 < t := by positivity
  have htr : closedBall x t ⊆ ball x r := closedBall_subset_ball ((min_le_left _ _).trans_lt (by
      linarith))
  have htV : closedBall x t ⊆ V := fun z hz => (hrV z (htr hz)).1
  have hcont : ContinuousOn (fun z => ‖g z - g x‖) (sphere x t) :=
    ((hg.continuousOn.mono (sphere_subset_closedBall.trans htV)).sub continuousOn_const).norm
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere x t).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 ht.le) hcont
  set m := ‖g z₀ - g x‖
  have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 ((hrV z₀ (htr (sphere_subset_closedBall hz₀))).2
    (ne_of_mem_sphere hz₀ ht.ne')))
  refine ⟨m / 8, by positivity, ?_⟩
  have hdt : Tendsto (fun n => deriv (h n) x) F (𝓝 (deriv g x)) := (hl.deriv hd hV).tendsto_at hx
  filter_upwards [hd, hdt.eventually_ne hne, unif_of_compact hV hl (isCompact_closedBall x t) htV
    (show 0 < m / 8 by positivity)] with n hn hn1 hn2
  have hxt : x ∈ closedBall x t := mem_closedBall_self ht.le
  have hs : ∀ z ∈ sphere x t, m / 2 ≤ ‖h n z - h n x‖ := fun z hz => by
    have a1 := hn2 z (sphere_subset_closedBall hz)
    have a2 := hn2 x hxt
    have a3 : m ≤ ‖g z - g x‖ := hmin hz
    rw [dist_eq_norm] at a1 a2
    have e : g z - g x = (g z - h n z) + (h n z - h n x) - (g x - h n x) := by ring
    rw [e] at a3
    linarith [norm_sub_le ((g z - h n z) + (h n z - h n x)) (g x - h n x),
      norm_add_le (g z - h n z) (h n z - h n x)]
  have hnx := (hn.differentiableAt (hV.mem_nhds hx)).hasDerivAt
  have hsub := DiffContOnCl.ball_subset_image_closedBall (f := h n) (z₀ := x)
    ((hn.mono htV).diffContOnCl_ball subset_rfl) ht hs
    (((hnx.eventually_ne hn1).frequently).filter_mono nhdsWithin_le_nhds)
  intro w hw
  have : w ∈ ball (h n x) (m / 2 / 2) := by
    have a2 := hn2 x hxt
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w (g x) (h n x)]
  obtain ⟨z, hz, rfl⟩ := hsub this
  exact ⟨z, ⟨closedBall_subset_closedBall (min_le_right _ _) hz, htV hz⟩, rfl⟩

/-- Holomorphic square root on a disk. -/
lemma exists_sqrt {q : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R) (hq : DifferentiableOn ℂ q (ball a R))
    (h0 : ∀ z ∈ ball a R, q z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a R) ∧ ∀ z ∈ ball a R, s z ^ 2 = q z := by
  have ha : a ∈ ball a R := mem_ball_self hR
  obtain ⟨l, hl⟩ := ((hq.deriv isOpen_ball).div hq h0).isExactOn_ball
  have hd : ∀ w ∈ ball a R, HasDerivAt (fun w => q w * Complex.exp (-l w)) 0 w := by
    intro w hw
    have h1 := (hq.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.mul (hl w hw).neg.cexp
    have hw0 := h0 w hw
    convert h1 using 1
    simp only [Pi.div_apply]
    field_simp; ring
  have hcon : ∀ z ∈ ball a R, q z * Complex.exp (-l z) = q a * Complex.exp (-l a) := fun z hz => by
    refine (convex_ball a R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => ?_) hz ha
    rw [fderivWithin_of_isOpen isOpen_ball hw, (hd w hw).hasFDerivAt.fderiv]
    ext; simp
  refine ⟨fun z => (q a * Complex.exp (-l a)) ^ (1 / 2 : ℂ) * Complex.exp (l z / 2), ?_,
      fun z hz => ?_⟩
  · exact fun z hz => ((((hl z hz).div_const 2).cexp.const_mul
      _).differentiableAt).differentiableWithinAt
  · have e1 : ((q a * Complex.exp (-l a)) ^ (1 / 2 : ℂ)) ^ 2 = q a * Complex.exp (-l a) := by simp
    rw [mul_pow, e1, ← hcon z hz, ← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
    have : -l z + ((2 : ℕ) : ℂ) * (l z / 2) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]

/-- Inverse branches of `P^m` on a disk without the critical values `z_1, …, z_m`. -/
theorem exists_inverse_branch (c : ℂ) {a : ℂ} {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∀ w : ℂ, (∀ j, 1 ≤ j → j ≤ m → (f c)^[j] 0 ∉ ball a R) → (f c)^[m] w ∈ ball a R →
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball a R) ∧ (∀ z ∈ ball a R, (f c)^[m] (G z) = z) ∧
      G ((f c)^[m] w) = w := by
  induction m with
  | zero => exact fun w _ _ => ⟨id, differentiableOn_id, fun z _ => rfl, rfl⟩
  | succ m ih =>
    intro w hj hw
    rw [Function.iterate_succ_apply] at hw
    obtain ⟨G, hG, hGr, hGw⟩ := ih (f c w) (fun j h1 h2 => hj j h1 (by omega)) hw
    have h0 : ∀ z ∈ ball a R, G z - c ≠ 0 := fun z hz h => by
      apply hj (m + 1) (by omega) le_rfl
      have e : f c 0 = G z := by rw [f_eq]; linear_combination -h
      rw [Function.iterate_succ_apply, e, hGr z hz]; exact hz
    obtain ⟨s, hs, hs2⟩ := exists_sqrt hR (hG.sub_const c) h0
    have hsw : s ((f c)^[m] (f c w)) ^ 2 = w ^ 2 := by
      rw [hs2 _ hw, hGw, f_eq]; ring
    have hstep : ∀ z ∈ ball a R, ∀ y, y ^ 2 = s z ^ 2 → (f c)^[m + 1] y = z := fun z hz y hy => by
      rw [Function.iterate_succ_apply, f_eq, hy, hs2 z hz, sub_add_cancel, hGr z hz]
    rw [Function.iterate_succ_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsw with h | h
    · exact ⟨s, hs, fun z hz => hstep z hz _ rfl, h⟩
    · exact ⟨fun z => -s z, hs.neg, fun z hz => hstep z hz _ (neg_sq _), by simp only [h, neg_neg]⟩

lemma ev_notMem {E : Set ℂ} (hE : IsClosed E) (hEd : IsDiscrete E) (x : ℂ) : ∀ᶠ y in 𝓝[≠] x,
    y ∉ E := by
  by_cases hx : x ∈ E
  · obtain ⟨ε, hε, h⟩ := Metric.exists_ball_inter_eq_singleton_of_mem_discrete hEd hx
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds x hε] with y hy hyx hyE
    exact hyx (h ▸ (⟨hy, hyE⟩ : y ∈ ball x ε ∩ E))
  · exact nhdsWithin_le_nhds (hE.isOpen_compl.mem_nhds hx)

/-- A bounded holomorphic function off a closed discrete set is constant. -/
theorem liouville_discrete {E : Set ℂ} (hE : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ E) {g : ℂ → ℂ} {M : ℝ}
    (hEc : IsClosed E) (hg : DifferentiableOn ℂ g Eᶜ) (hM : ∀ z ∉ E, ‖g z‖ ≤ M) :
    ∃ k, ∀ z ∉ E, g z = k := by
  set H : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) g
  have hHg : ∀ z ∉ E, H z = g z := fun z hz =>
    ((hg.differentiableAt (hEc.isOpen_compl.mem_nhds hz)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).limUnder_eq
  have hHd : Differentiable ℂ H := fun x => by
    obtain ⟨r, hr, hrE⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (hE x))
    have hs : ball x r \ {x} ⊆ Eᶜ := fun y hy => hrE y hy.1 hy.2
    have h1 := differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds x hr) (hg.mono hs)
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hM y (hs hy)⟩
    refine (h1.congr fun y hy => ?_).differentiableAt (ball_mem_nhds x hr)
    by_cases hyx : y = x
    · subst hyx; simp [H]
    · rw [update_of_ne hyx]; exact hHg y (hs ⟨hy, hyx⟩)
  have hHM : ∀ x, ‖H x‖ ≤ M := fun x =>
    le_of_tendsto ((hHd x).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
      ((hE x).mono fun y hy => by rw [hHg y hy]; exact hM y hy)
  refine ⟨H 0, fun z hz => ?_⟩
  rw [← hHg z hz]
  exact hHd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨M,
      by rintro _ ⟨x, rfl⟩; exact hHM x⟩) _ _

/-- An injective holomorphic function off a closed discrete set is a Möbius map. -/
theorem mobius {E : Set ℂ} (hE : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ E) (hEc : IsClosed E) {I : ℂ → ℂ}
    (hI : DifferentiableOn ℂ I Eᶜ) (hinj : InjOn I Eᶜ) {z₀ : ℂ} (hz₀ : z₀ ∉ E) :
    ∃ k : ℂ, ∀ z ∉ E, (I z - I z₀) * (k * (z - z₀) + (deriv I z₀)⁻¹) = z - z₀ := by
  have hO : IsOpen Eᶜ := hEc.isOpen_compl
  have hd0 : deriv I z₀ ≠ 0 := Koebe.deriv_ne_zero_of_injOn hO hI hinj hz₀
  set d := deriv I z₀
  set q := dslope I z₀
  have hq : DifferentiableOn ℂ q Eᶜ := (differentiableOn_dslope (hO.mem_nhds hz₀)).2 hI
  have hq0 : q z₀ = d := dslope_same I z₀
  have hIq : ∀ z, I z - I z₀ = (z - z₀) * q z := fun z => by
    have := sub_smul_dslope I z₀ z
    simpa [smul_eq_mul] using this.symm
  have hqne : ∀ z ∉ E, q z ≠ 0 := fun z hz h => by
    by_cases hzz : z = z₀
    · rw [hzz, hq0] at h; exact hd0 h
    · have := hIq z
      rw [h, mul_zero, sub_eq_zero] at this
      exact hzz (hinj hz hz₀ this)
  set u : ℂ → ℂ := fun z => (q z)⁻¹
  have hu : DifferentiableOn ℂ u Eᶜ := hq.inv hqne
  set g := dslope u z₀
  have hg : DifferentiableOn ℂ g Eᶜ := (differentiableOn_dslope (hO.mem_nhds hz₀)).2 hu
  have hgu : ∀ z, u z - u z₀ = (z - z₀) * g z := fun z => by
    have := sub_smul_dslope u z₀ z
    simpa [smul_eq_mul] using this.symm
  -- bounds
  obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.1 hO z₀ hz₀
  have hr2 : ball z₀ (r / 2) ⊆ Eᶜ := (ball_subset_ball (by linarith)).trans hrE
  obtain ⟨δ, hδ, hδI⟩ : ∃ δ > 0, ball (I z₀) δ ⊆ I '' ball z₀ (r / 2) := by
    have := koebe.quarter (half_pos hr) (hI.mono hr2) (hinj.mono hr2)
    exact ⟨_, by have := norm_pos_iff.2 hd0; positivity, this⟩
  have hcomp : ContinuousOn g (closedBall z₀ (r / 2)) :=
    hg.continuousOn.mono ((closedBall_subset_ball (by linarith)).trans hrE)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall z₀ (r / 2)).exists_bound_of_continuousOn hcomp
  have hM₂ : ∀ z ∉ E, ‖g z‖ ≤ max M₁ (δ⁻¹ + ‖d⁻¹‖ / (r / 2)) := fun z hz => by
    by_cases hzr : z ∈ ball z₀ (r / 2)
    · exact (hM₁ z (ball_subset_closedBall hzr)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have hzn : r / 2 ≤ ‖z - z₀‖ := by rwa [mem_ball_iff_norm, not_lt] at hzr
      have hz0 : z - z₀ ≠ 0 := norm_pos_iff.1 ((half_pos hr).trans_le hzn)
      have hI1 : δ ≤ ‖I z - I z₀‖ := by
        by_contra hlt
        push Not at hlt
        obtain ⟨y, hy, hyz⟩ := hδI (mem_ball_iff_norm.2 hlt)
        exact hzr (hinj (hr2 hy) hz hyz ▸ hy)
      have hI0 : I z - I z₀ ≠ 0 := norm_pos_iff.1 (hδ.trans_le hI1)
      have e : g z = (I z - I z₀)⁻¹ - d⁻¹ / (z - z₀) := by
        have h1 := hgu z
        have h2 : u z = (z - z₀) * (I z - I z₀)⁻¹ := by
          simp only [u]; rw [hIq z]; have := hqne z hz; field_simp
        have h3 : u z₀ = d⁻¹ := by simp only [u, hq0]
        rw [h2, h3] at h1
        have h4 : g z = ((z - z₀) * (I z - I z₀)⁻¹ - d⁻¹) / (z - z₀) := by
          rw [h1, mul_div_cancel_left₀ _ hz0]
        rw [h4, sub_div, mul_div_cancel_left₀ _ hz0]
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_inv, norm_div]
      gcongr
  obtain ⟨k, hk⟩ := liouville_discrete hE hEc hg hM₂
  refine ⟨k, fun z hz => ?_⟩
  have h1 := hgu z
  rw [hk z hz] at h1
  have h3 : u z₀ = d⁻¹ := by simp only [u, hq0]
  have h4 : k * (z - z₀) + d⁻¹ = (q z)⁻¹ := by
    have : u z = (q z)⁻¹ := rfl
    rw [← this, ← h3]; linear_combination -h1
  rw [h4, hIq z, mul_assoc, mul_inv_cancel₀ (hqne z hz), mul_one]

/-- The Möbius map of `mobius`, normalized by `I(0) = 0`, `I'(0) = 1/ξ`. -/
lemma mobius_normal {E : Set ℂ} (hE : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ E)
    (hEc : IsClosed E) {I J : ℂ → ℂ} (hI : DifferentiableOn ℂ I Eᶜ) (hinj : InjOn I Eᶜ)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (h0 : ∀ᶠ z in 𝓝[≠] 0, I z = J z) (hJ0 : J 0 = 0)
    (hJ : HasDerivAt J ξ⁻¹ 0) : ∃ κ : ℂ, ∀ z ∉ E, I z * (κ * z + ξ) = z := by
  obtain ⟨z₀, hz₀⟩ := (hE 0).exists
  have hd0 : deriv I z₀ ≠ 0 := Koebe.deriv_ne_zero_of_injOn hEc.isOpen_compl hI hinj hz₀
  obtain ⟨k, hk⟩ := mobius hE hEc hI hinj hz₀
  set d := deriv I z₀
  set w₀ := I z₀
  -- the bilinear relation, normalized at `0`
  set B := d⁻¹ - k * z₀
  set C := -(k * w₀ + 1)
  set D := z₀ + k * w₀ * z₀ - w₀ * d⁻¹
  have hrel : ∀ z ∉ E, k * (I z * z) + B * I z + C * z + D = 0 := fun z hz => by
    simp only [B, C, D]; linear_combination hk z hz
  have hJc : Tendsto J (𝓝[≠] 0) (𝓝 0) := by
    have := hJ.continuousAt.tendsto; rw [hJ0] at this; exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hrelJ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), k * (J z * z) + B * J z + C * z + D = 0 := by
    filter_upwards [h0, hE 0] with z h1 h2
    rw [← h1]; exact hrel z h2
  have hD : D = 0 := by
    have h1 : Tendsto (fun z => k * (J z * z) + B * J z + C * z + D) (𝓝[≠] 0) (𝓝 (k * (0 * 0)
        + B * 0 + C * 0 + D)) :=
      ((((hJc.mul hid).const_mul k).add (hJc.const_mul B)).add (hid.const_mul C)).add_const D
    have h2 := tendsto_nhds_unique (h1.congr' hrelJ) tendsto_const_nhds
    simpa using h2
  have hC : B * ξ⁻¹ + C = 0 := by
    have hs : Tendsto (fun z => J z / z) (𝓝[≠] 0) (𝓝 ξ⁻¹) := by
      have := hasDerivAt_iff_tendsto_slope.1 hJ
      refine this.congr fun z => ?_
      rw [slope_def_field, hJ0]; simp
    have h1 : Tendsto (fun z => k * J z + B * (J z / z) + C) (𝓝[≠] 0) (𝓝 (k * 0 + B * ξ⁻¹ + C)) :=
      ((hJc.const_mul k).add (hs.const_mul B)).add_const C
    have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), k * J z + B * (J z / z) + C = 0 := by
      filter_upwards [hrelJ, self_mem_nhdsWithin] with z h3 h4
      have h4 : z ≠ 0 := h4
      rw [hD] at h3
      field_simp
      linear_combination h3
    have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
    simpa using h3
  have hB : B ≠ 0 := fun hB => by
    have hC0 : C = 0 := by simpa [hB] using hC
    have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), k = 0 := by
      have h5 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), J z ≠ 0 := by
        have := hJ.eventually_ne (inv_ne_zero hξ0) (c := J 0)
        rwa [hJ0] at this
      filter_upwards [hrelJ, h5, self_mem_nhdsWithin] with z h3 h4 h6
      rw [hB, hC0, hD] at h3
      simpa [h4, show z ≠ 0 from h6] using h3
    have hk0 : k = 0 := hall.exists.choose_spec
    simp only [B, hk0, zero_mul, sub_zero] at hB
    exact hd0 (inv_eq_zero.1 hB)
  refine ⟨k * ξ / B, fun z hz => ?_⟩
  have h1 := hrel z hz
  have h2 : C = -B * ξ⁻¹ := by linear_combination hC
  rw [hD, h2] at h1
  field_simp at h1 ⊢
  linear_combination h1

/-- **End of Step 4 of Proposition 7.2.** A sequence of entire maps fixing `1` cannot converge to
the inverse of
an injective holomorphic `I` on the complement of a countable closed set, if `I(0) = 0` and `I'(0)
= 1/ξ`, `ξ ≠ 1`. -/
theorem no_univalent_inverse {F : Filter ℕ} [F.NeBot] {E : Set ℂ} (hE : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ E)
    (hEc : IsClosed E) (hEn : E.Countable) {I J : ℂ → ℂ} (hI : DifferentiableOn ℂ I Eᶜ)
        (hinj : InjOn I Eᶜ)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ : ξ ≠ 1) (h0 : ∀ᶠ z in 𝓝[≠] 0, I z = J z) (hJ0 : J 0 = 0)
    (hJ : HasDerivAt J ξ⁻¹ 0) {T : ℕ → ℂ → ℂ} (hTd : ∀ n, Differentiable ℂ (T n))
        (hT1 : ∀ᶠ n in F, T n 1 = 1)
    (hT : ∀ z ∉ E, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in F, ∀ w ∈ ball (I z) η,
        ‖T n w - z‖ < ε) : False := by
  obtain ⟨κ, hrel'⟩ := mobius_normal hE hEc hI hinj hξ0 h0 hJ0 hJ
  -- a circle in the image
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, (1 + ‖κ‖⁻¹) < R ∧ ∀ z ∈ E, ‖z / (κ * z + ξ)‖ ≠ R := by
    have hc := hEn.image fun z => ‖z / (κ * z + ξ)‖
    obtain ⟨R, hR, h⟩ := (hc.dense_compl ℝ).exists_gt (1 + ‖κ‖⁻¹)
    exact ⟨R, h, fun z hz he => hR ⟨z, hz, he⟩⟩
  have hκi : 0 ≤ ‖κ‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have hR0 : 0 < R := by linarith
  have hne : ∀ w ∈ sphere (0 : ℂ) R, 1 - κ * w ≠ 0 := fun w hw h => by
    have hw' : ‖w‖ = R := by simpa using hw
    have h1 : κ * w = 1 := by linear_combination -h
    have h2 : ‖κ‖ * R = 1 := by rw [← hw', ← norm_mul, h1, norm_one]
    have h3 : ‖κ‖⁻¹ = R := by
      have : ‖κ‖ ≠ 0 := fun h => by simp [h] at h2
      field_simp; linarith
    linarith
  set φ : ℂ → ℂ := fun w => ξ * w / (1 - κ * w)
  have hφc : ContinuousOn φ (sphere 0 R) := by
    intro w hw
    have h1 : ContinuousAt (fun w : ℂ => ξ * w) w := by fun_prop
    have h2 : ContinuousAt (fun w : ℂ => 1 - κ * w) w := by fun_prop
    exact (h1.div₀ h2 (hne w hw)).continuousWithinAt
  have hφ : ∀ w ∈ sphere (0 : ℂ) R, φ w ∉ E ∧ I (φ w) = w := fun w hw => by
    have h1 := hne w hw
    have hw' : ‖w‖ = R := by simpa using hw
    have h2 : κ * φ w + ξ = ξ / (1 - κ * w) := by simp only [φ]; field_simp; ring
    have h3 : φ w / (κ * φ w + ξ) = w := by
      rw [h2, div_div_eq_mul_div, div_eq_iff hξ0]
      simp only [φ]; rw [div_mul_cancel₀ _ h1]; ring
    have h4 : φ w ∉ E := fun h => hR _ h (by rw [h3, hw'])
    refine ⟨h4, ?_⟩
    have h5 := hrel' _ h4
    have h6 : κ * φ w + ξ ≠ 0 := by rw [h2]; exact div_ne_zero hξ0 h1
    rw [← eq_div_iff h6] at h5
    rw [h5, h3]
  have hunif : TendstoUniformlyOn T φ F (sphere 0 R) := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere _ _),
      Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε w hw
    obtain ⟨h1, h2⟩ := hφ w hw
    obtain ⟨η, hη, h3⟩ := hT _ h1 (ε / 2) (by positivity)
    rw [h2] at h3
    refine ⟨{y | dist (φ y) (φ w) < ε / 2} ∩ ball w η, inter_mem
      ((Metric.tendsto_nhds.1 (hφc w hw)) _ (by positivity)) (mem_nhdsWithin_of_mem_nhds
          (ball_mem_nhds _ hη)), ?_⟩
    filter_upwards [h3] with n hn y hy
    have h4 := hn y hy.2
    have h5 : dist (φ y) (φ w) < ε / 2 := hy.1
    rw [← dist_eq_norm, dist_comm] at h4
    linarith [dist_triangle (φ y) (φ w) (T n y)]
  -- the maximum principle
  have hmax : ∀ x ∈ closedBall (0 : ℂ) R, Tendsto (fun n => (1 - κ * x) * T n x - ξ * x)
      F (𝓝 0) := fun x hx => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hA : 0 < 1 + ‖κ‖ * R := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2 / (1 + ‖κ‖ * R))
        (by positivity)] with n hn
    have hG : Differentiable ℂ fun x => (1 - κ * x) * T n x - ξ * x :=
      (((differentiable_const _).sub (differentiable_id.const_mul κ)).mul (hTd n)).sub
          (differentiable_id.const_mul ξ)
    have h1 : ‖(1 - κ * x) * T n x - ξ * x‖ ≤ ε / 2 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun x => (1 - κ * x)
          * T n x - ξ * x)
        (U := ball 0 R) isBounded_ball hG.diffContOnCl
        (fun w hw => ?_) (by rwa [closure_ball _ hR0.ne'])
      rw [frontier_ball _ hR0.ne'] at hw
      have hw' : ‖w‖ = R := by simpa using hw
      have h2 := hn w hw
      have h3 : (1 - κ * w) * T n w - ξ * w = -((1 - κ * w) * (φ w - T n w)) := by
        have := hne w hw
        simp only [φ]; field_simp; ring
      rw [h3, norm_neg, norm_mul]
      rw [dist_eq_norm] at h2
      have h4 : ‖1 - κ * w‖ ≤ 1 + ‖κ‖ * R := by
        rw [← hw', ← norm_mul]; simpa using norm_sub_le (1 : ℂ) (κ * w)
      calc _ ≤ (1 + ‖κ‖ * R) * (ε / 2 / (1 + ‖κ‖ * R)) := by gcongr
        _ = ε / 2 := by field_simp
    rw [dist_zero_right]; linarith
  have h1 : 1 - κ = ξ := by
    have h2 := hmax 1 (by simp; linarith)
    have h3 : ∀ᶠ n in F, (1 - κ * 1) * T n 1 - ξ * 1 = 1 - κ - ξ := hT1.mono fun n hn =>
        by rw [hn]; ring
    have h4 := tendsto_nhds_unique (h2.congr' h3) tendsto_const_nhds
    linear_combination -h4
  by_cases hκ : κ = 0
  · exact hξ (by rw [← h1, hκ, sub_zero])
  · have h2 := hmax κ⁻¹ (by
      rw [mem_closedBall_zero_iff, norm_inv]; linarith)
    have h3 : (fun n => (1 - κ * κ⁻¹) * T n κ⁻¹ - ξ * κ⁻¹) = fun _ => -(ξ * κ⁻¹) := by
      funext n; rw [mul_inv_cancel₀ hκ]; ring
    rw [h3] at h2
    have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
    exact mul_ne_zero hξ0 (inv_ne_zero hκ) (by linear_combination h4)

/-- Packing: at most `(1 + 2R/ε)²` points with mutual distance at least `ε` lie in a disk of
radius `R`. -/
lemma packing {s : Finset ℂ} {a : ℂ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hs : ∀ x ∈ s, ‖x - a‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ ‖x - y‖) : (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ 2 := by
  have hv : ∀ (x : ℂ) (r : ℝ), 0 ≤ r → (volume (ball x r)).toReal = π * r ^ 2 := fun x r hr => by
    rw [Complex.volume_ball]; simp [ENNReal.toReal_ofReal hr, mul_comm]
  have h1 : volume (⋃ x ∈ s, ball x (ε / 2)) ≤ volume (ball a (R + ε / 2)) := by
    refine measure_mono (iUnion₂_subset fun x hx y hy => ?_)
    rw [mem_ball_iff_norm] at hy ⊢
    calc ‖y - a‖ = ‖(y - x) + (x - a)‖ := by ring_nf
      _ ≤ ‖y - x‖ + ‖x - a‖ := norm_add_le _ _
      _ < _ := by linarith [hs x hx]
  rw [measure_biUnion_finset (fun x hx y hy hxy => ?_) (fun _ _ => measurableSet_ball)] at h1
  · have h2 := ENNReal.toReal_mono measure_ball_lt_top.ne h1
    rw [ENNReal.toReal_sum (fun _ _ => measure_ball_lt_top.ne), hv _ _ (by positivity)] at h2
    simp_rw [hv _ _ (half_pos hε).le] at h2
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (s.card : ℝ) * (ε / 2) ^ 2 ≤ (R + ε / 2) ^ 2 := by
      have := Real.pi_pos
      refine le_of_mul_le_mul_left ?_ this; linarith
    have h4 : (1 + 2 * R / ε) ^ 2 * (ε / 2) ^ 2 = (R + ε / 2) ^ 2 := by field_simp; ring
    rw [← h4] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  · refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]; linarith [hsep x hx y hy hxy]

/-- Cauchy's estimate for the second derivative. -/
lemma second_deriv_le {F : ℂ → ℂ} {b b' : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hF : DifferentiableOn ℂ F
    (ball b ρ))
    (hM : ∀ z ∈ ball b ρ, ‖F z - b'‖ ≤ M) : ‖deriv (deriv F) b‖ ≤ 8 * M / ρ ^ 2 := by
  have hsub : closedBall b (ρ / 2) ⊆ ball b ρ := closedBall_subset_ball (by linarith)
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := b) (f :=
      fun z => F z - b') 2
    (half_pos hρ) (((hF.sub_const b').mono hsub).diffContOnCl_ball subset_rfl)
    (fun z hz => hM z (hsub (sphere_subset_closedBall hz)))
  have h2 : iteratedDeriv 2 (fun z => F z - b') b = deriv (deriv F) b := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    congr 1; funext z; simp
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  simp [Nat.factorial]; field_simp; ring

/-- Koebe distortion between two points of the half disk. -/
lemma koebe_two {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball a (2 *
    r)))
    (hi : InjOn g (ball a (2 * r))) {y z : ℂ} (hy : y ∈ ball a r) (hz : z ∈ ball a r) :
    ‖deriv g z‖ ≤ 4096 * ‖deriv g y‖ ∧ ‖g z - g y‖ ≤ 8192 * r * ‖deriv g y‖ := by
  have H : ∀ y ∈ ball a r, ∀ z ∈ ball a r, ‖deriv g z‖ ≤ 4096 * ‖deriv g y‖ := fun y hy z hz => by
    have h1 := koebe.dist (by linarith : 0 < 2 * r) hg hi (ρ := 1 / 2) (by norm_num) (w := y)
      (by rw [mem_ball_iff_norm] at hy; linarith)
    have h2 := koebe.dist (by linarith : 0 < 2 * r) hg hi (ρ := 1 / 2) (by norm_num) (w := z)
      (by rw [mem_ball_iff_norm] at hz; linarith)
    norm_num at h1 h2
    linarith
  refine ⟨H y hy z hz, ?_⟩
  have h3 := (convex_ball a r).norm_image_sub_le_of_norm_deriv_le (f := g) (C := 4096 * ‖deriv g y‖)
    (fun w hw => hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw)))
    (fun w hw => H y hy w hw) hy hz
  refine h3.trans ?_
  have h4 : ‖z - y‖ ≤ 2 * r := by
    rw [mem_ball_iff_norm] at hy hz
    have : z - y = (z - a) - (y - a) := by ring
    rw [this]; linarith [norm_sub_le (z - a) (y - a)]
  calc 4096 * ‖deriv g y‖ * ‖z - y‖ ≤ 4096 * ‖deriv g y‖ * (2 * r) := by gcongr
    _ = _ := by ring

end MLC.Quad.NT

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real Polynomial

namespace MLC.Quad

/-! ## Notation of Section 2 of the paper -/

/-- The critical orbit `z_j = P^j(0)`. -/
def crit (c : ℂ) (j : ℕ) : ℂ := (f c)^[j] 0

/-- `Π_j = ∏_{1 ≤ l < j} P'(z_l)`. -/
noncomputable def critProd (c : ℂ) (j : ℕ) : ℂ := ∏ l ∈ Finset.Ico 1 j, 2 * crit c l

namespace Cycle
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

/-- `r`, the smallest modulus on the cycle. -/
noncomputable def rad : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun i => ‖B.b i‖

/-- `r'`, the second smallest modulus, counted with multiplicity: the minimum over pairs `i ≠ j` of
`max(|b_i|, |b_j|)`. -/
noncomputable def rad' : ℝ :=
  sInf ((fun u : ZMod p × ZMod p => max ‖B.b u.1‖ ‖B.b u.2‖) '' {u | u.1 ≠ u.2})

/-- `L = r'/r`. -/
noncomputable def ratio : ℝ := B.rad' / B.rad

/-- `s_i = dist(b_i, B \ {b_i})`, the spacing of `b_i` in the cycle. -/
noncomputable def sp (i : ZMod p) : ℝ := infDist (B.b i) (B.b '' {i}ᶜ)

/-- `s_B = min_i s_i`. -/
noncomputable def spMin : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ B.sp

/-- `σ_j = dist(z_j, B)`. -/
noncomputable def sig (j : ℕ) : ℝ := infDist (crit c j) (range B.b)

/-- Condition `(H_ε)` of Section 4: exact period at least 2, `||μ| - 1| < ε`, `|μ - 1| ≥ δ`, `L ≤
K`. -/
structure H (ε δ K : ℝ) : Prop where
  two_le : 2 ≤ p
  near : |‖B.mult‖ - 1| < ε
  away : δ ≤ ‖B.mult - 1‖
  ratio_le : B.ratio ≤ K

/-- The units of Proposition 5.2 for a cycle labelled with `|b_0| = r`: `l_0 = r`, and
`l_i = r² |(P^{i-1})'(b_1)|` for `1 ≤ i < p`. -/
noncomputable def unit (i : ZMod p) : ℝ :=
  if i = 0 then B.rad else B.rad ^ 2 * ‖deriv (f c)^[i.val - 1] (B.b 1)‖

/-- The return in the units of Proposition 5.2: `f_i(w) = (P^p(b_i + l_i w) - b_i) / l_i`. -/
noncomputable def ret (i : ZMod p) (w : ℂ) : ℂ := ((f c)^[p] (B.b i + B.unit i * w) - B.b i)
    / B.unit i

end Cycle

/-! ## The statements of Sections 2 to 5 used below, all NEW, as propositions (`d = 2`) -/

/-- **Proposition 2.6, formula (2.6)** of [Jas26d]. NEW, PROVED (`Quad.prop26`). For cycles of
exact periods `p_n ≥ 2` with `r > 0`,
`|μ| ≤ 2`, `L → ∞`, labelled with `|b_0| = r`: `P^p(b_0 z)/b_0 = 1 + (μ/2)(z² - 1) + o(1)` locally
uniformly. -/
def Prop26 : Prop := ∀ (c : ℕ → ℂ) (p : ℕ → ℕ) [∀ n, NeZero (p n)] (B : ∀ n, Cycle (c n) (p n)),
  (∀ n, 2 ≤ p n) → (∀ n, 0 < (B n).rad) → (∀ n, ‖(B n).b 0‖ = (B n).rad) → (∀ n, ‖(B n).mult‖ ≤ 2) →
  Tendsto (fun n => (B n).ratio) atTop atTop →
  TendstoLocallyUniformly (fun n z => (f (c n))^[p n] ((B n).b 0 * z) / (B n).b 0 -
    (1 + (B n).mult / 2 * (z ^ 2 - 1))) (fun _ => 0) atTop

/-- **Corollary 4.2** of [Jas26d]. NEW, PROVED (`Crit.cor42`). -/
def Cor42 : Prop := ∀ δ K : ℝ, 0 < δ → 1 ≤ K → ∃ ε α : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < α ∧
  ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p), B.H ε δ K →
  ∀ (q : ℕ) [NeZero q] (W : Cycle c q), q ≤ p → range W.b ≠ range B.b → ∀ i, α * B.rad ≤ ‖W.b i‖

/-- **Proposition 4.4** of [Jas26d]. NEW, PROVED (`Crit.prop44`). -/
def Prop44 : Prop := ∀ δ K : ℝ, 0 < δ → 1 ≤ K → ∃ ε h C : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < h ∧ 1 ≤ C ∧
  ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p), B.H ε δ K → ∀ j, 1 ≤ j → j ≤ p →
    (C⁻¹ * B.sig j ≤ ‖critProd c j‖ * B.rad ^ 2 ∧ ‖critProd c j‖ * B.rad ^ 2 ≤ C * B.sig j) ∧
    (∀ i, h * B.sp i ≤ ‖crit c j - B.b i‖) ∧
    (∃ i, ‖crit c j - B.b i‖ ≤ C * B.sp i ∧ C⁻¹ * B.sp i ≤ B.sig j ∧ B.sig j ≤ C * B.sp i) ∧
    (∀ l < j, h * max (B.sig l) (B.sig j) ≤ ‖crit c l - crit c j‖)

/-- **Proposition 5.1** of [Jas26d]. NEW, PROVED (`Crit.prop51`). The last sentence of the paper's
statement (the returns) is the case
`l = p`. "The branch of `P^{-l}` sending `b_{i+l}` to `b_i`" is a holomorphic right inverse `G` of
`P^l`. -/
def Prop51 : Prop := ∀ K : ℝ, 1 ≤ K → ∃ ρ C : ℝ, 0 < ρ ∧ 1 ≤ C ∧
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε ≤ 1 / 2 →
  ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p), B.H ε δ K → ∀ (i : ZMod p) (l : ℕ), 1 ≤ l → l ≤ p →
    (InjOn (f c)^[l] (ball (B.b i) (ρ * B.sp i)) ∧
      MapsTo (f c)^[l] (ball (B.b i) (ρ * B.sp i)) (ball (B.b (i + l)) (B.sp (i + l) / 3)) ∧
      ∀ z ∈ ball (B.b i) (ρ * B.sp i), C⁻¹ ≤ B.sp i / B.sp (i + l) * ‖deriv (f c)^[l] z‖ ∧
        B.sp i / B.sp (i + l) * ‖deriv (f c)^[l] z‖ ≤ C) ∧
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (B.b (i + l)) (ρ * B.sp (i + l))) ∧
      (∀ z ∈ ball (B.b (i + l)) (ρ * B.sp (i + l)), (f c)^[l] (G z) = z) ∧ G (B.b (i + l)) = B.b i ∧
      InjOn G (ball (B.b (i + l)) (ρ * B.sp (i + l))) ∧
      MapsTo G (ball (B.b (i + l)) (ρ * B.sp (i + l))) (ball (B.b i) (B.sp i / 3)) ∧
      ∀ z ∈ ball (B.b (i + l)) (ρ * B.sp (i + l)), C⁻¹ ≤ B.sp (i + l) / B.sp i * ‖deriv G z‖ ∧
        B.sp (i + l) / B.sp i * ‖deriv G z‖ ≤ C

/-- **Proposition 5.2** of [Jas26d]. NEW, PROVED (`Crit.prop52`). `φ` is the extraction. In (c),
"every limit of `f_{i_n}`" is a locally
uniform limit along any subsequence `ψ`. (d) is asked only eventually, which is the same after
extraction. -/
def Prop52 : Prop := ∀ (c : ℕ → ℂ) (p : ℕ → ℕ) [∀ n, NeZero (p n)] (B : ∀ n, Cycle (c n) (p n))
    (ξ : ℂ),
  (∀ n, 2 ≤ p n) → (∀ n, ‖(B n).b 0‖ = (B n).rad) → ‖ξ‖ = 1 → ξ ≠ 1 →
  Tendsto (fun n => (B n).mult) atTop (𝓝 ξ) → Tendsto (fun n => (B n).ratio) atTop atTop →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∀ T : ℝ, 1 ≤ T → ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      Disjoint (ball ((B (φ n)).b i) (T * (B (φ n)).unit i)) (ball ((B (φ n)).b j)
          (T * (B (φ n)).unit j))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ i : ℕ, 1 ≤ i → i < p (φ n) →
        |‖crit (c (φ n)) i - (B (φ n)).b i‖ / (B (φ n)).unit i - 1| < ε) ∧
      |‖crit (c (φ n)) (p (φ n)) - (B (φ n)).b 0‖ / (B (φ n)).rad - 1 / 2| < ε) ∧
    ((∀ T : ℝ, ∃ M : ℝ, ∀ᶠ n in atTop, ∀ i, ∀ w ∈ ball (0 : ℂ) T, ‖(B (φ n)).ret i w‖ ≤ M) ∧
      ∀ (i : ∀ n, ZMod (p (φ n))) (ψ : ℕ → ℕ), StrictMono ψ → ∀ g : ℂ → ℂ,
        TendstoLocallyUniformly (fun n => (B (φ (ψ n))).ret (i (ψ n))) g atTop →
        ∃ P : ℂ[X], P.natDegree = 2 ∧ (∀ z, g z = P.eval z) ∧ g 0 = 0 ∧ deriv g 0 = ξ) ∧
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 3), ∀ᶠ n in atTop, ∀ i, ∀ k ≤ p (φ n), ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball ((B (φ n)).b i) (ρ * (B (φ n)).unit i)) ∧
      (∀ z ∈ ball ((B (φ n)).b i) (ρ * (B (φ n)).unit i), (f (c (φ n)))^[k] (G z) = z) ∧
      G ((B (φ n)).b i) = (B (φ n)).b (i - k) ∧ InjOn G (ball ((B (φ n)).b i) (ρ * (B (φ n)).unit
          i)) ∧
      MapsTo G (ball ((B (φ n)).b i) (ρ * (B (φ n)).unit i)) (ball ((B (φ n)).b (i - k))
          ((B (φ n)).unit (i - k)))

/-! ## First lemmas on cycles -/

namespace Cycle
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

lemma rad_le (i : ZMod p) : B.rad ≤ ‖B.b i‖ := Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_rad : ∃ i, ‖B.b i‖ = B.rad := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨(0 : ZMod p),
      Finset.mem_univ _⟩ fun i => ‖B.b i‖
  exact ⟨i, h.symm⟩

lemma rad_pos (h : B.mult ≠ 0) : 0 < B.rad := by
  obtain ⟨i, hi⟩ := B.exists_rad
  rw [← hi]; exact norm_pos_iff.2 (B.b_ne h i)

lemma spMin_le (i : ZMod p) : B.spMin ≤ B.sp i := Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_spMin : ∃ i, B.sp i = B.spMin := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨(0 : ZMod p),
      Finset.mem_univ _⟩ B.sp
  exact ⟨i, h.symm⟩

lemma sp_le {i j : ZMod p} (h : i ≠ j) : B.sp i ≤ ‖B.b i - B.b j‖ := by
  rw [← dist_eq_norm]; exact infDist_le_dist_of_mem ⟨j, fun h' => h (by simpa using h'.symm), rfl⟩

lemma exists_sp (hp : 2 ≤ p) (i : ZMod p) : ∃ j, i ≠ j ∧ B.sp i = ‖B.b i - B.b j‖ := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.2 (by omega)
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  obtain ⟨_, ⟨j, hj, rfl⟩, h⟩ := ((Set.toFinite (B.b '' {i}ᶜ)).isCompact).exists_infDist_eq_dist
    ⟨_, j₀, hj₀, rfl⟩ (B.b i)
  exact ⟨j, fun h' => hj h'.symm, by rw [sp, h, dist_eq_norm]⟩

lemma sp_pos (hp : 2 ≤ p) (i : ZMod p) : 0 < B.sp i := by
  obtain ⟨j, h, e⟩ := B.exists_sp hp i
  rw [e]; exact norm_pos_iff.2 (sub_ne_zero.2 (B.inj.ne h))

lemma spMin_pos (hp : 2 ≤ p) : 0 < B.spMin := by
  obtain ⟨i, hi⟩ := B.exists_spMin
  rw [← hi]; exact B.sp_pos hp i

lemma sig_le (i : ZMod p) (j : ℕ) : B.sig j ≤ ‖crit c j - B.b i‖ := by
  rw [← dist_eq_norm]; exact infDist_le_dist_of_mem ⟨i, rfl⟩

lemma exists_sig (j : ℕ) : ∃ i, B.sig j = ‖crit c j - B.b i‖ := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := ((Set.toFinite (range B.b)).isCompact).exists_infDist_eq_dist ⟨_, 0,
      rfl⟩ (crit c j)
  exact ⟨i, by rw [sig, h, dist_eq_norm]⟩

/-- Relabelling. -/
def shift (t : ZMod p) : Cycle c p where
  b := fun i => B.b (i + t)
  inj := fun _ _ h => add_right_cancel (B.inj h)
  step := fun i => by rw [← B.step]; congr 1; ring

lemma shift_mult (t : ZMod p) : (B.shift t).mult = B.mult :=
  Fintype.prod_equiv (Equiv.addRight t) _ _ fun _ => rfl

lemma shift_range (t : ZMod p) : range (B.shift t).b = range B.b :=
  (Equiv.addRight t).surjective.range_comp B.b

lemma shift_rad (t : ZMod p) : (B.shift t).rad = B.rad := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := B.exists_rad
    rw [← hi]; have := (B.shift t).rad_le (i - t); simpa [shift] using this
  · obtain ⟨i, hi⟩ := (B.shift t).exists_rad
    rw [← hi]; exact B.rad_le (i + t)

lemma shift_ratio (t : ZMod p) : (B.shift t).ratio = B.ratio := by
  have : (B.shift t).rad' = B.rad' := by
    simp only [rad']
    congr 1
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u.1 + t, u.2 + t), fun h => hu (add_right_cancel h), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u.1 - t, u.2 - t), fun h => hu (sub_left_injective h), by simp [shift]⟩
  rw [ratio, ratio, this, shift_rad]

/-- Two cycles with a common point have the same points. -/
lemma range_eq {q : ℕ} [NeZero q] (W : Cycle c q) {i : ZMod p} {j : ZMod q} (h : B.b i = W.b j) :
    range B.b = range W.b := by
  have key : ∀ {p q : ℕ} [NeZero p] [NeZero q] (B : Cycle c p) (W : Cycle c q) (i : ZMod p)
      (j : ZMod q),
      B.b i = W.b j → range B.b ⊆ range W.b := by
    rintro p q _ _ B W i j h _ ⟨l, rfl⟩
    have h1 := B.iterate_b i (l - i).val
    rw [ZMod.natCast_val, ZMod.cast_id', id, add_sub_cancel, h, W.iterate_b] at h1
    exact ⟨_, h1⟩
  exact (key B W i j h).antisymm (key W B j i h.symm)

lemma disjoint_of_ne {q : ℕ} [NeZero q] (W : Cycle c q) (h : range B.b ≠ range W.b) :
    Disjoint (range B.b) (range W.b) := by
  rw [disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; exact h (B.range_eq W hj.symm)

lemma mult_ne_zero_of_near {ε : ℝ} (hε : ε ≤ 1) (h : |‖B.mult‖ - 1| < ε) : B.mult ≠ 0 :=
    fun h0 => by
  rw [h0, norm_zero] at h; norm_num at h; linarith

lemma mult_ne_one_of_away {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ ‖B.mult - 1‖) : B.mult ≠ 1 := fun h0 => by
  rw [h0, sub_self, norm_zero] at h; linarith

end Cycle

/-- No critical value of `P^m` in `V`, from the critical orbit. -/
lemma noCritVal_of_crit {c : ℂ} {m : ℕ} {V : Set ℂ} (h : ∀ j, 1 ≤ j → j ≤ m → crit c j ∉ V) :
    NoCritVal c m V := by
  intro w hw hwV
  rw [(hasDerivAt_iterate c w m).deriv, Finset.prod_eq_zero_iff] at hw
  obtain ⟨k, hk, hk0⟩ := hw
  have hk := Finset.mem_range.1 hk
  have hk0 : (f c)^[k] w = 0 := by simpa using hk0
  refine h (m - k) (by omega) (by omega) ?_
  have : (f c)^[m] w = crit c (m - k) := by
    rw [crit, ← hk0, ← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
  rwa [← this]

end MLC.Quad

end

section

open Set Complex MLC MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-! ## Inverse branches of the rescaled return, with bounds for the partial branches -/

/-- Local uniqueness of inverse branches. -/
lemma near_unique {F : ℂ → ℂ} {w d : ℂ} (hF : HasStrictDerivAt F d w) (hd : d ≠ 0) {u v : ℂ → ℂ}
    {y : ℂ}
    (hu : ContinuousAt u y) (hv : ContinuousAt v y) (huy : u y = w) (hvy : v y = w)
    (h : ∀ᶠ z in 𝓝 y, F (u z) = F (v z)) : ∀ᶠ z in 𝓝 y, u z = v z := by
  have hs' := hF.hasStrictFDerivAt_equiv hd
  set e := hs'.toOpenPartialHomeomorph _
  have he : e.source ∈ 𝓝 w := e.open_source.mem_nhds hs'.mem_toOpenPartialHomeomorph_source
  filter_upwards [h, hu.preimage_mem_nhds (huy ▸ he), hv.preimage_mem_nhds (hvy ▸ he)]
      with z h1 h2 h3
  exact e.injOn h2 h3 h1

/-- `I` is a branch on `D(x, r)` of the inverse of `Ψ⁻¹ ∘ P^p ∘ Ψ`, `Ψ(z) = αz + γ`, and for `0 ≤
j ≤ p` the partial
branch `P^{p-j} ∘ Ψ ∘ I` stays within `C s_{k-j}` of `b_{k-j}`, with derivative of modulus
comparable to `s_{k-j}`. -/
structure BD {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (k : ZMod p) (α γ : ℂ) (C : ℝ) (x : ℂ)
    (r : ℝ)
    (I : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ I (ball x r)
  right : ∀ z ∈ ball x r, (f c)^[p] (α * I z + γ) = α * z + γ
  size : ∀ z ∈ ball x r, ∀ j ≤ p, ‖(f c)^[p - j] (α * I z + γ) - B.b (k - j)‖ ≤ C * B.sp (k - j)
  lower : ∀ z ∈ ball x r, ∀ j ≤ p, B.sp (k - j) ≤ C * ‖deriv (fun y => (f c)^[p - j]
      (α * I y + γ)) z‖
  upper : ∀ z ∈ ball x r, ∀ j ≤ p, ‖deriv (fun y => (f c)^[p - j] (α * I y + γ)) z‖ ≤ C * B.sp (k
      - j)

section single
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {k : ZMod p} {α γ : ℂ} {C : ℝ} {x : ℂ} {r : ℝ}
    {I : ℂ → ℂ}

lemma BD.C_nonneg (h : BD B k α γ C x r I) (hp : 2 ≤ p) {z : ℂ} (hz : z ∈ ball x r) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.size z hz 0 (Nat.zero_le _))) (B.sp_pos hp _)

lemma BD.part_diff (h : BD B k α γ C x r I) (j : ℕ) :
    DifferentiableOn ℂ (fun y => (f c)^[p - j] (α * I y + γ)) (ball x r) :=
  (differentiable_iterate c _).comp_differentiableOn ((h.diff.const_mul α).add_const γ)

lemma BD.part_right (h : BD B k α γ C x r I) {j : ℕ} (hj : j ≤ p) {z : ℂ} (hz : z ∈ ball x r) :
    (f c)^[j] ((f c)^[p - j] (α * I z + γ)) = α * z + γ := by
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj, h.right z hz]

lemma inj_of_right {g : ℂ → ℂ} {S : Set ℂ} (hα : α ≠ 0) {j : ℕ} (h : ∀ z ∈ S, (f c)^[j] (g z) =
    α * z + γ) :
    InjOn g S := fun u hu v hv e => by
  have h1 := (h u hu).symm.trans ((congrArg _ e).trans (h v hv))
  simpa [hα] using h1

/-- **Step 3 of Proposition 7.2**, one step of the continuation: a branch continues to every disk
whose double
contains no critical value, and the bounds persist by the Koebe distortion theorem. -/
theorem BD.propagate (h : BD B k α γ C x r I) (hp : 2 ≤ p) (hα : α ≠ 0) {x' : ℂ} {r' : ℝ}
    (hr' : 0 < r') {y : ℂ}
    (hy : y ∈ ball x r) (hy' : y ∈ ball x' r')
    (hc : ∀ z ∈ ball x' (2 * r'), ∀ j, 1 ≤ j → j ≤ p → α * z + γ ≠ crit c j) :
    ∃ I', BD B k α γ (8192 * (1 + r') * C) x' r' I' ∧ ∀ᶠ z in 𝓝 y, I' z = I z := by
  have hC := h.C_nonneg hp hy
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hbig : ball x' r' ⊆ ball x' (2 * r') := ball_subset_ball (by linarith)
  have hΨ : ∀ z ∈ ball x' (2 * r'), α * z + γ ∈ ball (α * x' + γ) (‖α‖ * (2 * r')) := fun z hz => by
    rw [mem_ball_iff_norm] at hz ⊢
    have : α * z + γ - (α * x' + γ) = α * (z - x') := by ring
    rw [this, norm_mul]; exact mul_lt_mul_of_pos_left hz hαn
  have hΨ' : ∀ w ∈ ball (α * x' + γ) (‖α‖ * (2 * r')), ∃ z ∈ ball x' (2 * r'), α * z + γ = w :=
      fun w hw => by
    refine ⟨(w - γ) / α, ?_, by field_simp; ring⟩
    rw [mem_ball_iff_norm] at hw ⊢
    have : (w - γ) / α - x' = (w - (α * x' + γ)) / α := by field_simp; ring
    rw [this, norm_div, div_lt_iff₀ hαn]; linarith
  set w₀ := α * I y + γ
  have hw₀ : (f c)^[p] w₀ = α * y + γ := h.right y hy
  obtain ⟨G, hGd, hGr, hGw⟩ := NT.exists_inverse_branch c (a := α * x' + γ) (R := ‖α‖ * (2 * r'))
      (by positivity) p w₀
    (fun j h1 h2 hj => by
      obtain ⟨z, hz, e⟩ := hΨ' _ hj
      exact hc z hz j h1 h2 e) (by rw [hw₀]; exact hΨ y (hbig hy'))
  rw [hw₀] at hGw
  set I' : ℂ → ℂ := fun z => (G (α * z + γ) - γ) / α
  have hI'G : ∀ z, α * I' z + γ = G (α * z + γ) := fun z => by simp only [I']; field_simp; ring
  have hI'd : DifferentiableOn ℂ I' (ball x' (2 * r')) :=
    ((hGd.comp (by fun_prop) hΨ).sub_const γ).div_const α
  have hI'r : ∀ z ∈ ball x' (2 * r'), (f c)^[p] (α * I' z + γ) = α * z + γ := fun z hz => by
    rw [hI'G, hGr _ (hΨ z hz)]
  have hI'y : I' y = I y := by simp only [I', hGw, w₀]; field_simp; ring
  -- agreement near `y`
  have hnear : ∀ᶠ z in 𝓝 y, I' z = I z := by
    have hId := (h.diff.differentiableAt (isOpen_ball.mem_nhds hy))
    have hI'dy := (hI'd.differentiableAt (isOpen_ball.mem_nhds (hbig hy')))
    have hs : HasStrictDerivAt (f c)^[p] (deriv (f c)^[p] w₀) w₀ :=
      ((differentiable_iterate c p).analyticAt w₀).hasStrictDerivAt
    have hne : deriv (f c)^[p] w₀ ≠ 0 := fun h0 => by
      have h1 : HasDerivAt (fun z => (f c)^[p] (α * I z + γ)) (deriv (f c)^[p] w₀ * (α * deriv I
          y)) y :=
        hs.hasDerivAt.comp y ((hId.hasDerivAt.const_mul α).add_const γ)
      have h2 : HasDerivAt (fun z => α * z + γ) α y := by
        simpa using ((hasDerivAt_id y).const_mul α).add_const γ
      have h3 := h1.unique (h2.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz using h.right z hz))
      rw [h0, zero_mul] at h3; exact hα h3.symm
    have := near_unique hs hne (u := fun z => α * I' z + γ) (v := fun z => α * I z + γ) (y := y)
      ((hI'dy.continuousAt.const_mul α).add_const γ) ((hId.continuousAt.const_mul α).add_const γ)
      (by simp only [hI'y, w₀]) rfl (by
        filter_upwards [isOpen_ball.mem_nhds hy, isOpen_ball.mem_nhds (hbig hy')] with z hz hz'
        rw [h.right z hz, hI'r z hz'])
    filter_upwards [this] with z hz
    simpa [hα] using hz
  refine ⟨I', ?_, hnear⟩
  have hK : ∀ j ≤ p, ∀ z ∈ ball x' r',
      let g := fun y => (f c)^[p - j] (α * I' y + γ)
      ‖deriv g z‖ ≤ 4096 * ‖deriv g y‖ ∧ ‖deriv g y‖ ≤ 4096 * ‖deriv g z‖ ∧ ‖g z - g y‖ ≤ 8192 *
          r' * ‖deriv g y‖ := by
    intro j hj z hz g
    have hg : DifferentiableOn ℂ g (ball x' (2 * r')) :=
      (differentiable_iterate c _).comp_differentiableOn ((hI'd.const_mul α).add_const γ)
    have hi : InjOn g (ball x' (2 * r')) := inj_of_right (c := c) (γ := γ) hα (j := j)
        fun z hz => by
      simp only [g]; rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj, hI'r z hz]
    exact ⟨(NT.koebe_two hr' hg hi hy' hz).1, (NT.koebe_two hr' hg hi hz hy').1, (NT.koebe_two hr'
        hg hi hy' hz).2⟩
  have hgy : ∀ j, (fun y => (f c)^[p - j] (α * I' y + γ)) =ᶠ[𝓝 y] fun y => (f c)^[p - j]
      (α * I y + γ) := fun j => by
    filter_upwards [hnear] with z hz; rw [hz]
  refine ⟨hI'd.mono hbig, fun z hz => hI'r z (hbig hz), fun z hz j hj => ?_, fun z hz j hj => ?_,
      fun z hz j hj => ?_⟩
  · obtain ⟨-, -, h3⟩ := hK j hj z hz
    have h4 := h.size y hy j hj
    have h5 := h.upper y hy j hj
    rw [(hgy j).deriv_eq] at h3
    simp only [hI'y] at h3
    have hs := (B.sp_pos hp (k - j)).le
    have e : (f c)^[p - j] (α * I' z + γ) - B.b (k - j) = ((f c)^[p - j] (α * I' z + γ)
        - (f c)^[p - j] (α * I y + γ)) +
      ((f c)^[p - j] (α * I y + γ) - B.b (k - j)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
    calc _ ≤ 8192 * r' * (C * B.sp (k - j)) + C * B.sp (k - j) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC hs]
  · obtain ⟨-, h2, -⟩ := hK j hj z hz
    have h5 := h.lower y hy j hj
    rw [(hgy j).deriv_eq] at h2
    refine h5.trans ((mul_le_mul_of_nonneg_left h2 hC).trans ?_)
    have h6 := norm_nonneg (deriv (fun y => (f c)^[p - j] (α * I' y + γ)) z)
    nlinarith [mul_nonneg hC h6, mul_nonneg (mul_nonneg hC h6) hr'.le]
  · obtain ⟨h1, -, -⟩ := hK j hj z hz
    have h5 := h.upper y hy j hj
    rw [(hgy j).deriv_eq] at h1
    have hs := (B.sp_pos hp (k - j)).le
    refine h1.trans ((mul_le_mul_of_nonneg_left h5 (by norm_num)).trans ?_)
    nlinarith [mul_nonneg hC hs, mul_nonneg (mul_nonneg hC hs) hr'.le]

/-- **Step 3 of Proposition 7.2**, the overlap bound: the nodes along a branch with the bounds of
`BD` cover each
point at most `ν` times, with `ν` independent of the period. The distance of the images to the
cycle is
bounded below by Koebe's quarter theorem, in place of the Hurwitz argument of the paper. -/
theorem BD.overlap (h : BD B k α γ C x r I) (hp : 2 ≤ p) (hα : α ≠ 0) {v : ℂ} {t τ : ℝ}
    (ht : 0 < t) (hτ : 0 < τ)
    (hsub : ball v (t + τ) ⊆ ball x r) (hpole : ∀ z ∈ ball x r, ∀ i, α * z + γ ≠ B.b i) {ν : ℕ}
    (hν : (1 + 8 * C ^ 3 / τ) ^ 2 ≤ ν) :
    Overlap c p (fun _ : Unit => fun z => α * I ((z - γ) / α) + γ) (closedBall (α * v + γ)
        (‖α‖ * t)) ν := by
  classical
  intro z
  set g : ℕ → ℂ → ℂ := fun j y => (f c)^[p - j] (α * I y + γ)
  have hv : v ∈ ball x r := hsub (mem_ball_self (by linarith))
  have hC := h.C_nonneg hp hv
  have hC0 : 0 < C := by
    refine hC.lt_of_ne fun h0 => ?_
    have := h.lower v hv 0 (Nat.zero_le _)
    rw [← h0, zero_mul] at this
    linarith [B.sp_pos hp (k - (0 : ℕ))]
  have hnode : ∀ j, nodes c p (fun _ : Unit => fun z => α * I ((z - γ) / α) + γ) (closedBall (α *
      v + γ) (‖α‖ * t)) j
      = {g j '' closedBall v t} := fun j => by
    rw [nodes, range_const, ← image_affine hα, image_image, image_image]
    congr 1
    refine image_congr fun y _ => ?_
    have : (α * y + γ - γ) / α = y := by field_simp; ring
    simp only [g, this]
  set s := (Finset.range p).filter fun j => z ∈ g j '' closedBall v t
  have h1 : ∑ j ∈ Finset.range p, {U ∈ nodes c p (fun _ : Unit => fun z => α * I ((z - γ) / α) + γ)
      (closedBall (α * v + γ) (‖α‖ * t)) j | z ∈ U}.ncard = s.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hnode j]
    split_ifs with hj
    · have : {U ∈ ({g j '' closedBall v t} : Set (Set ℂ)) | z ∈ U} = {g j '' closedBall v t} := by
        ext U; constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, hj⟩
      rw [this, ncard_singleton]
    · have : {U ∈ ({g j '' closedBall v t} : Set (Set ℂ)) | z ∈ U} = ∅ := by
        ext U; constructor
        · rintro ⟨rfl, h⟩; exact absurd h hj
        · exact fun h => h.elim
      rw [this, ncard_empty]
  rw [h1]
  rcases s.eq_empty_or_nonempty with he | ⟨j₀, hj₀⟩
  · rw [he, Finset.card_empty]; exact Nat.zero_le _
  set d := infDist z (range B.b)
  have hdle : ∀ i, d ≤ ‖z - B.b i‖ := fun i => by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem ⟨i, rfl⟩
  have key : ∀ j ∈ s, j < p ∧ ‖z - B.b (k - j)‖ ≤ C * B.sp (k - j) ∧ τ / (4 * C) * B.sp (k - j)
      ≤ d := fun j hj => by
    obtain ⟨hjp, y, hy, rfl⟩ := Finset.mem_filter.1 hj
    have hjp := Finset.mem_range.1 hjp
    have hyb : ball y τ ⊆ ball x r := (ball_subset_ball' (by
      have := mem_closedBall.1 hy; linarith)).trans hsub
    have hyx : y ∈ ball x r := hyb (mem_ball_self hτ)
    refine ⟨hjp, h.size y hyx j hjp.le, ?_⟩
    have hq := koebe.quarter hτ ((h.part_diff j).mono hyb)
      (inj_of_right (c := c) (γ := γ) hα (j := j) fun z hz => h.part_right hjp.le (hyb hz))
    have hlow := h.lower y hyx j hjp.le
    have hle : τ / (4 * C) * B.sp (k - j) ≤ τ * ‖deriv (g j) y‖ / 4 := by
      calc _ ≤ τ / (4 * C) * (C * ‖deriv (g j) y‖) := by gcongr
        _ = _ := by field_simp
    refine hle.trans (le_infDist (range_nonempty B.b) |>.2 ?_)
    rintro _ ⟨i, rfl⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨z', hz', e⟩ := hq (mem_ball'.2 hlt)
    have h2 := h.part_right hjp.le (hyb hz')
    simp only at e
    rw [e, B.iterate_b] at h2
    exact hpole z' (hyb hz') _ h2.symm
  have hd0 : 0 < d := lt_of_lt_of_le (by have := B.sp_pos hp (k - j₀); positivity) (key j₀ hj₀).2.2
  have hinj : InjOn (fun j : ℕ => B.b (k - j)) s := fun i hi j hj e => by
    have h2 := sub_right_injective (B.inj e)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (key i hi).1, Nat.mod_eq_of_lt (key j
        hj).1] at h2
    exact h2
  have hpack := NT.packing (s := s.image fun j : ℕ => B.b (k - j)) (a := z) (R :=
      4 * C ^ 2 * d / τ) (ε := d / C)
    (by positivity) (by positivity) (by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨-, h2, h3⟩ := key j hj
      rw [norm_sub_rev]
      refine h2.trans ?_
      have h4 : B.sp (k - j) ≤ 4 * C * d / τ := by
        rw [le_div_iff₀ hτ]
        have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * C by positivity)
        have e : 4 * C * (τ / (4 * C) * B.sp (k - j)) = B.sp (k - j) * τ := by field_simp
        linarith
      calc C * B.sp (k - j) ≤ C * (4 * C * d / τ) := by gcongr
        _ = _ := by ring)
    (by
      intro w hw w' hw' hne
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hw'
      have h2 := (hdle _).trans (key j hj).2.1
      rw [div_le_iff₀ hC0]
      have h3 := B.sp_le (i := k - j) (j := k - j') fun e => hne (by rw [e])
      calc d ≤ C * B.sp (k - j) := h2
        _ ≤ C * ‖B.b (k - j) - B.b (k - j')‖ := by gcongr
        _ = _ := by ring)
  rw [Finset.card_image_of_injOn hinj] at hpack
  have e : 1 + 2 * (4 * C ^ 2 * d / τ) / (d / C) = 1 + 8 * C ^ 3 / τ := by field_simp; ring
  rw [e] at hpack
  exact_mod_cast hpack.trans hν

end single

lemma overlap_pair {c : ℂ} {m : ℕ} {I₁ I₂ : ℂ → ℂ} {V : Set ℂ} {ν₁ ν₂ : ℕ}
    (h₁ : Overlap c m (fun _ : Unit => I₁) V ν₁) (h₂ : Overlap c m (fun _ : Unit => I₂) V ν₂) :
    Overlap c m (fun b : Bool => cond b I₁ I₂) V (ν₁ + ν₂) := by
  intro z
  refine le_trans ?_ (add_le_add (h₁ z) (h₂ z))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (ncard_le_ncard (t := {U ∈ nodes c m (fun _ : Unit => I₁) V j | z ∈ U} ∪
    {U ∈ nodes c m (fun _ : Unit => I₂) V j | z ∈ U}) ?_ ?_).trans (ncard_union_le _ _)
  · rintro U ⟨⟨b, rfl⟩, hz⟩
    cases b
    · exact Or.inr ⟨⟨(), rfl⟩, hz⟩
    · exact Or.inl ⟨⟨(), rfl⟩, hz⟩
  · exact ((finite_range _).subset (sep_subset _ _)).union ((finite_range _).subset (sep_subset _
      _))

/-! ## Masses in rescaled coordinates -/

/-- Change of variables for the mass. -/
lemma mass_image {q g : ℂ → ℂ} {V' V : Set ℂ} (hV' : IsOpen V') (hV : MeasurableSet V)
    (hVV : V ⊆ V')
    (hg : DifferentiableOn ℂ g V') (hi : InjOn g V) :
    (∫ z in g '' V, ‖q z‖ = ∫ z in V, ‖q (g z) * deriv g z ^ 2‖) ∧
      (IntegrableOn (fun z => ‖q z‖) (g '' V) → IntegrableOn (fun z => ‖q (g z) * deriv g z ^ 2‖)
          V) := by
  have hfd : ∀ x ∈ V, HasFDerivWithinAt g
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g x)).restrictScalars ℝ) V x := fun x hx =>
    ((hg.differentiableAt (hV'.mem_nhds (hVV hx))).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt
  have e : ∀ z, |((ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ).det| • ‖q
      (g z)‖ =
      ‖q (g z) * deriv g z ^ 2‖ := fun z => by
    simp only [Cyl.abs_det_smulRight, smul_eq_mul, norm_mul, norm_pow]; ring
  constructor
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume hV hfd hi]
    exact integral_congr_ae (.of_forall fun z => e z)
  · intro h
    exact ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hV hfd hi _).1 h).congr
      (.of_forall fun z => e z)

/-- (6.3) for two distinct branches in rescaled coordinates. -/
lemma Levin.two_branches {c : ℂ} {ι : Type} [Fintype ι] (D : Levin c ι) {α γ : ℂ} (hα : α ≠ 0)
    {N : ℝ} (hN : 1 ≤ N)
    {v : ℂ} {t : ℝ} {V' : Set ℂ} (hV' : IsOpen V') (hVV : closedBall v t ⊆ V') {m : ℕ}
        {I₁ I₂ : ℂ → ℂ}
    (hd₁ : DifferentiableOn ℂ I₁ V') (hd₂ : DifferentiableOn ℂ I₂ V')
    (hr₁ : ∀ z ∈ V', (f c)^[m] (α * I₁ z + γ) = α * z + γ) (hr₂ : ∀ z ∈ V', (f c)^[m]
        (α * I₂ z + γ) = α * z + γ)
    (hpole : ∀ z ∈ closedBall v t, ∀ i, α * z + γ ≠ D.b i)
    (hcrit : ∀ z ∈ closedBall v t, ∀ j, 1 ≤ j → j ≤ m → α * z + γ ≠ crit c j)
    (hne : ∃ z ∈ closedBall v t, I₁ z ≠ I₂ z) {ν₁ ν₂ : ℕ}
    (h₁ : Overlap c m (fun _ : Unit => fun z => α * I₁ ((z - γ) / α) + γ) (closedBall (α * v + γ)
        (‖α‖ * t)) ν₁)
    (h₂ : Overlap c m (fun _ : Unit => fun z => α * I₂ ((z - γ) / α) + γ) (closedBall (α * v + γ)
        (‖α‖ * t)) ν₂) :
    let q := fun x => D.Q (α * x + γ) * α ^ 2 / N
    IntegrableOn (fun z => ‖pull I₁ q z‖ + ‖pull I₂ q z‖) (closedBall v t) ∧
    ∫ z in closedBall v t, (‖pull I₁ q z‖ + ‖pull I₂ q z‖) ≤
      (∫ z in closedBall v t, ‖q z‖) + (ν₁ + ν₂ : ℕ) * ∫ z, theta c D.Q z := by
  intro q
  have hN0 : 0 < N := by linarith
  have hAi : ∀ y, (α * y + γ - γ) / α = y := fun y => by field_simp; ring
  have himg := image_affine hα γ v t
  have hmem : ∀ w ∈ closedBall (α * v + γ) (‖α‖ * t), ∃ z ∈ closedBall v t, α * z + γ = w :=
      fun w hw => by
    rw [← himg] at hw; exact hw
  set I : Bool → ℂ → ℂ := fun b => cond b I₁ I₂
  have hId : ∀ b, DifferentiableOn ℂ (I b) V' := by rintro (_ | _); exacts [hd₂, hd₁]
  have hIr : ∀ b, ∀ z ∈ V', (f c)^[m] (α * I b z + γ) = α * z + γ := by rintro (_ | _); exacts
      [hr₂, hr₁]
  set K : Bool → ℂ → ℂ := fun b => cond b (fun z => α * I₁ ((z - γ) / α) + γ) fun z => α * I₂ ((z
      - γ) / α) + γ
  have hK : ∀ b z, K b z = α * I b ((z - γ) / α) + γ := by rintro (_ | _) z <;> rfl
  have hbr : ∀ b, Branch c m (closedBall (α * v + γ) (‖α‖ * t)) (K b) := fun b => by
    have hKf : K b = fun z => α * I b ((z - γ) / α) + γ := funext (hK b)
    constructor
    · rw [hKf]
      refine (continuousOn_const.mul ((hId b).continuousOn.comp (by fun_prop) ?_)).add
          continuousOn_const
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hmem w hw
      simp only [hAi]; exact hVV hz
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := hmem w hw
      rw [hK, hAi, hIr b z (hVV hz)]
  have hKimg : ∀ b, K b '' closedBall (α * v + γ) (‖α‖ * t) = (fun z => α * I b z + γ)
      '' closedBall v t := fun b => by
    rw [← himg, image_image]
    exact image_congr fun z _ => by rw [hK, hAi]
  obtain ⟨i1, i2⟩ := D.lemma_6_3 (I := K) (x₀ := α * v + γ) (r := ‖α‖ * t) (m := m)
    (fun i hi => by obtain ⟨z, hz, e⟩ := hmem _ hi; exact hpole z hz i e)
    (noCritVal_of_crit fun j h1 h2 hj => by
      obtain ⟨z, hz, e⟩ := hmem _ hj
      exact hcrit z hz j h1 h2 e)
    hbr (by
      obtain ⟨z, hz, hz'⟩ := hne
      have hz1 : α * z + γ ∈ closedBall (α * v + γ) (‖α‖ * t) := by rw [← himg]; exact ⟨z, hz, rfl⟩
      have e : K true (α * z + γ) ≠ K false (α * z + γ) := by
        rw [hK, hK, hAi]
        intro h; exact hz' (by simpa [hα, I] using h)
      rintro (_ | _) (_ | _) hkl
      exacts [absurd rfl hkl, ⟨_, hz1, e.symm⟩, ⟨_, hz1, e⟩, absurd rfl hkl])
    (overlap_pair h₁ h₂)
  have hVm : MeasurableSet (closedBall v t) := measurableSet_closedBall
  have hgd : ∀ b, DifferentiableOn ℂ (fun z => α * I b z + γ) V' := fun b => ((hId b).const_mul
      α).add_const γ
  have hder : ∀ b, ∀ z ∈ closedBall v t, deriv (fun z => α * I b z + γ) z = α * deriv (I b) z :=
      fun b z hz => by
    have := ((hId b).differentiableAt (hV'.mem_nhds (hVV hz))).hasDerivAt
    exact ((this.const_mul α).add_const γ).deriv
  have hpt : ∀ b, ∀ z ∈ closedBall v t, ‖D.Q (α * I b z + γ) * deriv (fun z => α * I b z + γ)
      z ^ 2‖ =
      N * ‖pull (I b) q z‖ := fun b z hz => by
    rw [hder b z hz]
    have : D.Q (α * I b z + γ) * (α * deriv (I b) z) ^ 2 = N * pull (I b) q z := by
      simp only [pull, q]
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
      field_simp
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN0.le]
  have hmass : ∀ b, (∫ z in K b '' closedBall (α * v + γ) (‖α‖ * t), ‖D.Q z‖ =
      N * ∫ z in closedBall v t, ‖pull (I b) q z‖) ∧ IntegrableOn (fun z => ‖pull (I b) q z‖)
          (closedBall v t) := by
    intro b
    have hi : InjOn (fun z => α * I b z + γ) (closedBall v t) :=
      inj_of_right (c := c) (γ := γ) hα (j := m) fun z hz => hIr b z (hVV hz)
    obtain ⟨m1, m2⟩ := mass_image (q := D.Q) hV' hVm hVV (hgd b) hi
    have i1b := i1 b
    rw [hKimg b] at i1b ⊢
    constructor
    · rw [m1, setIntegral_congr_fun hVm (hpt b), integral_const_mul]
    · have h5 : IntegrableOn (fun z => N * ‖pull (I b) q z‖) (closedBall v t) := (m2
        i1b).congr_fun (hpt b) hVm
      have h6 : IntegrableOn (fun z => N⁻¹ * (N * ‖pull (I b) q z‖)) (closedBall v t) :=
          Integrable.const_mul h5 N⁻¹
      refine h6.congr_fun (fun z _ => ?_) hVm
      field_simp
  have hbase : ∫ z in closedBall (α * v + γ) (‖α‖ * t), ‖D.Q z‖ = N * ∫ z in closedBall v t,
      ‖q z‖ := by
    have hi : InjOn (fun z => α * z + γ) (closedBall v t) := fun x _ y _ h => by simpa [hα] using h
    obtain ⟨m1, -⟩ := mass_image (q := D.Q) (g := fun z => α * z + γ) isOpen_univ hVm (subset_univ
        _)
      (by fun_prop) hi
    rw [← himg, m1, ← integral_const_mul]
    refine setIntegral_congr_fun hVm fun z _ => ?_
    have h1 : deriv (fun z => α * z + γ) z = α := by
      have : HasDerivAt (fun z => α * z + γ) (α * 1) z := ((hasDerivAt_id' z).const_mul
          α).add_const γ
      rw [this.deriv, mul_one]
    simp only [h1, q]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]; field_simp
  have j1 : IntegrableOn (fun z => ‖pull I₁ q z‖) (closedBall v t) := (hmass true).2
  have j2 : IntegrableOn (fun z => ‖pull I₂ q z‖) (closedBall v t) := (hmass false).2
  refine ⟨j1.add j2, ?_⟩
  rw [integral_add j1 j2]
  rw [Fintype.sum_bool, (hmass true).1, (hmass false).1, hbase] at i2
  have hθ : 0 ≤ ∫ z, theta c D.Q z := integral_nonneg_of_ae D.theta_nonneg_ae
  have h3 : ((ν₁ + ν₂ : ℕ) : ℝ) * ∫ z, theta c D.Q z ≤ N * ((ν₁ + ν₂ : ℕ) * ∫ z, theta c D.Q z) :=
    le_mul_of_one_le_left (by positivity) hN
  refine le_of_mul_le_mul_left ?_ hN0
  change N * ((∫ z in closedBall v t, ‖pull (I true) q z‖) + ∫ z in closedBall v t,
      ‖pull (I false) q z‖) ≤ _
  linarith

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-- The situation of Steps 1 and 3 of Proposition 7.2: a sequence of rescaled Levin differentials
that converges to
`Qs` off `E`, where `E` contains the limits of the poles and of the critical values. Subsequences
are replaced by
the ultrafilter `𝒰`. -/
structure Blow where
  /-- The ultrafilter encoding the choice of subsequence. -/
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  /-- The sequence of quadratic parameters. -/
  c : ℕ → ℂ
  /-- The period at each parameter. -/
  p : ℕ → ℕ
  [ne : ∀ n, NeZero (p n)]
  /-- The marked cycle at each parameter. -/
  B : ∀ n, Cycle (c n) (p n)
  two_le : ∀ n, 2 ≤ p n
  /-- The choice of marked cycle index in each blowup. -/
  k : ∀ n, ZMod (p n)
  /-- The nonzero scaling coefficients of the blowup. -/
  α : ℕ → ℂ
  /-- The translations in the affine blowup coordinates. -/
  γ : ℕ → ℂ
  hα : ∀ n, α n ≠ 0
  /-- The finite index types of the Levin orbit data. -/
  ι : ℕ → Type
  [fin : ∀ n, Fintype (ι n)]
  /-- The Levin quadratic differential data at each parameter. -/
  D : ∀ n, Levin (c n) (ι n)
  sub : ∀ n i, ∃ i', (D n).b i' = (B n).b i
  theta : Tendsto (fun n => ∫ z, theta (c n) (D n).Q z) atTop (𝓝 0)
  /-- The discrete set of possible limit points of the poles and critical values. -/
  E : Set ℂ
  closed : IsClosed E
  disc : IsDiscrete E
  free : ∀ x r, closedBall x r ⊆ Eᶜ → ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ closedBall x r,
    (∀ i, α n * z + γ n ≠ (D n).b i) ∧ ∀ j, 1 ≤ j → j ≤ p n → α n * z + γ n ≠ crit (c n) j
  /-- The normalization factors for the rescaled quadratic differentials. -/
  N : ℕ → ℝ
  one_le : ∀ n, 1 ≤ N n
  /-- The nonzero meromorphic limit off the discrete exceptional set. -/
  Qs : ℂ → ℂ
  mero : ∀ x, MeromorphicAt Qs x
  diffQ : DifferentiableOn ℂ Qs Eᶜ
  ne0 : ∃ x ∉ E, Qs x ≠ 0
  conv : TendstoLocallyUniformlyOn (fun n x => (D n).Q (α n * x + γ n) * α n ^ 2 / N n) Qs atTop Eᶜ

attribute [instance] Blow.ne Blow.fin

/-- A meromorphic function on the plane that is somewhere not zero is not identically zero near
any point. -/
lemma order_ne_top {Q : ℂ → ℂ} (hm : ∀ x, MeromorphicAt Q x) {E : Set ℂ} (hE : IsClosed E)
    (hd : DifferentiableOn ℂ Q Eᶜ) (h0 : ∃ x ∉ E, Q x ≠ 0) (x : ℂ) : meromorphicOrderAt Q x ≠ ⊤ :=
        by
  obtain ⟨y, hy, hy0⟩ := h0
  have h1 : meromorphicOrderAt Q y ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm y)]
    exact ((hd.differentiableAt (hE.isOpen_compl.mem_nhds hy)).continuousAt.eventually_ne
        hy0).filter_mono
      nhdsWithin_le_nhds
  exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (U := univ) (fun z _ => hm z)
      isPreconnected_univ
    (mem_univ y) (mem_univ x) h1

/-- The identity theorem for `J^* Q = k Q` on a preconnected open set. -/
lemma pull_identity {Q J : ℂ → ℂ} (hm : ∀ x, MeromorphicAt Q x) {S : Set ℂ} (hS : IsOpen S)
    (hSc : IsPreconnected S)
    (hJ : DifferentiableOn ℂ J S) (k : ℂ) {y : ℂ} (hy : y ∈ S) (h : ∀ᶠ w in 𝓝[≠] y, pull J Q w =
        k * Q w) :
    ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z, pull J Q w = k * Q w := by
  have hmer : MeromorphicOn (fun w => pull J Q w - k * Q w) S := fun z hz => by
    have ha : AnalyticAt ℂ J z := hJ.analyticAt (hS.mem_nhds hz)
    have h1 : MeromorphicAt (Q ∘ J) z := (hm (J z)).comp_analyticAt ha
    exact (h1.mul (ha.deriv.meromorphicAt.pow 2)).sub ((MeromorphicAt.const k z).mul (hm z))
  intro z hz
  have h1 : meromorphicOrderAt (fun w => pull J Q w - k * Q w) y = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h] with w hw; rw [hw, sub_self]
  have h2 := hmer.meromorphicOrderAt_eq_top_of_isPreconnected hSc hy hz h1
  rw [meromorphicOrderAt_eq_top_iff] at h2
  filter_upwards [h2] with w hw
  exact sub_eq_zero.1 hw

namespace Blow
variable (S : Blow)

lemma notMem (x : ℂ) : ∀ᶠ y in 𝓝[≠] x, y ∉ S.E := NT.ev_notMem S.closed S.disc x

lemma countable : S.E.Countable :=
  (HereditarilyLindelofSpace.isLindelof S.E).countable_of_isDiscrete S.disc

lemma preconnected : IsPreconnected S.Eᶜ :=
  (S.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected

/-- A disk with a limit `J` of inverse branches with bounds, `J^* Q_* = Q_*`. -/
structure Good (x : ℂ) (r : ℝ) (J : ℂ → ℂ) : Prop where
  pos : 0 < r
  sub : closedBall x r ⊆ S.Eᶜ
  ex : ∃ (C : ℝ) (I : ℕ → ℂ → ℂ), (∀ᶠ n in (S.𝒰 : Filter ℕ), BD (S.B n) (S.k n) (S.α n) (S.γ n)
      C x r (I n)) ∧
    TendstoLocallyUniformlyOn I J S.𝒰 (ball x r)
  inv : ∀ z ∈ ball x r, ∀ᶠ w in 𝓝[≠] z, pull J S.Qs w = S.Qs w

variable {S}

lemma deriv_part_zero {c : ℂ} {p : ℕ} {α γ : ℂ} {I : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ I z) :
    deriv (fun y => (f c)^[p - p] (α * I y + γ)) z = α * deriv I z := by
  simp only [Nat.sub_self, Function.iterate_zero, id]
  exact ((h.hasDerivAt.const_mul α).add_const γ).deriv

/-- The bounds for the branch itself. `k - p = k` in `ZMod p`, and `|α| = s_k` in the application.
-/
lemma _root_.MLC.Quad.BD.self {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {k : ZMod p} {α γ : ℂ}
    {C : ℝ} {x : ℂ} {r : ℝ}
    {I : ℂ → ℂ} (h : BD B k α γ C x r I) (hγ : γ = B.b k) (hαk : ‖α‖ = B.sp k) (hα : α ≠ 0) {z : ℂ}
    (hz : z ∈ ball x r) : ‖I z‖ ≤ C ∧ 1 ≤ C * ‖deriv I z‖ := by
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  have h1 := h.size z hz p le_rfl
  have h2 := h.lower z hz p le_rfl
  rw [deriv_part_zero (h.diff.differentiableAt (isOpen_ball.mem_nhds hz))] at h2
  simp only [Nat.sub_self, Function.iterate_zero, id, CharP.cast_eq_zero, sub_zero, hγ,
      add_sub_cancel_right,
    norm_mul, ← hαk] at h1 h2
  constructor
  · rw [mul_comm] at h1; exact le_of_mul_le_mul_right h1 hαn
  · refine le_of_mul_le_mul_left ?_ hαn
    rw [mul_one]; linarith

section
variable (hγ : ∀ n, S.γ n = (S.B n).b (S.k n)) (hαk : ∀ n, ‖S.α n‖ = (S.B n).sp (S.k n))
include hγ hαk

lemma Good.deriv_ne {x : ℂ} {r : ℝ} {J : ℂ → ℂ} (h : S.Good x r J) {z : ℂ} (hz : z ∈ ball x r)
    : deriv J z ≠ 0 := by
  obtain ⟨C, I, h1, h2⟩ := h.ex
  have h3 : Tendsto (fun n => C * ‖deriv (I n) z‖) S.𝒰 (𝓝 (C * ‖deriv J z‖)) :=
    ((h2.deriv (h1.mono fun n hn => hn.diff) isOpen_ball).tendsto_at hz).norm.const_mul C
  have h4 : 1 ≤ C * ‖deriv J z‖ := ge_of_tendsto h3 (h1.mono fun n hn => (hn.self (hγ n) (hαk n)
      (S.hα n) hz).2)
  intro h0
  rw [h0, norm_zero, mul_zero] at h4; linarith

omit hγ hαk in
lemma Good.diff {x : ℂ} {r : ℝ} {J : ℂ → ℂ} (h : S.Good x r J) : DifferentiableOn ℂ J (ball x r)
    := by
  obtain ⟨C, I, h1, h2⟩ := h.ex
  exact h2.differentiableOn (h1.mono fun n hn => hn.diff) isOpen_ball

/-- **Step 3**: continuation to an overlapping disk. -/
theorem Good.propagate {x : ℂ} {r : ℝ} {J : ℂ → ℂ} (h : S.Good x r J) {x' : ℂ} {r' : ℝ}
    (hr' : 0 < r')
    (hE : closedBall x' (2 * r') ⊆ S.Eᶜ) {y : ℂ} (hy : y ∈ ball x r) (hy' : y ∈ ball x' r') :
    ∃ J', S.Good x' r' J' := by
  classical
  obtain ⟨C, I, h1, h2⟩ := h.ex
  have h3 : ∀ᶠ n in (S.𝒰 : Filter ℕ), ∃ I', BD (S.B n) (S.k n) (S.α n) (S.γ n) (8192 * (1 + r')
      * C) x' r' I' ∧
      ∀ᶠ z in 𝓝 y, I' z = I n z := by
    filter_upwards [h1, S.free x' (2 * r') hE] with n hn hf
    exact hn.propagate (S.two_le n) (S.hα n) hr' hy hy' fun z hz j h1 h2 => (hf z
        (ball_subset_closedBall hz)).2 j h1 h2
  set I' : ℕ → ℂ → ℂ := fun n => if h : ∃ I', BD (S.B n) (S.k n) (S.α n) (S.γ n) (8192 * (1 + r')
      * C) x' r' I' ∧
      ∀ᶠ z in 𝓝 y, I' z = I n z then h.choose else 0
  have h4 : ∀ᶠ n in (S.𝒰 : Filter ℕ), BD (S.B n) (S.k n) (S.α n) (S.γ n) (8192 * (1 + r') * C)
      x' r' (I' n) ∧
      ∀ᶠ z in 𝓝 y, I' n z = I n z := h3.mono fun n hn => by
    simp only [I']; rw [dite_eq_left hn]; exact hn.choose_spec
  obtain ⟨J', hJ', hJ'd, -⟩ := NT.montel isOpen_ball (h4.mono fun n hn =>
    ⟨hn.1.diff, fun z hz => (hn.1.self (hγ n) (hαk n) (S.hα n) hz).1⟩)
  refine ⟨J', hr', (closedBall_subset_closedBall (by linarith)).trans hE, ⟨_, I',
      h4.mono fun n hn => hn.1, hJ'⟩, ?_⟩
  -- the limits agree near `y`
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter isOpen_ball) y ⟨hy, hy'⟩
  have hagree : ∀ z ∈ ball y ρ, J' z = J z := fun z hz => by
    have e : ∀ᶠ n in (S.𝒰 : Filter ℕ), I' n z = I n z := by
      filter_upwards [h1, h4] with n hn hn'
      have a1 : AnalyticOnNhd ℂ (I' n) (ball y ρ) :=
        (hn'.1.diff.mono fun w hw => (hρs hw).2).analyticOnNhd isOpen_ball
      have a2 : AnalyticOnNhd ℂ (I n) (ball y ρ) :=
        (hn.diff.mono fun w hw => (hρs hw).1).analyticOnNhd isOpen_ball
      exact a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_ball y ρ).isPreconnected
          (mem_ball_self hρ) hn'.2 hz
    exact tendsto_nhds_unique (hJ'.tendsto_at (hρs hz).2) ((h2.tendsto_at (hρs hz).1).congr'
        (e.mono fun n hn => hn.symm))
  have hloc : ∀ᶠ w in 𝓝[≠] y, pull J' S.Qs w = 1 * S.Qs w := by
    filter_upwards [h.inv y hy, nhdsWithin_le_nhds (ball_mem_nhds y hρ)] with w hw hwρ
    have : J' =ᶠ[𝓝 w] J := by
      filter_upwards [isOpen_ball.mem_nhds hwρ] with z hz using hagree z hz
    rw [one_mul, ← hw, pull, pull, this.eq_of_nhds, this.deriv_eq]
  intro z hz
  simpa using pull_identity S.mero isOpen_ball (convex_ball x' r').isPreconnected hJ'd 1 hy' hloc
      z hz

/-- **Step 5**: two limits of inverse branches agree where both are defined, since otherwise the
two branches would
carry twice the mass that Lemma 6.3 allows. -/
theorem Good.unique {x₁ x₂ : ℂ} {r₁ r₂ : ℝ} {J₁ J₂ : ℂ → ℂ} (h₁ : S.Good x₁ r₁ J₁)
    (h₂ : S.Good x₂ r₂ J₂) {z : ℂ}
    (hz₁ : z ∈ ball x₁ r₁) (hz₂ : z ∈ ball x₂ r₂) : J₁ z = J₂ z := by
  by_contra hne
  have hd₁ := h₁.diff
  have hd₂ := h₂.diff
  have hD₁ := (hd₁.differentiableAt (isOpen_ball.mem_nhds hz₁))
  have hD₂ := (hd₂.differentiableAt (isOpen_ball.mem_nhds hz₂))
  -- a good centre `v`
  have hgen : ∀ {J : ℂ → ℂ}, DifferentiableAt ℂ J z → deriv J z ≠ 0 → ∀ᶠ v in 𝓝[≠] z, J v ∉ S.E :=
      fun hJ h0 =>
    (tendsto_nhdsWithin_iff.2 ⟨hJ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        hJ.hasDerivAt.eventually_ne h0⟩)
      |>.eventually (S.notMem _)
  have a3 : ∀ᶠ v in 𝓝[≠] z, (J₁ - J₂) v ≠ 0 :=
    nhdsWithin_le_nhds ((hD₁.continuousAt.sub hD₂.continuousAt).eventually_ne (sub_ne_zero.2 hne))
  have a4 : ∀ᶠ v in 𝓝[≠] z, v ∈ ball x₁ r₁ ∩ ball x₂ r₂ :=
    nhdsWithin_le_nhds ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hz₁, hz₂⟩)
  obtain ⟨v, hv1, hv2, hv3, hvb⟩ := ((hgen hD₁ (h₁.deriv_ne hγ hαk hz₁)).and ((hgen hD₂
      (h₂.deriv_ne hγ hαk hz₂)).and
    (a3.and a4))).exists
  have hv3 : J₁ v ≠ J₂ v := sub_ne_zero.1 hv3
  have hEo := S.closed.isOpen_compl
  have hcv : ∀ᶠ w in 𝓝 v, (w ∈ ball x₁ r₁ ∧ w ∈ ball x₂ r₂) ∧ J₁ w ∉ S.E ∧ J₂ w ∉ S.E :=
    Filter.Eventually.and ((isOpen_ball.inter isOpen_ball).mem_nhds hvb)
    (((hd₁.differentiableAt (isOpen_ball.mem_nhds hvb.1)).continuousAt.eventually (hEo.mem_nhds
        hv1)).and
      ((hd₂.differentiableAt (isOpen_ball.mem_nhds hvb.2)).continuousAt.eventually (hEo.mem_nhds
          hv2)))
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1 hcv
  -- radii: `V = closedBall v t`, `V' = ball v (2t)`, `closedBall v (3t) ⊆ ball v ρ`
  set t := ρ / 4
  have ht : 0 < t := by positivity
  have hK : closedBall v (3 * t) ⊆ ball v ρ := closedBall_subset_ball (by simp only [t]; linarith)
  have hV' : ball v (t + t) ⊆ ball v ρ := ball_subset_ball (by simp only [t]; linarith)
  have hVV : closedBall v t ⊆ ball v (t + t) := closedBall_subset_ball (by linarith)
  have hKV : ball v (t + t) ⊆ closedBall v (3 * t) := ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith))
  have s1 : ball v ρ ⊆ ball x₁ r₁ := fun w hw => (hρs w hw).1.1
  have s2 : ball v ρ ⊆ ball x₂ r₂ := fun w hw => (hρs w hw).1.2
  obtain ⟨C₁, I₁, b₁, l₁⟩ := h₁.ex
  obtain ⟨C₂, I₂, b₂, l₂⟩ := h₂.ex
  obtain ⟨ν₁, hν₁⟩ := exists_nat_ge ((1 + 8 * C₁ ^ 3 / t) ^ 2)
  obtain ⟨ν₂, hν₂⟩ := exists_nat_ge ((1 + 8 * C₂ ^ 3 / t) ^ 2)
  have hvK : v ∈ closedBall v (3 * t) := mem_closedBall_self (by positivity)
  have hne' : ∀ᶠ n in (S.𝒰 : Filter ℕ), I₁ n v ≠ I₂ n v :=
    (((l₁.tendsto_at hvb.1).sub (l₂.tendsto_at hvb.2)).eventually_ne (sub_ne_zero.2 hv3)).mono fun
        n => sub_ne_zero.1
  -- a subsequence
  obtain ⟨ψ, hψ, hP⟩ := NT.exists_subseq S.le (P := fun m n =>
    (BD (S.B n) (S.k n) (S.α n) (S.γ n) C₁ x₁ r₁ (I₁ n) ∧ BD (S.B n) (S.k n) (S.α n) (S.γ n)
        C₂ x₂ r₂ (I₂ n)) ∧
    ((∀ w ∈ closedBall x₁ r₁, (∀ i, S.α n * w + S.γ n ≠ (S.D n).b i) ∧
      ∀ j, 1 ≤ j → j ≤ S.p n → S.α n * w + S.γ n ≠ crit (S.c n) j) ∧
      (∀ w ∈ closedBall x₂ r₂, (∀ i, S.α n * w + S.γ n ≠ (S.D n).b i) ∧
      ∀ j, 1 ≤ j → j ≤ S.p n → S.α n * w + S.γ n ≠ crit (S.c n) j)) ∧ I₁ n v ≠ I₂ n v ∧
    (∀ w ∈ closedBall v (3 * t), dist (J₁ w) (I₁ n w) < 1 / ((m : ℝ) + 1)) ∧
    ∀ w ∈ closedBall v (3 * t), dist (J₂ w) (I₂ n w) < 1 / ((m : ℝ) + 1)) fun m =>
      (b₁.and b₂).and (((S.free x₁ r₁ h₁.sub).and (S.free x₂ r₂ h₂.sub)).and (hne'.and
        ((NT.unif_of_compact isOpen_ball l₁ (isCompact_closedBall _ _) (hK.trans s1)
            (by positivity)).and
          (NT.unif_of_compact isOpen_ball l₂ (isCompact_closedBall _ _) (hK.trans s2)
              (by positivity)))))
  have u₁ : TendstoLocallyUniformlyOn (fun m => I₁ (ψ m)) J₁ atTop (ball v (t + t)) :=
    ((NT.tendstoUniformlyOn_of_lt fun m => (hP m).2.2.2.1).mono hKV).tendstoLocallyUniformlyOn
  have u₂ : TendstoLocallyUniformlyOn (fun m => I₂ (ψ m)) J₂ atTop (ball v (t + t)) :=
    ((NT.tendstoUniformlyOn_of_lt fun m => (hP m).2.2.2.2).mono hKV).tendstoLocallyUniformlyOn
  set Qt : ℕ → ℂ → ℂ := fun m x => (S.D (ψ m)).Q (S.α (ψ m) * x + S.γ (ψ m)) * S.α (ψ m)
      ^ 2 / S.N (ψ m)
  have hQt : TendstoLocallyUniformlyOn Qt S.Qs atTop S.Eᶜ := by
    have := S.conv
    rw [Metric.tendstoLocallyUniformlyOn_iff] at this ⊢
    intro ε hε x hx
    obtain ⟨T, hT, h⟩ := this ε hε x hx
    exact ⟨T, hT, hψ.tendsto_atTop.eventually h⟩
  have two : ∀ m, IntegrableOn (fun w => ‖pull (I₁ (ψ m)) (Qt m) w‖ + ‖pull (I₂ (ψ m)) (Qt m) w‖)
      (closedBall v t) ∧
      ∫ w in closedBall v t, (‖pull (I₁ (ψ m)) (Qt m) w‖ + ‖pull (I₂ (ψ m)) (Qt m) w‖) ≤
        (∫ w in closedBall v t, ‖Qt m w‖) + (ν₁ + ν₂ : ℕ) * ∫ w, Quad.theta (S.c (ψ m))
            (S.D (ψ m)).Q w := fun m => by
    obtain ⟨⟨B₁, B₂⟩, ⟨F₁, F₂⟩, hn, -, -⟩ := hP m
    have pole₁ : ∀ w ∈ ball x₁ r₁, ∀ i, S.α (ψ m) * w + S.γ (ψ m) ≠ (S.B (ψ m)).b i :=
        fun w hw i => by
      obtain ⟨i', hi'⟩ := S.sub (ψ m) i
      rw [← hi']; exact (F₁ w (ball_subset_closedBall hw)).1 i'
    have pole₂ : ∀ w ∈ ball x₂ r₂, ∀ i, S.α (ψ m) * w + S.γ (ψ m) ≠ (S.B (ψ m)).b i :=
        fun w hw i => by
      obtain ⟨i', hi'⟩ := S.sub (ψ m) i
      rw [← hi']; exact (F₂ w (ball_subset_closedBall hw)).1 i'
    have hcl : ∀ w ∈ closedBall v t, w ∈ closedBall x₁ r₁ := fun w hw => ball_subset_closedBall
        (s1 (hV' (hVV hw)))
    exact (S.D (ψ m)).two_branches (S.hα _) (S.one_le _) isOpen_ball hVV
      (B₁.diff.mono (hV'.trans s1)) (B₂.diff.mono (hV'.trans s2))
      (fun w hw => B₁.right w (s1 (hV' hw))) (fun w hw => B₂.right w (s2 (hV' hw)))
      (fun w hw => (F₁ w (hcl w hw)).1) (fun w hw => (F₁ w (hcl w hw)).2) ⟨v, mem_closedBall_self
          ht.le, hn⟩
      (B₁.overlap (S.two_le _) (S.hα _) ht ht (hV'.trans s1) pole₁ hν₁)
      (B₂.overlap (S.two_le _) (S.hα _) ht ht (hV'.trans s2) pole₂ hν₂)
  -- the limit
  have hVE : closedBall v t ⊆ S.Eᶜ := fun w hw => h₁.sub (ball_subset_closedBall (s1 (hV' (hVV
      hw))))
  have hQc : ContinuousOn S.Qs (closedBall v t) := S.diffQ.continuousOn.mono hVE
  have hptw : ∀ {I : ℕ → ℂ → ℂ} {J : ℂ → ℂ}, TendstoLocallyUniformlyOn I J atTop (ball v (t + t)) →
      (∀ m, DifferentiableOn ℂ (I m) (ball v (t + t))) → (∀ w ∈ closedBall v t, J w ∉ S.E) →
      ∀ w ∈ closedBall v t, Tendsto (fun m => ‖pull (I m) (Qt m) w‖) atTop (𝓝 ‖pull J S.Qs w‖) := by
    intro I J hI hId hJE w hw
    have t1 : Tendsto (fun n => I n w) atTop (𝓝 (J w)) := hI.tendsto_at (hVV hw)
    have t2 : Tendsto (fun n => deriv (I n) w) atTop (𝓝 (deriv J w)) :=
      (hI.deriv (.of_forall hId) isOpen_ball).tendsto_at (hVV hw)
    have t4 : Tendsto (fun n => Qt n (I n w)) atTop (𝓝 (S.Qs (J w))) := by
      refine hQt.tendsto_comp (S.diffQ.continuousOn _ (hJE w hw)) (hJE w hw) ?_
      exact tendsto_nhdsWithin_iff.2 ⟨t1, t1.eventually (hEo.mem_nhds (hJE w hw))⟩
    exact (t4.mul (t2.pow 2)).norm
  have p₁ := hptw u₁ (fun m => (hP m).1.1.diff.mono (hV'.trans s1)) fun w hw => (hρs w (hV' (hVV
      hw))).2.1
  have p₂ := hptw u₂ (fun m => (hP m).1.2.diff.mono (hV'.trans s2)) fun w hw => (hρs w (hV' (hVV
      hw))).2.2
  set μ := (volume : Measure ℂ).restrict (closedBall v t)
  have hfin : IsFiniteMeasure μ := ⟨by simp only [μ, Measure.restrict_apply_univ]; exact
      measure_closedBall_lt_top⟩
  have hVm : MeasurableSet (closedBall v t) := measurableSet_closedBall
  have hQi : Integrable (fun w => ‖S.Qs w‖) μ := (hQc.norm.integrableOn_compact
      (isCompact_closedBall _ _))
  -- the invariance holds almost everywhere
  have hae : ∀ {x : ℂ} {r : ℝ} {J : ℂ → ℂ}, S.Good x r J → ball v ρ ⊆ ball x r →
      ∀ᵐ w ∂μ, pull J S.Qs w = S.Qs w := by
    intro x r J hG hs
    have hopen : ∀ w ∈ closedBall v t, ∃ O ∈ 𝓝[closedBall v t] w, volume (O ∩ {w | pull J S.Qs w ≠
        S.Qs w}) = 0 := by
      intro w hw
      have h3 := hG.inv w (hs (hV' (hVV hw)))
      rw [eventually_nhdsWithin_iff] at h3
      refine ⟨_, mem_nhdsWithin_of_mem_nhds h3, ?_⟩
      refine measure_mono_null (t := {w}) ?_ (by simp)
      rintro y ⟨h4, h5⟩
      by_contra hy
      exact h5 (h4 hy)
    have h4 : volume ({w | pull J S.Qs w ≠ S.Qs w} ∩ closedBall v t) = 0 := by
      refine measure_null_of_locally_null _ fun w hw => ?_
      obtain ⟨O, hO, h0⟩ := hopen w hw.2
      refine ⟨O ∩ {w | pull J S.Qs w ≠ S.Qs w}, ?_, h0⟩
      rw [inter_comm, nhdsWithin_inter']
      exact inter_mem (mem_inf_of_left hO) (mem_inf_of_right (mem_principal_self _))
    rw [ae_restrict_iff' hVm, ae_iff]
    refine measure_mono_null ?_ h4
    intro w hw
    simp only [mem_ofPred_eq, Classical.not_imp] at hw
    exact ⟨hw.2, hw.1⟩
  have hF := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun m w => ENNReal.ofReal (‖pull (I₁ (ψ m)) (Qt m) w‖ + ‖pull (I₂ (ψ m)) (Qt m) w‖))
    fun m => (two m).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have e1 : ∫⁻ w, liminf (fun m => ENNReal.ofReal (‖pull (I₁ (ψ m)) (Qt m) w‖ + ‖pull (I₂ (ψ m))
      (Qt m) w‖)) atTop ∂μ =
      ENNReal.ofReal (∫ w, 2 * ‖S.Qs w‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hQi.const_mul 2) (.of_forall fun w => by positivity)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae h₁ s1, hae h₂ s2, ae_restrict_mem hVm] with w a1 a2 hw
    have h3 := ((ENNReal.continuous_ofReal.tendsto _).comp ((p₁ w hw).add (p₂ w hw))).liminf_eq
    rw [a1, a2] at h3
    rw [two_mul]; exact h3
  have hQlim : Tendsto (fun m => ∫ w, ‖Qt m w‖ ∂μ) atTop (𝓝 (∫ w, ‖S.Qs w‖ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖S.Qs w‖ + 1)
        (.of_forall fun m => ?_) ?_
      (hQi.add (integrable_const 1)) ?_
    · exact ((((S.D (ψ m)).measurable_Q.comp (by fun_prop)).mul_const _).div_const
        _).norm.aestronglyMeasurable
    · filter_upwards [NT.unif_of_compact hEo hQt (isCompact_closedBall v t) hVE one_pos] with m hm
      filter_upwards [ae_restrict_mem hVm] with w hw
      have h3 := hm w hw
      rw [dist_eq_norm] at h3
      rw [norm_norm]
      have : Qt m w = S.Qs w - (S.Qs w - Qt m w) := by ring
      rw [this]; linarith [norm_sub_le (S.Qs w) (S.Qs w - Qt m w)]
    · filter_upwards [ae_restrict_mem hVm] with w hw using (hQt.tendsto_at (hVE hw)).norm
  have e2 : Tendsto (fun m => ENNReal.ofReal ((∫ w, ‖Qt m w‖ ∂μ) +
      (ν₁ + ν₂ : ℕ) * ∫ w, Quad.theta (S.c (ψ m)) (S.D (ψ m)).Q w)) atTop (𝓝 (ENNReal.ofReal (∫ w,
          ‖S.Qs w‖ ∂μ))) := by
    have := hQlim.add ((S.theta.comp hψ.tendsto_atTop).const_mul ((ν₁ + ν₂ : ℕ) : ℝ))
    rw [mul_zero, add_zero] at this
    exact (ENNReal.continuous_ofReal.tendsto _).comp this
  have h5 : ENNReal.ofReal (∫ w, 2 * ‖S.Qs w‖ ∂μ) ≤ ENNReal.ofReal (∫ w, ‖S.Qs w‖ ∂μ) := by
    rw [← e1, ← e2.liminf_eq]
    refine hF.trans (liminf_le_liminf (.of_forall fun m => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (two m).1 (.of_forall fun w => by positivity)]
    exact ENNReal.ofReal_le_ofReal (two m).2
  have hm0 : 0 ≤ ∫ w, ‖S.Qs w‖ ∂μ := integral_nonneg fun w => norm_nonneg _
  rw [ENNReal.ofReal_le_ofReal_iff hm0, integral_const_mul] at h5
  have hzero : ∫ w, ‖S.Qs w‖ ∂μ = 0 := by linarith
  rw [integral_eq_zero_iff_of_nonneg (fun w => norm_nonneg _) hQi] at hzero
  have hz2 : EqOn S.Qs (fun _ => 0) (ball v t) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball (hQc.mono
        ball_subset_closedBall) continuousOn_const
    refine ae_mono (Measure.restrict_mono ball_subset_closedBall le_rfl) ?_
    filter_upwards [hzero] with w hw
    simpa using hw
  refine order_ne_top S.mero S.closed S.diffQ S.ne0 v ?_
  rw [meromorphicOrderAt_eq_top_iff]
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds v ht)] with w hw using hz2 hw

/-- **Step 4**: the limit branches fit together to one function on the complement of `E`. -/
theorem Good.global {x₀ : ℂ} {r₀ : ℝ} {J₀ : ℂ → ℂ} (h₀ : S.Good x₀ r₀ J₀) :
    ∃ I : ℂ → ℂ, (∀ x r J, S.Good x r J → ∀ z ∈ ball x r, I z = J z) ∧
      ∀ x ∈ S.Eᶜ, ∃ r J, S.Good x r J := by
  have hEo := S.closed.isOpen_compl
  have hcov : ∀ x ∈ S.Eᶜ, ∃ r J, S.Good x r J := by
    set A : Set ℂ := {x | ∃ r J, S.Good x r J}
    have hstep : ∀ x ∈ S.Eᶜ, ∃ ρ > 0, (∃ y ∈ ball x ρ, y ∈ A) → ball x ρ ⊆ A := by
      intro x hx
      obtain ⟨ρ, hρ, hρE⟩ := Metric.isOpen_iff.1 hEo x hx
      refine ⟨ρ / 8, by positivity, ?_⟩
      rintro ⟨y, hy, r, J, hG⟩ w hw
      have hwx : dist w x < ρ / 8 := hw
      have hyx : dist y x < ρ / 8 := hy
      obtain ⟨J', hJ'⟩ := hG.propagate hγ hαk (x' := w) (r' := ρ / 4) (y := y) (by positivity)
        (fun z hz => hρE (by
          have : dist z w ≤ 2 * (ρ / 4) := hz
          rw [mem_ball]; linarith [dist_triangle z w x])) (mem_ball_self hG.pos)
        (by rw [mem_ball]; linarith [dist_triangle_right y w x])
      exact ⟨_, J', hJ'⟩
    have hAo : IsOpen (S.Eᶜ ∩ A) := by
      rw [Metric.isOpen_iff]
      rintro x ⟨hx, hxA⟩
      obtain ⟨ρ, hρ, h⟩ := hstep x hx
      obtain ⟨ρ', hρ', h'⟩ := Metric.isOpen_iff.1 hEo x hx
      refine ⟨min ρ ρ', by positivity, fun w hw => ⟨h' (ball_subset_ball (min_le_right _ _) hw),
        h ⟨x, mem_ball_self hρ, hxA⟩ (ball_subset_ball (min_le_left _ _) hw)⟩⟩
    have hBo : IsOpen (S.Eᶜ ∩ Aᶜ) := by
      rw [Metric.isOpen_iff]
      rintro x ⟨hx, hxA⟩
      obtain ⟨ρ, hρ, h⟩ := hstep x hx
      obtain ⟨ρ', hρ', h'⟩ := Metric.isOpen_iff.1 hEo x hx
      refine ⟨min ρ ρ', by positivity, fun w hw => ⟨h' (ball_subset_ball (min_le_right _ _) hw),
          fun hwA => ?_⟩⟩
      exact hxA (h ⟨w, ball_subset_ball (min_le_left _ _) hw, hwA⟩ (mem_ball_self hρ))
    intro x hx
    by_contra hxA
    obtain ⟨w, -, hw1, hw2⟩ := S.preconnected _ _ hAo hBo (fun y hy => by
      by_cases h : y ∈ A
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩) ⟨x₀, h₀.sub (mem_closedBall_self h₀.pos.le), h₀.sub
          (mem_closedBall_self h₀.pos.le),
        r₀, J₀, h₀⟩ ⟨x, hx, hx, hxA⟩
    exact hw2.2 hw1.2
  choose! R J hG using hcov
  refine ⟨fun z => J z z, fun x r J' hJ' z hz => ?_, fun x hx => ⟨_, _, hG x hx⟩⟩
  have hz' : z ∈ S.Eᶜ := hJ'.sub (ball_subset_closedBall hz)
  exact (hG z hz').unique hγ hαk hJ' (mem_ball_self (hG z hz').pos) hz

end

end Blow

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-- **Step 2 of Proposition 7.2**, also used for `L → ∞`: `J^* Q_* = Q_*` near `0`, for a limit
`J` of inverse branches
with `J(0) = 0` and `|J'(0)| = 1`. By Lemma 6.5 `J^* Q_* = k Q_*` with `k ∈ [0, 1]`, and comparing
leading terms
at `0` gives `|k| = 1`. -/
theorem invariance_at_zero {c : ℕ → ℂ} {ι : ℕ → Type} [∀ n, Fintype (ι n)] (D : ∀ n, Levin (c n)
    (ι n))
    (hϑ : Tendsto (fun n => ∫ z, theta (c n) (D n).Q z) atTop (𝓝 0))
    {α γ : ℕ → ℂ} (hα : ∀ n, α n ≠ 0) {N : ℕ → ℝ} (hN : ∀ n, 1 ≤ N n) {E : Set ℂ} (hE : IsClosed E)
    (hEd : IsDiscrete E) {Qs : ℂ → ℂ} (hm : ∀ x, MeromorphicAt Qs x) (hQd : DifferentiableOn ℂ Qs
        Eᶜ)
    (hQ0 : ∃ x ∉ E, Qs x ≠ 0)
    (hQ : TendstoLocallyUniformlyOn (fun n x => (D n).Q (α n * x + γ n) * α n ^ 2 / N n)
        Qs atTop Eᶜ)
    {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {m : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ) {It : ℕ → ℂ → ℂ}
        {J : ℂ → ℂ}
    (hJ : TendstoLocallyUniformlyOn It J F (ball 0 ρ))
    (hIt : ∀ᶠ n in F, DifferentiableOn ℂ (It n) (ball 0 ρ) ∧
      ∀ x ∈ ball (0 : ℂ) ρ, (f (c n))^[m n] (α n * It n x + γ n) = α n * x + γ n)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hJ0 : J 0 = 0) (hJ' : HasDerivAt J ζ 0)
    (hloc : ∀ v t, 0 < t → closedBall v t ⊆ ball 0 ρ → closedBall v t ⊆ Eᶜ → (0 : ℂ)
        ∉ closedBall v t → ∃ ν : ℕ, ∀ᶠ n in F,
      (∀ x ∈ closedBall v t, (∀ i, α n * x + γ n ≠ (D n).b i) ∧
        ∀ j, 1 ≤ j → j ≤ m n → α n * x + γ n ≠ crit (c n) j) ∧
      Overlap (c n) (m n) (fun _ : Unit => fun z => α n * It n ((z - γ n) / α n) + γ n)
        (closedBall (α n * v + γ n) (‖α n‖ * t)) ν) :
    ∀ᶠ w in 𝓝[≠] 0, pull J Qs w = Qs w := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hJd : DifferentiableOn ℂ J (ball 0 ρ) := hJ.differentiableOn (hIt.mono fun n hn => hn.1)
      isOpen_ball
  have hJne : ∀ᶠ v in 𝓝[≠] (0 : ℂ), J v ≠ 0 := by
    have := hJ'.eventually_ne hζ0 (c := J 0); rwa [hJ0] at this
  have hJt : Tendsto J (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hJne⟩
    have := hJ'.continuousAt.tendsto; rw [hJ0] at this; exact this.mono_left nhdsWithin_le_nhds
  -- a disk near `0`
  have a4 : ∀ᶠ v in 𝓝[≠] (0 : ℂ), v ∈ ball (0 : ℂ) ρ := nhdsWithin_le_nhds (isOpen_ball.mem_nhds
      h00)
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := ((hJt.eventually (NT.ev_notMem hE hEd 0)).and ((NT.ev_notMem
      hE hEd 0).and
    (a4.and self_mem_nhdsWithin))).exists
  have hv4 : v ≠ 0 := hv4
  have hEo := hE.isOpen_compl
  have hcv : ∀ᶠ w in 𝓝 v, w ∈ ball (0 : ℂ) ρ ∧ J w ∉ E ∧ w ∉ E ∧ w ≠ 0 :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hv3)
      (((hJd.differentiableAt (isOpen_ball.mem_nhds hv3)).continuousAt.eventually (hEo.mem_nhds
          hv1)).and
        (Filter.Eventually.and (hEo.mem_nhds hv2) (eventually_ne_nhds hv4)))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 hcv
  set t := δ / 4
  have ht : 0 < t := by positivity
  have hK : closedBall v (3 * t) ⊆ ball v δ := closedBall_subset_ball (by simp only [t]; linarith)
  have hVV : closedBall v t ⊆ ball v (2 * t) := closedBall_subset_ball (by linarith)
  have hKV : ball v (2 * t) ⊆ closedBall v (3 * t) := ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith))
  have hVδ : closedBall v t ⊆ ball v δ := hVV.trans (hKV.trans hK)
  obtain ⟨ν, hν⟩ := hloc v t ht (fun w hw => (hδs w (hVδ hw)).1) (fun w hw => (hδs w (hVδ
      hw)).2.2.1)
    fun h => (hδs 0 (hVδ h)).2.2.2 rfl
  obtain ⟨ψ, hψ, hP⟩ := NT.exists_subseq hF (P := fun k n =>
    (DifferentiableOn ℂ (It n) (ball 0 ρ) ∧
      ∀ x ∈ ball (0 : ℂ) ρ, (f (c n))^[m n] (α n * It n x + γ n) = α n * x + γ n) ∧
    ((∀ x ∈ closedBall v t, (∀ i, α n * x + γ n ≠ (D n).b i) ∧
        ∀ j, 1 ≤ j → j ≤ m n → α n * x + γ n ≠ crit (c n) j) ∧
      Overlap (c n) (m n) (fun _ : Unit => fun z => α n * It n ((z - γ n) / α n) + γ n)
        (closedBall (α n * v + γ n) (‖α n‖ * t)) ν) ∧
    ∀ w ∈ closedBall v (3 * t), dist (J w) (It n w) < 1 / ((k : ℝ) + 1)) fun k =>
      hIt.and (hν.and (NT.unif_of_compact isOpen_ball hJ (isCompact_closedBall _ _)
        (fun w hw => (hδs w (hK hw)).1) (by positivity)))
  have hmem : ∀ n, ∀ w ∈ closedBall (α n * v + γ n) (‖α n‖ * t), ∃ z ∈ closedBall v t,
      α n * z + γ n = w :=
    fun n w hw => by rw [← image_affine (hα n)] at hw; exact hw
  have hV'ρ : ball v (2 * t) ⊆ ball 0 ρ := fun w hw => (hδs w (hK (hKV hw))).1
  obtain ⟨k, hk, hkQ⟩ := lemma_6_5 (fun n => D (ψ n)) (hϑ.comp hψ.tendsto_atTop) (α :=
      fun n => α (ψ n))
    (γ := fun n => γ (ψ n)) (fun n => hα _) (N := fun n => N (ψ n)) (fun n => hN _) hE hEd hQd hQ0
    (by
      rw [Metric.tendstoLocallyUniformlyOn_iff] at hQ ⊢
      intro ε hε x hx
      obtain ⟨T, hT, h⟩ := hQ ε hε x hx
      exact ⟨T, hT, hψ.tendsto_atTop.eventually h⟩)
    ht (disjoint_left.2 fun w hw => (hδs w (hVδ hw)).2.2.1) isOpen_ball hVV (m := fun n => m (ψ n))
    (It := fun n => It (ψ n)) (fun n => (hP n).1.1.mono hV'ρ) (fun n x hx => (hP n).1.2 x (hV'ρ hx))
    (fun n i hi => by obtain ⟨z, hz, e⟩ := hmem _ _ hi; exact ((hP n).2.1.1 z hz).1 i e)
    (fun n => noCritVal_of_crit fun j h1 h2 hj => by
      obtain ⟨z, hz, e⟩ := hmem _ _ hj; exact ((hP n).2.1.1 z hz).2 j h1 h2 e)
    (fun n => (hP n).2.1.2) (J := J)
    ((NT.tendstoUniformlyOn_of_lt fun m => (hP m).2.2).mono hKV).tendstoLocallyUniformlyOn
    (disjoint_left.2 (by rintro _ ⟨w, hw, rfl⟩; exact (hδs w (hVδ hw)).2.1))
  have hnear := pull_identity hm isOpen_ball (convex_ball 0 ρ).isPreconnected hJd (k : ℂ) hv3 (by
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds v ht)] with w hw using hkQ w hw) 0 h00
  -- leading terms
  obtain ⟨g, hg, hg0, hgQ⟩ := (meromorphicOrderAt_ne_top_iff (hm 0)).1 (order_ne_top hm hE hQd hQ0
      0)
  set n := (meromorphicOrderAt Qs 0).untop₀
  have hs : Tendsto (fun z => J z / z) (𝓝[≠] 0) (𝓝 ζ) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hJ').congr fun z => ?_
    rw [slope_def_field, hJ0]; simp
  have hdJ : Tendsto (deriv J) (𝓝[≠] 0) (𝓝 ζ) := by
    have := (hJd.analyticAt (isOpen_ball.mem_nhds h00)).deriv.continuousAt.tendsto
    rw [hJ'.deriv] at this; exact this.mono_left nhdsWithin_le_nhds
  have hgt : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have l1 : Tendsto (fun w => (J w / w) ^ n * g (J w) * deriv J w ^ 2) (𝓝[≠] 0) (𝓝 (ζ ^ n * g 0 *
      ζ ^ 2)) :=
    ((hs.zpow₀ n (Or.inl hζ0)).mul (hgt.comp hJt)).mul (hdJ.pow 2)
  have l2 : Tendsto (fun w => (k : ℂ) * g w) (𝓝[≠] 0) (𝓝 (k * g 0)) := hgt.const_mul _
  have e : ∀ᶠ w in 𝓝[≠] (0 : ℂ), (J w / w) ^ n * g (J w) * deriv J w ^ 2 = k * g w := by
    filter_upwards [hnear, hgQ, hJt.eventually hgQ, self_mem_nhdsWithin] with w h1 h2 h3 h4
    have h4 : w ≠ 0 := h4
    rw [pull, h2, h3, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul] at h1
    have h5 : w ^ n ≠ 0 := zpow_ne_zero n h4
    rw [div_zpow]
    field_simp
    linear_combination h1
  have h1 := tendsto_nhds_unique (l1.congr' e) l2
  have h2 : ‖(k : ℂ)‖ = 1 := by
    have h3 := congrArg norm h1
    rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_pow, hζ, one_zpow, one_pow, one_mul,
        mul_one] at h3
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hg0) (h3.symm.trans (one_mul _).symm)
  rw [Complex.norm_real, Real.norm_of_nonneg hk.1] at h2
  filter_upwards [hnear] with w hw
  rw [hw, h2, ofReal_one, one_mul]

lemma BD.mono {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {k : ZMod p} {α γ : ℂ} {C : ℝ} {x x' : ℂ}
    {r r' : ℝ}
    {I : ℂ → ℂ} (h : BD B k α γ C x r I) (hs : ball x' r' ⊆ ball x r) : BD B k α γ C x' r' I :=
  ⟨h.diff.mono hs, fun z hz => h.right z (hs hz), fun z hz => h.size z (hs hz), fun z hz =>
      h.lower z (hs hz),
    fun z hz => h.upper z (hs hz)⟩

/-- The derivative of an inverse branch of a rescaled function. -/
lemma deriv_inverse {F I : ℂ → ℂ} {α γ μ d x : ℂ} (hα : α ≠ 0) (h1 : HasDerivAt I d x)
    (h2 : HasDerivAt F μ (α * I x + γ)) (h : ∀ᶠ z in 𝓝 x, F (α * I z + γ) = α * z + γ) : d =
        μ⁻¹ := by
  have h3 : HasDerivAt (fun z => F (α * I z + γ)) (μ * (α * d)) x :=
    HasDerivAt.comp (h₂ := F) (h := fun z => α * I z + γ) x h2 ((h1.const_mul α).add_const γ)
  have h4 : HasDerivAt (fun z => α * z + γ) (α * 1) x := ((hasDerivAt_id' x).const_mul
      α).add_const γ
  have h5 := h3.unique (h4.congr_of_eventuallyEq h)
  have h6 : μ * d = 1 := mul_left_cancel₀ hα (by linear_combination h5)
  exact eq_inv_of_mul_eq_one_right h6

/-- **Steps 2 to 5 of Proposition 7.2**: the situation `Blow` is impossible when the return fixes
`0` and `1` (in the
units `Ψ(z) = b_k + (b_{k'} - b_k) z`), its inverse branch at `0` has the bounds of Proposition
5.1, and
`μ_n → ξ`, `|ξ| = 1`, `ξ ≠ 1`. -/
theorem Blow.absurd (S : Blow) (hγ : ∀ n, S.γ n = (S.B n).b (S.k n)) (hαk : ∀ n, ‖S.α n‖ =
    (S.B n).sp (S.k n))
    (hk' : ∀ n, ∃ k', S.α n + S.γ n = (S.B n).b k') {ξ : ℂ} (hξ1 : ‖ξ‖ = 1) (hξ : ξ ≠ 1)
    (hμ : Tendsto (fun n => (S.B n).mult) atTop (𝓝 ξ)) {ρ C : ℝ} (hρ : 0 < ρ) {It : ℕ → ℂ → ℂ}
    (hIt : ∀ᶠ n in (S.𝒰 : Filter ℕ), BD (S.B n) (S.k n) (S.α n) (S.γ n) C 0 ρ (It n) ∧ It n 0 = 0)
        : False := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.1 (by rw [hξ1]; exact one_ne_zero)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  obtain ⟨J, hJ, hJd, -⟩ := NT.montel isOpen_ball (hIt.mono fun n hn =>
    ⟨hn.1.diff, fun z hz => (hn.1.self (hγ n) (hαk n) (S.hα n) hz).1⟩)
  have hJ0 : J 0 = 0 := tendsto_nhds_unique (hJ.tendsto_at h00)
    (tendsto_const_nhds.congr' (hIt.mono fun n hn => hn.2.symm))
  have hdI : ∀ᶠ n in (S.𝒰 : Filter ℕ), deriv (It n) 0 = ((S.B n).mult)⁻¹ := by
    filter_upwards [hIt] with n hn
    have h1 := (hn.1.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have h2 : HasDerivAt (f (S.c n))^[S.p n] (S.B n).mult (S.α n * It n 0 + S.γ n) := by
      rw [hn.2, mul_zero, zero_add, hγ]; exact (S.B n).hasDerivAt_return _
    exact deriv_inverse (S.hα n) h1 h2 (by
      filter_upwards [isOpen_ball.mem_nhds h00] with z hz using hn.1.right z hz)
  have hJ' : HasDerivAt J ξ⁻¹ 0 := by
    have h1 := (hJ.deriv (hIt.mono fun n hn => hn.1.diff) isOpen_ball).tendsto_at h00
    have h2 := tendsto_nhds_unique (h1.congr' hdI) ((hμ.mono_left S.le).inv₀ hξ0)
    rw [← h2]
    exact (hJd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  -- Step 2
  have hinv := invariance_at_zero S.D S.theta S.hα S.one_le S.closed S.disc S.mero S.diffQ S.ne0
      S.conv S.le
    (m := S.p) hρ hJ (hIt.mono fun n hn => ⟨hn.1.diff, hn.1.right⟩) (ζ := ξ⁻¹) (by rw [norm_inv,
        hξ1, inv_one]) hJ0 hJ'
    (by
      intro v t ht hvρ hvE _
      have hO : IsOpen (ball (0 : ℂ) ρ ∩ S.Eᶜ) := isOpen_ball.inter S.closed.isOpen_compl
      obtain ⟨τ, hτ, hτs⟩ := (isCompact_closedBall v t).exists_cthickening_subset_open hO
          (subset_inter hvρ hvE)
      rw [cthickening_closedBall hτ.le ht.le] at hτs
      obtain ⟨ν, hν⟩ := exists_nat_ge ((1 + 8 * C ^ 3 / τ) ^ 2)
      refine ⟨ν, ?_⟩
      have hb : ball v (t + τ) ⊆ closedBall v (t + τ) := ball_subset_closedBall
      have hs : closedBall v (t + τ) ⊆ ball 0 ρ ∩ S.Eᶜ := by rwa [add_comm] at hτs
      filter_upwards [hIt, S.free v (t + τ) (hs.trans inter_subset_right)] with n hn hf
      refine ⟨fun x hx => hf x (closedBall_subset_closedBall (by linarith) hx), ?_⟩
      exact (hn.1.mono (hb.trans (hs.trans inter_subset_left))).overlap (S.two_le n) (S.hα n)
          ht hτ subset_rfl
        (fun z hz i => by obtain ⟨i', hi'⟩ := S.sub n i; rw [← hi']; exact (hf z (hb hz)).1 i') hν)
  -- good disks near `0`
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (hinv.and
      (S.notMem 0)))
  set δ' := min δ ρ
  have hδ' : 0 < δ' := by positivity
  have hgood : ∀ y : ℂ, y ≠ 0 → ‖y‖ < δ' / 2 → S.Good y (‖y‖ / 2) J := by
    intro y hy hyδ
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hsub : ∀ z ∈ closedBall y (‖y‖ / 2), z ∈ ball (0 : ℂ) δ' ∧ z ≠ 0 := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      constructor
      · rw [mem_ball_zero_iff]
        have : z = (z - y) + y := by ring
        rw [this]; linarith [norm_add_le (z - y) y]
      · rintro rfl; rw [zero_sub, norm_neg] at hz; linarith
    have h1 : ball y (‖y‖ / 2) ⊆ ball 0 ρ := fun z hz =>
      ball_subset_ball (min_le_right _ _) (hsub z (ball_subset_closedBall hz)).1
    refine ⟨by positivity, fun z hz => ?_, ⟨C, It, hIt.mono fun n hn => hn.1.mono h1, hJ.mono h1⟩,
        fun z hz => ?_⟩
    · obtain ⟨h2, h3⟩ := hsub z hz
      exact (hδs z (ball_subset_ball (min_le_left _ _) h2) h3).2
    · refine nhdsWithin_le_nhds ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      obtain ⟨h2, h3⟩ := hsub w (ball_subset_closedBall hw)
      exact (hδs w (ball_subset_ball (min_le_left _ _) h2) h3).1
  obtain ⟨I, hI, hcov⟩ := (hgood (δ' / 4 : ℝ) (by exact_mod_cast (by positivity : δ' / 4 ≠ 0)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)).global hγ hαk
  set T : ℕ → ℂ → ℂ := fun n w => ((f (S.c n))^[S.p n] (S.α n * w + S.γ n) - S.γ n) / S.α n
  have hT : ∀ z ∉ S.E, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in (S.𝒰 : Filter ℕ),
      ∀ w ∈ ball (I z) η, ‖T n w - z‖ < ε := by
    intro z hz ε hε
    obtain ⟨r, Jz, hG⟩ := hcov z hz
    have hzz := mem_ball_self (x := z) hG.pos
    obtain ⟨C', I', b, l⟩ := hG.ex
    obtain ⟨η, hη, h⟩ := NT.hurwitz isOpen_ball (b.mono fun n hn => hn.diff) l hzz (hG.deriv_ne hγ
        hαk hzz) (half_pos hε)
    refine ⟨η, hη, ?_⟩
    filter_upwards [h, b] with n hn hb w hw
    rw [hI z r Jz hG z hzz] at hw
    obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hn hw
    have h1 : T n (I' n y) = y := by
      simp only [T]; rw [hb.right y hy2]; have := S.hα n; field_simp; ring
    rw [h1, ← dist_eq_norm]
    exact (mem_closedBall.1 hy1).trans_lt (by linarith)
  have hIdiff : DifferentiableOn ℂ I S.Eᶜ := fun z hz => by
    obtain ⟨r, Jz, hG⟩ := hcov z hz
    refine (((hG.diff).differentiableAt (ball_mem_nhds z hG.pos)).congr_of_eventuallyEq
        ?_).differentiableWithinAt
    filter_upwards [ball_mem_nhds z hG.pos] with w hw using hI z r Jz hG w hw
  have hinj : InjOn I S.Eᶜ := by
    intro z₁ hz₁ z₂ hz₂ he
    by_contra hne
    have hd : 0 < dist z₁ z₂ := dist_pos.2 hne
    obtain ⟨η₁, hη₁, h1⟩ := hT z₁ hz₁ _ (half_pos hd)
    obtain ⟨η₂, hη₂, h2⟩ := hT z₂ hz₂ _ (half_pos hd)
    obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
    have h3 := h1 (I z₁) (mem_ball_self hη₁)
    have h4 := h2 (I z₁) (he ▸ mem_ball_self hη₂)
    rw [← dist_eq_norm] at h3 h4
    linarith [dist_triangle_left z₁ z₂ (T n (I z₁))]
  refine NT.no_univalent_inverse (F := S.𝒰) S.notMem S.closed S.countable hIdiff hinj hξ0 hξ (J :=
      J) ?_ hJ0 hJ'
    (T := T) (fun n => ?_) (.of_forall fun n => ?_) hT
  · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (half_pos hδ')),
      self_mem_nhdsWithin] with z hz hz0
    have hz0 : z ≠ 0 := hz0
    have hG := hgood z hz0 (by simpa using hz)
    exact hI _ _ _ hG z (mem_ball_self hG.pos)
  · exact (((differentiable_iterate _ _).comp (by fun_prop)).sub_const _).div_const _
  · obtain ⟨k', hk'⟩ := hk' n
    simp only [T, mul_one]
    rw [hk', (S.B n).iterate_period, ← hk']
    have := S.hα n; field_simp; ring

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-- Transport of coefficients along an injective indexing. -/
lemma exists_coeff {ι : Type} {u : ι → ℂ} (hu : Injective u) (i₀ : ι) :
    ∃ cf : (ι → ℂ) → ℂ → ℂ, (∀ g i, cf g (u i) = g i) ∧ (∀ g e, (∀ i, u i ≠ e) → cf g e = 0) ∧
      ∀ g (M : ℝ), (∀ i, ‖g i‖ ≤ M) → ∀ e, ‖cf g e‖ ≤ M := by
  classical
  refine ⟨fun g e => if H : ∃ i, u i = e then g H.choose else 0, fun g i => ?_, fun g e he => ?_,
      fun g M hM e => ?_⟩
  · have H : ∃ i', u i' = u i := ⟨i, rfl⟩
    beta_reduce
    rw [dite_eq_left H]
    exact congrArg g (hu H.choose_spec)
  · beta_reduce
    rw [dite_eq_right]
    rintro ⟨i, hi⟩; exact he i hi
  · beta_reduce
    split_ifs with H
    · exact hM _
    · rw [norm_zero]; exact (norm_nonneg _).trans (hM i₀)
/-- **Step 1 of Proposition 7.2**: Lemma 6.4 for a sequence of Levin differentials in the
coordinates
`α_n x + γ_n`, `γ_n` a pole. The finite sets `Z_n` (critical values) are added to the poles with
coefficients `0`. -/
theorem Levin.limit {c : ℕ → ℂ} {ι : ℕ → Type} [∀ n, Fintype (ι n)] (D : ∀ n, Levin (c n) (ι n))
    {α γ : ℕ → ℂ}
    (hα : ∀ n, α n ≠ 0) {h C : ℝ} (hh : 0 < h) (i₀ : ∀ n, ι n) (hi₀ : ∀ n, (D n).b (i₀ n) = γ n)
    (hβ₀ : ∀ n, (D n).β (i₀ n) = 1) (hβ : ∀ n i, ‖(D n).β i‖ ≤ 1)
    (ha : ∀ n i, ‖(D n).β i * (D n).a i‖ * ‖α n‖ ≤ C)
    (hsep : ∀ n i j, i ≠ j → h * ‖α n‖ ≤ ‖(D n).b i - (D n).b j‖) (Z : ℕ → Finset ℂ)
    (hZ1 : ∀ n, ∀ z ∈ Z n, ∀ i, h * ‖α n‖ ≤ ‖(D n).b i - z‖)
    (hZ2 : ∀ n, ∀ z ∈ Z n, ∀ z' ∈ Z n, z ≠ z' → h * ‖α n‖ ≤ ‖z - z'‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ N : ℕ → ℝ, (∀ n, 1 ≤ N n) ∧ ∃ E : Set ℂ, IsClosed E ∧ IsDiscrete
        E ∧
      (∀ e ∈ E, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∃ i, ‖((D (φ n)).b i - γ (φ n)) / α (φ n)
          - e‖ < ε) ∨
        ∃ z ∈ Z (φ n), ‖(z - γ (φ n)) / α (φ n) - e‖ < ε) ∧
      (∀ x r, closedBall x r ⊆ Eᶜ → ∀ᶠ n in atTop, ∀ z ∈ closedBall x r,
        (∀ i, α (φ n) * z + γ (φ n) ≠ (D (φ n)).b i) ∧ ∀ w ∈ Z (φ n), α (φ n) * z + γ (φ n) ≠ w) ∧
      ∃ Qs : ℂ → ℂ, (∀ x, MeromorphicAt Qs x) ∧ DifferentiableOn ℂ Qs Eᶜ ∧ (∃ x ∉ E, Qs x ≠ 0) ∧
      TendstoLocallyUniformlyOn (fun n x => (D (φ n)).Q (α (φ n) * x + γ (φ n)) * α (φ n)
          ^ 2 / N n) Qs atTop Eᶜ ∧
      (meromorphicOrderAt Qs 0 = (-2 : ℤ) ∨ ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ x, Qs x = A + B * x) :=
          by
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℂ → ℂ, ∀ n z, S n z = (z - γ n) / α n := ⟨_, fun _ _ => rfl⟩
  have hαn : ∀ n, 0 < ‖α n‖ := fun n => norm_pos_iff.2 (hα n)
  have hSd : ∀ n u v, ‖S n u - S n v‖ = ‖u - v‖ / ‖α n‖ := fun n u v => by
    rw [← norm_div]; congr 1; simp only [hS]; ring
  have hSi : ∀ n, Injective (S n) := fun n u v e => by
    have := hSd n u v
    rw [e, sub_self, norm_zero, eq_comm, div_eq_zero_iff] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 (this.resolve_right (hαn n).ne'))
  obtain ⟨EF, hEF0⟩ : ∃ EF : ℕ → Finset ℂ, ∀ n, EF n = (Finset.univ.image fun i => S n ((D n).b
      i)) ∪ (Z n).image (S n) :=
    ⟨_, fun _ => rfl⟩
  have hEF : ∀ n e, e ∈ EF n ↔ (∃ i, S n ((D n).b i) = e) ∨ ∃ z ∈ Z n, S n z = e := fun n e => by
    simp only [hEF0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  have hbi : ∀ n, Injective fun i => S n ((D n).b i) := fun n => (hSi n).comp (D n).b_inj
  -- the coefficients as functions of the pole
  choose cf hcf hcfz hcf0 using fun n => exists_coeff (hbi n) (i₀ n)
  have hz0 : ∀ n, S n ((D n).b (i₀ n)) = 0 := fun n => by simp only [hS]; rw [hi₀, sub_self,
      zero_div]
  have hne : ∀ n, ∀ z ∈ Z n, ∀ i, S n ((D n).b i) ≠ S n z := fun n z hz i e => by
    have h1 := hZ1 n z hz i
    rw [hSi n e, sub_self, norm_zero] at h1
    have := mul_pos hh (hαn n); linarith
  obtain ⟨φ, hφ, N, hN, E, hEc, hEd, hconv, Qs, hm, hd, h0, hl, hdi⟩ := lemma_6_4 (h₀ := h) (C :=
      C) hh (E := EF)
    (w := fun n => cf n (D n).β) (a := fun n => cf n fun i => (D n).β i * (α n * (D n).a i))
    (fun n => (hEF n 0).2 (Or.inl ⟨i₀ n, hz0 n⟩))
    (fun n e he e' he' hee => by
      rw [hEF] at he he'
      rcases he with ⟨i, rfl⟩ | ⟨z, hz, rfl⟩ <;> rcases he' with ⟨j, rfl⟩ | ⟨z', hz', rfl⟩ <;>
        rw [hSd, le_div_iff₀ (hαn n)]
      · exact hsep n i j fun e => hee (by rw [e])
      · exact hZ1 n z' hz' i
      · rw [norm_sub_rev]; exact hZ1 n z hz j
      · exact hZ2 n z hz z' hz' fun e => hee (by rw [e]))
    (fun n => by have := hcf n (D n).β (i₀ n); rw [hz0 n] at this; rw [this]; exact hβ₀ n)
    (fun n e _ => hcf0 n _ _ (hβ n) e)
    (fun n e _ => hcf0 n _ _ (fun i => by
      have := ha n i
      calc ‖(D n).β i * (α n * (D n).a i)‖ = ‖(D n).β i * (D n).a i‖ * ‖α n‖ := by
            simp only [norm_mul]; ring
        _ ≤ C := this) e)
  refine ⟨φ, hφ, N, hN, E, hEc, hEd, fun e he ε hε => ?_, fun x r hxr => ?_, Qs, hm, hd, h0, ?_, ?_⟩
  · simp only [← hS]
    filter_upwards [hconv ‖e‖ ε hε] with n hn
    obtain ⟨e', he', hlt⟩ := hn.2 e he le_rfl
    rw [norm_sub_rev] at hlt
    rcases (hEF _ _).1 he' with ⟨i, rfl⟩ | ⟨z, hz, rfl⟩
    · exact Or.inl ⟨i, hlt⟩
    · exact Or.inr ⟨z, hz, hlt⟩
  · obtain ⟨ε, hε, hd⟩ := (isCompact_closedBall x r).exists_thickening_subset_open
      hEc.isOpen_compl hxr
    filter_upwards [hconv (‖x‖ + r) ε hε] with n hn z hz
    have key : ∀ w, S (φ n) w ∈ EF (φ n) → α (φ n) * z + γ (φ n) ≠ w := by
      rintro w hw rfl
      have e : S (φ n) (α (φ n) * z + γ (φ n)) = z :=
        by simp only [hS]; have := hα (φ n); field_simp; ring
      rw [e] at hw
      obtain ⟨e', he', hlt⟩ := hn.1 z hw (by
        rw [mem_closedBall, dist_eq_norm] at hz
        calc ‖z‖ = ‖x + (z - x)‖ := by ring_nf
          _ ≤ _ := (norm_add_le _ _).trans (by linarith))
      exact hd (mem_thickening_iff.2 ⟨z, hz, by rwa [dist_eq_norm, norm_sub_rev]⟩) he'
    exact ⟨fun i => key _ ((hEF _ _).2 (Or.inl ⟨i, rfl⟩)), fun w hw => key _ ((hEF _ _).2 (Or.inr
        ⟨w, hw, rfl⟩))⟩
  · refine hl.congr fun n x _ => ?_
    simp only []
    congr 1
    rw [Levin.rescale_eq _ (hα _)]
    simp only [← hS]
    rw [hEF0, Finset.sum_union, Finset.sum_image fun i _ j _ e => hbi _ e, Finset.sum_eq_zero (s
        := (Z (φ n)).image _),
      add_zero]
    · exact Finset.sum_congr rfl fun i _ => by rw [hcf, hcf]
    · intro e he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      have H : ¬ ∃ i, S (φ n) ((D (φ n)).b i) = S (φ n) z := fun ⟨i, hi⟩ => hne _ z hz i hi
      rw [hcfz _ _ _ fun i hi => H ⟨i, hi⟩, hcfz _ _ _ fun i hi => H ⟨i, hi⟩]; simp
    · rw [Finset.disjoint_left]
      rintro e he he'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 he'
      exact hne _ z hz i hz'.symm
  · exact hdi.imp (fun h => h.2) fun h => h.2

/-- (6.1) with Cauchy's estimate: the simple coefficient at `b_i` is `O(1/s)` if the return maps
`D(b_i, ρ s)` into
`D(b_i, M s)`. -/
lemma Cycle.a_bound {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {δ ρ s M : ℝ} (hδ : 0 < δ)
    (hρ : 0 < ρ) (hs : 0 < s)
    (h1 : 1 / 2 ≤ ‖B.mult‖) (h2 : δ ≤ ‖B.mult - 1‖) (i : ZMod p)
    (hF : ∀ z ∈ ball (B.b i) (ρ * s), ‖(f c)^[p] z - B.b i‖ ≤ M * s) :
    ‖B.a i‖ * s ≤ 16 * M / (ρ ^ 2 * δ) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF _ (mem_ball_self (by
      positivity)))) hs
  have h3 := NT.second_deriv_le (b' := B.b i) (by positivity : 0 < ρ * s) (differentiable_iterate
      c p).differentiableOn hF
  rw [Cycle.a, (B.hasDerivAt_return i).deriv, norm_div, norm_div, norm_sub_rev 1]
  have h4 : 0 < ‖B.mult‖ := by linarith
  have h5 : 0 < ‖B.mult - 1‖ := by linarith
  calc ‖deriv (deriv (f c)^[p]) (B.b i)‖ / ‖B.mult‖ / ‖B.mult - 1‖ * s
      ≤ (8 * (M * s) / (ρ * s) ^ 2) / (1 / 2) / δ * s := by gcongr
    _ = _ := by field_simp; ring

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-- The conclusion of Proposition 5.1 for one cycle. -/
def P51 {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (ρ C : ℝ) : Prop := ∀ (i : ZMod p) (l : ℕ),
    1 ≤ l → l ≤ p →
    (InjOn (f c)^[l] (ball (B.b i) (ρ * B.sp i)) ∧
      MapsTo (f c)^[l] (ball (B.b i) (ρ * B.sp i)) (ball (B.b (i + l)) (B.sp (i + l) / 3)) ∧
      ∀ z ∈ ball (B.b i) (ρ * B.sp i), C⁻¹ ≤ B.sp i / B.sp (i + l) * ‖deriv (f c)^[l] z‖ ∧
        B.sp i / B.sp (i + l) * ‖deriv (f c)^[l] z‖ ≤ C) ∧
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (B.b (i + l)) (ρ * B.sp (i + l))) ∧
      (∀ z ∈ ball (B.b (i + l)) (ρ * B.sp (i + l)), (f c)^[l] (G z) = z) ∧ G (B.b (i + l)) = B.b i ∧
      InjOn G (ball (B.b (i + l)) (ρ * B.sp (i + l))) ∧
      MapsTo G (ball (B.b (i + l)) (ρ * B.sp (i + l))) (ball (B.b i) (B.sp i / 3)) ∧
      ∀ z ∈ ball (B.b (i + l)) (ρ * B.sp (i + l)), C⁻¹ ≤ B.sp (i + l) / B.sp i * ‖deriv G z‖ ∧
        B.sp (i + l) / B.sp i * ‖deriv G z‖ ≤ C

/-- The branch of the inverse of the rescaled return that fixes `0`, with the bounds of
Proposition 5.1. -/
lemma initial_branch {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (hp : 2 ≤ p) {ρ C h : ℝ}
    (hρ : 0 < ρ) (hC : 1 ≤ C)
    (hh : 0 < h) (h51 : P51 B ρ C) (k : ZMod p) (h44 : ∀ j, 1 ≤ j → j ≤ p → h * B.sp k ≤ ‖crit c j
        - B.b k‖)
    {α : ℂ} (hα : ‖α‖ = B.sp k) :
    ∃ I, BD B k α (B.b k) C 0 (min ρ (min h 1)) I ∧ I 0 = 0 := by
  set ρ' := min ρ (min h 1)
  have hρ' : 0 < ρ' := by positivity
  have hs := B.sp_pos hp
  have hα0 : α ≠ 0 := norm_pos_iff.1 (by rw [hα]; exact hs k)
  have hP := NeZero.one_le (n := p)
  have hρρ : ρ' ≤ ρ := min_le_left _ _
  have hΨ : ∀ z ∈ ball (0 : ℂ) ρ', α * z + B.b k ∈ ball (B.b k) (ρ' * B.sp k) := fun z hz => by
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, hα, mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hz) (hs k)
  have hΨρ : ∀ z ∈ ball (0 : ℂ) ρ', α * z + B.b k ∈ ball (B.b k) (ρ * B.sp k) := fun z hz =>
    ball_subset_ball (mul_le_mul_of_nonneg_right hρρ (hs k).le) (hΨ z hz)
  have hVρ : ball (B.b k) (ρ' * B.sp k) ⊆ ball (B.b k) (ρ * B.sp k) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right hρρ (hs k).le)
  -- the partial branches of Proposition 5.1
  have hG : ∀ j, 1 ≤ j → j ≤ p → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (B.b k) (ρ * B.sp k)) ∧
      (∀ z ∈ ball (B.b k) (ρ * B.sp k), (f c)^[j] (G z) = z) ∧ G (B.b k) = B.b (k - j) ∧
      MapsTo G (ball (B.b k) (ρ * B.sp k)) (ball (B.b (k - j)) (B.sp (k - j) / 3)) ∧
      ∀ z ∈ ball (B.b k) (ρ * B.sp k), C⁻¹ ≤ B.sp k / B.sp (k - j) * ‖deriv G z‖ ∧
        B.sp k / B.sp (k - j) * ‖deriv G z‖ ≤ C := fun j h1 h2 => by
    obtain ⟨-, G, g1, g2, g3, -, g5, g6⟩ := h51 (k - j) j h1 h2
    rw [sub_add_cancel] at g1 g2 g3 g5 g6
    exact ⟨G, g1, g2, g3, g5, g6⟩
  obtain ⟨G, g1, g2, g3, g5, g6⟩ := hG p hP le_rfl
  have hkp : k - ((p : ℕ) : ZMod p) = k := by simp
  rw [hkp] at g3 g5 g6
  set I : ℂ → ℂ := fun z => (G (α * z + B.b k) - B.b k) / α
  have hIG : ∀ z, α * I z + B.b k = G (α * z + B.b k) := fun z => by simp only [I]; field_simp; ring
  have hnc : ∀ m ≤ p, NoCritVal c m (ball (B.b k) (ρ' * B.sp k)) := fun m hm => noCritVal_of_crit
      fun j h1 h2 hj => by
    rw [mem_ball_iff_norm] at hj
    have h3 := h44 j h1 (h2.trans hm)
    have h4 : ρ' * B.sp k ≤ h * B.sp k :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (hs k).le
    linarith
  have hb0 : B.b k ∈ ball (B.b k) (ρ' * B.sp k) := mem_ball_self (by have := hs k; positivity)
  -- identification of the partial branches
  have hid : ∀ j, 1 ≤ j → j ≤ p → ∀ Gj : ℂ → ℂ, DifferentiableOn ℂ Gj (ball (B.b k) (ρ * B.sp k)) →
      (∀ z ∈ ball (B.b k) (ρ * B.sp k), (f c)^[j] (Gj z) = z) → Gj (B.b k) = B.b (k - j) →
      ∀ z ∈ ball (B.b k) (ρ' * B.sp k), (f c)^[p - j] (G z) = Gj z := fun j h1 h2 Gj d r e z hz =>
          by
    have b1 : Branch c j (ball (B.b k) (ρ' * B.sp k)) fun z => (f c)^[p - j] (G z) :=
      ⟨((continuous_iterate c _).comp_continuousOn (g1.continuousOn.mono hVρ)), fun z hz => by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h2, g2 z (hVρ hz)]⟩
    have b2 : Branch c j (ball (B.b k) (ρ' * B.sp k)) Gj := ⟨d.continuousOn.mono hVρ,
        fun z hz => r z (hVρ hz)⟩
    refine b1.eqOn b2 (hnc j h2) (convex_ball _ _).isPreconnected hb0 ?_ hz
    simp only [g3, e]
    rw [B.iterate_b, Nat.cast_sub h2]; congr 1; simp [sub_eq_add_neg]
  have hdα : ∀ (g : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ g (α * z + B.b k) →
      deriv (fun y => g (α * y + B.b k)) z = α * deriv g (α * z + B.b k) := fun g z hg => by
    have h1 : HasDerivAt (fun y => α * y + B.b k) (α * 1) z := ((hasDerivAt_id' z).const_mul
        α).add_const _
    have h2 : HasDerivAt (fun y => g (α * y + B.b k)) (deriv g (α * z + B.b k) * (α * 1)) z :=
      HasDerivAt.comp (h₂ := g) (h := fun y => α * y + B.b k) z hg.hasDerivAt h1
    rw [h2.deriv]; ring
  have hC0 : 0 < C := by linarith
  -- the bounds
  have hbd : ∀ z ∈ ball (0 : ℂ) ρ', ∀ j ≤ p, ‖(f c)^[p - j] (α * I z + B.b k) - B.b (k - j)‖ ≤ C *
      B.sp (k - j) ∧
      B.sp (k - j) ≤ C * ‖deriv (fun y => (f c)^[p - j] (α * I y + B.b k)) z‖ ∧
      ‖deriv (fun y => (f c)^[p - j] (α * I y + B.b k)) z‖ ≤ C * B.sp (k - j) := by
    intro z hz j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have e : ∀ y ∈ ball (0 : ℂ) ρ', (f c)^[p - 0] (α * I y + B.b k) = α * y + B.b k :=
        fun y hy => by
        rw [Nat.sub_zero, hIG, g2 _ (hΨρ y hy)]
      have e' : deriv (fun y => (f c)^[p - 0] (α * I y + B.b k)) z = α := by
        have h1 : HasDerivAt (fun y => α * y + B.b k) (α * 1) z := ((hasDerivAt_id' z).const_mul
            α).add_const _
        rw [(h1.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds hz] with y hy using e y hy)).deriv, mul_one]
      rw [e z hz, e', hα, Nat.cast_zero, sub_zero, add_sub_cancel_right, norm_mul, hα]
      have h1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le.trans ((min_le_right _ _).trans
          (min_le_right _ _))
      have h2 := hs k
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · obtain ⟨Gj, k1, k2, k3, k5, k6⟩ := hG j hj1 hj
      have hidj := hid j hj1 hj Gj k1 k2 k3
      have e : ∀ y ∈ ball (0 : ℂ) ρ', (f c)^[p - j] (α * I y + B.b k) = Gj (α * y + B.b k) :=
          fun y hy => by
        rw [hIG, hidj _ (hΨ y hy)]
      have e' : deriv (fun y => (f c)^[p - j] (α * I y + B.b k)) z = α * deriv Gj (α * z + B.b k)
          := by
        rw [← hdα Gj z (k1.differentiableAt (isOpen_ball.mem_nhds (hΨρ z hz)))]
        exact Filter.EventuallyEq.deriv_eq (by
          filter_upwards [isOpen_ball.mem_nhds hz] with y hy using e y hy)
      have h1 := mem_ball_iff_norm.1 (k5 (hΨρ z hz))
      obtain ⟨h2, h3⟩ := k6 _ (hΨρ z hz)
      have h4 := hs (k - j)
      rw [e z hz, e', norm_mul, hα]
      rw [div_mul_eq_mul_div, div_le_iff₀ h4] at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ h4, inv_mul_le_iff₀ hC0] at h2
      exact ⟨by nlinarith, h2, h3⟩
  refine ⟨I, ⟨?_, fun z hz => ?_, fun z hz j hj => (hbd z hz j hj).1, fun z hz j hj => (hbd z hz j
      hj).2.1,
    fun z hz j hj => (hbd z hz j hj).2.2⟩, ?_⟩
  · exact ((g1.comp (by fun_prop) hΨρ).sub_const _).div_const _
  · rw [hIG, g2 _ (hΨρ z hz)]
  · simp only [I, mul_zero, zero_add]; rw [g3, sub_self, zero_div]

/-- The simple coefficients `a_i` of `Q_B` are `O(1/s_i)`. -/
lemma Cycle.a_bound' {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (hp : 2 ≤ p) {δ ρ C : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ)
    (h51 : P51 B ρ C) (h1 : 1 / 2 ≤ ‖B.mult‖) (h2 : δ ≤ ‖B.mult - 1‖) (i : ZMod p) :
    ‖B.a i‖ * B.sp i ≤ 16 / 3 / (ρ ^ 2 * δ) := by
  have h3 := B.a_bound (M := 1 / 3) hδ hρ (B.sp_pos hp i) h1 h2 i fun z hz => by
    have := (h51 i p NeZero.one_le le_rfl).1.2.1 hz
    rw [CharP.cast_eq_zero, add_zero, mem_ball_iff_norm] at this
    linarith
  exact h3.trans_eq (by ring)

/-- **Proposition 7.2** of [Jas26d], abstract form. `D_n` is a Levin differential containing
`Q_{B_n}` with weight `1`
(`e n` embeds the points of `B_n` into the poles); the other poles satisfy (d). `(H_ε)` with `ε`
fixed small and
`|μ_n| → 1`. The two forms of the paper (`W = ∅`, and `W` a cycle) are `prop_7_2_single` and
`prop_7_2`. -/
theorem prop_7_2_core {δ K h₀ C₀ ε h ρ C : ℝ} (hδ : 0 < δ) (hh₀ : 0 < h₀) (hh : 0 < h)
    (hρ : 0 < ρ) (hC : 1 ≤ C) (hε : ε ≤ 1 / 2)
    (c : ℕ → ℂ) (p : ℕ → ℕ) [∀ n, NeZero (p n)] (B : ∀ n, Cycle (c n) (p n)) (hH : ∀ n,
        (B n).H ε δ K)
    (h44b : ∀ n j, 1 ≤ j → j ≤ p n → ∀ i, h * (B n).sp i ≤ ‖crit (c n) j - (B n).b i‖)
    (h44d : ∀ n j, 1 ≤ j → j ≤ p n → ∀ l < j, h * max ((B n).sig l) ((B n).sig j) ≤ ‖crit (c n)
        l - crit (c n) j‖)
    (h51 : ∀ n, P51 (B n) ρ C)
    {ξ : ℂ} (hξ1 : ‖ξ‖ = 1) (hξ : ξ ≠ 1) (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 ξ))
    (ι : ℕ → Type) [∀ n, Fintype (ι n)] (D : ∀ n, Levin (c n) (ι n)) (e : ∀ n, ZMod (p n) → ι n)
    (he : ∀ n i, (D n).b (e n i) = (B n).b i) (hea : ∀ n i, (D n).a (e n i) = (B n).a i)
    (heβ : ∀ n i, (D n).β (e n i) = 1) (hβ : ∀ n i, ‖(D n).β i‖ ≤ 1)
    (hϑ : Tendsto (fun n => ∫ z, theta (c n) (D n).Q z) atTop (𝓝 0))
    (hsep : ∀ n i, i ∉ range (e n) → (∀ j, j ≠ i → h₀ * (B n).spMin ≤ ‖(D n).b i - (D n).b j‖) ∧
      (∀ j, 1 ≤ j → j ≤ p n → h₀ * (B n).spMin ≤ ‖(D n).b i - crit (c n) j‖) ∧
      ‖(D n).β i * (D n).a i‖ * (B n).spMin ≤ C₀) : False := by
  classical
  have hp := fun n => (hH n).two_le
  choose k hk using fun n => (B n).exists_spMin
  choose k' hkk' hk' using fun n => (B n).exists_sp (hp n) (k n)
  set α : ℕ → ℂ := fun n => (B n).b (k' n) - (B n).b (k n)
  set γ : ℕ → ℂ := fun n => (B n).b (k n)
  have hαk : ∀ n, ‖α n‖ = (B n).sp (k n) := fun n => by rw [hk' n, norm_sub_rev]
  have hαm : ∀ n, ‖α n‖ = (B n).spMin := fun n => by rw [hαk, hk]
  have hm0 : ∀ n, 0 < (B n).spMin := fun n => (B n).spMin_pos (hp n)
  have hα : ∀ n, α n ≠ 0 := fun n => norm_pos_iff.1 (by rw [hαm]; exact hm0 n)
  have hμ2 : ∀ n, 1 / 2 ≤ ‖(B n).mult‖ := fun n => by
    have := (hH n).near; rw [abs_lt] at this; linarith
  set h' := min (min h₀ 1) (min h (h * h))
  have hh' : 0 < h' := by positivity
  have q1 : h' ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : h' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : h' ≤ h := (min_le_right _ _).trans (min_le_left _ _)
  have q4 : h' ≤ h * h := (min_le_right _ _).trans (min_le_right _ _)
  have hsig : ∀ n j, 1 ≤ j → j ≤ p n → h * (B n).spMin ≤ (B n).sig j := fun n j h1 h2 => by
    obtain ⟨i, hi⟩ := (B n).exists_sig j
    rw [hi]; exact (mul_le_mul_of_nonneg_left ((B n).spMin_le i) hh.le).trans (h44b n j h1 h2 i)
  have hzz : ∀ n l j, 1 ≤ j → j ≤ p n → l < j → h' * (B n).spMin ≤ ‖crit (c n) l - crit (c n) j‖ :=
    fun n l j h1 h2 h3 => by
      refine le_trans ?_ (h44d n j h1 h2 l h3)
      calc h' * (B n).spMin ≤ h * h * (B n).spMin := mul_le_mul_of_nonneg_right q4 (hm0 n).le
        _ = h * (h * (B n).spMin) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hsig n j h1 h2).trans (le_max_right _ _)) hh.le
  obtain ⟨φ, hφ, N, hN, E, hEc, hEd, -, hfree, Qs, hm, hd, h0, hl, -⟩ := Levin.limit D hα (h := h')
    (C := max C₀ (16 / 3 / (ρ ^ 2 * δ))) hh' (fun n => e n (k n)) (fun n => he n _)
        (fun n => heβ n _) hβ
    (fun n i => by
      rw [hαm]
      by_cases hi : i ∈ range (e n)
      · obtain ⟨j, rfl⟩ := hi
        rw [heβ, hea, one_mul]
        exact (mul_le_mul_of_nonneg_left ((B n).spMin_le j) (norm_nonneg _)).trans
          (((B n).a_bound' (hp n) hδ hρ (h51 n) (hμ2 n) (hH n).away j).trans (le_max_right _ _))
      · exact (hsep n i hi).2.2.trans (le_max_left _ _))
    (fun n i j hij => by
      rw [hαm]
      by_cases hi : i ∈ range (e n)
      · by_cases hj : j ∈ range (e n)
        · obtain ⟨i, rfl⟩ := hi
          obtain ⟨j, rfl⟩ := hj
          rw [he, he]
          have h1 := (B n).sp_le (i := i) (j := j) fun h => hij (by rw [h])
          have h2 := (B n).spMin_le i
          nlinarith [hm0 n]
        · rw [norm_sub_rev]
          exact (mul_le_mul_of_nonneg_right q1 (hm0 n).le).trans ((hsep n j hj).1 i hij)
      · exact (mul_le_mul_of_nonneg_right q1 (hm0 n).le).trans ((hsep n i hi).1 j hij.symm))
    (fun n => (Finset.Icc 1 (p n)).image (crit (c n)))
    (fun n z hz i => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
      rw [hαm]
      by_cases hi : i ∈ range (e n)
      · obtain ⟨i, rfl⟩ := hi
        rw [he, norm_sub_rev]
        refine le_trans ?_ (h44b n j h1 h2 i)
        exact (mul_le_mul_of_nonneg_right q3 (hm0 n).le).trans (mul_le_mul_of_nonneg_left ((B
            n).spMin_le i) hh.le)
      · exact (mul_le_mul_of_nonneg_right q1 (hm0 n).le).trans ((hsep n i hi).2.1 j h1 h2))
    (fun n z hz z' hz' hne => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hz'
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
      obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hl
      rw [hαm]
      rcases lt_trichotomy j l with hjl | rfl | hjl
      · exact hzz n j l h3 h4 hjl
      · exact absurd rfl hne
      · rw [norm_sub_rev]; exact hzz n l j h1 h2 hjl)
  -- the branch at `0`
  choose I hI hI0 using fun n => initial_branch (B n) (hp n) hρ hC hh (h51 n) (k n)
      (fun j h1 h2 => h44b n j h1 h2 _)
    (hαk n)
  let S : Blow :=
    { 𝒰 := hyperfilter ℕ
      le := Nat.hyperfilter_le_atTop
      c := fun n => c (φ n)
      p := fun n => p (φ n)
      B := fun n => B (φ n)
      two_le := fun n => hp (φ n)
      k := fun n => k (φ n)
      α := fun n => α (φ n)
      γ := fun n => γ (φ n)
      hα := fun n => hα (φ n)
      ι := fun n => ι (φ n)
      D := fun n => D (φ n)
      sub := fun n i => ⟨e (φ n) i, he _ _⟩
      theta := hϑ.comp hφ.tendsto_atTop
      E := E
      closed := hEc
      disc := hEd
      free := fun x r hxr => Filter.Eventually.mono (Nat.hyperfilter_le_atTop (hfree x r hxr))
          fun n hn z hz =>
        ⟨(hn z hz).1, fun j h1 h2 => (hn z hz).2 _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2
            ⟨h1, h2⟩))⟩
      N := N
      one_le := hN
      Qs := Qs
      mero := hm
      diffQ := hd
      ne0 := h0
      conv := hl }
  exact S.absurd (fun n => rfl) (fun n => hαk (φ n)) (fun n => ⟨k' (φ n), sub_add_cancel _ _⟩)
      hξ1 hξ
    (hμ.comp hφ.tendsto_atTop) (ρ := min ρ (min h 1)) (C := C) (by positivity) (It :=
        fun n => I (φ n))
    (.of_forall fun n => ⟨hI (φ n), hI0 (φ n)⟩)

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real Polynomial

namespace MLC.Quad

lemma Cycle.H.mono {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {ε ε' δ δ' K K' : ℝ} (h : B.H ε δ K)
    (h1 : ε ≤ ε')
    (h2 : δ' ≤ δ) (h3 : K ≤ K') : B.H ε' δ' K' :=
  ⟨h.two_le, h.near.trans_le h1, h2.trans h.away, h.ratio_le.trans h3⟩

lemma norm_limit_one {μ : ℕ → ℂ} {ξ : ℂ} (hμ : Tendsto μ atTop (𝓝 ξ)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, |‖μ n‖ - 1| < ε n) : ‖ξ‖ = 1 := by
  have h1 : Tendsto (fun n => ‖μ n‖ - 1) atTop (𝓝 0) := squeeze_zero_norm (fun n => (h n).le) hε
  have h2 := tendsto_nhds_unique (hμ.norm.sub_const 1) h1
  linarith

lemma ne_one_of_limit {μ : ℕ → ℂ} {ξ : ℂ} (hμ : Tendsto μ atTop (𝓝 ξ)) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, δ ≤ ‖μ n - 1‖) :
    ξ ≠ 1 := by
  have h1 : δ ≤ ‖ξ - 1‖ := ge_of_tendsto (hμ.sub_const 1).norm (.of_forall h)
  rintro rfl; rw [sub_self, norm_zero] at h1; linarith

/-- **Proposition 7.2** of [Jas26d] for a cycle `W_n`, `d = 2`, from Propositions 4.4 and 5.1. The
periods of
`W_n` and `B_n` may differ, as in the paper. (c) is the relation of Lemma 6.1(c) with `β_B = 1`. -/
theorem prop_7_2 (h44 : Prop44) (h51 : Prop51) {δ K h₀ C₀ : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K)
    (hh₀ : 0 < h₀)
    (c : ℕ → ℂ) (p q : ℕ → ℕ) [∀ n, NeZero (p n)] [∀ n, NeZero (q n)] (B : ∀ n, Cycle (c n) (p n))
    (W : ∀ n, Cycle (c n) (q n)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hH : ∀ n, (B n).H (ε n)
        δ K)
    {ξ : ℂ} (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 ξ)) (hBW : ∀ n, range (B n).b ≠ range (W
        n).b)
    (hW0 : ∀ n, (W n).mult ≠ 0) (hW1 : ∀ n, (W n).mult ≠ 1) {β : ℕ → ℂ} (hβ : ∀ n, ‖β n‖ ≤ 1)
    (hinv : ∀ n, (B n).dmult / (B n).mult + β n * ((W n).dmult / (W n).mult) = 0)
    (hϑ : Tendsto (fun n => ∫ z, theta (c n) (fun z => (B n).Q z + β n * (W n).Q z) z) atTop (𝓝 0))
    (d1 : ∀ n i j, i ≠ j → h₀ * (B n).spMin ≤ ‖(W n).b i - (W n).b j‖)
    (d2 : ∀ n i j, h₀ * (B n).spMin ≤ ‖(W n).b i - (B n).b j‖)
    (d3 : ∀ n i j, 1 ≤ j → j ≤ p n → h₀ * (B n).spMin ≤ ‖(W n).b i - crit (c n) j‖)
    (d4 : ∀ n i, ‖β n * (W n).a i‖ * (B n).spMin ≤ C₀) : False := by
  obtain ⟨ε₀, h, C₁, hε₀, hε₀', hh, -, h44⟩ := h44 δ K hδ hK
  obtain ⟨ρ, C, hρ, hC, h51⟩ := h51 K hK
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hε.eventually_lt_const hε₀)
  have hH' : ∀ n, (B (n + n₀)).H ε₀ δ K := fun n => (hH _).mono (hn₀ _ (by omega)).le le_rfl le_rfl
  have hB0 : ∀ n, (B (n + n₀)).mult ≠ 0 := fun n => (B _).mult_ne_zero_of_near (by linarith)
      (hH' n).near
  have hB1 : ∀ n, (B (n + n₀)).mult ≠ 1 := fun n => (B _).mult_ne_one_of_away hδ (hH' n).away
  have hi : ∀ n, 1 * ((B (n + n₀)).dmult / (B (n + n₀)).mult) +
      β (n + n₀) * ((W (n + n₀)).dmult / (W (n + n₀)).mult) = 0 :=
          fun n => by rw [one_mul]; exact hinv _
  have hdj := fun n => (B (n + n₀)).disjoint_of_ne (W (n + n₀)) (hBW _)
  refine prop_7_2_core (K := K) (ε := ε₀) (h := h) (ρ := ρ) (C := C) (C₀ := C₀) hδ hh₀ hh hρ hC hε₀'
    (fun n => c (n + n₀)) (fun n => p (n + n₀)) (fun n => B (n + n₀)) hH'
    (fun n j h1 h2 => (h44 _ _ _ (hH' n) j h1 h2).2.1) (fun n j h1 h2 => (h44 _ _ _ (hH' n)
        j h1 h2).2.2.2)
    (fun n => h51 δ ε₀ hδ hε₀ hε₀' _ _ _ (hH' n)) (norm_limit_one hμ hε fun n => (hH n).near)
    (ne_one_of_limit hμ hδ fun n => (hH n).away) ((tendsto_add_atTop_iff_nat n₀).2 hμ)
    (fun n => ZMod (p (n + n₀)) ⊕ ZMod (q (n + n₀)))
    (fun n => (B (n + n₀)).levin₂ (W (n + n₀)) (hB0 n) (hB1 n) (hW0 _) (hW1 _) (hdj n)
        1 (β (n + n₀)) (hi n))
    (fun n => Sum.inl) (fun n i => rfl) (fun n i => rfl) (fun n i => rfl) ?_ ?_ ?_
  · rintro n (i | i)
    · exact norm_one.le
    · exact hβ _
  · refine ((tendsto_add_atTop_iff_nat n₀).2 hϑ).congr fun n => ?_
    rw [Cycle.levin₂_Q]; simp only [one_mul]
  · rintro n (i | i) hin
    · exact absurd ⟨i, rfl⟩ hin
    · refine ⟨?_, fun j h1 h2 => d3 _ i j h1 h2, d4 _ i⟩
      rintro (j | j) hj
      · exact d2 _ i j
      · exact d1 _ i j fun h => hj (by rw [h])

/-- **Proposition 7.2** of [Jas26d] for `W_n = ∅`. -/
theorem prop_7_2_single (h44 : Prop44) (h51 : Prop51) {δ K : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K)
    (c : ℕ → ℂ) (p : ℕ → ℕ) [∀ n, NeZero (p n)] (B : ∀ n, Cycle (c n) (p n))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hH : ∀ n, (B n).H (ε n) δ K)
    {ξ : ℂ} (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 ξ)) (hinv : ∀ n, (B n).dmult = 0)
    (hϑ : Tendsto (fun n => ∫ z, theta (c n) (B n).Q z) atTop (𝓝 0)) : False := by
  obtain ⟨ε₀, h, C₁, hε₀, hε₀', hh, -, h44⟩ := h44 δ K hδ hK
  obtain ⟨ρ, C, hρ, hC, h51⟩ := h51 K hK
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hε.eventually_lt_const hε₀)
  have hH' : ∀ n, (B (n + n₀)).H ε₀ δ K := fun n => (hH _).mono (hn₀ _ (by omega)).le le_rfl le_rfl
  have hB0 : ∀ n, (B (n + n₀)).mult ≠ 0 := fun n => (B _).mult_ne_zero_of_near (by linarith)
      (hH' n).near
  have hB1 : ∀ n, (B (n + n₀)).mult ≠ 1 := fun n => (B _).mult_ne_one_of_away hδ (hH' n).away
  have hi : ∀ n, 1 * ((B (n + n₀)).dmult / (B (n + n₀)).mult) = 0 := fun n => by rw [hinv]; simp
  refine prop_7_2_core (K := K) (ε := ε₀) (h := h) (ρ := ρ) (C := C) (C₀ := 0) hδ one_pos hh hρ hC
      hε₀'
    (fun n => c (n + n₀)) (fun n => p (n + n₀)) (fun n => B (n + n₀)) hH'
    (fun n j h1 h2 => (h44 _ _ _ (hH' n) j h1 h2).2.1) (fun n j h1 h2 => (h44 _ _ _ (hH' n)
        j h1 h2).2.2.2)
    (fun n => h51 δ ε₀ hδ hε₀ hε₀' _ _ _ (hH' n)) (norm_limit_one hμ hε fun n => (hH n).near)
    (ne_one_of_limit hμ hδ fun n => (hH n).away) ((tendsto_add_atTop_iff_nat n₀).2 hμ)
    (fun n => ZMod (p (n + n₀))) (fun n => (B (n + n₀)).levin (hB0 n) (hB1 n) 1 (hi n))
    (fun n => id) (fun n i => rfl) (fun n i => rfl) (fun n i => rfl) (fun n i => norm_one.le) ?_
    fun n i hin => absurd ⟨i, rfl⟩ hin
  refine ((tendsto_add_atTop_iff_nat n₀).2 hϑ).congr fun n => ?_
  rw [Cycle.levin_Q]; simp only [one_mul]

/-! ## Proposition 7.1, the case `L → ∞` -/

/-- Entire functions bounded on every disk along an ultrafilter have a locally uniform limit. -/
lemma montel_entire {𝒰 : Ultrafilter ℕ} {h : ℕ → ℂ → ℂ} (hd : ∀ n, Differentiable ℂ (h n))
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ ball (0 : ℂ) T, ‖h n w‖ ≤ M) :
    ∃ g, TendstoLocallyUniformlyOn h g 𝒰 univ ∧ Differentiable ℂ g := by
  have H : ∀ T : ℕ, ∃ g, TendstoLocallyUniformlyOn h g 𝒰 (ball 0 T) := fun T => by
    obtain ⟨M, hM⟩ := hb T
    obtain ⟨g, hg, -⟩ := NT.montel isOpen_ball (hM.mono fun n hn => ⟨(hd n).differentiableOn, hn⟩)
    exact ⟨g, hg⟩
  choose g hg using H
  have hN : ∀ z : ℂ, ∃ T : ℕ, z ∈ ball (0 : ℂ) T := fun z => by
    obtain ⟨T, hT⟩ := exists_nat_gt ‖z‖
    exact ⟨T, mem_ball_zero_iff.2 hT⟩
  choose T hT using hN
  have key : TendstoLocallyUniformlyOn h (fun z => g (T z) z) 𝒰 univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z _
    obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 (hg (T z)) ε hε z (hT z)
    rw [(isOpen_ball.nhdsWithin_eq (hT z))] at ht
    refine ⟨t ∩ ball 0 (T z), ?_, ?_⟩
    · rw [nhdsWithin_univ]; exact inter_mem ht (isOpen_ball.mem_nhds (hT z))
    · filter_upwards [h1] with n hn y hy
      have : g (T y) y = g (T z) y := tendsto_nhds_unique ((hg (T y)).tendsto_at (hT y))
          ((hg (T z)).tendsto_at hy.2)
      rw [this]; exact hn y hy.1
  exact ⟨_, key, differentiableOn_univ.1 (key.differentiableOn (.of_forall fun n => (hd
      n).differentiableOn) isOpen_univ)⟩

/-- Branches whose partial images lie in disjoint sets have overlap one. -/
lemma overlap_of_disjoint {c : ℂ} {m : ℕ} {I : ℂ → ℂ} {V : Set ℂ} (A : ℕ → Set ℂ)
    (hA : ∀ j < m, (f c)^[m - j] '' (I '' V) ⊆ A j) (hd : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (A i)
        (A j)) :
    Overlap c m (fun _ : Unit => I) V 1 := by
  classical
  intro z
  have h1 : ∀ j ∈ Finset.range m, {U ∈ nodes c m (fun _ : Unit => I) V j | z ∈ U}.ncard ≤ if z ∈ A
      j then 1 else 0 := by
    intro j hj
    have hs : {U ∈ nodes c m (fun _ : Unit => I) V j | z ∈ U} ⊆ {(f c)^[m - j] '' (I '' V)} := by
      rintro U ⟨⟨_, rfl⟩, -⟩; rfl
    split_ifs with h
    · exact (ncard_le_ncard hs (finite_singleton _)).trans (ncard_singleton _).le
    · have : {U ∈ nodes c m (fun _ : Unit => I) V j | z ∈ U} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro U ⟨⟨_, rfl⟩, hz⟩
        exact h (hA j (Finset.mem_range.1 hj) hz)
      rw [this, ncard_empty]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.card_filter]
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  by_contra hne
  exact disjoint_left.1 (hd i (Finset.mem_range.1 hi1) j (Finset.mem_range.1 hj1) hne) hi2 hj2

/-- The end of the proof of Proposition 7.1: `f^* Q_* = Q_*` is impossible for a quadratic
polynomial `f` fixing `0`
with multiplier `ξ ≠ 0`, if `Q_*` is a nonzero polynomial of degree at most one or has a double
pole at `0` and
no other pole. -/
lemma no_invariant {g Q : ℂ → ℂ} {P : ℂ[X]} (hP : P.natDegree = 2) (hgP : ∀ z, g z = P.eval z)
    (hg0 : g 0 = 0)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hg' : deriv g 0 = ξ) (_hm : ∀ x, MeromorphicAt Q x) (hQd :
        DifferentiableOn ℂ Q {0}ᶜ)
    (hinv : ∀ z, ∀ᶠ w in 𝓝[≠] z, pull g Q w = Q w)
    (hQ : meromorphicOrderAt Q 0 = (-2 : ℤ) ∨ ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ x, Q x = A + B * x)
        : False := by
  set a := P.coeff 2
  set b := P.coeff 1
  have ha : a ≠ 0 := by
    have : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun h => by
        rw [h] at hP; simp at hP
    rwa [Polynomial.leadingCoeff, hP] at this
  have hform : ∀ z, g z = a * z ^ 2 + b * z := fun z => by
    have h0 : P.coeff 0 = 0 := by
      have := hgP 0; rw [hg0, ← Polynomial.coeff_zero_eq_eval_zero] at this; exact this.symm
    rw [hgP, Polynomial.eval_eq_sum_range, hP]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0]; ring
  have hgd : ∀ z, HasDerivAt g (2 * a * z + b) z := fun z => by
    have h1 : HasDerivAt (fun z => a * z ^ 2 + b * z) (a * (2 * z) + b * 1) z := by
      have := ((hasDerivAt_pow 2 z).const_mul a).add ((hasDerivAt_id' z).const_mul b)
      convert! this using 1; simp
    rw [funext hform]; convert! h1 using 1; ring
  have hb : b = ξ := by rw [← hg', (hgd 0).deriv]; ring
  have hb0 : b ≠ 0 := hb ▸ hξ
  have hinv' : ∀ z, ∀ᶠ w in 𝓝[≠] z, Q (g w) * (2 * a * w + b) ^ 2 = Q w := fun z =>
    (hinv z).mono fun w hw => by rw [pull, (hgd w).deriv] at hw; exact hw
  have hgc : ∀ z, ContinuousAt g z := fun z => (hgd z).continuousAt
  rcases hQ with hQ | ⟨A, B, hAB, hQ⟩
  · -- a double pole
    set x₁ := -b / a
    have hx₁ : x₁ ≠ 0 := div_ne_zero (neg_ne_zero.2 hb0) ha
    have hgx : g x₁ = 0 := by rw [hform]; simp only [x₁]; field_simp; ring
    have hdx : 2 * a * x₁ + b = -b := by simp only [x₁]; field_simp; ring
    have t1 : Tendsto g (𝓝[≠] x₁) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hgc x₁).tendsto; rw [hgx] at this; exact this.mono_left nhdsWithin_le_nhds
      · have := (hgd x₁).eventually_ne (by rw [hdx]; exact neg_ne_zero.2 hb0) (c := g x₁)
        rwa [hgx] at this
    have t2 := (tendsto_cobounded_of_meromorphicOrderAt_neg (f := Q) (x := 0)
        (by rw [hQ]; exact_mod_cast (by norm_num : (-2 : ℤ) < 0))).comp t1
    have hc : ContinuousAt (fun w : ℂ => 2 * a * w + b) x₁ := by fun_prop
    have t3 : Tendsto (fun w => ((2 * a * w + b) ^ 2)⁻¹) (𝓝[≠] x₁) (𝓝 (((-b) ^ 2)⁻¹)) := by
      have h1 := hc.tendsto
      rw [hdx] at h1
      exact ((h1.pow 2).inv₀ (pow_ne_zero 2 (neg_ne_zero.2 hb0))).mono_left nhdsWithin_le_nhds
    have t4 : Tendsto Q (𝓝[≠] x₁) (𝓝 (Q x₁)) :=
      (hQd.differentiableAt (isOpen_compl_singleton.mem_nhds hx₁)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    have e1 : ∀ᶠ w in 𝓝[≠] x₁, Q w * ((2 * a * w + b) ^ 2)⁻¹ = Q (g w) := by
      filter_upwards [hinv' x₁, nhdsWithin_le_nhds (hc.eventually_ne
        (by rw [hdx]; exact neg_ne_zero.2 hb0))] with w hw h0
      rw [← hw]; field_simp
    have t5 := (t4.mul t3).congr' e1
    exact t5.not_tendsto (disjoint_nhds_cobounded _) t2
  · -- a polynomial
    have hall : ∀ w, (A + B * g w) * (2 * a * w + b) ^ 2 = A + B * w := fun z => by
      have h1 : ∀ᶠ w in 𝓝[≠] z, (A + B * g w) * (2 * a * w + b) ^ 2 = A + B * w :=
        (hinv' z).mono fun w hw => by rwa [hQ, hQ] at hw
      have c1 : ContinuousAt (fun w => (A + B * g w) * (2 * a * w + b) ^ 2) z := by
        have := hgc z; fun_prop
      have c2 : ContinuousAt (fun w => A + B * w) z := by fun_prop
      exact tendsto_nhds_unique ((c1.tendsto.mono_left nhdsWithin_le_nhds).congr' h1)
        (c2.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [hform] at hall
    set x₀ := -b / (2 * a)
    have hx₀ : 2 * a * x₀ + b = 0 := by simp only [x₀]; field_simp; ring
    have e0 := hall x₀
    rw [hx₀] at e0
    have e1 := hall (x₀ + 1)
    have e2 := hall (x₀ - 1)
    have hb' : b = -(2 * a * x₀) := by linear_combination hx₀
    have hA : A = -(B * x₀) := by linear_combination -e0
    rw [hb', hA] at e1 e2
    have e3 : B = 0 := by
      have h1 : 2 * B = 0 := by linear_combination e2 - e1
      simpa using h1
    rcases hAB with h | h
    · exact h (by rw [hA, e3]; ring)
    · exact h e3

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real Polynomial

namespace MLC.Quad

lemma Cycle.unit_pos {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (h : B.mult ≠ 0) (i : ZMod p)
    : 0 < B.unit i := by
  have hr := B.rad_pos h
  rw [Cycle.unit]
  split_ifs
  · exact hr
  · refine mul_pos (by positivity) (norm_pos_iff.2 ?_)
    rw [(hasDerivAt_iterate c _ _).deriv, Finset.prod_ne_zero_iff]
    intro k _
    rw [B.iterate_b]
    exact mul_ne_zero two_ne_zero (B.b_ne h _)

/-- If `J` is a right inverse of `g` near `0`, `J(0) = 0`, and `J^* Q = Q` near `0`, then `g^* Q =
Q` near `0`. -/
lemma pull_inverse {g J Q : ℂ → ℂ} (hg : Differentiable ℂ g) {ρ : ℝ} (hρ : 0 < ρ)
    (hJ : DifferentiableOn ℂ J (ball 0 ρ)) (hgJ : ∀ z ∈ ball (0 : ℂ) ρ, g (J z) = z) (hJ0 : J 0 = 0)
    (hd : deriv g 0 ≠ 0) (h : ∀ᶠ z in 𝓝[≠] 0, pull J Q z = Q z) : ∀ᶠ w in 𝓝[≠] 0, pull g Q w =
        Q w := by
  have h00 := mem_ball_self (x := (0 : ℂ)) hρ
  have hg0 : g 0 = 0 := by have := hgJ 0 h00; rwa [hJ0] at this
  have hgc : ContinuousAt g 0 := hg.continuous.continuousAt
  have hJc : ContinuousAt J 0 := (hJ.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ ball (0 : ℂ) ρ :=
    hgc.eventually (by rw [hg0]; exact isOpen_ball.mem_nhds h00)
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), J (g w) = w := by
    refine near_unique (F := g) (w := 0) (d := deriv g 0) (u := fun w => J (g w)) (v := id)
      ((hg.analyticAt 0).hasStrictDerivAt) hd ?_ continuousAt_id (by simp only [hg0, hJ0]) rfl ?_
    · exact ContinuousAt.comp (by rw [hg0]; exact hJc) hgc
    · filter_upwards [h1] with w hw using hgJ _ hw
  have hgt : Tendsto g (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hgc.tendsto; rw [hg0] at this; exact this.mono_left nhdsWithin_le_nhds
    · have := (hg 0).hasDerivAt.eventually_ne hd (c := g 0)
      rwa [hg0] at this
  filter_upwards [hgt.eventually h, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with w a1 a2 a3
  have d1 : HasDerivAt J (deriv J (g w)) (g w) := (hJ.differentiableAt (isOpen_ball.mem_nhds
      a2)).hasDerivAt
  have d2 : HasDerivAt g (deriv g w) (J (g w)) := by rw [a3]; exact (hg w).hasDerivAt
  have d3 : HasDerivAt (fun z => g (J z)) (deriv g w * deriv J (g w)) (g w) :=
    HasDerivAt.comp (h₂ := g) (h := J) (g w) d2 d1
  have d4 := d3.unique ((hasDerivAt_id' (g w)).congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds a2] with z hz using hgJ z hz))
  rw [pull, a3] at a1
  rw [pull, ← a1]
  linear_combination Q w * (deriv g w * deriv J (g w) + 1) * d4

private lemma critical_values_avoid_small_cycle_ball {c : ℂ} {p : ℕ} [NeZero p]
    (B : Cycle c p) (j : ZMod p) {ρ : ℝ} (hρ3 : ρ < 1 / 3)
    (hu : ∀ i, 0 < B.unit i)
    (hgap : ∀ i i', i ≠ i' → 4 * (B.unit i + B.unit i') ≤ ‖B.b i - B.b i'‖)
    (hinterior : ∀ i : ℕ, 1 ≤ i → i < p → |‖crit c i - B.b i‖ / B.unit i - 1| < 1 / 10)
    (hlast : |‖crit c p - B.b 0‖ / B.rad - 1 / 2| < 1 / 10) :
    ∀ i, 1 ≤ i → i ≤ p → crit c i ∉ ball (B.b j) (ρ * B.unit j) := by
  intro i h1 h2 hmem
  rw [mem_ball_iff_norm] at hmem
  have hln' := hu j
  have hρl : ρ * B.unit j < 1 / 3 * B.unit j := mul_lt_mul_of_pos_right hρ3 hln'
  -- `|z_i - b_i| ∈ [0.4, 1.1] l_i`
  have h3 : 4 / 10 * B.unit i ≤ ‖crit c i - B.b i‖ ∧
      ‖crit c i - B.b i‖ ≤ 11 / 10 * B.unit i := by
    have hui := hu i
    rcases h2.lt_or_eq with h2 | rfl
    · have h5 := hinterior i h1 h2
      rw [abs_lt] at h5
      have h6 : 9 / 10 < ‖crit c i - B.b i‖ / B.unit i :=
          by linarith [h5.1]
      have h7 : ‖crit c i - B.b i‖ / B.unit i < 11 / 10 :=
          by linarith [h5.2]
      rw [lt_div_iff₀ hui] at h6
      rw [div_lt_iff₀ hui] at h7
      exact ⟨by linarith, h7.le⟩
    · have h5 := hlast
      have e : B.unit (i : ZMod i) = B.rad :=
          by simp [Cycle.unit]
      rw [e] at hui ⊢
      rw [CharP.cast_eq_zero]
      rw [abs_lt] at h5
      have h6 : 4 / 10 < ‖crit c i - B.b 0‖ / B.rad :=
          by linarith [h5.1]
      have h7 : ‖crit c i - B.b 0‖ / B.rad < 11 / 10 :=
          by linarith [h5.2]
      rw [lt_div_iff₀ hui] at h6
      rw [div_lt_iff₀ hui] at h7
      exact ⟨h6.le, h7.le⟩
  by_cases hij : (i : ZMod p) = j
  · rw [hij] at h3
    have := h3.1
    change 4 / 10 * B.unit j ≤ _ at this
    linarith
  · have h5 := hgap _ _ hij
    have h6 : ‖B.b i - B.b j‖ ≤ ‖crit c i - B.b i‖ +
        ‖crit c i - B.b j‖ := by
      rw [norm_sub_rev (crit c i) (B.b i)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h7 := hu i
    change 4 * (_ + B.unit j) ≤ _ at h5
    linarith [h3.2]

private lemma pole_limits_eq_zero {E : Set ℂ} {ι : ℕ → Type*}
    (poles : ∀ n, ι n → ℂ) (index : ∀ n, ι n) (hzero : ∀ n, poles n (index n) = 0)
    (hfar : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ i, i ≠ index n → M ≤ ‖poles n i‖)
    (hnear : ∀ e ∈ E, ∀ ε > 0, ∀ᶠ n in atTop, ∃ i, ‖poles n i - e‖ < ε) :
    E ⊆ {0} := by
  intro e he
  by_contra he0
  have he0 : 0 < ‖e‖ := norm_pos_iff.2 he0
  obtain ⟨n, ⟨i, hi⟩, hbound⟩ := ((hnear e he (‖e‖ / 2) (by positivity)).and (hfar (2
      * ‖e‖))).exists
  by_cases hij : i = index n
  · rw [hij, hzero, zero_sub, norm_neg] at hi
    linarith only [hi, he0]
  · have h1 := hbound i hij
    have h2 := norm_sub_norm_le (poles n i) e
    linarith only [h1, h2, hi, he0]

private lemma overlap_cycle_inverse_branches {c : ℂ} {p : ℕ} [NeZero p]
    (B : Cycle c p) (j : ZMod p) {r : ℝ} (hr : 0 < r)
    {G : ℕ → ℂ → ℂ}
    (g1 : ∀ k ≤ p, DifferentiableOn ℂ (G k) (ball (B.b j) r))
    (g2 : ∀ k ≤ p, ∀ z ∈ ball (B.b j) r, (f c)^[k] (G k z) = z)
    (g3 : ∀ k ≤ p, G k (B.b j) = B.b (j - k))
    (g5 : ∀ k ≤ p, MapsTo (G k) (ball (B.b j) r) (ball (B.b (j - k)) (B.unit (j - k))))
    (hnc : ∀ k ≤ p, NoCritVal c k (ball (B.b j) r))
    (hu : ∀ i, 0 < B.unit i) (hgap : ∀ i i', i ≠ i' →
      4 * (B.unit i + B.unit i') ≤ ‖B.b i - B.b i'‖)
    {α v : ℂ} {t : ℝ} (hα : α ≠ 0) {It : ℂ → ℂ}
    (hIG : ∀ z, α * It z + B.b j = G p (α * z + B.b j))
    (hmem : ∀ x ∈ closedBall v t, α * x + B.b j ∈ ball (B.b j) r) :
    Overlap c p (fun _ : Unit => fun z => α * It ((z - B.b j) / α) + B.b j)
      (closedBall (α * v + B.b j) (‖α‖ * t)) 1 := by
  let W := ball (B.b j) r
  have hb0 : B.b j ∈ W := mem_ball_self hr
  have hkp : j - (p : ZMod p) = j := by simp
  have hid : ∀ k ≤ p, ∀ z ∈ W, (f c)^[p - k] (G p z) =
      G k z := by
    intro k hk z hz
    have b1 : Branch c k W fun z => (f c)^[p - k] (G p
        z) :=
      ⟨(continuous_iterate _ _).comp_continuousOn (g1 _ le_rfl).continuousOn,
          fun z hz => by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hk, g2 _ le_rfl z hz]⟩
    have b2 : Branch c k W (G k) := ⟨(g1 k hk).continuousOn, g2 k hk⟩
    refine b1.eqOn b2 (hnc k hk) (convex_ball _ _).isPreconnected hb0 ?_ hz
    rw [g3 _ le_rfl, g3 k hk, hkp, B.iterate_b, Nat.cast_sub hk]
    congr 1; simp [sub_eq_add_neg]
  refine overlap_of_disjoint (fun k => ball (B.b (j - k)) (B.unit
      (j - k))) ?_ ?_
  · rintro k hk _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [← image_affine (hα)] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have e : ((α : ℂ) * x + B.b (j) - B.b (j))
        / (α : ℂ) = x := by
      have := hα; field_simp; ring
    simp only [e]
    rw [hIG, hid k hk.le _ (hmem x hx)]
    exact g5 k hk.le (hmem x hx)
  · intro a ha b hb hab
    have hne : j - (a : ZMod p) ≠ j - b := fun h => hab (by
      have h2 := sub_right_injective h
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2)
    have h5 := hgap _ _ hne
    have h6 := hu (j - a)
    have h7 := hu (j - b)
    rw [disjoint_ball_ball_iff h6 h7, dist_eq_norm]; linarith

private lemma normalized_cycle_inverse {c : ℂ} {p : ℕ} [NeZero p]
    (B : Cycle c p) (j : ZMod p) {r : ℝ} (hr : 0 < r) (hl : 0 < B.unit j)
    {G : ℂ → ℂ}
    (hGd : DifferentiableOn ℂ G (ball (B.b j) (r * B.unit j)))
    (hGr : ∀ z ∈ ball (B.b j) (r * B.unit j), (f c)^[p] (G z) = z)
    (hG0 : G (B.b j) = B.b j)
    (hG1 : MapsTo G (ball (B.b j) (r * B.unit j)) (ball (B.b j) (B.unit j))) :
    let center := B.b j
    let l := B.unit j
    let It := fun z : ℂ => (G (l * z + center) - center) / l
    (∀ z, l * It z + center = G (l * z + center)) ∧
      (∀ z ∈ ball (0 : ℂ) r, l * z + center ∈ ball center (r * l)) ∧
      DifferentiableOn ℂ It (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, (f c)^[p] (l * It z + center) = l * z + center) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖It z‖ ≤ 1) ∧ It 0 = 0 ∧
      deriv It 0 = B.mult⁻¹ := by
  intro center l It
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hln : ‖(l : ℂ)‖ = l := by rw [Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hIG : ∀ z, l * It z + center = G (l * z + center) := by
    intro z
    dsimp only [It]
    field_simp
    ring
  have hΨ : ∀ z ∈ ball (0 : ℂ) r, l * z + center ∈ ball center (r * l) := by
    intro z hz
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, hln, mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hz) hl
  have hItd : DifferentiableOn ℂ It (ball 0 r) :=
    (((hGd.comp (by fun_prop) hΨ).sub_const _).div_const _)
  have hItr : ∀ z ∈ ball (0 : ℂ) r, (f c)^[p] (l * It z + center) = l * z + center :=
    fun z hz => (congrArg _ (hIG z)).trans (hGr _ (hΨ z hz))
  have hIt1 : ∀ z ∈ ball (0 : ℂ) r, ‖It z‖ ≤ 1 := by
    intro z hz
    have h := mem_ball_iff_norm.1 (hG1 (hΨ z hz))
    dsimp only [It]
    rw [norm_div, hln, div_le_one hl]
    exact h.le
  have hIt0 : It 0 = 0 := by
    simp only [It, mul_zero, zero_add]
    rw [hG0, sub_self, zero_div]
  refine ⟨hIG, hΨ, hItd, hItr, hIt1, hIt0, ?_⟩
  have hnh := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) hr)
  refine deriv_inverse (γ := center) hl0 ((hItd.differentiableAt hnh).hasDerivAt)
    (by rw [hIt0, mul_zero, zero_add]; exact B.hasDerivAt_return j) ?_
  filter_upwards [hnh] with z hz
  exact hItr z hz

private lemma locally_uniform_subsequence_of_hyperfilter {g : ℂ → ℂ} {F : ℕ → ℂ → ℂ}
    (hg : TendstoLocallyUniformlyOn F g (hyperfilter ℕ : Ultrafilter ℕ) univ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoLocallyUniformly (F ∘ ψ) g atTop := by
  obtain ⟨ψ, hψ, hψ'⟩ := NT.exists_subseq Nat.hyperfilter_le_atTop
    (P := fun m n => ∀ y ∈ closedBall (0 : ℂ) m, dist (g y) (F n y) < 1 / ((m : ℝ) + 1))
    fun m => NT.unif_of_compact isOpen_univ hg (isCompact_closedBall _ _) (subset_univ _)
      (by positivity)
  refine ⟨ψ, hψ, ?_⟩
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (‖x‖ + 1)
  refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε,
    eventually_ge_atTop m₀] with m h1 h2 y hy
  refine (hψ' m y ?_).trans h1
  rw [mem_closedBall_zero_iff]
  rw [mem_ball_iff_norm] at hy
  have h3 : (m₀ : ℝ) ≤ m := by exact_mod_cast h2
  calc
    ‖y‖ = ‖x + (y - x)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

private lemma theta_levin_tendsto_zero {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    (B : ∀ n, Cycle (c n) (p n)) (hB0 : ∀ n, (B n).mult ≠ 0)
    (hB1 : ∀ n, (B n).mult ≠ 1) (hinv : ∀ n, (B n).dmult = 0)
    {ξ : ℂ} (hξ1 : ‖ξ‖ = 1) (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 ξ)) :
    Tendsto (fun n => ∫ z, theta (c n) ((B n).levin (hB0 n) (hB1 n) 1
      (by rw [hinv]; simp)).Q z) atTop (𝓝 0) := by
  have h1 : ∀ n, ∫ z, theta (c n) ((B n).levin (hB0 n) (hB1 n) 1
      (by rw [hinv]; simp)).Q z = 2 * π * Real.log ‖(B n).mult‖ := by
    intro n
    have := ((B n).lemma_6_2_single (hB0 n) (hB1 n) (β := 1) (by rw [hinv]; simp)).2.2
    rw [norm_one, one_mul] at this
    rw [← this, ← Cycle.levin_Q (B n) (hB0 n) (hB1 n) 1 (by rw [hinv]; simp)]
  simp only [h1]
  have h2 : Tendsto (fun n => Real.log ‖(B n).mult‖) atTop (𝓝 (Real.log 1)) := by
    rw [← hξ1]
    exact (Real.continuousAt_log (by rw [hξ1]; exact one_ne_zero)).tendsto.comp hμ.norm
  simpa using h2.const_mul (2 * π)

private lemma iterate_bound_of_return_bound {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)
    (i : ZMod p) (hu : 0 < B.unit i) {M : ℝ}
    (hM : ∀ w ∈ ball (0 : ℂ) 1, ‖B.ret i w‖ ≤ M) :
    ∀ z ∈ ball (B.b i) (1 * B.unit i),
      ‖(f c)^[p] z - B.b i‖ ≤ M * B.unit i := by
  intro z hz
  have hu0 : (B.unit i : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have h1 := hM ((z - B.b i) / B.unit i) (by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le, div_lt_one hu]
    rwa [mem_ball_iff_norm, one_mul] at hz)
  have e : B.b i + B.unit i * ((z - B.b i) / B.unit i) = z := by
    field_simp
    ring
  rwa [Cycle.ret, e, norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le, div_le_iff₀ hu] at h1

/-- **Proposition 7.1, the case `L → ∞`**, from Proposition 5.2. -/
theorem prop_7_1_unbounded (h52 : Prop52) {δ : ℝ} (hδ : 0 < δ) (c : ℕ → ℂ) (p : ℕ → ℕ) [∀ n,
    NeZero (p n)] (B : ∀ n, Cycle (c n) (p n)) (hp : ∀ n, 2 ≤ p n) (hb : ∀ n, ‖(B n).b 0‖ = (B
    n).rad) (hm1 : ∀ n, 1 / 2 ≤ ‖(B n).mult‖) (hm2 : ∀ n, δ ≤ ‖(B n).mult - 1‖) {ξ : ℂ} (hξ1 : ‖ξ‖
    = 1) (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 ξ)) (hL : Tendsto (fun n => (B n).ratio)
    atTop atTop) (hinv : ∀ n, (B n).dmult = 0) : False := by
  have hξ : ξ ≠ 1 := ne_one_of_limit hμ hδ hm2
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.1 (by rw [hξ1]; exact one_ne_zero)
  have hB0 : ∀ n, (B n).mult ≠ 0 := fun n => norm_ne_zero_iff.1 (by linarith [hm1 n])
  have hB1 : ∀ n, (B n).mult ≠ 1 := fun n => (B n).mult_ne_one_of_away hδ (hm2 n)
  obtain ⟨φ, hφ, ha, hbb, ⟨hc1, hc2⟩, ρ, ⟨hρ, hρ3⟩, hd⟩ := h52 c p B ξ hp hb hξ1 hξ hμ hL
  obtain ⟨M, hM⟩ := hc1 1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (((ha 4 (by norm_num)).and hM).and ((hbb (1 / 10)
      (by norm_num)).and hd))
  -- the shifted sequence
  obtain ⟨σ, hσ, hσt, hσ2, hσφ⟩ : ∃ σ : ℕ → ℕ, (∀ n, σ n = φ (n + n₀)) ∧ Tendsto σ atTop atTop ∧
      (∀ P : ℕ → Prop, (∀ b, n₀ ≤ b → P (φ b)) → ∀ n, P (σ n)) ∧
      ∀ P : ℕ → Prop, (∀ᶠ n in atTop, P (φ n)) → ∀ᶠ n in atTop, P (σ n) :=
    ⟨fun n => φ (n + n₀), fun _ => rfl, hφ.tendsto_atTop.comp (tendsto_add_atTop_nat n₀),
      fun P h n => h _ (by omega), fun P h => (tendsto_add_atTop_nat n₀).eventually h⟩
  have hu : ∀ n i, 0 < (B n).unit i := fun n i => (B n).unit_pos (hB0 n) i
  have Hall := hσ2 (fun n => ((∀ i j, i ≠ j → Disjoint (ball ((B n).b i) (4 * (B n).unit i)) (ball
      ((B n).b j) (4 * (B n).unit j))) ∧ ∀ i, ∀ w ∈ ball (0 : ℂ) 1, ‖(B n).ret i w‖ ≤ M) ∧ ((∀ i :
      ℕ, 1 ≤ i → i < p n → |‖crit (c n) i - (B n).b i‖ / (B n).unit i - 1| < 1 / 10) ∧
          |‖crit (c n) (p n) - (B n).b 0‖ / (B n).rad - 1 / 2| < 1 / 10) ∧
        ∀ i, ∀ k ≤ p n, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball ((B n).b i) (ρ * (B n).unit i)) ∧
          (∀ z ∈ ball ((B n).b i) (ρ * (B n).unit i), (f (c n))^[k] (G z) = z) ∧
          G ((B n).b i) = (B n).b (i - k) ∧ InjOn G (ball ((B n).b i) (ρ * (B n).unit i)) ∧
          MapsTo G (ball ((B n).b i) (ρ * (B n).unit i)) (ball ((B n).b (i - k)) ((B n).unit (i -
              k)))) hn₀
  choose j hj using fun n => Finite.exists_min (B n).unit
  have hT : ∀ T : ℝ, 1 ≤ T → ∀ᶠ n in atTop, ∀ i i', i ≠ i' →
      T * ((B (σ n)).unit i + (B (σ n)).unit i') ≤ ‖(B (σ n)).b i - (B (σ n)).b i'‖ :=
          fun T hT => by
    refine (hσφ (fun n => ∀ i i', i ≠ i' → Disjoint (ball ((B n).b i) (T * (B n).unit i))
      (ball ((B n).b i') (T * (B n).unit i'))) (ha T hT)).mono fun n hn i i' hii => ?_
    have h1 := (disjoint_ball_ball_iff (by have := hu (σ n) i; positivity)
      (by have := hu (σ n) i'; positivity)).1 (hn i i' hii)
    rw [dist_eq_norm] at h1; linarith
  have h4 : ∀ n i i', i ≠ i' → 4 * ((B (σ n)).unit i + (B (σ n)).unit i') ≤ ‖(B (σ n)).b i - (B (σ
      n)).b i'‖ :=
    fun n i i' hii => by
    have h1 := (disjoint_ball_ball_iff (by have := hu (σ n) i; positivity)
      (by have := hu (σ n) i'; positivity)).1 ((Hall n).1.1 i i' hii)
    rw [dist_eq_norm] at h1; linarith
  set l : ℕ → ℝ := fun n => (B (σ n)).unit (j (σ n))
  have hl : ∀ n, 0 < l n := fun n => hu _ _
  have hln : ∀ n, ‖(l n : ℂ)‖ = l n := fun n => by rw [Complex.norm_real, Real.norm_of_nonneg (hl
      n).le]
  have hl0 : ∀ n, (l n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hl n).ne'
  set D : ∀ n, Levin (c (σ n)) (ZMod (p (σ n))) := fun n => (B (σ n)).levin (hB0 _) (hB1 _)
      1 (by rw [hinv]; simp)
  have hDb : ∀ n i, (D n).b i = (B (σ n)).b i := fun n i => rfl
  have hϑ : Tendsto (fun n => ∫ z, theta (c (σ n)) (D n).Q z) atTop (𝓝 0) :=
    theta_levin_tendsto_zero (fun n => B (σ n)) (fun n => hB0 _) (fun n => hB1 _)
      (fun n => hinv _) hξ1 (hμ.comp hσt)
  have hM0 (n) (i : ZMod (p (σ n))) :=
    iterate_bound_of_return_bound (B (σ n)) i (hu (σ n) i) ((Hall n).1.2 i)
  have hM' : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (hM0 0 0 _ (mem_ball_self (by have := hu (σ 0) 0; positivity)))) (hu (σ 0) 0)
  obtain ⟨φ₂, hφ₂, N, hN, E, hEc, hEd, hEconv, -, Qs, hmQ, hdQ, h0Q, hlQ, hdich⟩ := Levin.limit D
    (α := fun n => (l n : ℂ)) (γ := fun n => (B (σ n)).b (j (σ n))) hl0 (h := 1) (C :=
        16 * M / (1 ^ 2 * δ)) one_pos
    (fun n => j (σ n)) (fun n => rfl) (fun n => rfl) (fun n i => norm_one.le) (fun n i => by
      rw [hln]
      have h1 := (B (σ n)).a_bound hδ one_pos (hu _ i) (hm1 _) (hm2 _) i (hM0 n i)
      refine le_trans ?_ h1
      have e : (D n).β i * (D n).a i = (B (σ n)).a i := one_mul _
      rw [e]
      exact mul_le_mul_of_nonneg_left (hj _ i) (norm_nonneg _))
    (fun n i i' hii => by
      rw [hln, hDb, hDb]
      have h1 := h4 n i i' hii
      have h2 := hj (σ n) i
      have h3 := hu (σ n) i
      have h5 := hu (σ n) i'
      change 1 * (B (σ n)).unit (j (σ n)) ≤ _
      linarith)
    (fun _ => ∅) (fun n z hz => by simp at hz) (fun n z hz => by simp at hz)
  have hE0 : E ⊆ {0} := by
    apply pole_limits_eq_zero
      (fun n i => ((B (σ (φ₂ n))).b i - (B (σ (φ₂ n))).b (j (σ (φ₂ n)))) / (l (φ₂ n) : ℂ))
      (fun n => j (σ (φ₂ n))) (fun _ => by simp)
    · intro M
      filter_upwards [hφ₂.tendsto_atTop.eventually (hT (max 1 M) (le_max_left _ _))]
        with n hn i hi
      rw [norm_div, hln, le_div_iff₀ (hl _)]
      have hsep := hn i _ hi
      have hM : M * l (φ₂ n) ≤ max 1 M * ((B (σ (φ₂ n))).unit i + l (φ₂ n)) :=
        mul_le_mul (le_max_right _ _) (by linarith [hu (σ (φ₂ n)) i]) (hl _).le (by positivity)
      exact hM.trans hsep
    · intro e he ε hε
      filter_upwards [hEconv e he ε hε] with n hn
      rcases hn with ⟨i, hi⟩ | ⟨z, hz, -⟩
      · exact ⟨i, by simpa only [hDb] using hi⟩
      · simp at hz
  -- limits of the returns
  set s : ℕ → ℕ := fun n => φ₂ n + n₀
  have hs : StrictMono s := fun a b h => Nat.add_lt_add_right (hφ₂ h) _
  have hsσ : ∀ n, σ (φ₂ n) = φ (s n) := fun n => hσ _
  set F : ℕ → ℂ → ℂ := fun n => (B (φ n)).ret (j (φ n))
  have hFd : ∀ n, Differentiable ℂ (F n) := fun n =>
    (((differentiable_iterate _ _).comp (by fun_prop)).sub_const _).div_const _
  have hle : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨g, hg, hgd⟩ := montel_entire (𝒰 := hyperfilter ℕ) (h := fun n => F (s n))
      (fun n => hFd _) fun T => by
    obtain ⟨M, hM⟩ := hc1 T
    have h1 : ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) T, ‖F n w‖ ≤ M := hM.mono fun n hn w hw => hn _ w hw
    exact ⟨M, hle (hs.tendsto_atTop.eventually h1)⟩
  obtain ⟨P, hP, hgP, hg0, hg'⟩ : ∃ P : ℂ[X], P.natDegree = 2 ∧ (∀ z, g z = P.eval z) ∧ g 0 =
      0 ∧ deriv g 0 = ξ := by
    obtain ⟨ψ, hψ, hψ'⟩ := locally_uniform_subsequence_of_hyperfilter hg
    exact hc2 (fun n => j (φ n)) (s ∘ ψ) (hs.comp hψ) g hψ'
  -- the inverse branch at `0`
  have hG : ∀ n, ∀ k ≤ p (σ n), ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball ((B (σ n)).b (j (σ n))) (ρ
      * l n)) ∧ (∀ z ∈ ball ((B (σ n)).b (j (σ n))) (ρ * l n), (f (c (σ n)))^[k] (G z) = z) ∧ G
      ((B (σ n)).b (j (σ n))) = (B (σ n)).b (j (σ n) - k) ∧ MapsTo G (ball ((B (σ n)).b (j (σ n)))
      (ρ * l n)) (ball ((B (σ n)).b (j (σ n) - k)) ((B (σ n)).unit (j (σ n) - k))) :=
    fun n k hk => by
      obtain ⟨G, g1, g2, g3, -, g5⟩ := (Hall n).2.2 (j (σ n)) k hk
      exact ⟨G, g1, g2, g3, g5⟩
  choose! G g1 g2 g3 g5 using hG
  have hkp : ∀ n, j (σ n) - ((p (σ n) : ℕ) : ZMod (p (σ n))) = j (σ n) := fun n => by simp
  set It : ℕ → ℂ → ℂ := fun n z => (G n (p (σ n)) (l n * z + (B (σ n)).b (j (σ n)))
      - (B (σ n)).b (j (σ n))) / l n
  have hnormalized (n : ℕ) :=
    normalized_cycle_inverse (B (σ n)) (j (σ n)) hρ (hl n) (g1 n _ le_rfl) (g2 n _ le_rfl)
      (by rw [g3 n _ le_rfl, hkp]) (by simpa only [hkp] using g5 n _ le_rfl)
  have hIG (n : ℕ) := (hnormalized n).1
  have hΨ (n : ℕ) := (hnormalized n).2.1
  have hItd (n : ℕ) := (hnormalized n).2.2.1
  have hItr (n : ℕ) := (hnormalized n).2.2.2.1
  have hIt1 (n : ℕ) := (hnormalized n).2.2.2.2.1
  have hIt0 (n : ℕ) := (hnormalized n).2.2.2.2.2.1
  have hdI (n : ℕ) := (hnormalized n).2.2.2.2.2.2
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  obtain ⟨J, hJ, hJd, -⟩ := NT.montel (𝒰 := hyperfilter ℕ) (h := fun n => It (φ₂ n)) isOpen_ball
    (.of_forall fun n => ⟨hItd _, hIt1 _⟩)
  have hJ0 : J 0 = 0 := tendsto_nhds_unique (hJ.tendsto_at h00) (tendsto_const_nhds.congr fun n =>
    (hIt0 _).symm)
  have hσφ₂ : Tendsto (fun n => σ (φ₂ n)) atTop atTop := hσt.comp hφ₂.tendsto_atTop
  have hJ' : HasDerivAt J ξ⁻¹ 0 := by
    have h1 := (hJ.deriv (.of_forall fun n => hItd _) isOpen_ball).tendsto_at h00
    have h2 := tendsto_nhds_unique (h1.congr fun n => hdI _) (((hμ.comp hσφ₂).mono_left hle).inv₀
        hξ0)
    rw [← h2]
    exact (hJd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hcrit (n : ℕ) := critical_values_avoid_small_cycle_ball (B (σ n)) (j (σ n)) hρ3
    (hu (σ n)) (h4 n) (Hall n).2.1.1 (Hall n).2.1.2
  have hinv0 := invariance_at_zero (fun n => D (φ₂ n)) (hϑ.comp hφ₂.tendsto_atTop) (α :=
      fun n => (l (φ₂ n) : ℂ))
    (γ := fun n => (B (σ (φ₂ n))).b (j (σ (φ₂ n)))) (fun n => hl0 _) hN hEc hEd hmQ hdQ h0Q hlQ hle
    (m := fun n => p (σ (φ₂ n))) hρ hJ (.of_forall fun n => ⟨hItd _, hItr _⟩) (ζ := ξ⁻¹)
    (by rw [norm_inv, hξ1, inv_one]) hJ0 hJ' (by
      intro v t ht hvρ hvE hv0
      refine ⟨1, .of_forall fun n => ?_⟩
      have hmem : ∀ x ∈ closedBall v t, (l (φ₂ n) : ℂ) * x + (B (σ (φ₂ n))).b (j (σ (φ₂ n))) ∈
          ball ((B (σ (φ₂ n))).b (j (σ (φ₂ n)))) (ρ * l (φ₂ n)) := fun x hx => hΨ _ x (hvρ hx)
      refine ⟨fun x hx => ⟨fun i hi => ?_, fun i h1 h2 hi => hcrit (φ₂ n) i h1 h2 (hi ▸ hmem x
          hx)⟩, ?_⟩
      · rw [hDb] at hi
        by_cases hij : i = j (σ (φ₂ n))
        · rw [hij] at hi
          have h1 : (l (φ₂ n) : ℂ) * x = 0 := by linear_combination hi
          rcases mul_eq_zero.1 h1 with h | h
          · exact hl0 _ h
          · exact hv0 (h ▸ hx)
        · have h5 := h4 (φ₂ n) i _ hij
          have h6 := hmem x hx
          rw [hi, mem_ball_iff_norm] at h6
          have h7 := hu (σ (φ₂ n)) i
          have h8 := hl (φ₂ n)
          change 4 * (_ + l (φ₂ n)) ≤ _ at h5
          nlinarith
      · exact overlap_cycle_inverse_branches (B (σ (φ₂ n))) (j (σ (φ₂ n)))
          (mul_pos hρ (hl _)) (g1 _) (g2 _) (g3 _) (g5 _)
          (fun m hm => noCritVal_of_crit fun i h1 h2 => hcrit (φ₂ n) i h1 (h2.trans hm))
          (hu _) (h4 _) (hl0 _) (hIG _) hmem)
  -- `g ∘ J = id`
  have hgJ : ∀ z ∈ ball (0 : ℂ) ρ, g (J z) = z := fun z hz => by
    have h1 : Tendsto (fun n => F (s n) (It (φ₂ n) z)) (hyperfilter ℕ : Ultrafilter ℕ)
        (𝓝 (g (J z))) :=
      hg.tendsto_comp hgd.continuous.continuousAt.continuousWithinAt (mem_univ _)
        (by rw [nhdsWithin_univ]; exact hJ.tendsto_at hz)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    have h2 := hItr (φ₂ n) z hz
    have h3 := hl0 (φ₂ n)
    have e : ∀ m, m = σ (φ₂ n) → (B m).ret (j m) (It (φ₂ n) z) = z := by
      rintro _ rfl
      rw [Cycle.ret, add_comm]
      change ((f (c (σ (φ₂ n))))^[p (σ (φ₂ n))] ((l (φ₂ n) : ℂ) * It (φ₂ n) z + (B (σ (φ₂ n))).b
          (j (σ (φ₂ n)))) - _) /
        (l (φ₂ n) : ℂ) = z
      rw [h2]; field_simp; ring
    exact (e _ (hsσ n).symm).symm
  have h5 := pull_inverse hgd hρ hJd hgJ hJ0 (by rw [hg']; exact hξ0) hinv0
  refine no_invariant hP hgP hg0 hξ0 hg' hmQ (hdQ.mono (compl_subset_compl.2 hE0)) (fun z => ?_)
      hdich
  have := pull_identity hmQ isOpen_univ isPreconnected_univ hgd.differentiableOn 1 (mem_univ 0) (by
    simpa only [one_mul] using h5) z (mem_univ z)
  simpa only [one_mul] using this

/-- For a fixed point `μ' = 2/(1 - μ) ≠ 0`. -/
lemma dmult_ne_zero_one {c : ℂ} (B : Cycle c 1) (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1)
    : B.dmult ≠ 0 := by
  intro h
  have h2 := (B.lemma_6_1_b h0 h1).1
  have h3 := B.a_eq h0 h1 0
  rw [Fintype.sum_unique, h, zero_div] at h2
  have h2 : B.a 0 = 0 := by rw [← h2]; exact congrArg B.a (Subsingleton.elim _ _)
  rw [Subsingleton.elim ((0 : ZMod 1) + 1) 0, h2, mul_zero, add_zero, eq_comm, one_div,
      inv_eq_zero] at h3
  exact B.b_ne h0 0 h3

/-- **Proposition 7.1** of [Jas26d], `d = 2`, from Propositions 4.4, 5.1 and 5.2: nearly neutral
cycles with
multiplier away from `1` have `μ' ≠ 0`. -/
theorem prop_7_1 (h44 : Prop44) (h51 : Prop51) (h52 : Prop52) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p), |‖B.mult‖ - 1| < ε₁ → δ ≤
        ‖B.mult - 1‖ →
      B.dmult ≠ 0 := by
  by_contra! H
  have H' : ∀ n : ℕ, ∃ (c : ℂ) (p : ℕ) (_ : NeZero p) (B : Cycle c p), |‖B.mult‖ - 1| < 1 / ((n :
      ℝ) + 2) ∧
      δ ≤ ‖B.mult - 1‖ ∧ B.dmult = 0 ∧ ‖B.b 0‖ = B.rad := fun n => by
    obtain ⟨c, p, hp, B, h1, h2, h3⟩ := H (1 / ((n : ℝ) + 2)) (by positivity)
    obtain ⟨t, ht⟩ := B.exists_rad
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h0 := B.mult_ne_zero_of_near hle h1
    have h1' := B.mult_ne_one_of_away hδ h2
    have hm : (B.shift t).mult = B.mult := B.shift_mult t
    refine ⟨c, p, hp, B.shift t, by rw [hm]; exact h1, by rw [hm]; exact h2, ?_, ?_⟩
    · have e1 := ((B.shift t).lemma_6_1_b (by rwa [hm]) (by rwa [hm])).1
      have e2 := (B.lemma_6_1_b h0 h1').1
      have e3 : ∑ i, (B.shift t).a i = ∑ i, B.a i := by
        have : ∀ i, (B.shift t).a i = B.a (i + t) := fun i => by rw [Cycle.a, Cycle.a, hm]; rfl
        simp only [this]
        exact Equiv.sum_comp (Equiv.addRight t) B.a
      rw [e3, e2, h3, hm, zero_div, eq_comm, div_eq_zero_iff] at e1
      exact e1.resolve_right h0
    · rw [B.shift_rad, ← ht]; simp [Cycle.shift]
  choose c p hp B h1 h2 h3 h4 using H'
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ 1 / 2 := fun n => by
    apply one_div_le_one_div_of_le <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    push_cast; ring
  have hB0 : ∀ n, (B n).mult ≠ 0 := fun n => (B n).mult_ne_zero_of_near ((hle n).trans (by
      norm_num)) (h1 n)
  have hB1 : ∀ n, (B n).mult ≠ 1 := fun n => (B n).mult_ne_one_of_away hδ (h2 n)
  have hp2 : ∀ n, 2 ≤ p n := fun n => by
    by_contra hlt
    have h5 := NeZero.one_le (n := p n)
    have h6 : p n = 1 := by omega
    have key : ∀ (q : ℕ) (_ : NeZero q) (B' : Cycle (c n) q), q = 1 → B'.mult ≠ 0 → B'.mult ≠ 1 →
        B'.dmult ≠ 0 := by
      rintro q _ B' rfl a b
      exact dmult_ne_zero_one B' a b
    exact key (p n) (hp n) (B n) h6 (hB0 n) (hB1 n) (h3 n)
  have hbdd : ∀ n, (B n).mult ∈ closedBall (0 : ℂ) 2 := fun n => by
    rw [mem_closedBall_zero_iff]
    have := h1 n; rw [abs_lt] at this; linarith [hle n]
  obtain ⟨ξ, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hbdd
  have hξ1 : ‖ξ‖ = 1 := norm_limit_one hlim (hε.comp hφ.tendsto_atTop) fun n => h1 (φ n)
  by_cases hL : Tendsto (fun n => (B (φ n)).ratio) atTop atTop
  · exact prop_7_1_unbounded h52 hδ (fun n => c (φ n)) (fun n => p (φ n)) (fun n => B (φ n))
      (fun n => hp2 _)
      (fun n => h4 _) (fun n => by have := h1 (φ n); rw [abs_lt] at this; linarith [hle (φ n)])
          (fun n => h2 _) hξ1 hlim hL
      fun n => h3 _
  · rw [Filter.tendsto_atTop] at hL
    push Not at hL
    obtain ⟨K, hK⟩ := hL
    obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop hK
    have hlim' := hlim.comp hψ.tendsto_atTop
    refine prop_7_2_single h44 h51 (K := max K 1) hδ (le_max_right _ _) (fun n => c (φ (ψ n)))
        (fun n => p (φ (ψ n)))
      (fun n => B (φ (ψ n))) (hε.comp (hφ.comp hψ).tendsto_atTop)
      (fun n => ⟨hp2 _, h1 _, h2 _, (hψ' n).le.trans (le_max_left _ _)⟩) hlim' (fun n => h3 _) ?_
    have e : ∀ n, ∫ z, theta (c (φ (ψ n))) (B (φ (ψ n))).Q z = 2 * π * Real.log ‖(B (φ (ψ
        n))).mult‖ := fun n => by
      have := ((B (φ (ψ n))).lemma_6_2_single (hB0 _) (hB1 _) (β := 1) (by rw [h3]; simp)).2.2
      simpa only [one_mul, norm_one] using this
    simp only [e]
    have h5 : Tendsto (fun n => Real.log ‖(B (φ (ψ n))).mult‖) atTop (𝓝 (Real.log 1)) := by
      rw [← hξ1]
      exact ((Real.continuousAt_log (by rw [hξ1]; exact one_ne_zero)).tendsto).comp hlim'.norm
    simpa using h5.const_mul (2 * π)

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-! ## Section 8: two cycles of one period -/

/-- Quantitative form of "a simple fixed point is isolated". -/
lemma fixed_sep {F : ℂ → ℂ} {b z : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hF : DifferentiableOn ℂ F (ball b ρ))
    (hM : ∀ z ∈ ball b ρ, ‖F z - b‖ ≤ M) (hb : F b = b) (hz : z ∈ ball b ρ) (hFz : F z = z)
        (hne : z ≠ b) :
    ‖deriv F b - 1‖ * ρ ^ 2 ≤ 2 * M * ‖z - b‖ := by
  have hbb := mem_ball_self (x := b) hρ
  have h1 : ∀ w ∈ ball b ρ, ‖dslope F b w‖ ≤ M / ρ := fun w hw =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hF (fun w hw => by
      rw [mem_closedBall_iff_norm, hb]; exact hM w hw) hw
  have h2 : DifferentiableOn ℂ (dslope F b) (ball b ρ) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds hbb)).2 hF
  have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * (M / ρ)) h2 (fun w hw => by
    rw [mem_closedBall_iff_norm]
    calc _ ≤ ‖dslope F b w‖ + ‖dslope F b b‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [h1 w hw, h1 b hbb]) hz
  have h4 : dslope F b z = 1 := by
    rw [dslope_of_ne _ hne, slope_def_field, hFz, hb, div_self (sub_ne_zero.2 hne)]
  rw [h4, dslope_same, dist_eq_norm, dist_eq_norm, norm_sub_rev] at h3
  calc ‖deriv F b - 1‖ * ρ ^ 2 ≤ 2 * (M / ρ) / ρ * ‖z - b‖ * ρ ^ 2 := by gcongr
    _ = _ := by field_simp

/-- **Lemma 8.2, first step**: if `L_B → ∞`, no point of another cycle `W` of the same period with
nearly neutral
multiplier has modulus `O(r_B)`. -/
lemma moduli (h26 : Prop26) {δ : ℝ} (hδ : 0 < δ) (c : ℕ → ℂ) (p : ℕ → ℕ) [∀ n, NeZero (p n)]
    (B W : ∀ n, Cycle (c n) (p n)) (hp : ∀ n, 2 ≤ p n) (hBW : ∀ n, range (B n).b ≠ range (W n).b)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε2 : ∀ n, ε n ≤ 1 / 2) (hB : ∀ n, |‖(B n).mult‖ -
        1| < ε n)
    (hW : ∀ n, |‖(W n).mult‖ - 1| < ε n)
    (hBδ : ∀ n, δ ≤ ‖(B n).mult - 1‖) (hL : Tendsto (fun n => (B n).ratio) atTop atTop) (T : ℝ)
    (i : ∀ n, ZMod (p n)) (hT : ∀ n, ‖(W n).b (i n)‖ ≤ T * (B n).rad) : False := by
  have hB0 : ∀ n, (B n).mult ≠ 0 := fun n => (B n).mult_ne_zero_of_near ((hε2 n).trans (by
      norm_num)) (hB n)
  -- label `B` with `|b_0| = r`
  choose t ht using fun n => (B n).exists_rad
  set B' : ∀ n, Cycle (c n) (p n) := fun n => (B n).shift (t n)
  have hr : ∀ n, (B' n).rad = (B n).rad := fun n => (B n).shift_rad _
  have hμ : ∀ n, (B' n).mult = (B n).mult := fun n => (B n).shift_mult _
  have hr0 : ∀ n, 0 < (B n).rad := fun n => (B n).rad_pos (hB0 n)
  have hb0 : ∀ n, ‖(B' n).b 0‖ = (B n).rad := fun n => by rw [← ht n]; simp [B', Cycle.shift]
  have hμ2 : ∀ n, ‖(B n).mult‖ ≤ 2 := fun n => by
    have := hB n
    rw [abs_lt] at this
    linarith [hε2 n]
  have hconv := h26 c p B' hp (fun n => by rw [hr]; exact hr0 n) (fun n => by rw [hr, hb0])
    (fun n => by rw [hμ]; exact hμ2 n) (hL.congr fun n => ((B n).shift_ratio _).symm)
  set b : ℕ → ℂ := fun n => (B' n).b 0
  have hbn : ∀ n, b n ≠ 0 := fun n => norm_pos_iff.1 (by rw [hb0]; exact hr0 n)
  set F : ℕ → ℂ → ℂ := fun n z => (f (c n))^[p n] (b n * z) / b n
  have hFd : ∀ n, Differentiable ℂ (F n) := fun n => ((differentiable_iterate _ _).comp (by
      fun_prop)).div_const _
  have hFder : ∀ n z m, HasDerivAt (f (c n))^[p n] m (b n * z) → HasDerivAt (F n) m z :=
      fun n z m h => by
    have h1 : HasDerivAt (fun z => b n * z) (b n * 1) z := (hasDerivAt_id' z).const_mul _
    have h2 : HasDerivAt (fun z => (f (c n))^[p n] (b n * z)) (m * (b n * 1)) z :=
      HasDerivAt.comp (h₂ := (f (c n))^[p n]) (h := fun z => b n * z) z h h1
    have h3 := h2.div_const (b n)
    have e : m * (b n * 1) / b n = m := by have := hbn n; field_simp
    rwa [e] at h3
  set z : ℕ → ℂ := fun n => (W n).b (i n) / b n
  have hbz : ∀ n, b n * z n = (W n).b (i n) := fun n => mul_div_cancel₀ _ (hbn n)
  have hFz : ∀ n, F n (z n) = z n := fun n => by simp only [F]; rw [hbz, (W n).iterate_period]
  have hF1 : ∀ n, F n 1 = 1 := fun n => by
    simp only [F]; rw [mul_one, (B' n).iterate_period]; exact div_self (hbn n)
  have hz1 : ∀ n, z n ≠ 1 := fun n h => by
    have h1 := hbz n
    rw [h, mul_one] at h1
    exact hBW n ((B n).range_eq (W n) (i := 0 + t n) h1)
  have hdz : ∀ n, HasDerivAt (F n) (W n).mult (z n) := fun n => hFder n _ _ (by
    rw [hbz]; exact (W n).hasDerivAt_return _)
  have hd1 : ∀ n, HasDerivAt (F n) (B n).mult 1 := fun n => hFder n _ _ (by
    rw [mul_one, ← hμ n]; exact (B' n).hasDerivAt_return _)
  have hzT : ∀ n, ‖z n‖ ≤ T := fun n => by
    simp only [z]; rw [norm_div, hb0, div_le_iff₀ (hr0 n)]; exact hT n
  -- limits along an ultrafilter
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hle : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hcpt : ∀ {u : ℕ → ℂ} {R : ℝ}, (∀ n, ‖u n‖ ≤ R) → ∃ x, Tendsto u 𝒰 (𝓝 x) := fun {u R} hu => by
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds (𝒰.map u) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' fun n => mem_closedBall_zero_iff.2 (hu n))
    exact ⟨x, hx⟩
  obtain ⟨ξ, hξ⟩ := hcpt hμ2
  obtain ⟨ζ, hζ⟩ := hcpt (u := fun n => (W n).mult) (R := 2) fun n => by
    have := hW n; rw [abs_lt] at this; linarith [hε2 n]
  obtain ⟨x, hx⟩ := hcpt hzT
  have hone : ∀ {u : ℕ → ℂ} {y : ℂ}, Tendsto u 𝒰 (𝓝 y) → (∀ n, |‖u n‖ - 1| < ε n) → ‖y‖ = 1 :=
      fun {u y} h1 h2 => by
    have h3 : Tendsto (fun n => ‖u n‖ - 1) atTop (𝓝 0) := squeeze_zero_norm (fun n => (h2 n).le) hε
    have h4 := tendsto_nhds_unique (h1.norm.sub_const 1) (h3.mono_left hle)
    linarith
  have hξ1 := hone hξ hB
  have hζ1 := hone hζ hW
  have hξn : ξ ≠ 1 := by
    have h1 : δ ≤ ‖ξ - 1‖ := ge_of_tendsto (hξ.sub_const 1).norm (.of_forall hBδ)
    rintro rfl; rw [sub_self, norm_zero] at h1; linarith
  set H : ℕ → ℂ → ℂ := fun n z => F n z - (1 + (B n).mult / 2 * (z ^ 2 - 1))
  have hH : TendstoLocallyUniformlyOn H (fun _ => 0) 𝒰 univ := by
    have h1 : TendstoLocallyUniformly H (fun _ => 0) atTop := hconv.congr fun n z => by simp only
        [H, F, hμ, b]
    rw [tendstoLocallyUniformlyOn_univ]
    exact fun u hu y => by obtain ⟨t, ht, h⟩ := h1 u hu y; exact ⟨t, ht, hle h⟩
  have hHd : ∀ n z m, HasDerivAt (F n) m z → HasDerivAt (H n) (m - (B n).mult * z) z :=
      fun n z m h => by
    have h1 := h.sub ((((hasDerivAt_pow 2 z).sub_const 1).const_mul ((B n).mult / 2)).const_add 1)
    convert! h1 using 1; push_cast; ring
  have hHdd : ∀ n, Differentiable ℂ (H n) := fun n z => (hHd n z _ (hFd n
      z).hasDerivAt).differentiableAt
  -- the limit equations
  have l1 : Tendsto (fun n => H n (z n)) 𝒰 (𝓝 0) :=
    hH.tendsto_comp continuousWithinAt_const (mem_univ x) (by rwa [nhdsWithin_univ])
  have l2 : Tendsto (fun n => deriv (H n) (z n)) 𝒰 (𝓝 0) := by
    have h1 := hH.deriv (.of_forall fun n => (hHdd n).differentiableOn) isOpen_univ
    have h2 := h1.tendsto_comp (g := z) (x := x) (by simp only [deriv_const']; exact
        continuousWithinAt_const) (mem_univ x) (by rwa [nhdsWithin_univ])
    simpa using h2
  have e1 : x - (1 + ξ / 2 * (x ^ 2 - 1)) = 0 := by
    refine tendsto_nhds_unique (hx.sub (((hξ.div_const 2).mul ((hx.pow 2).sub_const 1)).const_add
        1)) (l1.congr fun n => ?_)
    simp only [H, hFz]
  have e2 : ζ - ξ * x = 0 := by
    refine tendsto_nhds_unique (hζ.sub (hξ.mul hx)) (l2.congr fun n => ?_)
    exact (hHd n _ _ (hdz n)).deriv
  have hx1 : ‖x‖ = 1 := by
    have : ζ = ξ * x := by linear_combination e2
    rw [this, norm_mul, hξ1, one_mul] at hζ1; exact hζ1
  have hfac : (x - 1) * (2 - ξ * (x + 1)) = 0 := by linear_combination 2 * e1
  rcases mul_eq_zero.1 hfac with h | h
  · -- the limit is `1`
    have hx' : x = 1 := by linear_combination h
    subst hx'
    have h3 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ y ∈ closedBall (1 : ℂ) 1, dist (0 : ℂ) (H n y) < 1 :=
      NT.unif_of_compact isOpen_univ hH (isCompact_closedBall _ _) (subset_univ _) one_pos
    have h4 : ∀ᶠ n in (𝒰 : Filter ℕ), δ ≤ 8 * ‖z n - 1‖ := by
      filter_upwards [h3, hx.eventually (ball_mem_nhds 1 one_pos)] with n hn hzn
      have h5 := fixed_sep (F := F n) (M := 4) one_pos (hFd n).differentiableOn (fun y hy => by
        have h6 := hn y (ball_subset_closedBall hy)
        rw [dist_zero_left] at h6
        have h7 : ‖y - 1‖ ≤ 1 := (mem_ball_iff_norm.1 hy).le
        have h8 : ‖y + 1‖ ≤ 3 := by
          calc ‖y + 1‖ = ‖(y - 1) + 2‖ := by ring_nf
            _ ≤ ‖y - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
            _ ≤ _ := by rw [Complex.norm_ofNat]; linarith
        have h9 : F n y - 1 = H n y + (B n).mult / 2 * ((y - 1) * (y + 1)) := by simp only [H]; ring
        rw [h9]
        refine (norm_add_le _ _).trans ?_
        have h10 : ‖(B n).mult / 2 * ((y - 1) * (y + 1))‖ ≤ 1 * (1 * 3) := by
          rw [norm_mul, norm_mul, norm_div, Complex.norm_ofNat]
          have := hμ2 n
          gcongr
          linarith
        linarith) (hF1 n) hzn (hFz n) (hz1 n)
      rw [(hd1 n).deriv] at h5
      have := hBδ n
      linarith
    have h5 : δ ≤ 8 * ‖(1 : ℂ) - 1‖ := ge_of_tendsto ((hx.sub_const 1).norm.const_mul 8) h4
    rw [sub_self, norm_zero, mul_zero] at h5; linarith
  · -- the other fixed point has modulus `> 1`
    have h3 : ξ * x = 2 - ξ := by linear_combination -h
    have h4 : ‖2 - ξ‖ = 1 := by rw [← h3, norm_mul, hξ1, hx1, one_mul]
    have h5 : Complex.normSq (2 - ξ) = 1 := by rw [Complex.normSq_eq_norm_sq, h4]; norm_num
    have h6 : Complex.normSq ξ = 1 := by rw [Complex.normSq_eq_norm_sq, hξ1]; norm_num
    rw [Complex.normSq_apply] at h5 h6
    simp at h5
    have h7 : ξ.re = 1 := by nlinarith
    have h8 : ξ.im = 0 := by rw [h7] at h6; nlinarith
    exact hξn (Complex.ext h7 h8)

/-- **Lemma 8.2**, the claim in "The spacings", quantitatively and for any two points of the
cycle: some critical value
`z_i`, `1 ≤ i ≤ p`, is within `R |b_{k'} - b_k|` of `b_k`. -/
lemma crit_near {δ : ℝ} (hδ : 0 < δ) : ∃ R : ℝ, 0 < R ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p]
    (B : Cycle c p),
    ‖B.mult‖ ≤ 2 → δ ≤ ‖B.mult - 1‖ → ∀ k k', k ≠ k' → ∃ i, 1 ≤ i ∧ i ≤ p ∧ ‖crit c i - B.b k‖ < R
        * ‖B.b k' - B.b k‖ := by
  obtain ⟨L₀, hL₀, hid⟩ := Near.near_id le_rfl (show 0 < δ / 4 by positivity)
  refine ⟨max L₀ 9, by positivity, fun c p _ B hμ2 hμ1 k k' hkk => ?_⟩
  by_contra! hno
  set R := max L₀ 9
  have hR : 0 < R := by positivity
  set α := B.b k' - B.b k
  have hα : α ≠ 0 := sub_ne_zero.2 fun h => hkk (B.inj h).symm
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  obtain ⟨G, g1, g2, g3⟩ := NT.exists_inverse_branch c (a := B.b k) (R := R * ‖α‖) (by positivity)
      p (B.b k)
    (fun j h1 h2 h => by
      have := hno j h1 h2
      rw [mem_ball_iff_norm] at h; exact absurd h (not_lt.2 this)) (by
      rw [B.iterate_period]; exact mem_ball_self (by positivity))
  rw [B.iterate_period] at g3
  set I : ℂ → ℂ := fun z => (G (α * z + B.b k) - B.b k) / α
  have hΨ : ∀ z ∈ ball (0 : ℂ) R, α * z + B.b k ∈ ball (B.b k) (R * ‖α‖) := fun z hz => by
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hz) hαn
  have hIG : ∀ z, α * I z + B.b k = G (α * z + B.b k) := fun z => by simp only [I]; field_simp; ring
  have hId : DifferentiableOn ℂ I (ball 0 R) := ((g1.comp (by fun_prop) hΨ).sub_const _).div_const _
  have hIr : ∀ z ∈ ball (0 : ℂ) R, (f c)^[p] (α * I z + B.b k) = α * z + B.b k := fun z hz => by
    rw [hIG, g2 _ (hΨ z hz)]
  have hI0 : I 0 = 0 := by simp only [I, mul_zero, zero_add]; rw [g3, sub_self, zero_div]
  have hIi : InjOn I (ball 0 R) := fun u hu v hv e =>
    inj_of_right (c := c) (γ := B.b k) hα (j := p) (g := fun z => α * I z + B.b k)
        hIr hu hv (by simp only [e])
  have h00 := mem_ball_self (x := (0 : ℂ)) hR
  have hd : deriv I 0 = B.mult⁻¹ := deriv_inverse (γ := B.b k) hα
    ((hId.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt)
    (by rw [hI0, mul_zero, zero_add]; exact B.hasDerivAt_return _)
    (by filter_upwards [isOpen_ball.mem_nhds h00] with z hz using hIr z hz)
  have hμ0 : B.mult ≠ 0 := fun h => by
    have := Koebe.deriv_ne_zero_of_injOn isOpen_ball hId hIi h00
    rw [hd, h, inv_zero] at this; exact this rfl
  have hμn : 0 < ‖B.mult‖ := norm_pos_iff.2 hμ0
  -- `I` takes the value `1`, at `1`
  have hq := koebe.quarter hR hId hIi
  rw [hI0, hd, norm_inv] at hq
  obtain ⟨x, hx, hx1⟩ := hq (show (1 : ℂ) ∈ _ by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ (by norm_num), ← div_eq_mul_inv, lt_div_iff₀ hμn]
    have : 9 ≤ R := le_max_right _ _
    linarith)
  have h1 := hIr x hx
  rw [hx1, mul_one, sub_add_cancel, B.iterate_period] at h1
  have hx' : x = 1 := by
    have h2 : α * x = α * 1 := by linear_combination -h1
    exact mul_left_cancel₀ hα h2
  rw [hx'] at hx1
  have h2 := (hid I R (le_max_left _ _) hId hIi hI0 hx1).1
  rw [hd] at h2
  have h3 : B.mult⁻¹ - 1 = -(B.mult - 1) / B.mult := by field_simp; ring
  rw [h3, norm_div, norm_neg, div_le_iff₀ hμn] at h2
  have h4 : δ / 4 * ‖B.mult‖ ≤ δ / 4 * 2 := by gcongr
  linarith

/-- **Lemma 8.2(b)**, one direction. -/
lemma separation {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] (B : Cycle c p) (W : Cycle c q)
    (hp : 2 ≤ p) (hqp : q ∣ p)
    (hne : range B.b ≠ range W.b) {δ ρ C : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (h51 : P51 B ρ C)
        (h1 : δ ≤ ‖B.mult - 1‖)
    (i : ZMod p) (j : ZMod q) : min ρ (δ * ρ ^ 2) * B.sp i ≤ ‖W.b j - B.b i‖ := by
  have hs := B.sp_pos hp i
  have hwb : W.b j ≠ B.b i := fun h => hne (B.range_eq W h.symm)
  by_cases hz : W.b j ∈ ball (B.b i) (ρ * B.sp i)
  · have hW : (f c)^[p] (W.b j) = W.b j := by
      obtain ⟨m, rfl⟩ := hqp
      rw [W.iterate_b]; congr 1; simp
    have h2 := fixed_sep (F := (f c)^[p]) (M := B.sp i / 3) (by positivity)
        (differentiable_iterate c p).differentiableOn
      (fun z hz => by
        have := (h51 i p NeZero.one_le le_rfl).1.2.1 hz
        rw [CharP.cast_eq_zero, add_zero, mem_ball_iff_norm] at this
        exact this.le) (B.iterate_period i) hz hW hwb
    rw [(B.hasDerivAt_return i).deriv] at h2
    have h3 : δ * (ρ * B.sp i) ^ 2 ≤ 2 * (B.sp i / 3) * ‖W.b j - B.b i‖ :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
    have h4 : δ * ρ ^ 2 * B.sp i ≤ ‖W.b j - B.b i‖ := by
      refine le_of_mul_le_mul_left ?_ hs
      have := norm_nonneg (W.b j - B.b i)
      nlinarith
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans h4
  · rw [mem_ball_iff_norm, not_lt] at hz
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le).trans hz

/-- **Lemma 8.2(a)**, one direction of the comparison of spacings, from the comparison of moduli. -/
lemma spacing_le {c : ℂ} {p : ℕ} [NeZero p] (B W : Cycle c p) (hp : 2 ≤ p) {α C R : ℝ}
    (hα : 0 < α) (hC : 1 ≤ C)
    (hr : α * W.rad ≤ B.rad) (hW0 : 0 < W.rad)
    (hBa : ∀ j, 1 ≤ j → j ≤ p → ‖critProd c j‖ * B.rad ^ 2 ≤ C * B.sig j)
    (hWa : ∀ j, 1 ≤ j → j ≤ p → C⁻¹ * W.sig j ≤ ‖critProd c j‖ * W.rad ^ 2)
    (hWc : ∀ j, 1 ≤ j → j ≤ p → ∃ i, C⁻¹ * W.sp i ≤ W.sig j)
    (hnear : ∀ k k', k ≠ k' → ∃ i, 1 ≤ i ∧ i ≤ p ∧ ‖crit c i - B.b k‖ < R * ‖B.b k' - B.b k‖) :
    W.spMin ≤ C ^ 3 * R / α ^ 2 * B.spMin := by
  have hC0 : 0 < C := by linarith
  obtain ⟨k, hk⟩ := B.exists_spMin
  obtain ⟨k', hkk, hk'⟩ := B.exists_sp hp k
  obtain ⟨j, h1, h2, h3⟩ := hnear k k' hkk
  obtain ⟨i, hi⟩ := hWc j h1 h2
  rw [norm_sub_rev (B.b k'), ← hk', hk] at h3
  have a1 : B.sig j ≤ R * B.spMin := (B.sig_le k j).trans h3.le
  have a2 : W.sp i ≤ C * W.sig j := by rwa [inv_mul_le_iff₀ hC0] at hi
  have a3 : W.sig j ≤ C * (‖critProd c j‖ * W.rad ^ 2) := by have := hWa j h1 h2; rwa
      [inv_mul_le_iff₀ hC0] at this
  have a4 : α ^ 2 * W.rad ^ 2 ≤ B.rad ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hr 2
  have a5 := hBa j h1 h2
  have a6 : α ^ 2 * (‖critProd c j‖ * W.rad ^ 2) ≤ C * (R * B.spMin) := by
    calc α ^ 2 * (‖critProd c j‖ * W.rad ^ 2) = ‖critProd c j‖ * (α ^ 2 * W.rad ^ 2) := by ring
      _ ≤ ‖critProd c j‖ * B.rad ^ 2 := by gcongr
      _ ≤ C * B.sig j := a5
      _ ≤ _ := by gcongr
  have a7 : ‖critProd c j‖ * W.rad ^ 2 ≤ C * (R * B.spMin) / α ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc W.spMin ≤ W.sp i := W.spMin_le i
    _ ≤ C * W.sig j := a2
    _ ≤ C * (C * (‖critProd c j‖ * W.rad ^ 2)) := by gcongr
    _ ≤ C * (C * (C * (R * B.spMin) / α ^ 2)) := by gcongr
    _ = _ := by ring

/-- **Lemma 8.2**, boundedness of `L_B`. -/
lemma ratio_bounded (h26 : Prop26) (h42 : Cor42) {δ : ℝ} (hδ : 0 < δ) (c : ℕ → ℂ) (p : ℕ → ℕ)
    [∀ n, NeZero (p n)]
    (B W : ∀ n, Cycle (c n) (p n)) (hp : ∀ n, 2 ≤ p n) (hBW : ∀ n, range (B n).b ≠ range (W n).b)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε2 : ∀ n, ε n ≤ 1 / 2) (hB : ∀ n, |‖(B n).mult‖ -
        1| < ε n)
    (hW : ∀ n, |‖(W n).mult‖ - 1| < ε n) (hBδ : ∀ n, δ ≤ ‖(B n).mult - 1‖) (hWδ : ∀ n,
        δ ≤ ‖(W n).mult - 1‖) :
    ∃ K : ℝ, ∀ᶠ n in atTop, (B n).ratio ≤ K := by
  by_contra! hK
  -- `L_B → ∞` along `ψ`
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_forall_of_frequently (P := fun (m n : ℕ) => (m : ℝ)
      < (B n).ratio) fun m =>
    (hK m).mono fun n hn => hn
  have hL : Tendsto (fun n => (B (ψ n)).ratio) atTop atTop :=
    tendsto_atTop_mono (fun n => (hψ' n).le) tendsto_natCast_atTop_atTop
  -- so `r_W / r_B → ∞` along `ψ`
  have key : ∀ T : ℝ, ∀ᶠ n in atTop, T * (B (ψ n)).rad < (W (ψ n)).rad := fun T => by
    by_contra hT
    rw [not_eventually] at hT
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hT
    choose i hi using fun n => (W n).exists_rad
    exact moduli h26 hδ (fun n => c (ψ (φ n))) (fun n => p (ψ (φ n))) (fun n => B (ψ (φ n)))
        (fun n => W (ψ (φ n)))
      (fun n => hp _) (fun n => hBW _) (hε.comp (hψ.comp hφ).tendsto_atTop) (fun n => hε2 _)
          (fun n => hB _)
      (fun n => hW _) (fun n => hBδ _) (hL.comp hφ.tendsto_atTop) T (fun n => i _) fun n => by
        rw [hi]; exact not_lt.1 (hφ' n)
  have hB0 : ∀ n, 0 < (B n).rad := fun n => (B n).rad_pos ((B n).mult_ne_zero_of_near ((hε2
      n).trans (by norm_num)) (hB n))
  have hW0 : ∀ n, 0 < (W n).rad := fun n => (W n).rad_pos ((W n).mult_ne_zero_of_near ((hε2
      n).trans (by norm_num)) (hW n))
  by_cases hLW : Tendsto (fun n => (W (ψ n)).ratio) atTop atTop
  · -- symmetric argument
    have hr : ∃ᶠ n in atTop, (B (ψ n)).rad ≤ 1 * (W (ψ n)).rad := by
      refine ((key 1).mono fun n hn => ?_).frequently
      linarith
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hr
    choose i hi using fun n => (B n).exists_rad
    exact moduli h26 hδ (fun n => c (ψ (φ n))) (fun n => p (ψ (φ n))) (fun n => W (ψ (φ n)))
        (fun n => B (ψ (φ n)))
      (fun n => hp _) (fun n => (hBW _).symm) (hε.comp (hψ.comp hφ).tendsto_atTop)
          (fun n => hε2 _) (fun n => hW _)
      (fun n => hB _) (fun n => hWδ _) (hLW.comp hφ.tendsto_atTop) 1 (fun n => i _) fun n => by
        rw [hi]; exact hφ' n
  · rw [Filter.tendsto_atTop] at hLW
    push Not at hLW
    obtain ⟨K, hK⟩ := hLW
    obtain ⟨ε₀, α, hε₀, -, hα, h42⟩ := h42 δ (max K 1) hδ (le_max_right _ _)
    obtain ⟨n, h1, h2, h3⟩ := (hK.and_eventually ((key α⁻¹).and
      ((hε.comp hψ.tendsto_atTop).eventually_lt_const hε₀))).exists
    obtain ⟨i, hi⟩ := (B (ψ n)).exists_rad
    have h4 := h42 _ _ (W (ψ n)) ⟨hp _, (hW _).trans h3, hWδ _, h1.le.trans (le_max_left _ _)⟩
        _ (B (ψ n)) le_rfl
      (hBW _) i
    rw [hi] at h4
    rw [inv_mul_lt_iff₀ hα] at h2
    linarith

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-- Proposition 8.1 for fixed points: `μ + λ = 2`. -/
lemma twins_one {c : ℂ} (B W : Cycle c 1) (hne : range B.b ≠ range W.b) : B.mult + W.mult = 2 := by
  have hB : B.b 0 = f c (B.b 0) := by have := B.iterate_period 0; simpa using this.symm
  have hW : W.b 0 = f c (W.b 0) := by have := W.iterate_period 0; simpa using this.symm
  have hbw : B.b 0 ≠ W.b 0 := fun h => hne (B.range_eq W h)
  have e1 : B.mult = 2 * B.b 0 := by rw [Cycle.mult]; exact Fintype.prod_subsingleton _ 0
  have e2 : W.mult = 2 * W.b 0 := by rw [Cycle.mult]; exact Fintype.prod_subsingleton _ 0
  rw [f_eq] at hB hW
  have h1 : (B.b 0 - W.b 0) * (B.b 0 + W.b 0 - 1) = 0 := by linear_combination hW - hB
  have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hbw)
  rw [e1, e2]; linear_combination 2 * h2

lemma twins_one_bound {c : ℂ} (B W : Cycle c 1) (hne : range B.b ≠ range W.b) {η : ℝ}
    (h1 : ‖B.mult‖ < 1 + η) (h2 : ‖W.mult‖ < 1 + η) : ‖B.mult - 1‖ ^ 2 ≤ 2 * η + η ^ 2 := by
  have h := twins_one B W hne
  set u := B.mult - 1
  have e1 : B.mult = 1 + u := by simp only [u]; ring
  have e2 : W.mult = 1 - u := by simp only [u]; linear_combination h
  rw [e1] at h1
  rw [e2] at h2
  have h3 := parallelogram_law_with_norm ℝ (1 : ℂ) u
  rw [norm_one] at h3
  nlinarith [norm_nonneg (1 + u), norm_nonneg (1 - u)]

/-- **End of the proof of Proposition 8.1**: there is no sequence of pairs of distinct cycles of
one period `≥ 2` with
nearly neutral multipliers away from `1`. The names are chosen so that `|μ'/μ| ≤ |λ'/λ|`. -/
theorem no_twin_sequence (h26 : Prop26) (h42 : Cor42) (h44 : Prop44) (h51 : Prop51) {δ : ℝ}
    (hδ : 0 < δ)
    (c : ℕ → ℂ) (p : ℕ → ℕ) [∀ n, NeZero (p n)]
    (B W : ∀ n, Cycle (c n) (p n)) (hp : ∀ n, 2 ≤ p n) (hBW : ∀ n, range (B n).b ≠ range (W n).b)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε2 : ∀ n, ε n ≤ 1 / 2) (hB : ∀ n, |‖(B n).mult‖ -
        1| < ε n)
    (hW : ∀ n, |‖(W n).mult‖ - 1| < ε n) (hBδ : ∀ n, δ ≤ ‖(B n).mult - 1‖) (hWδ : ∀ n,
        δ ≤ ‖(W n).mult - 1‖)
    (hord : ∀ n, ‖(B n).dmult / (B n).mult‖ ≤ ‖(W n).dmult / (W n).mult‖) : False := by
  obtain ⟨K₁, hK₁⟩ := ratio_bounded h26 h42 hδ c p B W hp hBW hε hε2 hB hW hBδ hWδ
  obtain ⟨K₂, hK₂⟩ := ratio_bounded h26 h42 hδ c p W B hp (fun n => (hBW n).symm)
      hε hε2 hW hB hWδ hBδ
  set K := max 1 (max K₁ K₂)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨ε₂, α, hε₂, hε₂', hα, h42⟩ := h42 δ K hδ hK
  obtain ⟨ε₄, h, C, hε₄, hε₄', hh, hC, h44'⟩ := h44 δ K hδ hK
  obtain ⟨ρ, C', hρ, hC', h51'⟩ := h51 K hK
  obtain ⟨R, hR, hnear⟩ := crit_near hδ
  -- a subsequence on which `μ_n` converges and everything holds
  have hbdd : ∀ n, (B n).mult ∈ closedBall (0 : ℂ) 2 := fun n => by
    rw [mem_closedBall_zero_iff]
    have := hB n; rw [abs_lt] at this; linarith [hε2 n]
  obtain ⟨ξ, -, φ₀, hφ₀, hlim⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hbdd
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hφ₀.tendsto_atTop.eventually ((hK₁.and hK₂).and
    ((hε.eventually_lt_const hε₂).and (hε.eventually_lt_const hε₄))))
  obtain ⟨φ, hφt, hφlim, hφ⟩ : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun n => (B (φ n)).mult) atTop (𝓝 ξ) ∧ ∀ n, ((B (φ n)).ratio ≤ K₁ ∧ (W (φ n)).ratio
          ≤ K₂) ∧
        ε (φ n) < ε₂ ∧ ε (φ n) < ε₄ :=
    ⟨fun n => φ₀ (n + n₀), hφ₀.tendsto_atTop.comp (tendsto_add_atTop_nat n₀), hlim.comp
        (tendsto_add_atTop_nat n₀),
      fun n => hn₀ _ (by omega)⟩
  have HB : ∀ n, (B (φ n)).H (ε (φ n)) δ K := fun n =>
    ⟨hp _, hB _, hBδ _, (hφ n).1.1.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have HW : ∀ n, (W (φ n)).H (ε (φ n)) δ K := fun n =>
    ⟨hp _, hW _, hWδ _, (hφ n).1.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hB0 : ∀ n, (B n).mult ≠ 0 := fun n => (B n).mult_ne_zero_of_near ((hε2 n).trans (by
      norm_num)) (hB n)
  have hW0 : ∀ n, (W n).mult ≠ 0 := fun n => (W n).mult_ne_zero_of_near ((hε2 n).trans (by
      norm_num)) (hW n)
  have hB1 : ∀ n, (B n).mult ≠ 1 := fun n => (B n).mult_ne_one_of_away hδ (hBδ n)
  have hW1 : ∀ n, (W n).mult ≠ 1 := fun n => (W n).mult_ne_one_of_away hδ (hWδ n)
  have hn2 : ∀ {μ : ℂ} {n : ℕ}, |‖μ‖ - 1| < ε n → 1 / 2 ≤ ‖μ‖ ∧ ‖μ‖ ≤ 2 := fun {μ n} h => by
    rw [abs_lt] at h; constructor <;> linarith [hε2 n]
  -- comparison of the moduli and of the spacings
  have r1 : ∀ n, α * (W (φ n)).rad ≤ (B (φ n)).rad := fun n => by
    obtain ⟨i, hi⟩ := (B (φ n)).exists_rad
    rw [← hi]
    exact h42 _ _ (W (φ n)) ((HW n).mono (hφ n).2.1.le le_rfl le_rfl) _ (B (φ n)) le_rfl (hBW _) i
  have r2 : ∀ n, α * (B (φ n)).rad ≤ (W (φ n)).rad := fun n => by
    obtain ⟨i, hi⟩ := (W (φ n)).exists_rad
    rw [← hi]
    exact h42 _ _ (B (φ n)) ((HB n).mono (hφ n).2.1.le le_rfl le_rfl) _ (W (φ n))
        le_rfl (hBW _).symm i
  have h44B := fun n => h44' _ _ (B (φ n)) ((HB n).mono (hφ n).2.2.le le_rfl le_rfl)
  have h44W := fun n => h44' _ _ (W (φ n)) ((HW n).mono (hφ n).2.2.le le_rfl le_rfl)
  have s1 : ∀ n, (B (φ n)).spMin ≤ C ^ 3 * R / α ^ 2 * (W (φ n)).spMin := fun n =>
    spacing_le (W (φ n)) (B (φ n)) (hp _) hα hC (r2 n) ((B (φ n)).rad_pos (hB0 _))
      (fun j h1 h2 => (h44W n j h1 h2).1.2) (fun j h1 h2 => (h44B n j h1 h2).1.1)
      (fun j h1 h2 => by obtain ⟨i, -, hi, -⟩ := (h44B n j h1 h2).2.2.1; exact ⟨i, hi⟩)
      (hnear _ _ (W (φ n)) (hn2 (hW _)).2 (hWδ _))
  set A := C ^ 3 * R / α ^ 2
  have hA : 0 < A := by have : 0 < C := by linarith
                        positivity
  have hmB : ∀ n, 0 < (B n).spMin := fun n => (B n).spMin_pos (hp n)
  have hmW : ∀ n, 0 < (W n).spMin := fun n => (W n).spMin_pos (hp n)
  have h51B : ∀ n, P51 (B (φ n)) ρ C' := fun n => h51' δ (1 / 2) hδ (by norm_num)
      le_rfl _ _ _ ((HB n).mono (hε2 _) le_rfl le_rfl)
  have h51W : ∀ n, P51 (W (φ n)) ρ C' := fun n => h51' δ (1 / 2) hδ (by norm_num)
      le_rfl _ _ _ ((HW n).mono (hε2 _) le_rfl le_rfl)
  set m := min ρ (δ * ρ ^ 2)
  have hm : 0 < m := by positivity
  -- the weight
  set β : ℕ → ℂ := fun n => -((B n).dmult / (B n).mult) / ((W n).dmult / (W n).mult)
  have hβ : ∀ n, ‖β n‖ ≤ 1 := fun n => by
    simp only [β]; rw [norm_div, norm_neg]; exact div_le_one_of_le₀ (hord n) (norm_nonneg _)
  have hrel : ∀ n, (B n).dmult / (B n).mult + β n * ((W n).dmult / (W n).mult) = 0 := fun n => by
    by_cases hz : (W n).dmult / (W n).mult = 0
    · have := hord n
      rw [hz, norm_zero] at this
      rw [hz, mul_zero, add_zero]; exact norm_le_zero_iff.1 this
    · simp only [β]; rw [div_mul_cancel₀ _ hz]; ring
  set h₀ := min A⁻¹ (min m (h * A⁻¹))
  have hh₀ : 0 < h₀ := by positivity
  have k1 : ∀ n, h₀ * (B (φ n)).spMin ≤ (W (φ n)).spMin := fun n => by
    have h1 : h₀ * (B (φ n)).spMin ≤ A⁻¹ * (B (φ n)).spMin := mul_le_mul_of_nonneg_right
        (min_le_left _ _) (hmB _).le
    refine h1.trans ?_
    rw [inv_mul_le_iff₀ hA]; exact s1 n
  refine prop_7_2 h44 h51 (K := K) (C₀ := 16 / 3 / (ρ ^ 2 * δ) * A) hδ hK hh₀ (fun n => c (φ n))
      (fun n => p (φ n))
    (fun n => p (φ n)) (fun n => B (φ n)) (fun n => W (φ n)) (hε.comp hφt) HB hφlim (fun n => hBW
        _) (fun n => hW0 _)
    (fun n => hW1 _) (β := fun n => β (φ n)) (fun n => hβ _) (fun n => hrel _) ?_ ?_ ?_ ?_ ?_
  · have h1 : ∀ n, ∫ z, theta (c (φ n)) (fun z => (B (φ n)).Q z + β (φ n) * (W (φ n)).Q z) z =
        2 * π * (Real.log ‖(B (φ n)).mult‖ + ‖β (φ n)‖ * Real.log ‖(W (φ n)).mult‖) := fun n => by
      have := ((B (φ n)).lemma_6_2 (W (φ n)) (hB0 _) (hB1 _) (hW0 _) (hW1 _)
        ((B (φ n)).disjoint_of_ne _ (hBW _)) (βB := 1) (βW := β (φ n))
            (by rw [one_mul]; exact hrel _)).2.2
      simpa only [one_mul, norm_one] using this
    simp only [h1]
    have hlog : ∀ {u : ℕ → ℂ}, (∀ n, |‖u n‖ - 1| < ε n) → Tendsto (fun n => Real.log ‖u (φ n)‖)
        atTop (𝓝 0) := by
      intro u hu
      have h2 : Tendsto (fun n => ‖u n‖ - 1) atTop (𝓝 0) := squeeze_zero_norm (fun n => (hu n).le)
          hε
      have h3 : Tendsto (fun n => ‖u n‖) atTop (𝓝 1) := by simpa using h2.add_const 1
      have h4 := (Real.continuousAt_log one_ne_zero).tendsto.comp (h3.comp hφt)
      rw [Real.log_one] at h4; exact h4
    have h5 : Tendsto (fun n => ‖β (φ n)‖ * Real.log ‖(W (φ n)).mult‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by simpa using (hlog hW).norm)
      rw [norm_mul, norm_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) (hβ _)
    simpa using ((hlog hB).add h5).const_mul (2 * π)
  · intro n i j hij
    exact (k1 n).trans (((W (φ n)).spMin_le i).trans ((W (φ n)).sp_le hij))
  · intro n i j
    have h1 := separation (B (φ n)) (W (φ n)) (hp _) dvd_rfl (hBW _) hδ hρ (h51B n) (hBδ _) j i
    refine le_trans ?_ h1
    exact mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) ((B (φ n)).spMin_le j)
        (hmB _).le hm.le
  · intro n i j h1 h2
    have h3 := (h44W n j h1 h2).2.1 i
    rw [norm_sub_rev]
    refine le_trans ?_ h3
    calc h₀ * (B (φ n)).spMin ≤ h * A⁻¹ * (B (φ n)).spMin :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (hmB _).le
      _ = h * (A⁻¹ * (B (φ n)).spMin) := by ring
      _ ≤ h * (W (φ n)).spMin := mul_le_mul_of_nonneg_left (by rw [inv_mul_le_iff₀ hA]; exact s1 n)
        hh.le
      _ ≤ _ := mul_le_mul_of_nonneg_left ((W (φ n)).spMin_le i) hh.le
  · intro n i
    have h1 := (W (φ n)).a_bound' (hp _) hδ hρ (h51W n) (hn2 (hW _)).1 (hWδ _) i
    rw [norm_mul]
    calc ‖β (φ n)‖ * ‖(W (φ n)).a i‖ * (B (φ n)).spMin ≤ 1 * ‖(W (φ n)).a i‖ * (A * (W (φ n)).sp
        i) := by
          have h2 := (s1 n).trans (mul_le_mul_of_nonneg_left ((W (φ n)).spMin_le i) hA.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hβ _) (norm_nonneg _)) h2 (hmB _).le (by
              positivity)
      _ = ‖(W (φ n)).a i‖ * (W (φ n)).sp i * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hA.le

/-- **Proposition 8.1** of [Jas26d], `d = 2`, from (2.6), Corollary 4.2, Propositions 4.4 and 5.1.
-/
theorem prop_8_1 (h26 : Prop26) (h42 : Cor42) (h44 : Prop44) (h51 : Prop51) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p] (B W : Cycle c p), |‖B.mult‖ - 1| < η₁ →
        |‖W.mult‖ - 1| < η₁ →
      δ ≤ ‖B.mult - 1‖ → δ ≤ ‖W.mult - 1‖ → range B.b = range W.b := by
  by_contra! H
  have H' : ∀ n : ℕ, ∃ (c : ℂ) (p : ℕ) (_ : NeZero p) (B W : Cycle c p), (|‖B.mult‖ - 1| < 1 / ((n
      : ℝ) + 2) ∧
      |‖W.mult‖ - 1| < 1 / ((n : ℝ) + 2)) ∧ (δ ≤ ‖B.mult - 1‖ ∧ δ ≤ ‖W.mult - 1‖)
          ∧ range B.b ≠ range W.b ∧
      ‖B.dmult / B.mult‖ ≤ ‖W.dmult / W.mult‖ := fun n => by
    obtain ⟨c, p, hp, B, W, h1, h2, h3, h4, h5⟩ := H (1 / ((n : ℝ) + 2)) (by positivity)
    rcases le_total ‖B.dmult / B.mult‖ ‖W.dmult / W.mult‖ with h | h
    · exact ⟨c, p, hp, B, W, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h⟩
    · exact ⟨c, p, hp, W, B, ⟨h2, h1⟩, ⟨h4, h3⟩, h5.symm, h⟩
  choose c p hp B W h1 h2 h3 h4 using H'
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    push_cast; ring
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ 1 / 2 := fun n => by
    apply one_div_le_one_div_of_le <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  -- period one happens only finitely often
  have hp2 : ∀ᶠ n in atTop, 2 ≤ p n := by
    have hs : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 2)) + (1 / ((n : ℝ) + 2)) ^ 2) atTop (𝓝 0)
        := by
      simpa using (hε.const_mul 2).add (hε.pow 2)
    filter_upwards [hs.eventually_lt_const (show 0 < δ ^ 2 by positivity)] with n hn
    by_contra hlt
    have h5 := NeZero.one_le (n := p n)
    have h6 : p n = 1 := by omega
    have key : ∀ (q : ℕ) (_ : NeZero q) (B' W' : Cycle (c n) q), q = 1 → range B'.b ≠ range W'.b →
        ‖B'.mult‖ < 1 + 1 / ((n : ℝ) + 2) → ‖W'.mult‖ < 1 + 1 / ((n : ℝ) + 2) → δ ≤ ‖B'.mult - 1‖
            → False := by
      rintro q _ B' W' rfl a1 a2 a3 a4
      have a5 := twins_one_bound B' W' a1 a2 a3
      have a6 := pow_le_pow_left₀ hδ.le a4 2
      linarith
    have b1 := (h1 n).1
    have b2 := (h1 n).2
    rw [abs_lt] at b1 b2
    exact key (p n) (hp n) (B n) (W n) h6 (h3 n) (by linarith) (by linarith) (h2 n).1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hp2
  exact no_twin_sequence h26 h42 h44 h51 hδ (fun n => c (n + n₀)) (fun n => p (n + n₀))
      (fun n => B (n + n₀))
    (fun n => W (n + n₀)) (fun n => hn₀ _ (by omega)) (fun n => h3 _) ((tendsto_add_atTop_iff_nat
        n₀).2 hε)
    (fun n => hle _) (fun n => (h1 _).1) (fun n => (h1 _).2) (fun n => (h2 _).1) (fun n => (h2
        _).2) fun n => h4 _

/-- **Theorem 1.1 (no twins)** of [Jas26d], `d = 2`, from (2.6), Corollary 4.2, Propositions 4.4
and 5.1. -/
theorem no_twins (h26 : Prop26) (h42 : Cor42) (h44 : Prop44) (h51 : Prop51) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ¬ ∃ (c : ℂ) (p : ℕ) (_ : NeZero p) (B W : Cycle c p), range B.b ≠ range W.b ∧
      (∃ ξ : ℂ, ‖ξ‖ = 1 ∧ δ ≤ ‖ξ - 1‖ ∧ ‖B.mult - ξ‖ < η) ∧ ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ δ ≤ ‖ξ - 1‖ ∧
          ‖W.mult - ξ‖ < η := by
  obtain ⟨η₁, hη₁, h⟩ := prop_8_1 h26 h42 h44 h51 (δ / 2) (by positivity)
  refine ⟨min η₁ (δ / 2), by positivity, ?_⟩
  rintro ⟨c, p, hp, B, W, hne, ⟨ξ, x1, x2, x3⟩, ⟨ζ, z1, z2, z3⟩⟩
  have key : ∀ {μ ξ : ℂ}, ‖ξ‖ = 1 → δ ≤ ‖ξ - 1‖ → ‖μ - ξ‖ < min η₁ (δ / 2) → |‖μ‖ - 1| < η₁ ∧ δ /
      2 ≤ ‖μ - 1‖ := by
    intro μ ξ h1 h2 h3
    constructor
    · rw [← h1]; exact (abs_norm_sub_norm_le μ ξ).trans_lt (h3.trans_le (min_le_left _ _))
    · have h4 := h3.trans_le (min_le_right _ _)
      have h5 : ‖ξ - 1‖ ≤ ‖μ - ξ‖ + ‖μ - 1‖ := by
        rw [norm_sub_rev μ ξ]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  exact hne (h c p B W (key x1 x2 x3).1 (key z1 z2 z3).1 (key x1 x2 x3).2 (key z1 z2 z3).2)

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-! ## Section 9: the curve of cycles -/

/-- **Lemma 9.1**, last sentence: `|μ| < 2` implies `|c| < 4` and `B ⊂ D(0, 3)`. -/
lemma cycle_bound {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (h : ‖B.mult‖ < 2) : ‖c‖ < 4 ∧ ∀ i,
    ‖B.b i‖ < 3 := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => ‖B.b i‖
  set R := ‖B.b i₀‖
  have hR0 : 0 ≤ R := norm_nonneg _
  have h1 : ∀ i, B.b i ^ 2 = B.b (i + 1) - c := fun i => by rw [B.step, f_eq]; ring
  have h2 : R ^ 2 ≤ R + ‖c‖ := by
    rw [← norm_pow, h1]; exact (norm_sub_le _ _).trans (add_le_add_left (hi₀ _) _)
  have hc : ‖c‖ < 4 := by
    by_contra hc
    push Not at hc
    have h3 : R < ‖c‖ - 1 := by
      by_contra h3; push Not at h3; nlinarith
    have h4 : ∀ i, 1 ≤ ‖B.b i‖ := fun i => by
      have h5 : ‖c‖ - R ≤ ‖B.b i‖ ^ 2 := by
        rw [← norm_pow, h1, norm_sub_rev]
        exact (sub_le_sub_left (hi₀ _) _).trans (norm_sub_norm_le _ _)
      nlinarith [norm_nonneg (B.b i)]
    have h5 : (2 : ℝ) ≤ ‖B.mult‖ := by
      rw [Cycle.mult, norm_prod]
      calc (2 : ℝ) = ∏ i : ZMod p, if i = 0 then 2 else 1 := by rw [Finset.prod_ite_eq']; simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> norm_num) fun i _ => by
          rw [norm_mul, Complex.norm_ofNat]
          have := h4 i
          split_ifs <;> linarith
    linarith
  exact ⟨hc, fun i => (hi₀ i).trans_lt (by nlinarith)⟩

lemma mult_eq_of_range {c : ℂ} {p : ℕ} [NeZero p] {B W : Cycle c p} (h : range B.b = range W.b)
    : B.mult = W.mult := by
  classical
  have key : ∀ B : Cycle c p, B.mult = ∏ z ∈ Finset.univ.image B.b, 2 * z := fun B => by
    rw [Finset.prod_image fun i _ j _ e => B.inj e]; rfl
  rw [key B, key W]
  congr 1
  apply Finset.coe_injective
  simp [h]

/-- **Lemma 9.1**, properness: cycles of period `p` with `|μ| < 2` and `|μ - 1| ≥ δ` have
convergent subsequences,
and the limit is a cycle of exact period `p`. -/
theorem cycle_compact {p : ℕ} [NeZero p] {δ : ℝ} (hδ : 0 < δ) {c : ℕ → ℂ} (B : ∀ n, Cycle (c n) p)
    (h2 : ∀ n, ‖(B n).mult‖ < 2) (h1 : ∀ n, δ ≤ ‖(B n).mult - 1‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (c₀ : ℂ) (B₀ : Cycle c₀ p), Tendsto (c ∘ φ) atTop (𝓝 c₀) ∧
      Tendsto (fun n => (B (φ n)).mult) atTop (𝓝 B₀.mult) := by
  have hK : IsCompact (closedBall (0 : ℂ) 4 ×ˢ Set.pi univ fun _ : ZMod p => closedBall (0 : ℂ) 3)
      :=
    (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  obtain ⟨⟨c₀, b⟩, -, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun n => (c n, (B n).b)) fun n =>
    ⟨mem_closedBall_zero_iff.2 (cycle_bound _ (h2 n)).1.le, fun i _ => mem_closedBall_zero_iff.2
        ((cycle_bound _ (h2 n)).2 i).le⟩
  have lc : Tendsto (c ∘ φ) atTop (𝓝 c₀) := (continuous_fst.tendsto _).comp hl
  have lb : ∀ i, Tendsto (fun n => (B (φ n)).b i) atTop (𝓝 (b i)) := fun i =>
    ((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto _).comp hl)
  have hstep : ∀ i, b (i + 1) = f c₀ (b i) := fun i => by
    refine tendsto_nhds_unique (lb (i + 1)) ?_
    have : Tendsto (fun n => (B (φ n)).b i ^ 2 + c (φ n)) atTop (𝓝 (b i ^ 2 + c₀)) :=
        ((lb i).pow 2).add lc
    exact this.congr fun n => ((B (φ n)).step i).symm
  -- a uniform bound for the returns
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 4).prod (isCompact_closedBall (0 : ℂ)
      4)).exists_bound_of_continuousOn
    (f := fun u : ℂ × ℂ => (f u.1)^[p] u.2) (contDiff_iterate p).continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) (by simp))
  have hinj : Injective b := fun i j hij => by
    by_contra hne
    have h3 : Tendsto (fun n => (B (φ n)).b i - (B (φ n)).b j) atTop (𝓝 0) := by
      have := (lb i).sub (lb j); rwa [hij, sub_self] at this
    have h4 : ∀ᶠ n in atTop, δ ≤ 2 * (M + 3) * ‖(B (φ n)).b i - (B (φ n)).b j‖ := by
      filter_upwards [h3.eventually (ball_mem_nhds 0 one_pos)] with n hn
      have hb := cycle_bound _ (h2 (φ n))
      have h5 := fixed_sep (F := (f (c (φ n)))^[p]) (b := (B (φ n)).b j) (z := (B (φ n)).b i)
          (M := M + 3) one_pos
        (differentiable_iterate _ _).differentiableOn (fun z hz => by
          refine (norm_sub_le _ _).trans (add_le_add (hM (c (φ n), z) ⟨mem_closedBall_zero_iff.2
              hb.1.le, ?_⟩) (hb.2 j).le)
          rw [mem_ball_iff_norm] at hz
          rw [mem_closedBall_zero_iff]
          calc ‖z‖ = ‖(z - (B (φ n)).b j) + (B (φ n)).b j‖ := by ring_nf
            _ ≤ _ := (norm_add_le _ _).trans (by linarith [hb.2 j])) ((B (φ n)).iterate_period j)
        (by rw [mem_ball_iff_norm]; exact mem_ball_zero_iff.1 hn) ((B (φ n)).iterate_period i)
        fun h => hne ((B (φ n)).inj h)
      rw [((B (φ n)).hasDerivAt_return j).deriv] at h5
      linarith [h1 (φ n)]
    have h5 : δ ≤ 2 * (M + 3) * ‖(0 : ℂ)‖ := ge_of_tendsto (h3.norm.const_mul _) h4
    rw [norm_zero, mul_zero] at h5; linarith
  refine ⟨φ, hφ, c₀, ⟨b, hinj, hstep⟩, lc, ?_⟩
  exact tendsto_finsetProd _ fun i _ => (lb i).const_mul 2

/-- The parameters with a cycle of exact period `p` and multiplier in `Δ`: the projection of
`μ⁻¹(Δ) ⊂ Y_p`. -/
def par (p : ℕ) [NeZero p] (Δ : Set ℂ) : Set ℂ := {c | ∃ B : Cycle c p, B.mult ∈ Δ}

open Classical in
/-- The multiplier, as a function on `par p Δ`; well defined when the projection to `c` is
injective. -/
noncomputable def mfun (p : ℕ) [NeZero p] (Δ : Set ℂ) (c : ℂ) : ℂ :=
  if h : ∃ B : Cycle c p, B.mult ∈ Δ then h.choose.mult else 0

/-- What Propositions 7.1 and 8.1 give over an open set `Δ`. -/
structure Reg (p : ℕ) [NeZero p] (Δ : Set ℂ) (δ : ℝ) : Prop where
  isOpen : IsOpen Δ
  pos : 0 < δ
  lt : ∀ μ ∈ Δ, ‖μ‖ < 2
  away : ∀ μ ∈ Δ, δ ≤ ‖μ - 1‖
  ne : ∀ μ ∈ Δ, μ ≠ 0
  uniq : ∀ (c : ℂ) (B W : Cycle c p), B.mult ∈ Δ → W.mult ∈ Δ → range B.b = range W.b
  crit : ∀ (c : ℂ) (B : Cycle c p), B.mult ∈ Δ → B.dmult ≠ 0

namespace Reg
variable {p : ℕ} [NeZero p] {Δ : Set ℂ} {δ : ℝ} (R : Reg p Δ δ)
include R

lemma mfun_eq {c : ℂ} (B : Cycle c p) (h : B.mult ∈ Δ) : mfun p Δ c = B.mult := by
  have H : ∃ B : Cycle c p, B.mult ∈ Δ := ⟨B, h⟩
  rw [mfun, dite_eq_left H]
  exact mult_eq_of_range (R.uniq _ _ _ H.choose_spec h)

omit R in
lemma mfun_mem {c : ℂ} (h : c ∈ par p Δ) : mfun p Δ c ∈ Δ := by
  have H : ∃ B : Cycle c p, B.mult ∈ Δ := h
  rw [mfun, dite_eq_left H]; exact H.choose_spec

/-- `c` is a local coordinate: the multiplier is holomorphic in `c` with nonzero derivative. -/
lemma strict {c : ℂ} (h : c ∈ par p Δ) : par p Δ ∈ 𝓝 c ∧ ∃ d ≠ 0, HasStrictDerivAt (mfun p Δ)
    d c := by
  obtain ⟨B, hB⟩ := h
  have h0 : B.mult ≠ 0 := R.ne _ hB
  have h1 : B.mult ≠ 1 := B.mult_ne_one_of_away R.pos (R.away _ hB)
  obtain ⟨γ, hγ, hinj⟩ := B.exists_continuation h1
  set g : ℂ → ℂ := fun c' => ∏ i, 2 * γ c' i
  have hg : AnalyticAt ℂ g c := Finset.analyticAt_fun_prod _ fun i _ => analyticAt_const.mul
      (hγ.diff i)
  have hgc : g c = B.mult := by simp only [g, hγ.base]; rfl
  have h2 : ∀ᶠ c' in 𝓝 c, c' ∈ par p Δ ∧ mfun p Δ c' = g c' := by
    filter_upwards [hinj, hγ.step, hg.continuousAt.eventually (R.isOpen.mem_nhds (hgc ▸ hB : g c ∈
        Δ))] with c' a1 a2 a3
    let B' : Cycle c' p := ⟨γ c', a1, a2⟩
    exact ⟨⟨B', a3⟩, R.mfun_eq B' a3⟩
  refine ⟨h2.mono fun _ h => h.1, deriv g c, ?_, ?_⟩
  · rw [← B.dmult_eq h0 h1 hγ]; exact R.crit c B hB
  · exact hg.hasStrictDerivAt.congr_of_eventuallyEq (h2.mono fun _ h => h.2.symm)

lemma par_open : IsOpen (par p Δ) := isOpen_iff_mem_nhds.2 fun _ h => (R.strict h).1

lemma continuousAt {c : ℂ} (h : c ∈ par p Δ) : ContinuousAt (mfun p Δ) c := by
  obtain ⟨-, d, -, hd⟩ := R.strict h
  exact hd.hasDerivAt.continuousAt

/-- `μ⁻¹(Δ) → Δ` is a covering map. -/
theorem covering : IsCoveringMap fun c : par p Δ => (⟨mfun p Δ c, mfun_mem c.property⟩ : Δ) := by
  set F : par p Δ → Δ := fun c => ⟨mfun p Δ c, mfun_mem c.property⟩
  have hFc : Continuous F := Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun c => (R.continuousAt c.property).comp
        continuousAt_subtypeVal) _
  have hloc : IsLocalHomeomorph F := by
    refine IsLocalHomeomorph.of_comp (g := ((↑) : Δ → ℂ)) ?_
        R.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph hFc
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    refine IsLocalHomeomorphOn.comp (g := mfun p Δ) (t := par p Δ) (f := ((↑) : par p Δ → ℂ)) ?_
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
          R.par_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      fun c _ => c.property
    refine IsLocalHomeomorphOn.mk _ _ fun c hc => ?_
    obtain ⟨-, d, hd0, hd⟩ := R.strict hc
    have hs := hd.hasStrictFDerivAt_equiv hd0
    exact ⟨hs.toOpenPartialHomeomorph _, hs.mem_toOpenPartialHomeomorph_source, fun x _ => rfl⟩
  -- compactness
  have hcpt : ∀ (u : ℕ → par p Δ) (y : Δ), Tendsto (fun n => F (u n)) atTop (𝓝 y) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : par p Δ, Tendsto (u ∘ φ) atTop (𝓝 x) ∧ F x = y := by
    intro u y hy
    choose B hB using fun n => (u n).property
    obtain ⟨φ, hφ, c₀, B₀, h1, h2⟩ := cycle_compact R.pos B (fun n => R.lt _ (hB n))
        fun n => R.away _ (hB n)
    have h3 : Tendsto (fun n => (B (φ n)).mult) atTop (𝓝 (y : ℂ)) := by
      have := ((continuous_subtypeVal.tendsto y).comp hy).comp hφ.tendsto_atTop
      refine this.congr fun n => ?_
      exact R.mfun_eq (B (φ n)) (hB _)
    have h4 : B₀.mult = y := tendsto_nhds_unique h2 h3
    have h5 : B₀.mult ∈ Δ := h4 ▸ y.property
    refine ⟨φ, hφ, ⟨c₀, B₀, h5⟩, tendsto_subtype_rng.2 h1, Subtype.ext ?_⟩
    simp only [F]; rw [R.mfun_eq B₀ h5, h4]
  have hclosed : IsClosedMap F := by
    intro C hC
    refine IsSeqClosed.isClosed fun u y hu hy => ?_
    choose v hv hvu using hu
    obtain ⟨φ, hφ, x, h1, h2⟩ := hcpt v y (hy.congr fun n => (hvu n).symm)
    exact ⟨x, hC.mem_of_tendsto h1 (.of_forall fun n => hv _), h2⟩
  have hfib : ∀ y ∈ (univ : Set Δ), (F ⁻¹' {y}).Finite := by
    intro y _
    have h1 : IsCompact (F ⁻¹' {y}) := by
      refine IsSeqCompact.isCompact fun u hu => ?_
      obtain ⟨φ, hφ, x, h1, h2⟩ := hcpt u y (tendsto_const_nhds.congr fun n => (hu n).symm)
      exact ⟨x, h2, φ, hφ, h1⟩
    refine h1.finite (IsDiscrete.of_openPartialHomeomorph F subset_rfl fun e he => ?_)
    obtain ⟨φ, hφ, h⟩ := hloc e
    exact ⟨φ, hφ, h.symm⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfib
    ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hloc).mono (subset_univ _))

/-- Two continuous maps into `par p Δ` with the same multipliers that agree at a point agree. -/
lemma eqOn {A : Set ℂ} (hA : IsOpen A) {u v : ℂ → ℂ} (hu : ContinuousOn u A)
    (hv : ContinuousOn v A) (huS : ∀ z ∈ A, u z ∈ par p Δ) (h : ∀ z ∈ A, mfun p Δ (u z) =
        mfun p Δ (v z))
    {L : Set ℂ} (hL : IsPreconnected L) (hLA : L ⊆ A) {a : ℂ} (ha : a ∈ L) (hav : u a = v a)
        : EqOn u v L := by
  have h1 : IsOpen {z ∈ A | u z = v z} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hzz⟩
    obtain ⟨-, d, hd0, hd⟩ := R.strict (huS z hz)
    filter_upwards [hA.mem_nhds hz, near_unique hd hd0 (hu.continuousAt (hA.mem_nhds hz))
        (hv.continuousAt (hA.mem_nhds hz))
      rfl hzz.symm (by filter_upwards [hA.mem_nhds hz] with w hw using h w hw)] with w h1 h2 using
          ⟨h1, h2⟩
  have h2 : IsOpen {z ∈ A | u z ≠ v z} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hzz⟩
    filter_upwards [hA.mem_nhds hz, ((hu.continuousAt (hA.mem_nhds hz)).sub (hv.continuousAt
        (hA.mem_nhds hz))).eventually_ne
      (sub_ne_zero.2 hzz)] with w h1 h2 using ⟨h1, sub_ne_zero.1 h2⟩
  intro z hz
  by_contra hne
  obtain ⟨w, -, hw1, hw2⟩ := hL _ _ h1 h2 (fun z hz => by
    by_cases h : u z = v z
    · exact Or.inl ⟨hLA hz, h⟩
    · exact Or.inr ⟨hLA hz, h⟩) ⟨a, ha, hLA ha, hav⟩ ⟨z, hz, hLA hz, hne⟩
  exact hw2.2 hw1.2

/-- The sheet through a point: over a disk the multiplier has a holomorphic section through every
point. -/
theorem sheet {ξ : ℂ} {ρ : ℝ} (hΔ : Δ = ball ξ ρ) {c₀ : ℂ} (h₀ : c₀ ∈ par p Δ) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ Δ ∧ (∀ y ∈ Δ, Ψ y ∈ par p Δ ∧ mfun p Δ (Ψ y) = y)
        ∧ Ψ (mfun p Δ c₀) = c₀ := by
  classical
  have hy₀ := mfun_mem h₀
  have hconv : Convex ℝ Δ := hΔ ▸ convex_ball ξ ρ
  have : ContractibleSpace Δ := hconv.contractibleSpace ⟨_, hy₀⟩
  have : LocallyPathConnectedSpace Δ := R.isOpen.locallyPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := R.covering.existsUnique_continuousMap_lifts (ContinuousMap.id Δ) ⟨_,
      hy₀⟩ ⟨c₀, h₀⟩ rfl
  let Ψ : ℂ → ℂ := fun y => if h : y ∈ Δ then ((g ⟨y, h⟩ : par p Δ) : ℂ) else 0
  have hΨ : ∀ y (h : y ∈ Δ), Ψ y = (g ⟨y, h⟩ : par p Δ) := fun y h => dite_eq_left h
  have hr : ∀ y ∈ Δ, Ψ y ∈ par p Δ ∧ mfun p Δ (Ψ y) = y := fun y h => by
    rw [hΨ y h]
    exact ⟨(g ⟨y, h⟩).property, congrArg Subtype.val (congrFun hg ⟨y, h⟩)⟩
  have hc : ContinuousOn Ψ Δ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp g.continuous).congr fun y => ?_
    rw [domRestrict_apply, hΨ _ y.property]; rfl
  refine ⟨Ψ, fun y hy => ?_, hr, by rw [hΨ _ hy₀, hg0]⟩
  obtain ⟨-, d, hd0, hd⟩ := R.strict (hr y hy).1
  exact (HasDerivAt.of_local_left_inverse (hc.continuousAt (R.isOpen.mem_nhds hy)) hd.hasDerivAt hd0
    (Filter.mem_of_superset (R.isOpen.mem_nhds hy) fun z hz => (hr z
        hz).2)).differentiableAt.differentiableWithinAt

end Reg

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-- `ψ` is a **multiplier chart** of period `p`: a univalent function on the unit disk such that
`z² + ψ(λ)` has a cycle
of exact period `p` and multiplier `λ`, for `|λ| < 1`. For a hyperbolic component `H` of period
`p` the inverse `ψ_H` of
the multiplier map `μ_H : H → 𝔻` is one (Douady-Hubbard, [Mil00, Theorem 6.5]); nothing else about
`H` is used. -/
structure MultChart (p : ℕ) [NeZero p] (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (ball 0 1)
  inj : InjOn ψ (ball 0 1)
  mult : ∀ l ∈ ball (0 : ℂ) 1, ∃ B : Cycle (ψ l) p, B.mult = l

/-- `ρ` is an admissible radius for `δ`, as in (9.1): what is used of Propositions 7.1 and 8.1. -/
structure Rad (δ ρ : ℝ) : Prop where
  pos : 0 < ρ
  half : ρ ≤ 1 / 2
  quarter : ρ ≤ δ / 4
  reg : ∀ (p : ℕ) [NeZero p] (ξ : ℂ), ‖ξ‖ = 1 → δ ≤ ‖ξ - 1‖ → Reg p (ball ξ ρ) (δ / 2)
  band : ∀ (c : ℂ) (p : ℕ) [NeZero p] (B W : Cycle c p), |‖B.mult‖ - 1| < ρ → |‖W.mult‖ - 1| < ρ →
    δ / 2 ≤ ‖B.mult - 1‖ → δ / 2 ≤ ‖W.mult - 1‖ → range B.b = range W.b

lemma near_circle {ξ μ : ℂ} {δ ρ : ℝ} (h1 : ‖ξ‖ = 1) (h2 : δ ≤ ‖ξ - 1‖) (h3 : ρ ≤ δ / 4)
    (hδ : 0 < δ) (h : μ ∈ ball ξ ρ) :
    |‖μ‖ - 1| < ρ ∧ δ / 2 ≤ ‖μ - 1‖ := by
  rw [mem_ball_iff_norm] at h
  constructor
  · rw [← h1]; exact (abs_norm_sub_norm_le μ ξ).trans_lt h
  · have h5 : ‖ξ - 1‖ ≤ ‖μ - ξ‖ + ‖μ - 1‖ := by
      rw [norm_sub_rev μ ξ]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith

/-- The choice (9.1) of `ρ(δ)`. -/
theorem exists_rad_nine (h26 : Prop26) (h42 : Cor42) (h44 : Prop44) (h51 : Prop51) (h52 : Prop52)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, Rad δ ρ := by
  obtain ⟨ε₁, hε₁, h7⟩ := prop_7_1 h44 h51 h52 (δ / 2) (by positivity)
  obtain ⟨η₁, hη₁, h8⟩ := prop_8_1 h26 h42 h44 h51 (δ / 2) (by positivity)
  set ρ := min (min (1 / 2) (δ / 4)) (min ε₁ η₁)
  have hρ : 0 < ρ := by positivity
  have r1 : ρ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : ρ ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : ρ ≤ η₁ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ, r1, r2, fun p _ ξ hξ1 hξδ => ?_, fun c p _ B W a1 a2 a3 a4 =>
    h8 c p B W (a1.trans_le r4) (a2.trans_le r4) a3 a4⟩
  have key : ∀ μ ∈ ball ξ ρ, |‖μ‖ - 1| < ρ ∧ δ / 2 ≤ ‖μ - 1‖ := fun μ hμ => near_circle hξ1 hξδ r2
      hδ hμ
  refine ⟨isOpen_ball, by positivity, fun μ hμ => ?_, fun μ hμ => (key μ hμ).2, fun μ hμ h0 => ?_,
      fun c B W hB hW => ?_,
    fun c B hB => ?_⟩
  · have := (key μ hμ).1; rw [abs_lt] at this; linarith
  · have := (key μ hμ).1; rw [h0, norm_zero, abs_lt] at this; linarith
  · exact h8 c p B W ((key _ hB).1.trans_le r4) ((key _ hW).1.trans_le r4) (key _ hB).2 (key _ hW).2
  · exact h7 c p B ((key _ hB).1.trans_le r3) (key _ hB).2

/-- `Ψ` is the extension of the chart `ψ` of period `p` to `𝔻 ∪ D(ξ, ρ)`. -/
structure Ext (p : ℕ) [NeZero p] (ψ : ℂ → ℂ) (ξ : ℂ) (ρ : ℝ) (Ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Ψ (ball 0 1 ∪ ball ξ ρ)
  eq : EqOn Ψ ψ (ball 0 1)
  inj : InjOn Ψ (ball ξ ρ)
  mult : ∀ y ∈ ball ξ ρ, ∃ B : Cycle (Ψ y) p, B.mult = y

lemma lens_mem {ξ : ℂ} {ρ : ℝ} (h1 : ‖ξ‖ = 1) (_hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {t : ℝ} (ht : 0 < t)
    (ht1 : t < ρ) :
    (((1 - t : ℝ) : ℂ) * ξ) ∈ ball (0 : ℂ) 1 ∩ ball ξ ρ ∧ ‖((1 - t : ℝ) : ℂ) * ξ - ξ‖ = t := by
  have h2 : ‖((1 - t : ℝ) : ℂ) * ξ - ξ‖ = t := by
    have : ((1 - t : ℝ) : ℂ) * ξ - ξ = -((t : ℝ) : ℂ) * ξ := by push_cast; ring
    rw [this, norm_mul, h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_one]
  refine ⟨⟨?_, ?_⟩, h2⟩
  · rw [mem_ball_zero_iff, norm_mul, h1, Complex.norm_real, Real.norm_of_nonneg (by linarith)];
      linarith
  · rw [mem_ball_iff_norm, h2]; exact ht1

/-- **Theorem 1.3(1)** of [Jas26d], `d = 2`, for one chart. -/
theorem Rad.extend {δ ρ : ℝ} (hR : Rad δ ρ) {p : ℕ} [NeZero p] {ψ : ℂ → ℂ} (hψ : MultChart p ψ)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hξδ : δ ≤ ‖ξ - 1‖) : ∃ Ψ : ℂ → ℂ, Ext p ψ ξ ρ Ψ := by
  classical
  have R := hR.reg p ξ hξ hξδ
  set L := ball (0 : ℂ) 1 ∩ ball ξ ρ
  have hmem : ∀ l ∈ L, ψ l ∈ par p (ball ξ ρ) ∧ mfun p (ball ξ ρ) (ψ l) = l := fun l hl => by
    obtain ⟨B, hB⟩ := hψ.mult l hl.1
    have hB' : B.mult ∈ ball ξ ρ := by rw [hB]; exact hl.2
    exact ⟨⟨B, hB'⟩, by rw [R.mfun_eq B hB', hB]⟩
  obtain ⟨hy, -⟩ := lens_mem hξ hR.pos hR.half (half_pos hR.pos) (by linarith [hR.pos])
  set y₀ := ((1 - ρ / 2 : ℝ) : ℂ) * ξ
  obtain ⟨Φ, hΦd, hΦ, hΦ0⟩ := R.sheet rfl (hmem y₀ hy).1
  rw [(hmem y₀ hy).2] at hΦ0
  have hLo : IsOpen L := isOpen_ball.inter isOpen_ball
  have hLc : IsPreconnected L := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hagree : EqOn Φ ψ L := R.eqOn hLo (hΦd.continuousOn.mono inter_subset_right)
    (hψ.diff.continuousOn.mono inter_subset_left) (fun z hz => (hΦ z hz.2).1)
    (fun z hz => by rw [(hΦ z hz.2).2, (hmem z hz).2]) hLc subset_rfl hy hΦ0
  set Ψ : ℂ → ℂ := fun z => if z ∈ ball (0 : ℂ) 1 then ψ z else Φ z
  have e1 : EqOn Ψ ψ (ball 0 1) := fun z hz => ite_eq_left hz
  have e2 : EqOn Ψ Φ (ball ξ ρ) := fun z hz => by
    by_cases h : z ∈ ball (0 : ℂ) 1
    · rw [e1 h, hagree ⟨h, hz⟩]
    · exact ite_eq_right h
  refine ⟨Ψ, ?_, e1, ?_, fun y hy => ?_⟩
  · rintro z (hz | hz)
    · exact ((hψ.diff.differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw using e1 hw)).differentiableWithinAt
    · exact ((hΦd.differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw using e2 hw)).differentiableWithinAt
  · intro z hz w hw h
    rw [e2 hz, e2 hw] at h
    rw [← (hΦ z hz).2, h, (hΦ w hw).2]
  · obtain ⟨⟨B, hB⟩, h2⟩ := hΦ y hy
    rw [e2 hy]
    exact ⟨B, by rw [← R.mfun_eq B hB, h2]⟩

lemma Ext.mem {p : ℕ} [NeZero p] {ψ : ℂ → ℂ} {ξ : ℂ} {ρ δ' : ℝ} {Ψ : ℂ → ℂ} (h : Ext p ψ ξ ρ Ψ)
    (R : Reg p (ball ξ ρ) δ')
    {y : ℂ} (hy : y ∈ ball ξ ρ) : Ψ y ∈ par p (ball ξ ρ) ∧ mfun p (ball ξ ρ) (Ψ y) = y := by
  obtain ⟨B, hB⟩ := h.mult y hy
  have hB' : B.mult ∈ ball ξ ρ := by rw [hB]; exact hy
  exact ⟨⟨B, hB'⟩, by rw [R.mfun_eq B hB', hB]⟩

/-- **Theorem 1.3(2)**, `d = 2`: the images of `Δ` under distinct charts of one period are
disjoint. (For `d = 2` each
component has one branch.) -/
theorem Rad.disjoint {δ ρ : ℝ} (hR : Rad δ ρ) {p : ℕ} [NeZero p] {ψ₁ ψ₂ : ℂ → ℂ} (h₁ : MultChart p
    ψ₁)
    (h₂ : MultChart p ψ₂) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hξδ : δ ≤ ‖ξ - 1‖) {Ψ₁ Ψ₂ : ℂ → ℂ}
        (e₁ : Ext p ψ₁ ξ ρ Ψ₁)
    (e₂ : Ext p ψ₂ ξ ρ Ψ₂) (hne : ¬ EqOn ψ₁ ψ₂ (ball 0 1)) : Disjoint (Ψ₁ '' ball ξ ρ)
        (Ψ₂ '' ball ξ ρ) := by
  have R := hR.reg p ξ hξ hξδ
  rw [disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have hab' : b = a := by rw [← (e₂.mem R hb).2, hab, (e₁.mem R ha).2]
  subst hab'
  have h3 : EqOn Ψ₁ Ψ₂ (ball ξ ρ) := R.eqOn isOpen_ball
    (e₁.diff.continuousOn.mono subset_union_right) (e₂.diff.continuousOn.mono subset_union_right)
    (fun z hz => (e₁.mem R hz).1) (fun z hz => by rw [(e₁.mem R hz).2, (e₂.mem R hz).2])
    (convex_ball _ _).isPreconnected subset_rfl ha hab.symm
  obtain ⟨hy, -⟩ := lens_mem hξ hR.pos hR.half (half_pos hR.pos) (by linarith [hR.pos])
  refine hne ((h₁.diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (h₂.diff.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hy.1 ?_)
  filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds hy] with z hz
  rw [← e₁.eq hz.1, ← e₂.eq hz.1, h3 hz.2]

/-! ### Uniqueness of the attracting cycle -/

lemma escape {c w : ℂ} (h : 2 + ‖c‖ ≤ ‖w‖) (n : ℕ) : ‖w‖ ≤ ‖(f c)^[n] w‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', f_eq]
    set u := (f c)^[n] w
    have h1 : ‖u‖ ^ 2 - ‖c‖ ≤ ‖u ^ 2 + c‖ := by
      rw [← norm_pow]
      have := norm_sub_norm_le (u ^ 2) (-c)
      rwa [norm_neg, sub_neg_eq_add] at this
    nlinarith [norm_nonneg c, norm_nonneg u]

/-- An attracting cycle attracts the critical point. -/
theorem attracts {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (h : ‖B.mult‖ < 1) :
    ∃ j : ℕ, Tendsto (fun n => (f c)^[p * n + j] 0) atTop (𝓝 (B.b 0)) := by
  set F := (f c)^[p]
  set b := B.b 0
  have hFb : F b = b := B.iterate_period 0
  have hFn : ∀ n, F^[n] b = b := fun n => Function.iterate_fixed hFb n
  -- a disk contracted into itself
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between h
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ1.le
  have h1 : ∀ᶠ z in 𝓝 b, ‖F z - b‖ ≤ κ * ‖z - b‖ := by
    have hd := (B.hasDerivAt_return 0).isLittleO
    have := hd.def (sub_pos.2 hκ1)
    filter_upwards [this] with z hz
    have e : F z - b = (F z - F b - (z - b) • B.mult) + (z - b) • B.mult := by rw [hFb]; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add hz (norm_smul_le _ _)).trans (le_of_eq (by ring)))
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hit : ∀ z ∈ ball b r, ∀ n, ‖F^[n] z - b‖ ≤ κ ^ n * ‖z - b‖ := by
    intro z hz n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h2 : F^[n] z ∈ ball b r := by
        rw [mem_ball_iff_norm] at hz ⊢
        exact ih.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hκ0
            hκ2.le)).trans_lt hz)
      calc _ ≤ κ * ‖F^[n] z - b‖ := hrs _ h2
        _ ≤ κ * (κ ^ n * ‖z - b‖) := by gcongr
        _ = _ := by ring
  have hconv : ∀ z ∈ ball b r, Tendsto (fun n => F^[n] z) atTop (𝓝 b) := fun z hz => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (hit z hz) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ2).mul_const ‖z - b‖
  by_cases hex : ∃ j, crit c j ∈ ball b r
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, (hconv _ hj).congr fun n => ?_⟩
    rw [crit, ← Function.iterate_mul, ← Function.iterate_add_apply]
  · exfalso
    push Not at hex
    -- inverse branches of all orders on the disk
    have hG : ∀ n, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball b r) ∧ (∀ z ∈ ball b r, (f c)^[p * n]
        (G z) = z) ∧ G b = b := by
      intro n
      have e : (f c)^[p * n] b = b := by rw [Function.iterate_mul]; exact hFn n
      obtain ⟨G, g1, g2, g3⟩ := NT.exists_inverse_branch c hr (p * n) b (fun j _ _ => hex j) (by
        rw [e]; exact mem_ball_self hr)
      rw [e] at g3
      exact ⟨G, g1, g2, g3⟩
    have hb := mem_ball_self (x := b) hr
    have hder : ∀ n (G : ℂ → ℂ), DifferentiableOn ℂ G (ball b r) → (∀ z ∈ ball b r, (f c)^[p * n]
        (G z) = z) → G b = b →
        B.mult ^ n * deriv G b = 1 := by
      intro n G g1 g2 g3
      have d1 := (g1.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
      have d2 : HasDerivAt (f c)^[p * n] (B.mult ^ n) (G b) := by
        rw [g3, Function.iterate_mul]
        exact HasDerivAt.iterate b (B.hasDerivAt_return 0) hFb n
      have d3 : HasDerivAt (fun z => (f c)^[p * n] (G z)) (B.mult ^ n * deriv G b) b :=
        HasDerivAt.comp (h₂ := (f c)^[p * n]) (h := G) b d2 d1
      exact d3.unique ((hasDerivAt_id' b).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hb] with z hz using g2 z hz))
    set T := 2 + ‖c‖ + ‖b‖ + r + 1
    have hT : 0 < T := by positivity
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg B.mult)
        h).mul_const (T + ‖b‖ + 1)).eventually_lt_const
      (show 0 * (T + ‖b‖ + 1) < r / 4 by rw [zero_mul]; positivity)).exists
    obtain ⟨G, g1, g2, g3⟩ := hG n
    have hd := hder n G g1 g2 g3
    have hi : InjOn G (ball b r) := fun u hu v hv e => by rw [← g2 u hu, e, g2 v hv]
    have hq := koebe.quarter hr g1 hi
    rw [g3] at hq
    have hd' : ‖B.mult‖ ^ n * ‖deriv G b‖ = 1 := by rw [← norm_pow, ← norm_mul, hd, norm_one]
    have hdn : 0 < ‖deriv G b‖ := by
      rcases (norm_nonneg (deriv G b)).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hd'; exact absurd hd' zero_ne_one
    have hbig : T + ‖b‖ + 1 < r * ‖deriv G b‖ / 4 := by
      have h3 := mul_lt_mul_of_pos_right hn hdn
      have h4 : ‖B.mult‖ ^ n * (T + ‖b‖ + 1) * ‖deriv G b‖ = T + ‖b‖ + 1 := by
        rw [mul_right_comm, hd', one_mul]
      linarith
    obtain ⟨z, hz, hzT⟩ := hq (show (T : ℂ) ∈ _ by
      rw [mem_ball_iff_norm]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hT.le]; linarith)
    have h3 := g2 z hz
    rw [hzT] at h3
    have h4 := escape (c := c) (w := T) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hT.le]
      simp only [T]
      linarith [norm_nonneg b]) (p * n)
    rw [h3, Complex.norm_real, Real.norm_of_nonneg hT.le] at h4
    rw [mem_ball_iff_norm] at hz
    have h5 : ‖z‖ ≤ ‖z - b‖ + ‖b‖ := by
      calc ‖z‖ = ‖(z - b) + b‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    simp only [T] at h4
    linarith [norm_nonneg c]

/-- `z² + c` has at most one attracting cycle. -/
theorem attracting_unique {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] (B : Cycle c p) (W : Cycle c q)
    (hB : ‖B.mult‖ < 1)
    (hW : ‖W.mult‖ < 1) : range B.b = range W.b := by
  obtain ⟨j, hj⟩ := attracts B hB
  obtain ⟨k, hk⟩ := attracts W hW
  have hp := NeZero.pos p
  have hq := NeZero.pos q
  have h1 : Tendsto (fun n => (f c)^[p * (q * n) + j] 0) atTop (𝓝 (B.b 0)) :=
    hj.comp (tendsto_id.const_mul_atTop' hq)
  have h2 : Tendsto (fun n => (f c)^[q * (p * n) + k] 0) atTop (𝓝 (W.b 0)) :=
    hk.comp (tendsto_id.const_mul_atTop' hp)
  have h3 := ((continuous_iterate c k).tendsto _).comp h1
  have h4 := ((continuous_iterate c j).tendsto _).comp h2
  have h5 : (f c)^[k] (B.b 0) = (f c)^[j] (W.b 0) := by
    refine tendsto_nhds_unique h3 (h4.congr fun n => ?_)
    simp only [comp_apply]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    congr 1; ring_nf
  rw [B.iterate_b, W.iterate_b] at h5
  exact B.range_eq W h5

lemma period_eq {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] (B : Cycle c p) (W : Cycle c q)
    (h : range B.b = range W.b) :
    p = q := by
  have h1 := congrArg ncard h
  rw [← image_univ, ← image_univ, ncard_image_of_injective _ B.inj, ncard_image_of_injective _
      W.inj,
    ncard_univ, ncard_univ, Nat.card_zmod, Nat.card_zmod] at h1
  exact h1

/-- A **sheet** of `μ⁻¹(D(ξ, ρ)) ⊂ Y_p`, given by the inverse `Ψ` of the multiplier on it,
composed with the projection
to the parameter. -/
structure Sheet (p : ℕ) [NeZero p] (ξ : ℂ) (ρ : ℝ) (Ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Ψ (ball ξ ρ)
  inj : InjOn Ψ (ball ξ ρ)
  mult : ∀ y ∈ ball ξ ρ, ∃ B : Cycle (Ψ y) p, B.mult = y

lemma Ext.sheet {p : ℕ} [NeZero p] {ψ : ℂ → ℂ} {ξ : ℂ} {ρ : ℝ} {Ψ : ℂ → ℂ} (h : Ext p ψ ξ ρ Ψ)
    : Sheet p ξ ρ Ψ :=
  ⟨h.diff.mono subset_union_right, h.inj, h.mult⟩

/-- The disk about `Ψ((1 - ρ/4) ξ)` inside the attracting part of the sheet, and the diameter of
`Ψ(D(ξ, ρ/2))` in
terms of its radius. This replaces the area estimate of the proof of Theorem 1.3(3); the constants
differ. -/
lemma Sheet.size {p : ℕ} [NeZero p] {ξ : ℂ} {ρ : ℝ} (hξ : ‖ξ‖ = 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 2) {Ψ : ℂ → ℂ} (h : Sheet p ξ ρ Ψ) :
    ∃ (a : ℂ) (τ : ℝ), 0 < τ ∧ ball a τ ⊆ Ψ '' (ball 0 1 ∩ ball ξ ρ) ∧
      (∀ z ∈ ball ξ (ρ / 2), ‖deriv Ψ z‖ ≤ 65536 / ρ * τ) ∧
      ∀ z ∈ ball ξ (ρ / 2), ∀ w ∈ ball ξ (ρ / 2), ‖Ψ z - Ψ w‖ ≤ 131072 * τ := by
  obtain ⟨⟨hw1, hw2⟩, hw3⟩ := lens_mem hξ hρ hρ1 (t := ρ / 4) (by positivity) (by linarith)
  set w := ((1 - ρ / 4 : ℝ) : ℂ) * ξ
  have hwn : ‖w‖ = 1 - ρ / 4 := by
    simp only [w]; rw [norm_mul, hξ, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_one]
  have hs1 : ball w (ρ / 4) ⊆ ball 0 1 := ball_subset_ball' (by rw [dist_zero_right, hwn]; linarith)
  have hs2 : ball w (ρ / 4) ⊆ ball ξ ρ := ball_subset_ball' (by rw [dist_eq_norm, hw3]; linarith)
  have hq := koebe.quarter (by positivity : 0 < ρ / 4) (h.diff.mono hs2) (h.inj.mono hs2)
  have hd0 : deriv Ψ w ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj hw2
  have hdn : 0 < ‖deriv Ψ w‖ := norm_pos_iff.2 hd0
  have hwb : w ∈ ball ξ (ρ / 2) := by rw [mem_ball_iff_norm, hw3]; linarith
  have e2 : 2 * (ρ / 2) = ρ := by ring
  have hdΨ : DifferentiableOn ℂ Ψ (ball ξ (2 * (ρ / 2))) := by rw [e2]; exact h.diff
  have hiΨ : InjOn Ψ (ball ξ (2 * (ρ / 2))) := by rw [e2]; exact h.inj
  have hk : ∀ z ∈ ball ξ (ρ / 2), ‖deriv Ψ z‖ ≤ 4096 * ‖deriv Ψ w‖ ∧ ‖Ψ z - Ψ w‖ ≤ 8192 * (ρ / 2)
      * ‖deriv Ψ w‖ :=
    fun z hz => NT.koebe_two (by positivity) hdΨ hiΨ hwb hz
  refine ⟨Ψ w, ρ / 4 * ‖deriv Ψ w‖ / 4, by positivity, hq.trans (image_mono (subset_inter hs1
      hs2)), fun z hz => ?_,
    fun z hz y hy => ?_⟩
  · refine (hk z hz).1.trans (le_of_eq ?_)
    field_simp; norm_num
  · have h1 := (hk z hz).2
    have h2 := (hk y hy).2
    have h3 : ‖Ψ z - Ψ y‖ ≤ ‖Ψ z - Ψ w‖ + ‖Ψ y - Ψ w‖ := by
      rw [norm_sub_rev (Ψ y) (Ψ w)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    refine h3.trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

lemma Sheet.attracting {p : ℕ} [NeZero p] {ξ : ℂ} {ρ : ℝ} {Ψ : ℂ → ℂ} (h : Sheet p ξ ρ Ψ) {x : ℂ}
    (hx : x ∈ Ψ '' (ball 0 1 ∩ ball ξ ρ)) : ∃ B : Cycle x p, ‖B.mult‖ < 1 := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨B, hB⟩ := h.mult l hl.2
  exact ⟨B, by rw [hB]; exact mem_ball_zero_iff.1 hl.1⟩

/-- **Theorem 1.3(3)** of [Jas26d], `d = 2`, for all sheets: the diameters of the images of `D(ξ,
ρ/2)` tend to zero as the
period grows, uniformly in `ξ` and in the sheet. -/
theorem sheets_shrink {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) : ∃ P : ℕ,
    ∀ (p : ℕ) [NeZero p], P ≤ p →
    ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ Ψ : ℂ → ℂ, Sheet p ξ ρ Ψ →
      ∀ z ∈ ball ξ (ρ / 2), ∀ w ∈ ball ξ (ρ / 2), ‖Ψ z - Ψ w‖ ≤ ε := by
  by_contra! H
  set τ := ε / 131072
  have hτ : 0 < τ := by positivity
  have H' : ∀ P : ℕ, ∃ p, P ≤ p ∧ ∃ (_ : NeZero p) (a : ℂ), ∀ x ∈ ball a τ, ∃ B : Cycle x p,
      ‖B.mult‖ < 1 := by
    intro P
    obtain ⟨p, hp, hP, ξ, h1, Ψ, h3, z, hz, w, hw, hlt⟩ := H P
    obtain ⟨a, τ', hτ', hsub, -, hd⟩ := h3.size h1 hρ hρ1
    refine ⟨p, hP, hp, a, fun x hx => h3.attracting (hsub (ball_subset_ball ?_ hx))⟩
    have := hlt.trans_le (hd z hz w hw)
    simp only [τ]
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hfr : ∃ᶠ p in atTop, ∃ (_ : NeZero p) (a : ℂ), ∀ x ∈ ball a τ, ∃ B : Cycle x p,
      ‖B.mult‖ < 1 :=
    frequently_atTop.2 H'
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hfr
  choose hne a hmem using hφ'
  have hsep : ∀ m n, m ≠ n → τ ≤ ‖a m - a n‖ := fun m n hmn => by
    by_contra hlt
    push Not at hlt
    obtain ⟨B, hB⟩ := hmem m (a m) (mem_ball_self hτ)
    obtain ⟨W, hW⟩ := hmem n (a m) (mem_ball_iff_norm.2 hlt)
    exact hmn (hφ.injective (period_eq B W (attracting_unique B W hB hW)))
  have hinj : Injective a := fun m n h => by
    by_contra hmn
    have := hsep m n hmn
    rw [h, sub_self, norm_zero] at this; linarith
  have hbd : ∀ n, ‖a n‖ ≤ 4 := fun n => by
    obtain ⟨B, hB⟩ := hmem n (a n) (mem_ball_self hτ)
    exact (cycle_bound B (by linarith)).1.le
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + 2 * 4 / τ) ^ 2)
  classical
  have := NT.packing (s := (Finset.range N).image a) (a := 0) (R := 4) (ε := τ) (by norm_num) hτ
    (fun x hx => by obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx; rw [sub_zero]; exact hbd n)
    (fun x hx y hy hxy => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hy
      exact hsep m n fun h => hxy (by rw [h]))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
  linarith

/-- **Theorem 1.3** of [Jas26d], `d = 2`, from (2.6), Corollary 4.2, Propositions 4.4, 5.1 and
5.2. For `d = 2` a component
has one branch `ψ`; `Ext p ψ ξ ρ Ψ` says that `Ψ` extends `ψ` holomorphically to `𝔻 ∪ D(ξ, ρ)`,
injectively on `D(ξ, ρ)`. -/
theorem theorem_1_3 (h26 : Prop26) (h42 : Cor42) (h44 : Prop44) (h51 : Prop51) (h52 : Prop52)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ρ ≤ 1 / 2 ∧
      -- (1)
      (∀ (p : ℕ) [NeZero p] (ψ : ℂ → ℂ), MultChart p ψ → ∀ ξ : ℂ, ‖ξ‖ = 1 → δ ≤ ‖ξ - 1‖ → ∃ Ψ,
          Ext p ψ ξ ρ Ψ) ∧
      -- (2)
      (∀ (p : ℕ) [NeZero p] (ψ₁ ψ₂ : ℂ → ℂ), MultChart p ψ₁ → MultChart p ψ₂ → ¬ EqOn ψ₁ ψ₂ (ball
          0 1) →
        ∀ ξ : ℂ, ‖ξ‖ = 1 → δ ≤ ‖ξ - 1‖ → ∀ Ψ₁ Ψ₂, Ext p ψ₁ ξ ρ Ψ₁ → Ext p ψ₂ ξ ρ Ψ₂ →
          Disjoint (Ψ₁ '' ball ξ ρ) (Ψ₂ '' ball ξ ρ)) ∧
      -- (3)
      (∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], P ≤ p → ∀ (ψ : ℂ → ℂ), MultChart p ψ → ∀ ξ
          : ℂ, ‖ξ‖ = 1 →
        δ ≤ ‖ξ - 1‖ → ∀ Ψ : ℂ → ℂ, Ext p ψ ξ ρ Ψ → ∀ z ∈ ball ξ (ρ / 2), ∀ w ∈ ball ξ (ρ / 2),
            ‖Ψ z - Ψ w‖ ≤ ε) ∧
      -- (4)
      ∀ (ξ : ℂ), ‖ξ‖ = 1 → δ ≤ ‖ξ - 1‖ → ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p),
          B.mult ∈ ball ξ ρ → B.dmult ≠ 0 := by
  obtain ⟨ρ, hR⟩ := exists_rad_nine h26 h42 h44 h51 h52 δ hδ
  exact ⟨ρ, ⟨hR.pos, by linarith [hR.half]⟩, hR.half, fun p _ ψ hψ ξ h1 h2 => hR.extend hψ h1 h2,
    fun p _ ψ₁ ψ₂ a1 a2 a3 ξ h1 h2 Ψ₁ Ψ₂ e1 e2 => hR.disjoint a1 a2 h1 h2 e1 e2 a3,
    fun ε hε => by
      obtain ⟨P, hP⟩ := sheets_shrink hR.pos hR.half ε hε
      exact ⟨P, fun p _ hp ψ _ ξ h1 _ Ψ h => hP p hp ξ h1 Ψ h.sheet⟩,
    fun ξ h1 h2 c p _ B hB => (hR.reg p ξ h1 h2).crit c B hB⟩

/-- If a point `Ψ a`, `a` close to `ξ`, lies in `ψ(𝔻)`, then its preimage `b` in `𝔻` is close to
the unit circle, uniformly in the
chart. Not in the paper. A disk about `ψ b` lies in the image of `D(b, (1 - |b|)/2)`; by the
distortion theorem it would
otherwise contain `ψ((1 - r) ξ)`. -/
lemma Ext.near_boundary {p : ℕ} [NeZero p] {ψ : ℂ → ℂ} (hψ : MultChart p ψ) {ξ : ℂ} {ρ : ℝ}
    (hξ : ‖ξ‖ = 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 2) {Ψ : ℂ → ℂ} (h : Ext p ψ ξ ρ Ψ) {r : ℝ} (hr : 0 < r) (hr1 : r < ρ / 2)
        {a b : ℂ} (ha : a ∈ ball ξ r)
    (hb : b ∈ ball (0 : ℂ) 1) (hab : Ψ a = ψ b) : 1 - ‖b‖ ≤ 2 * r ∨ (1 - ‖b‖) ^ 2 ≤ 2 ^ 26 * r / ρ
        ^ 3 := by
  have hS := h.sheet
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 hb
  obtain ⟨⟨ha1, ha2⟩, ha3⟩ := lens_mem hξ hρ hρ1 (t := r) hr (by linarith)
  obtain ⟨⟨hw1, hw2⟩, hw3⟩ := lens_mem hξ hρ hρ1 (t := ρ / 4) (by positivity) (by linarith)
  have hnorm : ∀ t : ℝ, t ≤ 1 → ‖((1 - t : ℝ) : ℂ) * ξ‖ = 1 - t := fun t ht => by
    rw [norm_mul, hξ, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_one]
  have na := hnorm r (by linarith)
  have nw := hnorm (ρ / 4) (by linarith)
  set a' := ((1 - r : ℝ) : ℂ) * ξ
  set w := ((1 - ρ / 4 : ℝ) : ℂ) * ξ
  set s := 1 - ‖b‖
  have hs : 0 < s := by simp only [s]; linarith
  have hsub : ball b (s / 2) ⊆ ball 0 1 := ball_subset_ball'
    (by rw [dist_zero_right]; simp only [s] at hs ⊢; linarith)
  have hq := koebe.quarter (half_pos hs) (hψ.diff.mono hsub) (hψ.inj.mono hsub)
  by_cases hlt : ‖Ψ a' - Ψ a‖ < s / 2 * ‖deriv ψ b‖ / 4
  · left
    obtain ⟨x, hx, hxa⟩ := hq (mem_ball_iff_norm.2 (by rw [← hab]; exact hlt))
    rw [h.eq ha1] at hxa
    have hxa' := hψ.inj (hsub hx) ha1 hxa
    rw [hxa', mem_ball_iff_norm] at hx
    have h1 : ‖a'‖ ≤ ‖a' - b‖ + ‖b‖ := by simpa using norm_add_le (a' - b) b
    simp only [s] at hx ⊢
    linarith
  · right
    push Not at hlt
    have e2 : 2 * (ρ / 2) = ρ := by ring
    have hwb : w ∈ ball ξ (ρ / 2) := by rw [mem_ball_iff_norm, hw3]; linarith
    have h1 : ∀ z ∈ ball ξ (ρ / 2), ‖deriv Ψ z‖ ≤ 4096 * ‖deriv Ψ w‖ := fun z hz =>
      (NT.koebe_two (half_pos hρ) (by rw [e2]; exact hS.diff) (by rw [e2]; exact hS.inj) hwb hz).1
    have h2 := (convex_ball ξ (ρ / 2)).norm_image_sub_le_of_norm_deriv_le (f := Ψ)
      (fun z hz => hS.diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith)
          hz))) h1
      (ball_subset_ball hr1.le ha) (show a' ∈ ball ξ (ρ / 2)
        by rw [mem_ball_iff_norm, ha3]; exact hr1)
    have h3 : ‖a' - a‖ ≤ 2 * r := by
      rw [mem_ball_iff_norm] at ha
      have := norm_sub_le_norm_sub_add_norm_sub a' ξ a
      rw [norm_sub_rev ξ a, ha3] at this; linarith
    have h4 : deriv Ψ w = deriv ψ w := (h.eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds
        hw1)).deriv_eq
    have h5 := (Koebe.distortion hψ.diff hψ.inj (mem_ball_zero_iff.1 hw1)).1
    have h6 := (Koebe.distortion hψ.diff hψ.inj hb1).2
    set D := ‖deriv ψ 0‖
    have hD : 0 < D := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hψ.diff hψ.inj
        (mem_ball_self one_pos))
    have h7 : ‖deriv Ψ w‖ ≤ D * (128 / ρ ^ 3) := by
      rw [h4]
      refine h5.trans ?_
      rw [nw, show 1 - (1 - ρ / 4) = ρ / 4 by ring, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hD.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hρ 3, pow_pos hρ 4]
    have h8 : D * s / 8 ≤ ‖deriv ψ b‖ := by
      refine le_trans ?_ h6
      have : (1 + ‖b‖) ^ 3 ≤ 8 := by
        calc (1 + ‖b‖) ^ 3 ≤ 2 ^ 3 := by gcongr; linarith
          _ = 8 := by norm_num
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) this
    have h9 : s / 2 * (D * s / 8) / 4 ≤ 4096 * (D * (128 / ρ ^ 3)) * (2 * r) :=
      calc s / 2 * (D * s / 8) / 4 ≤ s / 2 * ‖deriv ψ b‖ / 4 := by gcongr
        _ ≤ _ := hlt.trans (h2.trans (by gcongr))
    have h10 : D * s ^ 2 ≤ D * (2 ^ 26 * r / ρ ^ 3) := by
      have e : D * (2 ^ 26 * r / ρ ^ 3) = 64 * (4096 * (D * (128 / ρ ^ 3)) * (2 * r)) := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left h10 hD

/-- **The multiplier charts extend**: for all `δ, κ > 0` there is `r > 0` such that for every
multiplier chart `ψ` and every
`|ξ| = 1` with `|ξ - 1| ≥ δ`, `ψ` extends to a holomorphic function `Ψ` on `𝔻 ∪ D(ξ, r)`,
injective on `𝔻`, and
injective on the union of `D(ξ, r)` with `{λ ∈ 𝔻 : |λ - 1| ≥ κ}`. This contains Theorem 1.3(1),
which claims injectivity
only on `D(ξ, r)`, and is what [Jas26b, Theorem 2.1] cites. Injectivity on all of `𝔻 ∪ D(ξ, r)` is
not claimed by the paper
and is not proved here: what is missing is that `Ψ(D(ξ, r))` does not meet `ψ(D(1, κ) ∩ 𝔻)`. -/
theorem chart_extension (h26 : Prop26) (h42 : Cor42) (h44 : Prop44) (h51 : Prop51) (h52 : Prop52)
    (δ κ : ℝ) (hδ : 0 < δ)
    (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (p : ℕ) [NeZero p] (ψ : ℂ → ℂ), MultChart p ψ → ∀ ξ : ℂ, ‖ξ‖ =
        1 → δ ≤ ‖ξ - 1‖ →
      ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (ball 0 1 ∪ ball ξ r) ∧ EqOn Ψ ψ (ball 0 1)
          ∧ InjOn Ψ (ball 0 1) ∧
        InjOn Ψ (ball ξ r ∪ {l | ‖l‖ < 1 ∧ κ ≤ ‖l - 1‖}) := by
  obtain ⟨ρ, hR⟩ := exists_rad_nine h26 h42 h44 h51 h52 (min δ κ) (by positivity)
  have hρ := hR.pos
  have hhalf := hR.half
  have hp4 : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ.le (by linarith)
  have hr0 : 0 < ρ ^ 5 / 2 ^ 27 := by positivity
  have hr1 : 2 * (ρ ^ 5 / 2 ^ 27) < ρ := by nlinarith
  refine ⟨ρ ^ 5 / 2 ^ 27, hr0, fun p _ ψ hψ ξ h1 h2' => ?_⟩
  have h2 : min δ κ ≤ ‖ξ - 1‖ := (min_le_left _ _).trans h2'
  have hm : 0 < min δ κ := by positivity
  obtain ⟨Ψ, h⟩ := hR.extend hψ h1 h2
  have hsub : ball ξ (ρ ^ 5 / 2 ^ 27) ⊆ ball ξ ρ := ball_subset_ball (by linarith)
  have tr : ∀ (c c' : ℂ) (B : Cycle c p) (W : Cycle c' p), c = c' → |‖B.mult‖ - 1| < ρ → |‖W.mult‖
      - 1| < ρ →
      min δ κ / 2 ≤ ‖B.mult - 1‖ → min δ κ / 2 ≤ ‖W.mult - 1‖ → B.mult = W.mult := by
    rintro c _ B W rfl a1 a2 a3 a4
    exact mult_eq_of_range (hR.band c p B W a1 a2 a3 a4)
  have mix : ∀ a ∈ ball ξ (ρ ^ 5 / 2 ^ 27), ∀ b : ℂ, ‖b‖ < 1 → κ ≤ ‖b - 1‖ → Ψ a = Ψ b → a = b := by
    intro a ha b hb1 hb2 hab
    have hb : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hb1
    rw [h.eq hb] at hab
    have hnear : 1 - ‖b‖ < ρ := by
      rcases h.near_boundary hψ h1 hρ hhalf hr0 (by linarith) ha hb hab with h3 | h3
      · linarith
      · have e : (2 : ℝ) ^ 26 * (ρ ^ 5 / 2 ^ 27) / ρ ^ 3 = ρ ^ 2 / 2 := by field_simp
        rw [e] at h3
        nlinarith [pow_pos hρ 2]
    obtain ⟨B, hB⟩ := h.mult a (hsub ha)
    obtain ⟨W, hW⟩ := hψ.mult b hb
    obtain ⟨b1, b2⟩ := near_circle h1 h2 hR.quarter hm (hsub ha)
    rw [← hB, ← hW]
    exact tr _ _ B W hab (by rw [hB]; exact b1) (by rw [hW, abs_lt]; constructor <;> linarith)
        (by rw [hB]; exact b2)
      (by rw [hW]; linarith [min_le_right δ κ])
  refine ⟨Ψ, h.diff.mono (union_subset_union_right _ hsub), h.eq, hψ.inj.congr h.eq.symm, ?_⟩
  rintro x (hx | hx) y (hy | hy) hxy
  · exact h.inj (hsub hx) (hsub hy) hxy
  · exact mix x hx y hy.1 hy.2 hxy
  · exact (mix y hy x hx.1 hx.2 hxy.symm).symm
  · rw [h.eq (mem_ball_zero_iff.2 hx.1), h.eq (mem_ball_zero_iff.2 hy.1)] at hxy
    exact hψ.inj (mem_ball_zero_iff.2 hx.1) (mem_ball_zero_iff.2 hy.1) hxy

end MLC.Quad

end

section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace MLC.Quad

/-! ### Proposition 9.2 -/

/-- Every attracting parameter of period `p` lies in the image of a multiplier chart of period
`p`: Douady-Hubbard,
[Mil00, Theorem 6.5]. PROVED (`Qch.charts`). Used only to name the component of a sheet in
`prop_9_2`. -/
def Charts : Prop := ∀ (p : ℕ) [NeZero p] (c : ℂ) (B : Cycle c p), ‖B.mult‖ < 1 → ∃ ψ : ℂ → ℂ,
    MultChart p ψ ∧ ψ B.mult = c

/-- **Proposition 9.2** of [Jas26d], `d = 2`: through every point of `μ⁻¹(Δ)` passes a sheet; two
sheets are equal or
disjoint; the projection to `c` is injective on `μ⁻¹(Δ)`; every sheet extends a chart, and every
chart extends to
a sheet (`Rad.extend`). -/
theorem prop_9_2 (hDH : Charts) {δ ρ : ℝ} (hR : Rad δ ρ) (p : ℕ) [NeZero p] {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hξδ : δ ≤ ‖ξ - 1‖) :
    (∀ (c : ℂ) (B : Cycle c p), B.mult ∈ ball ξ ρ → ∃ Ψ, Sheet p ξ ρ Ψ ∧ Ψ B.mult = c) ∧
    (∀ Ψ₁ Ψ₂ : ℂ → ℂ, Sheet p ξ ρ Ψ₁ → Sheet p ξ ρ Ψ₂ → EqOn Ψ₁ Ψ₂ (ball ξ ρ) ∨ Disjoint (Ψ₁ ''
        ball ξ ρ) (Ψ₂ '' ball ξ ρ)) ∧
    (∀ (c : ℂ) (B W : Cycle c p), B.mult ∈ ball ξ ρ → W.mult ∈ ball ξ ρ → range B.b = range W.b) ∧
    (∀ Ψ, Sheet p ξ ρ Ψ → ∃ ψ, MultChart p ψ ∧ EqOn Ψ ψ (ball 0 1 ∩ ball ξ ρ)) ∧
    ∀ ψ, MultChart p ψ → ∃ Ψ, Sheet p ξ ρ Ψ ∧ EqOn Ψ ψ (ball 0 1 ∩ ball ξ ρ) := by
  have R := hR.reg p ξ hξ hξδ
  have hmem : ∀ {Ψ : ℂ → ℂ}, Sheet p ξ ρ Ψ → ∀ y ∈ ball ξ ρ, Ψ y ∈ par p (ball ξ ρ)
      ∧ mfun p (ball ξ ρ) (Ψ y) = y := by
    intro Ψ h y hy
    obtain ⟨B, hB⟩ := h.mult y hy
    have hB' : B.mult ∈ ball ξ ρ := by rw [hB]; exact hy
    exact ⟨⟨B, hB'⟩, by rw [R.mfun_eq B hB', hB]⟩
  refine ⟨fun c B hB => ?_, fun Ψ₁ Ψ₂ h₁ h₂ => ?_, R.uniq, fun Ψ h => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨Ψ, h1, h2, h3⟩ := R.sheet rfl (c₀ := c) ⟨B, hB⟩
    rw [R.mfun_eq B hB] at h3
    refine ⟨Ψ, ⟨h1, fun x hx y hy h => by rw [← (h2 x hx).2, h, (h2 y hy).2], fun y hy => ?_⟩, h3⟩
    obtain ⟨⟨W, hW⟩, h5⟩ := h2 y hy
    exact ⟨W, by rw [← R.mfun_eq W hW, h5]⟩
  · refine or_iff_not_imp_right.2 fun hnd => ?_
    rw [not_disjoint_iff] at hnd
    obtain ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ := hnd
    have hab' : b = a := by rw [← (hmem h₂ b hb).2, hab, (hmem h₁ a ha).2]
    subst hab'
    exact R.eqOn isOpen_ball h₁.diff.continuousOn h₂.diff.continuousOn (fun z hz => (hmem h₁ z
        hz).1)
      (fun z hz => by rw [(hmem h₁ z hz).2, (hmem h₂ z hz).2]) (convex_ball _ _).isPreconnected
          subset_rfl ha hab.symm
  · obtain ⟨hy, -⟩ := lens_mem hξ hR.pos hR.half (half_pos hR.pos) (by linarith [hR.pos])
    set y₀ := ((1 - ρ / 2 : ℝ) : ℂ) * ξ
    obtain ⟨B, hB⟩ := h.mult y₀ hy.2
    obtain ⟨ψ, hψ, hψB⟩ := hDH p _ B (by rw [hB]; exact mem_ball_zero_iff.1 hy.1)
    rw [hB] at hψB
    have hm : ∀ l ∈ ball (0 : ℂ) 1 ∩ ball ξ ρ, mfun p (ball ξ ρ) (ψ l) = l := fun l hl => by
      obtain ⟨B, hB⟩ := hψ.mult l hl.1
      rw [R.mfun_eq B (by rw [hB]; exact hl.2), hB]
    exact ⟨ψ, hψ, R.eqOn (isOpen_ball.inter isOpen_ball) (h.diff.continuousOn.mono
        inter_subset_right)
      (hψ.diff.continuousOn.mono inter_subset_left) (fun z hz => (hmem h z hz.2).1)
      (fun z hz => by rw [(hmem h z hz.2).2, hm z hz]) ((convex_ball _ _).inter (convex_ball _
          _)).isPreconnected
      subset_rfl hy hψB.symm⟩
  · obtain ⟨Ψ, h⟩ := hR.extend hψ hξ hξδ
    exact ⟨Ψ, h.sheet, fun z hz => h.eq hz.1⟩

/-! ## Section 10: limbs and small copies -/

/-- `e(τ) = e^{2πiτ}`. -/
noncomputable def ee (τ : ℂ) : ℂ := Complex.exp (2 * π * I * τ)

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  rw [ee, Complex.norm_exp]; simp

lemma ee_sub (τ : ℂ) (t : ℝ) : ‖ee τ - ee t‖ ≤ Real.exp (2 * π * ‖τ - t‖) - 1 := by
  have h1 : ee τ - ee t = ee t * (Complex.exp (2 * π * I * (τ - t)) - 1) := by
    rw [mul_sub, mul_one, ee, ee, ← Complex.exp_add]; congr 2; ring
  have h2 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (2 * π * I * (τ - t)) 1
  have h3 : ‖2 * π * I * (τ - t)‖ = 2 * π * ‖τ - t‖ := by
    simp [abs_of_pos Real.pi_pos]
  rw [h1, norm_mul, norm_ee, one_mul]
  simpa [h3] using h2

/-- `|e(t) - 1| ≥ 4 dist(t, ℤ)`. -/
lemma ee_away {t ε : ℝ} (h : ∀ n : ℤ, ε ≤ |t - n|) : 4 * ε ≤ ‖ee t - 1‖ := by
  set x := t - round t
  have hx : |x| ≤ 1 / 2 := abs_sub_round t
  have h1 : ee t = Complex.exp (I * ((2 * π * x : ℝ) : ℂ)) := by
    have e : I * ((2 * π * x : ℝ) : ℂ) = 2 * π * I * t - (round t : ℤ) * (2 * π * I) := by
      simp only [x]; push_cast; ring
    rw [e, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, ee]
  have hp := Real.pi_pos
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * π * x / 2 = π * x by ring, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [abs_mul, abs_of_pos hp]; nlinarith), abs_mul,
        abs_of_pos hp]
  have h2 := Real.mul_le_sin (x := π * |x|) (by positivity) (by nlinarith)
  have h3 : 2 / π * (π * |x|) = 2 * |x| := by field_simp
  rw [h3] at h2
  have h4 := h (round t)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- `Θ(p)`: the supremum of the diameters of the images of `D(ξ, ρ/2)` on the sheets of period
`p`. By `prop_9_2` the sheets
are the extended charts. -/
noncomputable def Theta (δ ρ : ℝ) (p : ℕ) [NeZero p] : ℝ :=
  sSup {x | ∃ (ξ : ℂ) (Ψ : ℂ → ℂ), ‖ξ‖ = 1 ∧ δ ≤ ‖ξ - 1‖ ∧ Sheet p ξ ρ Ψ ∧ x = diam (Ψ '' ball ξ
      (ρ / 2))}

lemma Sheet.subset {p : ℕ} [NeZero p] {ξ : ℂ} {ρ : ℝ} (hξ : ‖ξ‖ = 1) (hρ1 : ρ ≤ 1 / 2) {Ψ : ℂ → ℂ}
    (h : Sheet p ξ ρ Ψ) :
    Ψ '' ball ξ ρ ⊆ ball 0 4 := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨B, hB⟩ := h.mult y hy
  refine mem_ball_zero_iff.2 (cycle_bound B ?_).1
  rw [hB]
  rw [mem_ball_iff_norm] at hy
  calc ‖y‖ = ‖(y - ξ) + ξ‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < 2 := by rw [hξ]; linarith

lemma Sheet.diam_le {p : ℕ} [NeZero p] {δ ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) (hξδ : δ ≤ ‖ξ - 1‖)
    {Ψ : ℂ → ℂ} (h : Sheet p ξ ρ Ψ) {L : Set ℂ} (hL : L ⊆ Ψ '' ball ξ (ρ / 2)) : diam L ≤ Theta δ
        ρ p := by
  have hb : ∀ {ξ : ℂ} {Ψ : ℂ → ℂ}, ‖ξ‖ = 1 → Sheet p ξ ρ Ψ → Ψ '' ball ξ (ρ / 2) ⊆ ball 0 4 :=
      fun h1 h2 =>
    (image_mono (ball_subset_ball (by linarith))).trans (h2.subset h1 hρ1)
  refine (diam_mono hL (isBounded_ball.subset (hb hξ h))).trans (le_csSup ⟨2 * 4, ?_⟩ ⟨ξ, Ψ, hξ,
      hξδ, h, rfl⟩)
  rintro _ ⟨ζ, Φ, h1, -, h3, rfl⟩
  exact (diam_mono (hb h1 h3) isBounded_ball).trans (diam_ball (by norm_num))

/-- `Θ(p) → 0` as `p → ∞`. -/
theorem Theta_tendsto {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (δ ε : ℝ) (hε : 0 < ε) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], P ≤ p → Theta δ ρ p ≤ ε := by
  obtain ⟨P, hP⟩ := sheets_shrink hρ hρ1 ε hε
  refine ⟨P, fun p _ hp => Real.sSup_le ?_ hε.le⟩
  rintro _ ⟨ξ, Ψ, h1, -, h3, rfl⟩
  refine diam_le_of_forall_dist_le hε.le ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [dist_eq_norm]; exact hP p hp ξ h1 Ψ h3 z hz w hw

/-- The first paragraph of the proof of Theorem 1.4(1): a connected set of parameters over which a
cycle of period `p` has
its multiplier in `D(ξ, s)`, `s ≤ ρ`, lies in one sheet, over `D(ξ, s)`. -/
theorem Rad.connected {δ ρ : ℝ} (hR : Rad δ ρ) {p : ℕ} [NeZero p] {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hξδ : δ ≤ ‖ξ - 1‖) {s : ℝ}
    (hs : s ≤ ρ) {L : Set ℂ} (hL : IsPreconnected L) (hm : ∀ c ∈ L, ∃ B : Cycle c p,
        B.mult ∈ ball ξ s) {c₀ : ℂ}
    (hc₀ : c₀ ∈ L) {Ψ : ℂ → ℂ} (hΨ : Sheet p ξ ρ Ψ) {y₀ : ℂ} (hy₀ : y₀ ∈ ball ξ ρ) (h₀ : Ψ y₀ =
        c₀) :
    ∀ c ∈ L, ∀ B : Cycle c p, B.mult ∈ ball ξ ρ → Ψ B.mult = c := by
  have R := hR.reg p ξ hξ hξδ
  have hLp : L ⊆ par p (ball ξ ρ) := fun c hc => by
    obtain ⟨B, hB⟩ := hm c hc; exact ⟨B, ball_subset_ball hs hB⟩
  have hmem : ∀ y ∈ ball ξ ρ, Ψ y ∈ par p (ball ξ ρ) ∧ mfun p (ball ξ ρ) (Ψ y) = y := by
    intro y hy
    obtain ⟨B, hB⟩ := hΨ.mult y hy
    have hB' : B.mult ∈ ball ξ ρ := by rw [hB]; exact hy
    exact ⟨⟨B, hB'⟩, by rw [R.mfun_eq B hB', hB]⟩
  have h1 : EqOn (fun c => Ψ (mfun p (ball ξ ρ) c)) id L := by
    refine R.eqOn R.par_open (hΨ.diff.continuousOn.comp (fun c hc => (R.continuousAt
        hc).continuousWithinAt)
      fun c hc => Reg.mfun_mem hc) continuousOn_id (fun c hc => (hmem _ (Reg.mfun_mem hc)).1)
      (fun c hc => (hmem _ (Reg.mfun_mem hc)).2) hL hLp hc₀ ?_
    simp only [id, comp_apply]; rw [← h₀, (hmem y₀ hy₀).2]
  intro c hc B hB
  have := h1 hc
  simp only [id] at this
  rwa [R.mfun_eq B hB] at this

/-- The facts used about the limb `L = L(H, t)` of a component `H` of period `p` with chart `ψ`,
at `t = a/q`; `cH = c(H, t)`.
`conn`, `root`: `L = M ∩ W(H, t)` is connected and has `c(H, t)` in its closure, [Mil00, §§1, 3,
6, 9], ACCEPTED.
`yoccoz`: the cycle continued from `H` has multiplier `e(τ)` with `|τ - t| ≤ p log 2 / (π q)`,
Yoccoz's inequality,
[Hub93, Theorem I.B and proof of Proposition 4.2(b)], ACCEPTED. `lim` is the definition of `c(H,
t)`. -/
structure LimbData (p : ℕ) [NeZero p] (ψ : ℂ → ℂ) (t : ℚ) (cH : ℂ) (L : Set ℂ) : Prop where
  conn : IsPreconnected L
  lim : Tendsto ψ (𝓝[ball 0 1] ee (t : ℝ)) (𝓝 cH)
  root : cH ∈ closure L
  yoccoz : ∀ c ∈ L, ∃ (B : Cycle c p) (τ : ℂ), B.mult = ee τ ∧ ‖τ - ((t : ℝ) : ℂ)‖ ≤ p * Real.log
      2 / (π * t.den)

/-- `χ(ρ)`, with `e^{2πχ} - 1 = ρ/4`. -/
noncomputable def chi (ρ : ℝ) : ℝ := Real.log (1 + ρ / 4) / (2 * π)

lemma chi_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < chi ρ := div_pos (Real.log_pos (by linarith))
    (by positivity)

lemma exp_chi {ρ : ℝ} (hρ : 0 < ρ) : Real.exp (2 * π * chi ρ) = 1 + ρ / 4 := by
  rw [chi, mul_div_cancel₀ _ (by positivity), Real.exp_log (by linarith)]

lemma mem_of_lt_chi {ρ : ℝ} (hρ : 0 < ρ) {τ : ℂ} {t : ℝ} (h : ‖τ - t‖ < chi ρ) : ee τ ∈ ball (ee
    t) (ρ / 4) := by
  rw [mem_ball_iff_norm]
  refine (ee_sub τ t).trans_lt ?_
  have h1 : Real.exp (2 * π * ‖τ - t‖) < Real.exp (2 * π * chi ρ) :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left h (by positivity))
  rw [exp_chi hρ] at h1; linarith

/-- **Theorem 1.4(1)** of [Jas26d] and the area bound after it, for a component with limb data. `ρ
= ρ(4ε)`,
`C(ε) = log 2 / (π χ)`. -/
theorem Rad.limb {ε ρ : ℝ} (_hε : 0 < ε) (hR : Rad (4 * ε) ρ) {p : ℕ} [NeZero p] {ψ : ℂ → ℂ}
    (hψ : MultChart p ψ) {t : ℚ}
    (ht : ∀ n : ℤ, ε ≤ |(t : ℝ) - n|) (hq : Real.log 2 / (π * chi ρ) * p < t.den) {cH : ℂ}
        {L : Set ℂ}
    (hL : LimbData p ψ t cH L) {Ψ : ℂ → ℂ} (hΨ : Ext p ψ (ee (t : ℝ)) ρ Ψ) :
    Ψ (ee (t : ℝ)) = cH ∧ L ⊆ Ψ '' ball (ee (t : ℝ)) (ρ / 4) ∧ diam L ≤ Theta (4 * ε) ρ p ∧
      diam L ≤ 4 * 65536 / ρ / √π * (p / t.den) * √(volume (ψ '' ball 0 1)).toReal := by
  set ξ := ee (t : ℝ)
  have hξ : ‖ξ‖ = 1 := norm_ee _
  have hξδ : 4 * ε ≤ ‖ξ - 1‖ := ee_away ht
  have hρ := hR.pos
  have hπ := Real.pi_pos
  have hχ := chi_pos hρ
  have hq0 : (0 : ℝ) < t.den := by exact_mod_cast t.den_pos
  have hξb : ξ ∈ ball ξ ρ := mem_ball_self hρ
  have hS := hΨ.sheet
  -- `ψ_H(ξ) = c(H, t)`
  have hroot : Ψ ξ = cH := by
    have h1 : Tendsto Ψ (𝓝[ball 0 1] ξ) (𝓝 (Ψ ξ)) :=
      (hS.diff.differentiableAt (isOpen_ball.mem_nhds hξb)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    have h2 : Tendsto ψ (𝓝[ball 0 1] ξ) (𝓝 (Ψ ξ)) := h1.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz using hΨ.eq hz)
    have : (𝓝[ball (0 : ℂ) 1] ξ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero, mem_closedBall_zero_iff,
          hξ]
    exact tendsto_nhds_unique h2 hL.lim
  have hτ : p * Real.log 2 / (π * t.den) < chi ρ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hq
    linarith
  have hmult : ∀ c ∈ L, ∃ (B : Cycle c p) (τ : ℂ), B.mult = ee τ ∧ ‖τ - ((t : ℝ) : ℂ)‖ ≤ p *
      Real.log 2 / (π * t.den) ∧
      B.mult ∈ ball ξ (ρ / 4) := fun c hc => by
    obtain ⟨B, τ, h1, h2⟩ := hL.yoccoz c hc
    exact ⟨B, τ, h1, h2, by rw [h1]; exact mem_of_lt_chi hρ (h2.trans_lt hτ)⟩
  -- the limb meets the sheet of `H`
  have hopen : IsOpen (Ψ '' ball ξ (ρ / 4)) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := ξ) (ε := ρ / 4)) y hy
    have hs := hrs.trans (ball_subset_ball (by linarith) : ball ξ (ρ / 4) ⊆ ball ξ ρ)
    have h1 := koebe.quarter hr (hS.diff.mono hs) (hS.inj.mono hs)
    have h2 := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hS.diff hS.inj (hs
        (mem_ball_self hr)))
    exact Filter.mem_of_superset (ball_mem_nhds _ (by positivity)) (h1.trans (image_mono hrs))
  obtain ⟨c₀, ⟨y₀, hy₀, hyc⟩, hc₀⟩ := mem_closure_iff.1 hL.root _ hopen ⟨ξ, mem_ball_self (by
      positivity), hroot⟩
  have key := hR.connected hξ hξδ (s := ρ / 4) (by linarith) hL.conn
    (fun c hc => by obtain ⟨B, _, _, _, h⟩ := hmult c hc; exact ⟨B, h⟩) hc₀ hS
    (ball_subset_ball (by linarith) hy₀) hyc
  have hsub : L ⊆ Ψ '' ball ξ (ρ / 4) := fun c hc => by
    obtain ⟨B, _, _, _, h⟩ := hmult c hc
    exact ⟨B.mult, h, key c hc B (ball_subset_ball (by linarith) h)⟩
  refine ⟨hroot, hsub, hS.diam_le hρ hR.half hξ hξδ (hsub.trans (image_mono (ball_subset_ball (by
      linarith)))), ?_⟩
  -- the area bound
  obtain ⟨a, σ, hσ, hdisk, hder, -⟩ := hS.size hξ hρ hR.half
  have hsubH : ball a σ ⊆ ψ '' ball 0 1 := by
    refine hdisk.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.1, (hΨ.eq hz.1).symm⟩
  have hbdH : ψ '' ball 0 1 ⊆ ball 0 4 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨B, hB⟩ := hψ.mult z hz
    exact mem_ball_zero_iff.2 (cycle_bound B (by rw [hB]; linarith [mem_ball_zero_iff.1 hz])).1
  have harea : √π * σ ≤ √(volume (ψ '' ball 0 1)).toReal := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (volume (ball a σ)).toReal = π * σ ^ 2 := by
      rw [Complex.volume_ball]; simp [ENNReal.toReal_ofReal hσ.le, mul_comm]
    rw [mul_pow, Real.sq_sqrt hπ.le, ← h1]
    exact ENNReal.toReal_mono ((measure_mono hbdH).trans_lt measure_ball_lt_top).ne (measure_mono
        hsubH)
  have hpq : (0 : ℝ) ≤ p / t.den := by positivity
  have hest : ∀ c ∈ L, ‖c - cH‖ ≤ 65536 / ρ * σ * (2 * (p / t.den)) := fun c hc => by
    obtain ⟨B, τ, h1, h2, h3⟩ := hmult c hc
    have h4 := key c hc B (ball_subset_ball (by linarith) h3)
    have h5 : ‖B.mult - ξ‖ ≤ 2 * (p / t.den) := by
      rw [h1]
      refine (ee_sub τ t).trans ?_
      set x := 2 * π * ‖τ - ((t : ℝ) : ℂ)‖
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 2 * Real.log 2 * (p / t.den) := by
        calc x ≤ 2 * π * (p * Real.log 2 / (π * t.den)) := mul_le_mul_of_nonneg_left h2 (by
            positivity)
          _ = _ := by field_simp
      have hx2 : Real.exp x ≤ 1 + ρ / 4 := by
        rw [← exp_chi hρ]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h2.trans hτ.le) (by positivity))
      have hx3 : Real.exp x - 1 ≤ x * Real.exp x := by
        have := Real.add_one_le_exp (-x)
        rw [Real.exp_neg] at this
        have hpos := Real.exp_pos x
        have h6 := mul_le_mul_of_nonneg_right this hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at h6
        linarith
      have hl := Real.log_two_lt_d9
      have hl0 := (Real.log_pos one_lt_two)
      have hhalf := hR.half
      calc Real.exp x - 1 ≤ x * Real.exp x := hx3
        _ ≤ 2 * Real.log 2 * (p / t.den) * (9 / 8) := by gcongr; linarith
        _ ≤ 2 * (p / t.den) := by nlinarith
    have h6 : ball ξ (ρ / 2) ⊆ ball ξ ρ := ball_subset_ball (by linarith)
    have h7 := (convex_ball ξ (ρ / 2)).norm_image_sub_le_of_norm_deriv_le (f := Ψ) (C :=
        65536 / ρ * σ)
      (fun z hz => hS.diff.differentiableAt (isOpen_ball.mem_nhds (h6 hz))) hder (mem_ball_self
          (by positivity))
      (ball_subset_ball (by linarith) h3)
    rw [h4, hroot] at h7
    exact h7.trans (by gcongr)
  refine (diam_le_of_forall_dist_le (C := 2 * (65536 / ρ * σ * (2 * (p / t.den)))) (by positivity)
      fun x hx y hy => ?_).trans ?_
  · have := dist_triangle_right x y cH
    rw [dist_eq_norm x cH, dist_eq_norm y cH] at this
    linarith [hest x hx, hest y hy]
  · have hsπ : 0 < √π := Real.sqrt_pos.2 hπ
    calc 2 * (65536 / ρ * σ * (2 * (p / t.den))) = 4 * 65536 / ρ / √π * (p / t.den) * (√π * σ) :=
        by field_simp; ring
      _ ≤ _ := by gcongr

/-- `M` is locally connected at `c`: `c` has arbitrarily small connected neighborhoods, open in
`M`. -/
def LocConnAt (c : ℂ) : Prop := ∀ U ∈ 𝓝 c, ∃ O : Set ℂ, IsOpen O ∧ c ∈ O ∧ M ∩ O ⊆ U ∧
    IsPreconnected (M ∩ O)

/-- **Theorem 1.4** of [Jas26d], from (2.6), Corollary 4.2, Propositions 4.4, 5.1, 5.2 and the
accepted facts of `LimbData`.
In (2), the infinitely renormalizable parameter `c` enters through its levels: `S` is the set of
levels of the hypothesis,
`ψ n`, `L n` the chart of `H_n` and the limb at level `n`, which contains `c` and is open in `M`
([Mil00], [DH85],
ACCEPTED). -/
theorem theorem_1_4 (h26 : Prop26) (h42 : Cor42) (h44 : Prop44) (h51 : Prop51) (h52 : Prop52)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ C Kε : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < C ∧ (∀ ε' : ℝ, 0 < ε' → ∃ P : ℕ, ∀ (p : ℕ) [NeZero p],
        P ≤ p → Theta (4 * ε) ρ p ≤ ε') ∧
      -- (1)
      (∀ (p : ℕ) [NeZero p] (ψ : ℂ → ℂ), MultChart p ψ → ∀ t : ℚ, (∀ n : ℤ, ε ≤ |(t : ℝ) - n|)
          → C * p < t.den →
        ∀ (cH : ℂ) (L : Set ℂ), LimbData p ψ t cH L → ∃ Ψ, Ext p ψ (ee (t : ℝ)) ρ Ψ ∧ Ψ (ee (t :
            ℝ)) = cH ∧
          L ⊆ Ψ '' ball (ee (t : ℝ)) (ρ / 4) ∧ diam L ≤ Theta (4 * ε) ρ p ∧
          diam L ≤ Kε * (p / t.den) * √(volume (ψ '' ball 0 1)).toReal) ∧
      -- (2)
      ∀ (c : ℂ) (p : ℕ → ℕ) [∀ n, NeZero (p n)], c ∈ M → StrictMono p → ∀ S : Set ℕ, S.Infinite →
        (∀ n ∈ S, ∃ (ψ : ℂ → ℂ) (t : ℚ) (cH : ℂ) (L : Set ℂ), MultChart (p n) ψ ∧ (∀ m : ℤ,
            ε ≤ |(t : ℝ) - m|) ∧
          C * p n < t.den ∧ LimbData (p n) ψ t cH L ∧ c ∈ L ∧ ∃ O, IsOpen O ∧ L = M ∩ O)
              → LocConnAt c := by
  obtain ⟨ρ, hR⟩ := exists_rad_nine h26 h42 h44 h51 h52 (4 * ε) (by positivity)
  have hχ := chi_pos hR.pos
  have h1 : ∀ (p : ℕ) [NeZero p] (ψ : ℂ → ℂ), MultChart p ψ → ∀ t : ℚ, (∀ n : ℤ, ε ≤ |(t : ℝ)
      - n|) →
      Real.log 2 / (π * chi ρ) * p < t.den → ∀ (cH : ℂ) (L : Set ℂ), LimbData p ψ t cH L →
      ∃ Ψ, Ext p ψ (ee (t : ℝ)) ρ Ψ ∧ Ψ (ee (t : ℝ)) = cH ∧
          L ⊆ Ψ '' ball (ee (t : ℝ)) (ρ / 4) ∧ diam L ≤ Theta (4 * ε) ρ p ∧
          diam L ≤ 4 * 65536 / ρ / √π * (p / t.den) * √(volume (ψ '' ball 0 1)).toReal := by
    intro p _ ψ hψ t ht hq cH L hL
    obtain ⟨Ψ, hΨ⟩ := hR.extend hψ (norm_ee t) (ee_away ht)
    exact ⟨Ψ, hΨ, hR.limb hε hψ ht hq hL hΨ⟩
  refine ⟨ρ, Real.log 2 / (π * chi ρ), 4 * 65536 / ρ / √π, hR.pos, hR.half, div_pos (Real.log_pos
      one_lt_two) (by positivity),
    Theta_tendsto hR.pos hR.half (4 * ε), h1, fun c p _ hcM hp S hS hlev U hU => ?_⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨P, hP⟩ := Theta_tendsto hR.pos hR.half (4 * ε) (r / 2) (by positivity)
  obtain ⟨n, hnS, hn⟩ := hS.exists_gt P
  obtain ⟨ψ, t, cH, L, a1, a2, a3, a4, a5, O, hO, rfl⟩ := hlev n hnS
  obtain ⟨Ψ, b1, -, b3, b4, -⟩ := h1 (p n) ψ a1 t a2 a3 cH _ a4
  refine ⟨O, hO, a5.2, fun x hx => hrU ?_, a4.conn⟩
  have hbd : Bornology.IsBounded (M ∩ O) := isBounded_ball.subset
    (b3.trans ((image_mono (ball_subset_ball (by linarith [hR.pos]))).trans (b1.sheet.subset
        (norm_ee t) hR.half)))
  rw [mem_ball]
  calc dist x c ≤ diam (M ∩ O) := dist_le_diam_of_mem hbd hx a5
    _ ≤ r / 2 := b4.trans (hP (p n) (hn.le.trans (hp.id_le n)))
    _ < r := by linarith

/-- **Corollary 10.1** of [Jas26d]. `Minf = M_∞` is a connected set containing `c`; at the levels
`n ∈ S` a cycle of period `p_n`
has, over all of `M_∞`, multiplier `e(τ)` with `|τ - t_{n+1}| < χ`. The step from `M_∞ = {c}` to
local connectivity is
[Jas26c, Lemma B.16], NEW, taken as the hypothesis `hB16`. -/
theorem corollary_10_1 (h26 : Prop26) (h42 : Cor42) (h44 : Prop44) (h51 : Prop51) (h52 : Prop52)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ χ ρ : ℝ, 0 < χ ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∀ (c : ℂ) (p : ℕ → ℕ) [∀ n, NeZero (p n)] (t : ℕ → ℝ)
        (Minf : Set ℂ),
      StrictMono p → c ∈ Minf → IsPreconnected Minf → ∀ S : Set ℕ, S.Infinite → (∀ n ∈ S,
          (∀ m : ℤ, ε ≤ |t n - m|) ∧
        ∀ c' ∈ Minf, ∃ (B : Cycle c' (p n)) (τ : ℂ), B.mult = ee τ ∧ ‖τ - t n‖ < χ) → (Minf = {c}
            → LocConnAt c) →
      (∀ n ∈ S, diam Minf ≤ Theta (4 * ε) ρ (p n)) ∧ Minf = {c} ∧ LocConnAt c := by
  obtain ⟨ρ, hR⟩ := exists_rad_nine h26 h42 h44 h51 h52 (4 * ε) (by positivity)
  have hρ := hR.pos
  refine ⟨chi ρ, ρ, chi_pos hρ, hρ, hR.half, fun c p _ t Minf hp hc hconn S hS hlev hB16 => ?_⟩
  have key : ∀ n ∈ S, Bornology.IsBounded Minf ∧ diam Minf ≤ Theta (4 * ε) ρ (p n) := fun n hn => by
    obtain ⟨h1, h2⟩ := hlev n hn
    have hξ := norm_ee (t n)
    have hξδ := ee_away h1
    have hm : ∀ c' ∈ Minf, ∃ B : Cycle c' (p n), B.mult ∈ ball (ee (t n)) (ρ / 4) :=
        fun c' hc' => by
      obtain ⟨B, τ, a1, a2⟩ := h2 c' hc'
      exact ⟨B, by rw [a1]; exact mem_of_lt_chi hρ a2⟩
    obtain ⟨B₀, hB₀⟩ := hm c hc
    have hB₀' := ball_subset_ball (by linarith : ρ / 4 ≤ ρ) hB₀
    have R := hR.reg (p n) _ hξ hξδ
    obtain ⟨Ψ, s1, s2, s3⟩ := R.sheet rfl (c₀ := c) ⟨B₀, hB₀'⟩
    rw [R.mfun_eq B₀ hB₀'] at s3
    have hΨ : Sheet (p n) (ee (t n)) ρ Ψ := ⟨s1, fun x hx y hy h => by rw [← (s2 x hx).2, h,
        (s2 y hy).2], fun y hy => by
      obtain ⟨⟨W, hW⟩, h5⟩ := s2 y hy
      exact ⟨W, by rw [← R.mfun_eq W hW, h5]⟩⟩
    have hsub : Minf ⊆ Ψ '' ball (ee (t n)) (ρ / 4) := fun c' hc' => by
      obtain ⟨B, hB⟩ := hm c' hc'
      exact ⟨B.mult, hB, hR.connected hξ hξδ (by linarith) hconn hm hc hΨ hB₀' s3 c' hc' B
          (ball_subset_ball (by linarith) hB)⟩
    exact ⟨isBounded_ball.subset (hsub.trans ((image_mono (ball_subset_ball (by linarith))).trans
        (hΨ.subset hξ hR.half))),
      hΨ.diam_le hρ hR.half hξ hξδ (hsub.trans (image_mono (ball_subset_ball (by linarith))))⟩
  have hone : Minf = {c} := by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 hc)
    by_contra hne
    have hd : 0 < dist x c := dist_pos.2 hne
    obtain ⟨P, hP⟩ := Theta_tendsto hρ hR.half (4 * ε) (dist x c / 2) (by positivity)
    obtain ⟨n, hnS, hn⟩ := hS.exists_gt P
    obtain ⟨k1, k2⟩ := key n hnS
    have h1 := (dist_le_diam_of_mem k1 hx hc).trans (k2.trans (hP (p n) (hn.le.trans (hp.id_le n))))
    linarith
  exact ⟨fun n hn => (key n hn).2, hone, hB16 hone⟩

end MLC.Quad

end
