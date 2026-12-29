/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnFH
public import LeanPool.MandelbrotLocalConnectivity.GehrTop
public import LeanPool.MandelbrotLocalConnectivity.TnFE
public import LeanPool.MandelbrotLocalConnectivity.TnFG

/-!
# The root of a copy: `Tun.RootLimit`

Paper proof: `notes-review/TunRays-proof.md`, F2. Let `c` be a parameter of the copy, `c ≠ r`, and
`α` the fixed point of `f_c^n` in the little filled Julia set `K` over which no ray fixed by `f^n`
lands, `μ` its multiplier; let `h` be a hybrid conjugacy to `f_y`, and `lam` the multiplier of
`f_y` at `h α`; so `y = lam/2 - lam²/4`.
* `mult_same`: if `μ` and `lam` are not both of modulus `> 1`, then `lam = μ` (in the interior of
  `K`, `h` is conformal; for neutral points see `mult_eq`).
* `close`: otherwise Yoccoz's inequality holds for `μ` and for `lam` with the same number `ν/q`,
  `ν` prime to `q ≥ 2`. So `lam` is near `1` if `μ` is.
* `rootLimit`: as `μ → 1` at the root (`mult_one`), `y → 1/4`.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.TnF
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.Tn MLC.CoverFacts MLC.FinOrb
open MLC.Tun (Po Co HRes q4)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

variable {n : ℕ} {t t' : ℝ} {r c x y : ℂ} {g h : ℂ → ℂ} {K : Set ℂ}

/-! ## 1. The hybrid conjugacy near a point -/

lemma diff_of_det {z : ℂ} (h0 : 0 < (fderiv ℝ h z).det) : DifferentiableAt ℝ h z := by
  by_contra hd
  rw [fderiv_zero_of_not_differentiableAt hd] at h0
  have : (0 : ℂ →L[ℝ] ℂ).det = 0 := by
    change LinearMap.det (0 : ℂ →ₗ[ℝ] ℂ) = 0
    rw [LinearMap.det_zero, Complex.finrank_real_complex]; norm_num
  rw [this] at h0; exact lt_irrefl _ h0

/--
a hybrid conjugacy is a conjugacy with orientation near each point of `K`, and takes the
complement of `K` to the complement of `K(f_y)`
-/
lemma loc_of_hyb (hh : HybVia h g K y) (hx : x ∈ K) :
    ∃ ρ, Loc h g (f y) x (h x) ρ ∧ ∀ z ∈ ball x ρ, z ∉ K → 0 < Gr y (h z) :=
  by
  obtain ⟨N, H, h1, h2, h3, h4, -, h6, h7, h8, -⟩ := hh
  obtain ⟨ρ, hρ, hN⟩ := Metric.isOpen_iff.1 h1 x (h2 hx)
  refine
    ⟨ρ,
      ⟨hρ, h3.mono hN, h4.mono hN, rfl, fun z hz hz' => h7 z (hN hz) (hN hz'), fun ε hε =>
        ?_⟩,
      fun z hz hzK => ?_⟩
  · have ho : IsOpen (ball x (min ε ρ)) := isOpen_ball
    have h9 : ∀ᵐ z ∂(volume.restrict (ball x (min ε ρ))), 0 < (fderiv ℝ h z).det :=
      ae_restrict_of_ae_restrict_of_subset ((ball_subset_ball (min_le_right _ _)).trans hN)
        h6
    have h10 : NeBot (ae (volume.restrict (ball x (min ε ρ)))) :=
      ae_neBot.2 fun h0 =>
        (measure_ball_pos volume x (lt_min hε hρ)).ne' (by simpa using h0)
    obtain ⟨a, ha, ha'⟩ := (h9.and (ae_restrict_mem ho.measurableSet)).exists
    exact ⟨a, ball_subset_ball (min_le_left _ _) ha', diff_of_det ha, ha⟩
  · refine lt_of_le_of_ne (Gr_nonneg _ _) fun h0 => hzK ?_
    have h9 : h z ∈ FJ y := by rw [Str.FJ_eq]; exact h0.symm
    rw [show FJ y = h '' K from h8.symm] at h9
    obtain ⟨w, hw, e⟩ := h9
    rwa [← h4 (h2 hw) (hN hz) e]

/-- an attracting fixed point has small disks that are mapped into themselves -/
lemma attr_ball {F : ℂ → ℂ} {μ : ℂ} (hF : HasDerivAt F μ x) (hx : F x = x) (hμ : ‖μ‖ < 1)
    {W : Set ℂ} (hW : W ∈ 𝓝 x) :
    ∃ δ > 0, ball x δ ⊆ W ∧ ∀ z ∈ ball x δ, ∀ k : ℕ, F^[k] z ∈ ball x δ :=
  by
  obtain ⟨v, hv1, hv2⟩ := exists_between hμ
  obtain ⟨ρ, hρ, h1⟩ := RayL.rep_ball hF hx (u := -1) (by linarith [norm_nonneg μ]) hv1
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 hW
  have hm : MapsTo F (ball x (min ρ ε)) (ball x (min ρ ε)) := fun z hz =>
    by
    rw [mem_ball_iff_norm] at hz ⊢
    have h3 := (h1 z (hz.le.trans (min_le_left _ _))).2
    nlinarith [norm_nonneg (z - x)]
  exact
    ⟨min ρ ε, lt_min hρ hε, (ball_subset_ball (min_le_right _ _)).trans h2, fun z hz k =>
      hm.iterate k hz⟩

/-- **The multiplier is preserved, if one of the two is of modulus `≤ 1`.** -/
theorem mult_same {U : Set ℂ} (hg : Differentiable ℂ g) (hU : U ∈ 𝓝 x)
    (hh : HybVia h g (Kf g U) y) (hx : g x = x)
    (hle : ‖deriv g x‖ ≤ 1 ∨ ‖deriv (f y) (h x)‖ ≤ 1) : deriv (f y) (h x) = deriv g x :=
  by
  have hxK : x ∈ Kf g U := QE.fix_mem (mem_of_mem_nhds hU) hx
  have hol := Gehr.hybHol h g _ y hh
  obtain ⟨ρ, Q, -⟩ := loc_of_hyb hh hxK
  obtain ⟨N, H, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hh
  have hfy : Differentiable ℂ (f y) := differentiable_f y
  have hx' : f y (h x) = h x := by
    rw [← h7 x (h2 hxK) (by rw [hx]; exact h2 hxK), hx]
      -- the interior
  have hint : x ∈ interior (Kf g U) → deriv (f y) (h x) = deriv g x := fun hi =>
    by
    have hi' : InjOn h (interior (Kf g U)) := h4.mono (interior_subset.trans h2)
    refine
      (mult_conf (φ := h) (G₁ := g) (G₂ := f y)
          (hol.differentiableAt (isOpen_interior.mem_nhds hi))
          (Koebe.deriv_ne_zero_of_injOn isOpen_interior hol hi' hi) (hg x).hasDerivAt hx
          (hfy _).hasDerivAt ?_).symm
    have h9 : Tendsto g (𝓝 x) (𝓝 x) := by simpa only [hx] using hg.continuous.tendsto x
    filter_upwards [h1.mem_nhds (h2 hxK), h9.eventually (h1.mem_nhds (h2 hxK))] with z hz
      hz' using h7 z hz hz'
  by_cases a1 : ‖deriv g x‖ < 1
  · obtain ⟨δ, hδ, d1, d2⟩ := attr_ball (hg x).hasDerivAt hx a1 hU
    exact
      hint (mem_interior.2 ⟨_, fun z hz k => d1 (d2 z hz k), isOpen_ball, mem_ball_self hδ⟩)
  by_cases a2 : ‖deriv (f y) (h x)‖ < 1
  · obtain ⟨δ, hδ, -, d2⟩ := attr_ball (hfy _).hasDerivAt hx' a2 univ_mem
    refine hint (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [h1.mem_nhds (h2 hxK),
      (h3.continuousAt (h1.mem_nhds (h2 hxK))).preimage_mem_nhds (ball_mem_nhds _ hδ)] with
      z hz hz'
    have h9 : h z ∈ h '' Kf g U := by
      rw [h8]
      exact
        (isBounded_ball (x := h x) (r := δ)).subset (range_subset_iff.2 fun k => d2 _ hz' k)
    obtain ⟨w, hw, e⟩ := h9
    rwa [← h4 (h2 hw) hz e]
  · refine
      mult_eq (N := N) (H := H) ⟨h1, h3, h4, h5⟩
        (by rwa [ae_restrict_iff' h1.measurableSet] at h6) hg hfy (h2 hxK) hx h7
        (norm_pos_iff.1 (by linarith [not_lt.1 a1])) ?_
    exact
      hle.imp (fun h => le_antisymm h (not_lt.1 a1)) fun h => le_antisymm h (not_lt.1 a2)

/-! ## 2. The estimate -/

/-- a root of unity `≠ 1` of order dividing `q` is not very near `1` -/
lemma root_dist {z : ℂ} {q : ℕ} (hq : 0 < q) (hz : z ^ q = 1) (h1 : z ≠ 1) : 1 / (q : ℝ)
    ≤ ‖z - 1‖ := by
  have hn : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne').1 (by rw [← norm_pow, hz,
      norm_one])
  have h2 : ∑ j ∈ Finset.range q, z ^ j = 0 := by
    have := geom_sum_mul z q
    rw [hz, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  have h3 : ∀ j : ℕ, ‖1 - z ^ j‖ ≤ j * ‖z - 1‖ := fun j => by
    have := geom_sum_mul z j
    rw [norm_sub_rev, ← this, norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    simp [hn]
  have h4 : (q : ℂ) = ∑ j ∈ Finset.range q, (1 - z ^ j) := by rw [Finset.sum_sub_distrib, h2]; simp
  have h5 : (q : ℝ) ≤ q * (q * ‖z - 1‖) := by
    calc (q : ℝ) = ‖(q : ℂ)‖ := (Complex.norm_natCast q).symm
      _ ≤ ∑ j ∈ Finset.range q, ‖1 - z ^ j‖ := by rw [h4]; exact norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range q, (q * ‖z - 1‖ : ℝ) := Finset.sum_le_sum fun j hj => (h3 j).trans (by
          have : (j : ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.1 hj).le
          gcongr)
      _ = q * (q * ‖z - 1‖) := by simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hq']
  have := (le_mul_iff_one_le_right hq').1 h5
  linarith

/-- **The comparison of the two multipliers** at a parameter of the copy -/
theorem close {y₀ y' α e β : ℂ} {U' W : Set ℂ} (Z : Zero c n t t' y₀ y' α U' W e β) (hc : c ∈ M)
    {y : M} (hr : HRes c n y) :
    ∃ lam D D' : ℂ, (y : ℂ) = lam / 2 - lam ^ 2 / 4 ∧ lam = deriv (f c)^[n] α * exp (-D)
        * exp D' ∧ ‖D‖ ^ 2 ≤ 2 * (n * Real.log 2) * |Real.log ‖deriv (f c)^[n] α‖| ∧ ‖D'‖ ≤ 2 *
        Real.log 2 * ‖deriv (f c)^[n] α * exp (-D) - 1‖ := by
  have X := MilS.itf.dyn hc
  have hn := Z.hn
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨U₀, D₀⟩ := Z.D
  have hα := D₀.pull.αfix
  have hαK : α ∈ Kf (f c)^[n] U' := QE.fix_mem D₀.αmem hα
  -- the point over `α`
  set x := (f c)^[n - 1] α with hx
  have hfx : f c x = α := by rw [hx, ← Function.iterate_succ_apply' (f c), show (n - 1).succ =
      n by omega, hα]
  have hxfix : (f c)^[n] x = x := by rw [hx, comm_iter, hα]
  have hxd : deriv (f c)^[n] x = deriv (f c)^[n] α := mult_shift hn hα _
  have hxW : x ∈ Kf (f c)^[n] W := by rw [Z.pre, mem_preimage, hfx]; exact hαK
  obtain ⟨V, hV⟩ := Z.ql
  obtain ⟨U, V', hQ, hC⟩ := hr
  have eK := McL.mcM71 n c U V' W V hn hQ hV hC.1 hC.2.1 Z.zero
  have hxU : x ∈ U := by have : x ∈ Kf (f c)^[n] U := by rw [eK]; exact hxW
                         exact this 0
  have hUo : IsOpen U := (topQL hQ).1
  obtain ⟨h, hh⟩ := hyb_iff.1 hC.2.2
  have hg : Differentiable ℂ (f c)^[n] := Pseudo.f_iter_diff c n
  have hxK : x ∈ Kf (f c)^[n] U := QE.fix_mem hxU hxfix
  have hx' : f y (h x) = h x := by
    obtain ⟨N, H, -, h2, -, -, -, -, h7, -, -⟩ := hh
    rw [← h7 x (h2 hxK) (by rw [hxfix]; exact h2 hxK), hxfix]
  have hlam : deriv (f y) (h x) = 2 * h x := (FinOrb.hasDerivAt_f _ _).deriv
  have hy : (y : ℂ) = deriv (f y) (h x) / 2 - deriv (f y) (h x) ^ 2 / 4 := by
    have h1 : h x ^ 2 + (y : ℂ) = h x := hx'
    rw [hlam]; linear_combination h1
  rw [← hxd]
  by_cases hle : ‖deriv (f c)^[n] x‖ ≤ 1 ∨ ‖deriv (f y) (h x)‖ ≤ 1
  · refine ⟨_, 0, 0, hy, ?_, by rw [norm_zero, zero_pow two_ne_zero]; positivity,
      by rw [norm_zero]; positivity⟩
    rw [mult_same hg (hUo.mem_nhds hxU) hh hxfix hle]; simp
  push Not at hle
  obtain ⟨hrep, hrep'⟩ := hle
  obtain ⟨ρ, Q, hout⟩ := loc_of_hyb hh hxK
  have hTop := topQL hQ
  -- a ray at `x`
  obtain ⟨θ, ⟨p, hp, m, hm⟩, hθ⟩ := McL.lands (Btt.boett hc) (Gr_eq_zero hc) hn hxfix hrep
  have hex : ∃ q : ℕ, 0 < q ∧ ∃ m : ℤ, 2 ^ (n * q) * θ = θ + m := by
    obtain ⟨m', h⟩ := RayL.per_mul (N := 2) (θ := θ) (p := p) ⟨m, by exact_mod_cast hm⟩ n
    exact ⟨p, hp, m', by rw [Nat.mul_comm]; exact_mod_cast h⟩
  classical
  obtain ⟨hq0, hqp⟩ := Nat.find_spec hex
  have hqm : ∀ j, 0 < j → j < Nat.find hex → ¬ ∃ m : ℤ, 2 ^ (n * j) * θ = θ + m :=
      fun j h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  set q := Nat.find hex with hq
  have hq1 : q ≠ 1 := fun h1 => by
    rw [h1, mul_one] at hqp
    obtain ⟨k, hk⟩ := hqp
    have h2 : Lands Rb c (2 ^ 1 * θ) α := by have := X.ld_iter (y := x) (θ := θ) hθ 1; rwa
        [Function.iterate_one, hfx] at this
    exact (rays_α Z hc h2).2 ⟨2 * k, by push_cast; linear_combination 2 * hk⟩
  obtain ⟨ν, L, L', θ', hν, hL, hL1, hL', hL1', -, -, -⟩ := rep_transfer (Btt.boett hc)
      (Btt.boett y.property) hn hq0 hxfix hrep hqp hqm hθ Q (fun z hz h0 => hout z hz fun hzK =>
          h0.ne'
      (StarRot.Gr_fill (K_fill hn hTop hzK))) hx' hrep'
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hq' : (0 : ℝ) < q := by linarith
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  set w : ℂ := 2 * π * I * (ν / q) with hw
  have e1 : deriv (f c)^[n] x * exp (-(L - w)) = exp w :=
    by rw [← hL, ← Complex.exp_add]; congr 1; ring
  have hroot : exp w ^ q = 1 := by
    rw [← exp_natCast_mul, hw, show (q : ℂ) * (2 * π * I * (ν / q)) = ν * (2 * π * I) by field_simp,
        exp_int_mul_two_pi_mul_I]
  have hne : exp w ≠ 1 := fun h1 => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    have h2 : ((ν : ℤ) : ℂ) = ((q * k : ℤ) : ℂ) := by
      have h3 : (2 * π * I) * ((ν : ℂ) / q) = (2 * π * I) * k := by rw [← hw, hk]; ring
      have h4 := mul_left_cancel₀ two_pi_I_ne_zero h3
      rw [div_eq_iff hqc] at h4; push_cast; rw [h4]; ring
    have h2 : ν = q * k := by exact_mod_cast h2
    rw [h2] at hν
    have h3 := Int.isUnit_iff.1 (hν.isUnit_of_dvd' dvd_rfl (dvd_mul_right _ _))
    omega
  have hLre : L.re = Real.log ‖deriv (f c)^[n] x‖ := by rw [← hL, norm_exp, Real.log_exp]
  have hL0 : 0 < L.re := by rw [hLre]; exact Real.log_pos hrep
  refine ⟨_, L - w, L' - w, hy, ?_, ?_, ?_⟩
  · rw [e1, ← Complex.exp_add, ← hL']; congr 1; ring
  · rw [← hLre, abs_of_pos hL0]
    refine hL1.trans (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hqr) hL0.le)
  · rw [e1]
    have h2 := root_dist hq0 hroot hne
    have h3 : (L' - w).re = L'.re := by
      have : w = ((2 * π * (ν / q) : ℝ) : ℂ) * I := by rw [hw]; push_cast; ring
      rw [this]; simp
    have h4 : L'.re ≤ ‖L' - w‖ := h3 ▸ re_le_norm _
    have h5 : ‖L' - w‖ ≤ 2 * Real.log 2 / q := by
      have h6 : ‖L' - w‖ ^ 2 ≤ 2 * Real.log 2 / q * ‖L' - w‖ := hL1'.trans
          (mul_le_mul_of_nonneg_left h4 (by positivity))
      rcases (norm_nonneg (L' - w)).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · rw [sq] at h6; exact le_of_mul_le_mul_right h6 h0
    refine h5.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## 3. The limit -/

/--
**The target `Tun.RootLimit`**: the straightening map is continuous at the root, with value `1/4`.
-/
theorem rootLimit : Tun.RootLimit :=
  by
  intro n t t' r P c y hc hcr
  have hcM : ∀ k, c k ∈ M := fun k => (hc k).1.1
  have hZ : ∀ k, ∃ α y₀ y' U' W e β, Zero (c k) n t t' y₀ y' α U' W e β := fun k => by
    obtain ⟨y₀, y', α, U', W, e, β, Z⟩ := exists_zero P (hc k).1 (hc k).2.1;
    exact ⟨α, y₀, y', U', W, e, β, Z⟩
  choose α hα using hZ
  have hμ := mult_one P hcM hα hcr
  set μ : ℕ → ℂ := fun k => deriv (f (c k))^[n] (α k) with hμd
  have hcl :
    ∀ k,
      ∃ lam D D' : ℂ,
        ((y k : M) : ℂ) = lam / 2 - lam ^ 2 / 4 ∧
          lam = μ k * exp (-D) * exp D' ∧
            ‖D‖ ^ 2 ≤ 2 * (n * Real.log 2) * |Real.log ‖μ k‖| ∧
              ‖D'‖ ≤ 2 * Real.log 2 * ‖μ k * exp (-D) - 1‖ :=
    fun k => by obtain ⟨y₀, y', U', W, e, β, Z⟩ := hα k; exact close Z (hcM k) (hc k).2.2
  choose lam D D' a1 a2 a3 a4 using hcl
  have hD : Tendsto D atTop (𝓝 0) :=
    by
    have h1 : Tendsto (fun k => 2 * (n * Real.log 2) * |Real.log ‖μ k‖|) atTop (𝓝 0) :=
      by
      have h2 : Tendsto (fun k => Real.log ‖μ k‖) atTop (𝓝 0) :=
        by
        have := (Real.continuousAt_log (x := ‖(1 : ℂ)‖) (by simp)).tendsto.comp hμ.norm
        simpa [Function.comp_def] using this
      simpa using h2.abs.const_mul (2 * (n * Real.log 2))
    have h3 := squeeze_zero (fun k => sq_nonneg ‖D k‖) a3 h1
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
    rw [Real.sqrt_zero] at h4
    exact
      tendsto_zero_iff_norm_tendsto_zero.2 (h4.congr fun k => Real.sqrt_sq (norm_nonneg _))
  have hw : Tendsto (fun k => μ k * exp (-D k)) atTop (𝓝 1) :=
    by
    have h1 := hμ.mul ((continuous_exp.tendsto _).comp hD.neg)
    simpa using h1
  have hD' : Tendsto D' atTop (𝓝 0) :=
    by
    refine
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) a4 ?_)
    simpa using ((hw.sub_const 1).norm).const_mul (2 * Real.log 2)
  have hlam : Tendsto lam atTop (𝓝 1) :=
    by
    have h1 := hw.mul ((continuous_exp.tendsto _).comp hD')
    simp only [exp_zero, mul_one] at h1
    exact h1.congr fun k => (a2 k).symm
  rw [tendsto_subtype_rng]
  have h1 := (hlam.div_const 2).sub ((hlam.pow 2).div_const 4)
  rw [show (1 : ℂ) / 2 - 1 ^ 2 / 4 = 1 / 4 by norm_num] at h1
  exact h1.congr fun k => (a1 k).symm

end MLC.TnF
