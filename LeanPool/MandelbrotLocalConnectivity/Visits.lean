/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import LeanPool.MandelbrotLocalConnectivity.FirstVariation
public import LeanPool.MandelbrotLocalConnectivity.Passage
public import LeanPool.MandelbrotLocalConnectivity.Crossing

/-! # The visits of the critical orbit near the root, [Jas26b, Sections 16.2-16.4]

Lemma 16.2, Proposition 16.3, Lemma 16.4 and Proposition 16.5 of M. Jaswal, *Local connectivity at
unbounded
denominators* (`papers/jas26b.pdf`, pp. 79-83), and the hypotheses `Passage.PassageHyp` of
Sections 16.5 and 16.6, for
the family of ALL satellite components `Sat C Λ` with given `C > 0` and `Λ`. So the constants
depend on `C`, `Λ` only,
which are absolute in the paper. CONDITIONAL on the fields of `Near.Cyc` and `Sat` (each with its
number) and on
Schottky's theorem (ACCEPTED). No instance of `Sat` is given: it would be an actual satellite
component.

* `lemma_16_2`, `prop_16_3`: the visits in the directed coordinates.
* `lemma_16_4`, `green_le`: coarse bounds through the root; `green_le` has the form of the field
  `green_le` of
  `Crossing.Inputs`.
* `passageHyp`: `PassageHyp` for all components and all phases; `passageHyp_zero`: the phase `0`.
* `prop_16_5_a`, `prop_16_5_b`, `prop_16_5_c`, `prop_16_5_d`: Proposition 16.5 in all phases.

Order of the proofs, without a circle: 15.4-15.6, 16.2, 16.3 (from 16.2 and Corollary 4.2(b)),
16.4 (from 16.3 and
Corollary 4.2(a)), 16.5 (from 16.3 and 16.4).

Variables. Section 15 uses `s = log(μ - 1)`, Section 16 uses `s = log v` with `v = log μ`. The
exact change of variable is
`br s = s + log((e^v - 1)/v)`; nothing is approximated. The point `a = Jv` of the covering `𝒜` is
`σ = s + log J`.

Differences in the proofs.
* 16.2: the constant is `1` because, by Proposition 15.5(c), the limit map is unbounded on
  `[0,1)`. This replaces the
  comparison of two inverse branches in the paper. The recursion of `Q(B^m(y_*))` is exact
  (`Qf_step`).
* 16.3: Schottky on one large disk about a point of the line `Im σ = π`, and the identity theorem
  along an
  ultrafilter, replace Montel's theorem on `𝒜₀`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Visits

open MLC.Near (Cyc Schottky)
open MLC.Near.Cyc (lim lim_k lim_s)
open MLC.Passage (V E X cover ell hq g)

/-! ## Limits along an ultrafilter -/

lemma exists_ulim {ι : Type*} (U : Ultrafilter ι) {x : ι → ℂ} {B : ℝ} (h : ∀ᶠ ν in U, ‖x ν‖ ≤ B) :
    ∃ a : ℂ, ‖a‖ ≤ B ∧ Tendsto x U (𝓝 a) := by
  obtain ⟨a, ha, h1⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (U.map x) (by
    rw [le_principal_iff]
    change ∀ᶠ ν in (U : Filter ι), x ν ∈ closedBall 0 B
    filter_upwards [h] with ν hν using by simpa using hν)
  exact ⟨a, by simpa using ha, h1⟩

lemma exists_ulim_mem {ι Y : Type*} [TopologicalSpace Y] (U : Ultrafilter ι) {x : ι → Y} {K : Set Y}
    (hK : IsCompact K) (h : ∀ᶠ ν in U, x ν ∈ K) : ∃ a ∈ K, Tendsto x U (𝓝 a) := by
  obtain ⟨a, ha, h1⟩ := hK.ultrafilter_le_nhds (U.map x) (by
    rw [le_principal_iff]; exact h)
  exact ⟨a, ha, h1⟩

/-- **The normal family argument**: a locally bounded family of holomorphic functions on a disk
has a holomorphic
limit along every ultrafilter, the convergence is continuous, and the derivatives converge. -/
lemma holo_limit' {ι : Type*} (U : Ultrafilter ι) {g : ι → ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hd : ∀ᶠ ν in U, DifferentiableOn ℂ (g ν) (ball a R))
    (hb : ∀ z ∈ ball a R, ∃ r > 0, ball z r ⊆ ball a R ∧ ∃ S : ℝ, ∀ᶠ ν in U, ∀ y ∈ ball z r,
        ‖g ν y‖ ≤ S) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball a R) ∧ (∀ z ∈ ball a R, Tendsto (fun ν => g ν z)
        U (𝓝 (G z))) ∧
      (∀ (x : ι → ℂ) (z : ℂ), z ∈ ball a R → Tendsto x U (𝓝 z) → Tendsto (fun ν => g ν (x ν))
          U (𝓝 (G z))) ∧
      ∀ z ∈ ball a R, Tendsto (fun ν => deriv (g ν) z) U (𝓝 (deriv G z)) := by
  have h0 : ∀ z : ℂ, ∃ w : ℂ, z ∈ ball a R → Tendsto (fun ν => g ν z) U (𝓝 w) := fun z => by
    by_cases hz : z ∈ ball a R
    · obtain ⟨r, hr, -, S, hS⟩ := hb z hz
      obtain ⟨w, -, hw⟩ := exists_ulim U (x := fun ν => g ν z) (B := S) (hS.mono fun ν h => h z
          (mem_ball_self hr))
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose G hG using h0
  -- a Lipschitz bound near `z`
  have hL : ∀ z ∈ ball a R, ∃ r > 0, ∃ D : ℝ, 0 ≤ D ∧ ball z r ⊆ ball a R ∧ (∀ᶠ ν in U,
      ∀ y ∈ ball z r,
      ‖g ν y - g ν z‖ ≤ D * ‖y - z‖) ∧ ∀ y ∈ ball z r, ‖G y - G z‖ ≤ D * ‖y - z‖ := by
    intro z hz
    obtain ⟨r, hr, hsub, S, hb'⟩ := hb z hz
    have hS : 0 ≤ S := by
      obtain ⟨ν, hν⟩ := hb'.exists
      exact (norm_nonneg _).trans (hν z (mem_ball_self hr))
    have h1 : ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖g ν y - g ν z‖ ≤ 2 * S / r * ‖y - z‖ := by
      filter_upwards [hd, hb'] with ν h1 h2 y hy
      exact MLC.Near.osc (h1.mono hsub) h2 hy
    refine ⟨r, hr, 2 * S / r, by positivity, hsub, h1, fun y hy => ?_⟩
    exact le_of_tendsto ((hG y (hsub hy)).sub (hG z hz)).norm (h1.mono fun ν h => h y hy)
  have hloc : TendstoLocallyUniformlyOn g G U (ball a R) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨r, hr, D, hD, hsub, h1, h2⟩ := hL z hz
    have hr' : 0 < min r (ε / (3 * (D + 1))) := by positivity
    refine ⟨ball z (min r (ε / (3 * (D + 1)))), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr'),
        ?_⟩
    filter_upwards [h1, Metric.tendsto_nhds.1 (hG z hz) (ε / 3) (by positivity)] with ν h3 h4 y hy
    have hy1 : y ∈ ball z r := ball_subset_ball (min_le_left _ _) hy
    have hy2 : D * ‖y - z‖ ≤ ε / 3 := by
      have h5 : ‖y - z‖ < ε / (3 * (D + 1)) := by
        rw [mem_ball_iff_norm] at hy; exact hy.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h5
      nlinarith [norm_nonneg (y - z)]
    rw [dist_eq_norm] at h4
    rw [dist_eq_norm]
    calc ‖G y - g ν y‖ = ‖(G y - G z) - (g ν z - G z) - (g ν y - g ν z)‖ := by congr 1; ring
      _ ≤ ‖G y - G z‖ + ‖g ν z - G z‖ + ‖g ν y - g ν z‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ < ε := by linarith [h2 y hy1, h3 y hy1]
  refine ⟨G, hloc.differentiableOn hd isOpen_ball, hG, fun x z hz hx => ?_, fun z hz => ?_⟩
  · obtain ⟨r, hr, D, hD, hsub, h1, -⟩ := hL z hz
    have h3 : Tendsto (fun ν => g ν (x ν) - g ν z) U (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ν => D * ‖x ν - z‖) ?_ ?_
      · filter_upwards [h1, hx.eventually (ball_mem_nhds z hr)] with ν h3 h4 using h3 _ h4
      · have := ((hx.sub_const z).norm).const_mul D
        simpa using this
    simpa using h3.add (hG z hz)
  · exact (hloc.deriv hd isOpen_ball).tendsto_at hz

lemma holo_limit {ι : Type*} (U : Ultrafilter ι) {g : ι → ℂ → ℂ} {a : ℂ} {R S : ℝ}
    (hd : ∀ᶠ ν in U, DifferentiableOn ℂ (g ν) (ball a R))
    (hb : ∀ᶠ ν in U, ∀ z ∈ ball a R, ‖g ν z‖ ≤ S) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball a R) ∧
        (∀ z ∈ ball a R, Tendsto (fun ν => g ν z) U (𝓝 (G z))) ∧
          ∀ (x : ι → ℂ) (z : ℂ),
            z ∈ ball a R → Tendsto x U (𝓝 z) → Tendsto (fun ν => g ν (x ν)) U (𝓝 (G z)) :=
  by
  obtain ⟨G, h1, h2, h3, -⟩ :=
    holo_limit' U hd
      (fun z hz =>
        by
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
        exact ⟨r, hr, hsub, S, hb.mono fun ν h y hy => h y (hsub hy)⟩)
  exact ⟨G, h1, h2, h3⟩

/-! ## The functions `X` and `σ ↦ log (e^v - 1)` -/

/-- `log(1 - q)` with the real logarithm, times `-1/(2πi)`: the limit in Lemma 16.2 -/
noncomputable def L (q : ℝ) : ℂ := -(1 / (2 * π * I)) * (Real.log (1 - q) : ℝ)

/--
The change of variable between the two sections: `s = log v` with `v = log μ` in Section 16 and
`br s = log (μ - 1)` in Section 15. It is `s + log((e^v-1)/v)`, tangent to the identity at `Re s =
-∞`.
-/
noncomputable def br (s : ℂ) : ℂ :=
  s + ell (exp s)

lemma exp_br {s : ℂ} (hs : ‖exp s‖ < 2 * π) : exp (br s) = exp (exp s) - 1 := by
  rw [br, exp_add, Passage.exp_ell hs, Passage.hq_mul]

lemma one_add_exp_br {s : ℂ} (hs : ‖exp s‖ < 2 * π) : 1 + exp (br s) = exp (exp s) := by
  rw [exp_br hs]; ring

lemma br_diff {s : ℂ} (hs : ‖exp s‖ < 2 * π) : DifferentiableAt ℂ br s := by
  have h1 : DifferentiableAt ℂ ell (exp s) :=
    Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by simpa using hs))
  exact differentiableAt_id.add (h1.comp s differentiableAt_exp)

lemma norm_exp_sub_one_le {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖exp v - 1‖ ≤ 2 * ‖v‖ :=
  Complex.norm_exp_sub_one_le hv

lemma one_lt_two_pi : (1 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]

lemma br_re {s : ℂ} (hs : ‖exp s‖ ≤ 1) : (br s).re ≤ s.re + Real.log 2 := by
  have h1 := norm_exp_sub_one_le hs
  rw [← exp_br (hs.trans_lt one_lt_two_pi), norm_exp, norm_exp] at h1
  have h2 : Real.exp (br s).re ≤ Real.exp (s.re + Real.log 2) := by
    rw [Real.exp_add, Real.exp_log two_pos]; linarith
  exact Real.exp_le_exp.1 h2

/-- On the line `Im s = π` the change of variable is real. -/
lemma br_real {y : ℝ} (hy : y < Real.log (2 * π)) :
    br (y + π * I) = (Real.log (1 - Real.exp (-Real.exp y)) : ℝ) + π * I := by
  have h1 := Passage.X_real hy
  unfold X at h1
  have h2 := mul_left_cancel₀ (neg_ne_zero.2 (one_div_ne_zero Passage.tpi_ne)) h1
  rw [br, ← h2]; ring

lemma X_line {y : ℝ} (hy : y < Real.log (2 * π)) :
    X (y + π * I) = L (Real.exp (-Real.exp y)) :=
  Passage.X_real hy

/-- `X'(σ) = a V(X(σ))` with `a = e^σ`: the solution of `x' = a V(x)` -/
lemma X_deriv {σ : ℂ} (hσ : σ ∈ cover) : HasDerivAt X (exp σ * V (X σ)) σ :=
  by
  have hd : DifferentiableAt ℂ X σ :=
    by
    have h1 : DifferentiableAt ℂ ell (exp σ) :=
      Passage.ell_diff.differentiableAt
        (isOpen_ball.mem_nhds (by simpa using Passage.norm_exp_lt hσ))
    have h2 : DifferentiableAt ℂ (fun σ => ell (exp σ)) σ := h1.comp σ differentiableAt_exp
    unfold X
    exact ((differentiableAt_id.sub_const _).add h2).const_mul _
  have h1 :
    HasDerivAt (fun σ => exp (-(2 * π * I * X σ)))
      (exp (-(2 * π * I * X σ)) * -(2 * π * I * deriv X σ)) σ :=
    ((hd.hasDerivAt.const_mul (2 * π * I)).neg).cexp
  have h2 : HasDerivAt (fun σ => 1 - exp (exp σ)) (-(exp (exp σ) * exp σ)) σ := by
    simpa using ((hasDerivAt_exp σ).cexp).const_sub 1
  have h3 : (fun σ => exp (-(2 * π * I * X σ))) =ᶠ[𝓝 σ] fun σ => 1 - exp (exp σ) := by
    filter_upwards [Passage.isOpen_cover.mem_nhds hσ] with z hz using Passage.exp_X hz
  have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
  have h5 := Passage.exp_X hσ
  have h6 : exp (2 * π * I * X σ) * exp (-(2 * π * I * X σ)) = 1 := by rw [← exp_add]; simp
  have h7 := exp_ne_zero (-(2 * π * I * X σ))
  have h8 := Passage.tpi_ne
  refine hd.hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (mul_ne_zero h7 h8)
  have h9 : exp (exp σ) = 1 - exp (-(2 * π * I * X σ)) := by rw [h5]; ring
  rw [h9] at h4
  have h10 :
    exp (-(2 * π * I * X σ)) * (2 * π * I) * (exp σ * V (X σ)) =
      exp σ *
        (exp (2 * π * I * X σ) * exp (-(2 * π * I * X σ)) - exp (-(2 * π * I * X σ))) :=
    by unfold V; field_simp
  rw [h10, h6]
  linear_combination -h4

lemma cover_add_log {σ : ℂ} (hσ : σ ∈ cover) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    σ + Real.log t ∈ cover :=
  by
  have := Real.log_nonpos ht.le ht1
  have h1 : σ.re < Real.log (2 * π) := hσ
  change (σ + (Real.log t : ℝ)).re < Real.log (2 * π)
  rw [add_re, ofReal_re]; linarith

lemma E_period (x : ℂ) (r : ℤ) : E (r + x) = E x :=
  by
  unfold E
  rw [show -(2 * π * I * (r + x)) = -(2 * π * I * x) + (-r : ℤ) * (2 * π * I) by push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-! ## The real orbit, proof of Lemma 16.2 -/

/-- `B_ρ(y) = y(ρ - y)/(1 - ρy)`, the return in the coordinate `y = -b_0` -/
noncomputable def Bl (ρ y : ℂ) : ℂ := y * (ρ - y) / (1 - ρ * y)
/-- the same on the reals -/
noncomputable def Br (ρ y : ℝ) : ℝ := y * (ρ - y) / (1 - ρ * y)
/-- `y_* = ρ/(1 + √(1-ρ²))`, the critical point of `B_ρ` -/
noncomputable def ystar (ρ : ℝ) : ℝ := ρ / (1 + √(1 - ρ ^ 2))
/-- `Q(y) = 4y/(1+y)²` -/
noncomputable def Qf (y : ℝ) : ℝ := 4 * y / (1 + y) ^ 2

lemma Bl_ofReal (ρ y : ℝ) : Bl ρ y = Br ρ y := by simp [Bl, Br]

lemma one_sub_Qf {y : ℝ} (hy : 0 ≤ y) : 1 - Qf y = ((1 - y) / (1 + y)) ^ 2 := by
  unfold Qf; have : 1 + y ≠ 0 := by positivity
  field_simp; ring

/-- One step of the orbit in the coordinate `Q`, exactly. -/
lemma Qf_step {ρ y : ℝ} (hρ : ρ < 1) (hy : 0 ≤ y) (hy1 : y < 1) :
    Qf (Br ρ y) = ρ * Qf y - (1 - ρ) ^ 2 / 4 * (Qf y ^ 2 / (1 - Qf y)) := by
  have h1 : 1 - ρ * y ≠ 0 := by nlinarith
  have h2 : 1 + y ≠ 0 := by positivity
  have h3 : 1 - y ≠ 0 := by linarith
  have h4 : 1 + Br ρ y = (1 - y) * (1 + y) / (1 - ρ * y) := by
    unfold Br; rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; ring
  rw [one_sub_Qf hy, Qf, h4]
  unfold Br Qf
  field_simp; ring

lemma ystar_spec {ρ : ℝ} (hρ : ρ < 1) (hρ0 : 0 < ρ) : 0 < ystar ρ ∧ ystar ρ < ρ ∧
    1 - Qf (ystar ρ) = (1 - ρ) / (1 + ρ) := by
  have h0 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hw : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 h0
  have hw2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h0.le
  set w := √(1 - ρ ^ 2) with hwd
  have h1 : 0 < ystar ρ := by unfold ystar; positivity
  refine ⟨h1, ?_, ?_⟩
  · unfold ystar; rw [← hwd, div_lt_iff₀ (by positivity)]; nlinarith
  · rw [one_sub_Qf h1.le]
    unfold ystar; rw [← hwd]
    have h2 : 1 + w ≠ 0 := by positivity
    have h3 : 1 + w + ρ ≠ 0 := by positivity
    have h5 : (1 - ρ / (1 + w)) / (1 + ρ / (1 + w)) = (1 + w - ρ) / (1 + w + ρ) := by field_simp
    rw [h5, div_pow, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * ρ) * hw2

/-- the coordinate of the visit `u_m` -/
noncomputable def orb (ρ : ℝ) (m : ℕ) : ℝ := (Br ρ)^[m] (ystar ρ)

lemma orb_mem {ρ : ℝ} (hρ : ρ < 1) (hρ0 : 0 < ρ) (m : ℕ) : 0 ≤ orb ρ m ∧ orb ρ m ≤ ystar ρ := by
  obtain ⟨h1, h2, -⟩ := ystar_spec hρ hρ0
  induction m with
  | zero => exact ⟨h1.le, le_rfl⟩
  | succ m ih =>
    obtain ⟨h3, h4⟩ := ih
    rw [orb, Function.iterate_succ_apply', ← orb]
    have h5 : 0 < 1 - ρ * orb ρ m := by nlinarith
    refine ⟨div_nonneg (mul_nonneg h3 (by linarith)) h5.le, le_trans ?_ h4⟩
    rw [Br, div_le_iff₀ h5]
    nlinarith [mul_nonneg h3 (by nlinarith : 0 ≤ (1 - ρ * orb ρ m) - (ρ - orb ρ m))]

lemma orb_lt {ρ : ℝ} (hρ : ρ < 1) (hρ0 : 0 < ρ) (m : ℕ) : orb ρ m < 1 := by
  linarith [(orb_mem hρ hρ0 m).2, (ystar_spec hρ hρ0).2.1]

lemma Qf_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Qf y := by unfold Qf; positivity

lemma Qf_lt {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) : Qf y < 1 := by
  have h1 := one_sub_Qf hy
  have : 0 < ((1 - y) / (1 + y)) ^ 2 := by have : 0 < 1 - y := by linarith
                                           positivity
  linarith

lemma Qorb_succ {ρ : ℝ} (hρ : ρ < 1) (hρ0 : 0 < ρ) (m : ℕ) : Qf (orb ρ (m + 1)) =
    ρ * Qf (orb ρ m) - (1 - ρ) ^ 2 / 4 * (Qf (orb ρ m) ^ 2 / (1 - Qf (orb ρ m))) := by
  rw [orb, Function.iterate_succ_apply', ← orb]
  exact Qf_step hρ (orb_mem hρ hρ0 m).1 (orb_lt hρ hρ0 m)

lemma Qorb_le {ρ : ℝ} (hρ : ρ < 1) (hρ0 : 0 < ρ) (m : ℕ) : Qf (orb ρ m) ≤ ρ ^ m := by
  induction m with
  | zero => simpa using (Qf_lt (orb_mem hρ hρ0 0).1 (orb_lt hρ hρ0 0)).le
  | succ m ih =>
    have h1 := Qf_lt (orb_mem hρ hρ0 m).1 (orb_lt hρ hρ0 m)
    have h2 : 0 ≤ (1 - ρ) ^ 2 / 4 * (Qf (orb ρ m) ^ 2 / (1 - Qf (orb ρ m))) := by
      have : 0 < 1 - Qf (orb ρ m) := by linarith
      positivity
    rw [Qorb_succ hρ hρ0, pow_succ ρ m]
    nlinarith

/-- The first part of the proof of Lemma 16.2: `Q(B^m(y_*)) = ρ^m + o(1)`, with a rate. -/
lemma Qorb_ge {ρ K : ℝ} (hρ : ρ < 1) (hρ0 : 0 < ρ) (m : ℕ) (hm : (1 - ρ) * m ≤ K) :
    ρ ^ m - Qf (orb ρ m) ≤ 2 * (1 - ρ) + (1 - ρ) * (1 + K) * √m := by
  have hlam : 0 < 1 - ρ := by linarith
  have hstep : ∀ m : ℕ, ρ ^ (m + 1) - Qf (orb ρ (m + 1)) ≤ (ρ ^ m - Qf (orb ρ m))
      + (1 - ρ) ^ 2 / 4 * (1 / (1 - Qf (orb ρ m))) := by
    intro m
    have h1 := Qf_lt (orb_mem hρ hρ0 m).1 (orb_lt hρ hρ0 m)
    have h2 := Qf_nonneg (orb_mem hρ hρ0 m).1
    have h3 := Qorb_le hρ hρ0 m
    have h4 : 0 < 1 - Qf (orb ρ m) := by linarith
    have h5 : Qf (orb ρ m) ^ 2 / (1 - Qf (orb ρ m)) ≤ 1 / (1 - Qf (orb ρ m)) := by
      gcongr; nlinarith
    rw [Qorb_succ hρ hρ0, pow_succ ρ m]
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (1 - ρ) ^ 2 / 4)
    nlinarith
  have h00 : ρ ^ 0 - Qf (orb ρ 0) ≤ (1 - ρ) := by
    have := (ystar_spec hρ hρ0).2.2
    rw [pow_zero]; change 1 - Qf (ystar ρ) ≤ _
    rw [this, div_le_iff₀ (by positivity)]; nlinarith
  have hK : 0 ≤ K := le_trans (by positivity) hm
  induction m with
  | zero => simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]; linarith
  | succ m ih =>
    have h1 := hstep m
    push_cast at hm ⊢
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have h2 : (1 - ρ) ^ 2 / 4 * (1 / (1 - Qf (orb ρ 0))) ≤ 1 - ρ := by
        have h3 : 1 - Qf (orb ρ 0) = (1 - ρ) / (1 + ρ) := (ystar_spec hρ hρ0).2.2
        rw [h3, one_div_div]
        have : (1 - ρ) ^ 2 / 4 * ((1 + ρ) / (1 - ρ)) = (1 - ρ) * ((1 + ρ) / 4) := by field_simp
        rw [this]; nlinarith
      refine h1.trans ((add_le_add h00 h2).trans ?_)
      rw [← two_mul]; exact le_add_of_nonneg_right (by positivity)
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have h2 := ih (by nlinarith)
      -- `1 - ρ^m ≥ mλ/(1+mλ)`
      have h3 : ρ ^ m ≤ 1 / (1 + m * (1 - ρ)) := by
        have h5 := one_add_mul_le_pow (a := 1 - ρ) (by linarith) m
        have h6 : ρ ^ m * (1 + (1 - ρ)) ^ m ≤ 1 := by
          rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg (1 - ρ)])
        rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans h6
      have h4 : m * (1 - ρ) / (1 + m * (1 - ρ)) ≤ 1 - Qf (orb ρ m) := by
        have h5 := Qorb_le hρ hρ0 m
        have h6 : m * (1 - ρ) / (1 + m * (1 - ρ)) = 1 - 1 / (1 + m * (1 - ρ)) := by field_simp; ring
        rw [h6]; linarith
      have h5 : 1 / (1 - Qf (orb ρ m)) ≤ (1 + m * (1 - ρ)) / (m * (1 - ρ)) := by
        rw [← one_div_div (m * (1 - ρ))]; exact one_div_le_one_div_of_le (by positivity) h4
      have h6 : (1 - ρ) ^ 2 / 4 * (1 / (1 - Qf (orb ρ m))) ≤ (1 - ρ) * (1 + K) * (1 / (4 * m)) := by
        calc _ ≤ (1 - ρ) ^ 2 / 4 * ((1 + m * (1 - ρ)) / (m * (1 - ρ))) := by gcongr
          _ = (1 - ρ) * (1 + m * (1 - ρ)) * (1 / (4 * m)) := by field_simp
          _ ≤ _ := by gcongr; nlinarith
      have h7 : 1 / (4 * (m : ℝ)) ≤ √((m : ℝ) + 1) - √m := by
        have a1 : √((m : ℝ) + 1) ≤ m + 1 := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        have a2 : √(m : ℝ) ≤ m := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
        have a3 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)
        have a4 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ))
        have a5 : 0 < √((m : ℝ) + 1) := by positivity
        have a6 : 0 ≤ √(m : ℝ) := by positivity
        have a7 : √((m : ℝ) + 1) - √m = 1 / (√((m : ℝ) + 1) + √m) := by
          rw [eq_div_iff (by positivity)]; nlinarith
        rw [a7]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ (1 - ρ) * (1 + K))
      nlinarith

/-- the inverse of `Q` on `[0,1)` -/
noncomputable def Yf (q : ℝ) : ℝ := (1 - √(1 - q)) / (1 + √(1 - q))

lemma Yf_cont : Continuous Yf := by
  unfold Yf
  have h : Continuous fun q : ℝ => √(1 - q) := by fun_prop
  exact (continuous_const.sub h).div (continuous_const.add h) (fun q => by positivity)

lemma Yf_Qf {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) : Yf (Qf y) = y := by
  have h1 : √(1 - Qf y) = (1 - y) / (1 + y) := by
    rw [one_sub_Qf hy, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
  have : 1 + y ≠ 0 := by positivity
  rw [Yf, h1]; field_simp; ring

lemma Yf_mem {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) : 0 ≤ Yf q ∧ Yf q < 1 := by
  have h1 : 0 < √(1 - q) := Real.sqrt_pos.2 (by linarith)
  have h2 : √(1 - q) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [Yf, div_lt_one (by positivity)]; linarith

lemma Qf_Yf {q : ℝ} (hq1 : q ≤ 1) : Qf (Yf q) = q := by
  have h1 : √(1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have h2 : 0 ≤ √(1 - q) := Real.sqrt_nonneg _
  set w := √(1 - q)
  have h3 : 1 + Yf q = 2 / (1 + w) := by change 1 + (1 - w) / (1 + w) = _; field_simp; ring
  rw [Qf, h3]; change 4 * ((1 - w) / (1 + w)) / _ = _
  field_simp; linarith

/-! ## The setting -/

/-- A satellite component near its root: the cycle `W` of `Cyc` (Section 15), with the multiplier
chart through
`μ = 1` and the critical orbit. `Λ` is absolute (`e^Λ = 2 c_W ≤ c_*` in the paper), and so is `C`.
The fields:
* `ψ`, `ψ_diff`, `c_eq`: the chart `ψ_H` is holomorphic on a disk of absolute radius about `1`, NEW
  [Jas26b, Theorem 2.1];
* `c_le`: [Jas26b, Lemma 4.1], last line;
* `cor_4_2a`: NEW [Jas26b, Corollary 4.2(a)] with `e^Λ ≤ c_*`; it includes the root `μ = 1`;
* `lemma_5_1a`: [Jas26b, Lemma 5.1(a)] for real multipliers `μ = 1 - e^t`, and the choice of the
  label `w_0` on the
  line `Im s = π` (Section 15.1: `w_0` lies in the immediate basin of `0`). `φ` is the inverse of
  `b_0`, and `κ`, `a`
  are the parameters of the Blaschke product. ACCEPTED content (Riemann map of the basin;
  textbook). -/
structure Sat (C Λ : ℝ) extends Cyc C Λ where
  /-- The multiplier chart of the satellite component near one. -/
  ψ : ℂ → ℂ
  ψ_diff : DifferentiableOn ℂ ψ (ball 1 (Real.exp Λ))
  c_eq : ∀ s : ℂ, s.re < Λ → c s = ψ (1 + exp s)
  c_le : ∀ μ ∈ ball (1 : ℂ) (Real.exp Λ), ‖ψ μ‖ ≤ 3
  cor_4_2a : ∀ N : ℕ, 1 ≤ N → ∀ μ : ℂ, N * ‖μ - 1‖ < Real.exp Λ →
    InjOn (fun l : ℕ => (f (ψ μ))^[l] 0) (Iic (N * n)) ∧
      ∀ g, Crossing.IsGreen (ψ μ) g → g < (2 : ℝ) ^ (-(N * n : ℝ))
  lemma_5_1a : ∀ t : ℝ, t < Λ → t < 0 → ∃ (φ : ℂ → ℂ) (κ a : ℂ), DifferentiableOn ℂ φ (ball 0 1) ∧
    InjOn φ (ball 0 1) ∧ φ 0 = w 0 (t + π * I) ∧ 0 ∈ φ '' ball 0 1 ∧ ‖κ‖ = 1 ∧ κ * a =
        -(1 + exp (t + π * I)) ∧
    κ * ((1 - a) / (1 - starRingEnd ℂ a)) = 1 ∧
    ∀ b ∈ ball (0 : ℂ) 1, (f (c (t + π * I)))^[n] (φ b) = φ (κ * b * ((b - a) / (1 - starRingEnd ℂ
        a * b)))

/-- The visit `u_{j,i} = z_{jn+i}` in the directed coordinate at `w_i`; `s = log(μ - 1)`. -/
noncomputable def vis {C Λ : ℝ} (Z : Cyc C Λ) (j i : ℕ) (s : ℂ) : ℂ :=
  ((f (Z.c s))^[j * Z.n + i] 0 - Z.w i s) / Z.δ i s

section
variable {C Λ : ℝ}

lemma vis_phase {Z : Cyc C Λ} {s : ℂ} (hs : s.re < Λ) (j i : ℕ) :
    vis Z j i s = Z.ret 0 i s (vis Z j 0 s) :=
  by
  have h0 := Cyc.δ_ne (Z := Z) hs 0
  rw [vis, Cyc.ret, vis]
  simp only [Nat.cast_zero, add_zero, zero_add]
  rw [mul_div_cancel₀ _ h0, add_sub_cancel, ← Function.iterate_add_apply, add_comm i]

lemma vis_succ {Z : Cyc C Λ} {s : ℂ} (hs : s.re < Λ) (j : ℕ) :
    vis Z (j + 1) 0 s = Z.ret 0 Z.n s (vis Z j 0 s) :=
  by
  have h0 := Cyc.δ_ne (Z := Z) hs 0
  rw [Cyc.ret_n, vis, vis]
  simp only [Nat.cast_zero, add_zero]
  rw [mul_div_cancel₀ _ h0, add_sub_cancel, ← Function.iterate_add_apply]; congr 4; ring

lemma vis_iter {Z : Cyc C Λ} {s : ℂ} (hs : s.re < Λ) (j m : ℕ) :
    vis Z (j + m) 0 s = (Z.ret 0 Z.n s)^[m] (vis Z j 0 s) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih, ← vis_succ hs]; rfl

/-! ## Lemma 16.2 -/

lemma Bl_mem {ρ : ℝ} (hρ : ρ < 1) (hρ0 : 0 < ρ) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) :
    Bl ρ y ∈ ball (0 : ℂ) 1 ∧ 1 - (ρ : ℂ) * y ≠ 0 :=
  by
  rw [mem_ball_zero_iff] at hy
  have h1 : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
  have hne : 1 - (ρ : ℂ) * y ≠ 0 := fun h =>
    by
    have h2 : (ρ : ℂ) * y = 1 := by linear_combination -h
    have h3 := congrArg norm h2
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, norm_one] at h3
    nlinarith [norm_nonneg y]
  refine ⟨?_, hne⟩
  have h2 : ‖(ρ : ℂ) - y‖ ^ 2 < ‖1 - (ρ : ℂ) * y‖ ^ 2 :=
    by
    rw [← normSq_eq_norm_sq] at h1 ⊢
    rw [← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, one_re,
      one_im] at h1 ⊢
    nlinarith [mul_pos (by nlinarith : 0 < 1 - ρ ^ 2)
        (by linarith : 0 < 1 - (y.re * y.re + y.im * y.im))]
  have h3 := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  rw [mem_ball_zero_iff, Bl, norm_div, norm_mul, div_lt_one (norm_pos_iff.2 hne)]
  calc
    _ ≤ 1 * ‖(ρ : ℂ) - y‖ := by gcongr
    _ < _ := by rwa [one_mul]

/-- The inverse of the coordinate `y = -b_0` in directed units, in the proof of Lemma 16.2. -/
structure PhiData (Z : Sat C Λ) (t : ℝ) (Φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Φ (ball 0 1)
  inj : InjOn Φ (ball 0 1)
  zero : Φ 0 = 0
  ne_one : ∀ y ∈ ball (0 : ℂ) 1, Φ y ≠ 1
  conj : ∀ y ∈ ball (0 : ℂ) 1, Z.ret 0 Z.n (t + π * I) (Φ y) = Φ (Bl (1 - Real.exp t : ℝ) y)
  crit : Φ (ystar (1 - Real.exp t)) = vis Z.toCyc 0 0 (t + π * I)

lemma re_line (t : ℝ) : ((t : ℂ) + π * I).re = t := by simp

lemma exp_line (t : ℝ) : exp ((t : ℂ) + π * I) = -(Real.exp t : ℝ) := by
  rw [exp_add, exp_pi_mul_I]; push_cast; ring

lemma exists_Phi (Z : Sat C Λ) {t : ℝ} (ht : t < Λ) (ht0 : t < 0) : ∃ Φ, PhiData Z t Φ :=
  by
  obtain ⟨φ, κ, a, hd, hi, h0, ⟨b₀, hb₀, hφb⟩, hκ, hκa, hB1, hconj⟩ := Z.lemma_5_1a t ht ht0
  set s : ℂ := t + π * I with hs
  have hsΛ : s.re < Λ := by rw [hs, re_line]; exact ht
  set ρ : ℝ := 1 - Real.exp t with hρd
  have he := Real.exp_pos t
  have he1 : Real.exp t < 1 := Real.exp_lt_one_iff.2 ht0
  have hρ : ρ < 1 := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hκa' : κ * a = -ρ := by rw [hκa, hs, exp_line, hρd]; push_cast; ring
      -- `κ = 1` and `a = -ρ`
  have hcc : κ * starRingEnd ℂ κ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hκ]; simp
  have ha' : starRingEnd ℂ a = -ρ * κ :=
    by
    have h1 := congrArg (starRingEnd ℂ) hκa'
    rw [map_mul, map_neg, conj_ofReal] at h1
    calc
      starRingEnd ℂ a = (κ * starRingEnd ℂ κ) * starRingEnd ℂ a := by rw [hcc, one_mul]
      _ = κ * (starRingEnd ℂ κ * starRingEnd ℂ a) := by ring
      _ = _ := by rw [h1]; ring
  have hκ1 : κ = 1 :=
    by
    have hne : 1 - starRingEnd ℂ a ≠ 0 := fun h => by
      rw [h, div_zero, mul_zero] at hB1
      exact zero_ne_one hB1
    rw [← mul_div_assoc, div_eq_one_iff_eq hne, ha'] at hB1
    have h1 : (1 - (ρ : ℂ)) * (κ - 1) = 0 := by linear_combination hB1 + hκa'
    have h2 : (1 - (ρ : ℂ)) ≠ 0 :=
      by
      have : 1 - ρ ≠ 0 := by linarith
      exact_mod_cast this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)
  have haρ : a = -ρ := by rw [hκ1, one_mul] at hκa'; exact hκa'
  have hca : starRingEnd ℂ a = -ρ := by rw [ha', hκ1, mul_one]
  have hconj' : ∀ y ∈ ball (0 : ℂ) 1, (f (Z.c s))^[Z.n] (φ (-y)) = φ (-Bl ρ y) :=
    fun y hy =>
    by
    rw [hconj (-y) (by simpa using hy), hκ1, haρ, map_neg, conj_ofReal]; congr 1; rw [Bl]
    rw [show (1 : ℂ) - -↑ρ * -y = 1 - ρ * y by ring]; ring
  have hδ := Cyc.δ_ne (Z := Z.toCyc) hsΛ 0
  have hneg : ∀ y ∈ ball (0 : ℂ) 1, -y ∈ ball (0 : ℂ) 1 := fun y hy => by simpa using hy
  let Φ : ℂ → ℂ := fun y => (φ (-y) - Z.w 0 s) / Z.δ 0 s
  have hΦd : DifferentiableOn ℂ Φ (ball 0 1) :=
    ((hd.comp (by fun_prop) hneg).sub_const _).div_const _
  have hΦi : InjOn Φ (ball 0 1) := fun x hx y hy hxy =>
    by
    have h1 := (div_left_inj₀ hδ).1 hxy
    exact neg_injective (hi (hneg x hx) (hneg y hy) (sub_left_injective h1))
  have hΦ0 : Φ 0 = 0 := by simp only [Φ, neg_zero, h0, sub_self, zero_div]
  have hΦc : ∀ y ∈ ball (0 : ℂ) 1, Z.ret 0 Z.n s (Φ y) = Φ (Bl ρ y) := fun y hy =>
    by
    rw [Cyc.ret_n]; simp only [Φ]
    rw [mul_div_cancel₀ _ hδ, add_sub_cancel, hconj' y hy]
  refine ⟨Φ, hΦd, hΦi, hΦ0, fun y hy h1 => ?_, hΦc, ?_⟩
  · have h2 := hΦc y hy
    obtain ⟨h3, h4⟩ := Bl_mem hρ hρ0 hy
    rw [h1, Cyc.ret_one hsΛ, ← h1] at h2
    have h5 := hΦi hy h3 h2
    rw [Bl, eq_div_iff h4] at h5
    have h6 : y * ((1 - ρ : ℝ) * (1 + y)) = 0 := by push_cast; linear_combination h5
    rcases mul_eq_zero.1 h6 with h7 | h7
    · rw [h7, hΦ0] at h1; exact zero_ne_one h1
    · rcases mul_eq_zero.1 h7 with h8 | h8
      · have : (1 - ρ : ℝ) ≠ 0 := by linarith
        exact this (by exact_mod_cast h8)
      · have h9 : y = -1 := by linear_combination h8
        rw [h9] at hy; simp at hy
  · -- the critical point
    have hy₀ := hneg b₀ hb₀
    set y₀ := -b₀ with hy₀d
    have hφy : φ (-y₀) = 0 := by rw [hy₀d, neg_neg]; exact hφb
    obtain ⟨h3, h4⟩ := Bl_mem hρ hρ0 hy₀
    have hBd :
      HasDerivAt (Bl ρ)
        (((ρ - 2 * y₀) * (1 - ρ * y₀) + y₀ * (ρ - y₀) * ρ) / (1 - ρ * y₀) ^ 2) y₀ :=
      by
      have h5 : HasDerivAt (fun y : ℂ => y * (ρ - y)) (ρ - 2 * y₀) y₀ :=
        ((hasDerivAt_id' y₀).mul ((hasDerivAt_id' y₀).const_sub (ρ : ℂ))).congr_deriv
          (by ring)
      have h6 : HasDerivAt (fun y : ℂ => 1 - ρ * y) (-ρ) y₀ := by
        simpa using ((hasDerivAt_id' y₀).const_mul (ρ : ℂ)).const_sub 1
      exact (h5.div h6 h4).congr_deriv (by ring)
    have h7 :
      HasDerivAt (fun y => φ (-Bl ρ y))
        (deriv φ (-Bl ρ y₀) *
          -(((ρ - 2 * y₀) * (1 - ρ * y₀) + y₀ * (ρ - y₀) * ρ) / (1 - ρ * y₀) ^ 2))
        y₀ :=
      by
      have h8 := (hd.differentiableAt (isOpen_ball.mem_nhds (hneg _ h3))).hasDerivAt
      exact h8.comp y₀ hBd.fun_neg
    have h9 : HasDerivAt (fun y => (f (Z.c s))^[Z.n] (φ (-y))) 0 y₀ :=
      by
      have h10 := (hd.differentiableAt (isOpen_ball.mem_nhds (hneg _ hy₀))).hasDerivAt
      have h11 := hasDerivAt_iterate Z.n (Z.c s) (φ (-y₀))
      have h12 := h11.comp y₀ (h10.comp y₀ (hasDerivAt_neg y₀))
      refine h12.congr_deriv ?_
      rw [hφy]
      have : MLC.mult Z.n (Z.c s) 0 = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.2 Z.n_pos) (by simp)
      rw [this, zero_mul]
    have h13 : (fun y => (f (Z.c s))^[Z.n] (φ (-y))) =ᶠ[𝓝 y₀] fun y => φ (-Bl ρ y) := by
      filter_upwards [isOpen_ball.mem_nhds hy₀] with y hy using hconj' y hy
    have h14 := (h9.congr_of_eventuallyEq h13.symm).unique h7
    have h15 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi (hneg _ h3)
    have h16 : (ρ - 2 * y₀) * (1 - ρ * y₀) + y₀ * (ρ - y₀) * ρ = 0 :=
      by
      have := (mul_eq_zero.1 h14.symm).resolve_left h15
      rw [neg_eq_zero, div_eq_zero_iff] at this
      exact this.resolve_right (pow_ne_zero _ h4)
    set w := √(1 - ρ ^ 2) with hw
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hw2 : w ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
    have hw2' : (w : ℂ) ^ 2 = 1 - (ρ : ℂ) ^ 2 := by exact_mod_cast hw2
    have h17 : (1 - (ρ : ℂ) * y₀ - w) * (1 - ρ * y₀ + w) = 0 := by
      linear_combination ρ * h16 - hw2'
    have hw1 : (1 + w : ℝ) ≠ 0 := by positivity
    have hw1' : (1 + w : ℂ) ≠ 0 := by exact_mod_cast hw1
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    have hy : y₀ = (ystar ρ : ℝ) :=
      by
      rcases mul_eq_zero.1 h17 with h18 | h18
      · rw [ystar, ← hw]; push_cast
        rw [eq_div_iff hw1']
        apply mul_left_cancel₀ hρc
        linear_combination (-(1 + (w : ℂ))) * h18 - hw2'
      · exfalso
        have h19 : (ρ : ℂ) * y₀ = (1 + w : ℝ) := by push_cast; linear_combination -h18
        have h20 := congrArg norm h19
        rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg hρ0.le,
          Real.norm_of_nonneg (by positivity)] at h20
        rw [mem_ball_zero_iff] at hy₀
        nlinarith [norm_nonneg y₀]
    rw [← hy, vis]; simp only [Φ, hφy]; simp; rfl

lemma PhiData.orbit {Z : Sat C Λ} {t : ℝ} {Φ : ℂ → ℂ} (h : PhiData Z t Φ) (ht : t < Λ)
    (ht0 : t < 0) (m : ℕ) : Φ (orb (1 - Real.exp t) m) = vis Z.toCyc m 0 (t + π * I) :=
  by
  have he := Real.exp_pos t
  have he1 : Real.exp t < 1 := Real.exp_lt_one_iff.2 ht0
  induction m with
  | zero => exact h.crit
  | succ m
    ih =>
    rw [vis_succ (by rw [re_line]; exact ht), ← ih, h.conj, Bl_ofReal, orb,
      Function.iterate_succ_apply', ← orb]
    rw [mem_ball_zero_iff, norm_real,
      Real.norm_of_nonneg (orb_mem (by linarith) (by linarith) m).1]
    exact orb_lt (by linarith) (by linarith) m

lemma PhiData.bound {Z : Sat C Λ} {t : ℝ} {Φ : ℂ → ℂ} (h : PhiData Z t Φ) {y : ℂ} {b : ℝ}
    (hb : b < 1) (hy : ‖y‖ ≤ b) : ‖Φ y‖ ≤ 4 * b / (1 - b) ^ 2 :=
  by
  have h1 : ‖deriv Φ 0‖ ≤ 4 :=
    by
    have h2 := koebe.quarter_unit h.diff h.inj
    by_contra! h3
    have h4 : (1 : ℂ) ∈ ball (Φ 0) (‖deriv Φ 0‖ / 4) := by
      rw [h.zero, mem_ball_zero_iff, norm_one]; linarith
    obtain ⟨y, hy, h5⟩ := h2 h4
    exact h.ne_one y hy h5
  have h2 := Koebe.growth h.diff h.inj (z := y) (by linarith)
  rw [h.zero, sub_zero] at h2
  refine h2.trans ?_
  have : 0 < 1 - b := by linarith
  have : 0 ≤ b := (norm_nonneg y).trans hy
  gcongr

end

lemma holo_slope {ι : Type*} (U : Ultrafilter ι) {g : ι → ℂ → ℂ} {G : ℂ → ℂ} {z : ℂ}
    {r S : ℝ} (hr : 0 < r) (hd : ∀ᶠ ν in U, DifferentiableOn ℂ (g ν) (ball z r))
    (hb : ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖g ν y‖ ≤ S)
    (hG : Tendsto (fun ν => deriv (g ν) z) U (𝓝 (deriv G z))) {x : ι → ℂ}
    (hx : Tendsto x U (𝓝 z)) : Tendsto (fun ν => dslope (g ν) z (x ν)) U (𝓝 (deriv G z)) :=
  by
  have hz : z ∈ ball z r := mem_ball_self hr
  have h1 : ∀ᶠ ν in U, DifferentiableOn ℂ (dslope (g ν) z) (ball z r) :=
    by
    filter_upwards [hd] with ν h
    exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz)).2 h
  have h2 : ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖dslope (g ν) z y‖ ≤ 2 * S / r :=
    by
    filter_upwards [hd, hb] with ν h1 h2 y hy
    have hS : 0 ≤ 2 * S / r := by have := (norm_nonneg _).trans (h2 z hz); positivity
    rcases eq_or_ne y z with rfl | hne
    · rw [dslope_same]
      refine norm_deriv_le_of_lip' hS ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using MLC.Near.osc h1 h2 hw
    · have h3 := MLC.Near.osc h1 h2 hy
      rw [dslope_of_ne _ hne, slope_def_field, norm_div,
        div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))]
      exact h3
  obtain ⟨H, -, h3, h4⟩ := holo_limit U h1 h2
  have h5 := h3 z hz
  simp only [dslope_same] at h5
  rw [← tendsto_nhds_unique h5 hG]
  exact h4 x z hz hx

section
variable {C Λ : ℝ}

/-! ## Convergence along sequences -/

lemma tendsto_lim {ι : Type*} {𝓕 : Filter ι} {Z : ι → Cyc C Λ} {s : ι → ℂ} (i : ι → ℤ)
    (hk : Tendsto (fun ν => (Z ν).k) 𝓕 atTop) (hs : Tendsto (fun ν => (s ν).re) 𝓕 atBot) :
    Tendsto (fun ν => (Z ν, s ν, i ν)) 𝓕 (lim C Λ) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 hk, tendsto_comap_iff.2 hs⟩

lemma ev_le {ι : Type*} {𝓕 : Filter ι} {y : ι → ℂ} {y₀ : ℂ} (hy : Tendsto y 𝓕 (𝓝 y₀)) :
    ∀ᶠ ν in 𝓕, ‖y ν‖ ≤ ‖y₀‖ + 1 := (hy.norm.eventually_lt_const (by linarith)).mono fun _ h => h.le

/-- Proposition 15.6(a) along a sequence -/
lemma V_lim (hC : 0 < C) (hS : Schottky) {ι : Type*} {𝓕 : Filter ι} {Z : ι → Cyc C Λ}
    {s : ι → ℂ} (i : ι → ℤ) (hk : Tendsto (fun ν => (Z ν).k) 𝓕 atTop)
    (hs : Tendsto (fun ν => (s ν).re) 𝓕 atBot) {y : ι → ℂ} {y₀ : ℂ}
    (hy : Tendsto y 𝓕 (𝓝 y₀)) : Tendsto (fun ν => (Z ν).V (i ν) (s ν) (y ν)) 𝓕 (𝓝 (V y₀)) :=
  by
  have h1 : Tendsto (fun ν => (Z ν).V (i ν) (s ν) (y ν) - V (y ν)) 𝓕 (𝓝 0) :=
    by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_lim i hk hs).eventually
        (Cyc.prop_15_6_a hC hS (A := ‖y₀‖ + 1) (ε := ε / 2) (by linarith [norm_nonneg y₀])
          (by positivity)),
      ev_le hy] with ν h1 h2
    rw [dist_zero_right]
    exact ((h1 _ h2).1).trans_lt (by linarith)
  simpa using h1.add ((Passage.V_cont.tendsto y₀).comp hy)

/-! ## The limit of the maps `Φ` -/

/-- The differential equation `y(1+y)Φ_∞' = (1-y) V(Φ_∞)` of the limit. -/
lemma limit_ode (hC : 0 < C) (hS : Schottky) (U : Ultrafilter ℕ) {Z : ℕ → Sat C Λ}
    {t : ℕ → ℝ} {Φ : ℕ → ℂ → ℂ} (hk : Tendsto (fun ν => (Z ν).k) U atTop)
    (ht : Tendsto t U atBot) (hΦ : ∀ᶠ ν in U, PhiData (Z ν) (t ν) (Φ ν)) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 1) ∧
        G 0 = 0 ∧
          (∀ (x : ℕ → ℂ) (z : ℂ),
              z ∈ ball 0 1 → Tendsto x U (𝓝 z) → Tendsto (fun ν => Φ ν (x ν)) U (𝓝 (G z))) ∧
            ∀ y ∈ ball (0 : ℂ) 1, V (G y) = deriv G y * (y * (1 + y) / (1 - y)) :=
  by
  have hlb :
    ∀ z ∈ ball (0 : ℂ) 1,
      ∃ r > 0, ball z r ⊆ ball 0 1 ∧ ∃ S : ℝ, ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖Φ ν y‖ ≤ S :=
    by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hsub : ∀ y ∈ ball z ((1 - ‖z‖) / 2), ‖y‖ ≤ (1 + ‖z‖) / 2 := fun y hy =>
      by
      rw [mem_ball_iff_norm] at hy
      have := norm_add_le (y - z) z; rw [sub_add_cancel] at this; linarith
    refine
      ⟨(1 - ‖z‖) / 2, by linarith, fun y hy => by
        rw [mem_ball_zero_iff]
        linarith [hsub y hy], _,
        hΦ.mono fun ν h y hy => h.bound (b := (1 + ‖z‖) / 2) (by linarith) (hsub y hy)⟩
  obtain ⟨G, h1, h2, h3, h4⟩ := holo_limit' U (hΦ.mono fun ν h => h.diff) hlb
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨G, h1, ?_, h3, fun y hy => ?_⟩
  · exact
      tendsto_nhds_unique (h2 0 h00)
        (tendsto_const_nhds.congr' (hΦ.mono fun ν h => h.zero.symm))
          -- `ρ → 1`
  have he : Tendsto (fun ν => ((Real.exp (t ν) : ℝ) : ℂ)) U (𝓝 0) :=
    by
    have := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp ht)
    simpa [Function.comp_def] using this
  have hρ : Tendsto (fun ν => ((1 - Real.exp (t ν) : ℝ) : ℂ)) U (𝓝 1) :=
    by
    have := he.const_sub 1
    simpa using this
  have hy1 : 1 - y ≠ 0 := fun h => by rw [← sub_eq_zero.1 h] at hy; simp at hy
  set β : ℕ → ℂ := fun ν => y * (1 + y) / (1 - (1 - Real.exp (t ν) : ℝ) * y) with hβ
  have hβl : Tendsto β U (𝓝 (y * (1 + y) / (1 - y))) :=
    by
    have h5 : Tendsto (fun ν => 1 - ((1 - Real.exp (t ν) : ℝ) : ℂ) * y) U (𝓝 (1 - 1 * y)) :=
      (hρ.mul_const y).const_sub 1
    rw [one_mul] at h5
    have h6 := (tendsto_const_nhds (x := y * (1 + y)) (f := (U : Filter ℕ))).div h5 hy1
    exact h6
  have ht0 : ∀ᶠ ν in U, t ν < 0 := ht.eventually_lt_atBot 0
  have hBl : ∀ᶠ ν in U, Bl (1 - Real.exp (t ν) : ℝ) y - y = -(Real.exp (t ν) : ℝ) * β ν :=
    by
    filter_upwards [ht0] with ν hν
    have h6 :=
      (Bl_mem (ρ := 1 - Real.exp (t ν)) (by linarith [Real.exp_pos (t ν)])
          (by linarith [Real.exp_lt_one_iff.2 hν]) hy).2
    simp only [hβ, Bl]
    rw [div_sub' h6, ← mul_div_assoc]; congr 1; push_cast; ring
  have hBll : Tendsto (fun ν => Bl (1 - Real.exp (t ν) : ℝ) y) U (𝓝 y) :=
    by
    have h5 := (he.neg.mul hβl).add_const y
    rw [neg_zero, zero_mul, zero_add] at h5
    refine h5.congr' (hBl.mono fun ν h => ?_)
    rw [← h]; ring
  obtain ⟨r, hr, hsub, S, hb⟩ := hlb y hy
  have h5 := holo_slope U hr (hΦ.mono fun ν h => h.diff.mono hsub) hb (h4 y hy) hBll
  have h6 :=
    V_lim (𝓕 := U) hC hS (Z := fun ν => (Z ν).toCyc) (s := fun ν => (t ν : ℂ) + π * I)
      (fun _ => 0) hk (by simpa only [re_line] using ht) (h2 y hy)
  refine tendsto_nhds_unique h6 ((h5.mul hβl).congr' ?_)
  filter_upwards [hΦ, hBl] with ν h7 h8
  have h9 := sub_smul_dslope (Φ ν) y (Bl (1 - Real.exp (t ν) : ℝ) y)
  have he0 : ((Real.exp (t ν) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [smul_eq_mul, h8] at h9
  rw [Cyc.V, h7.conj y hy, ← h9, exp_line]; field_simp

/-- `E(Φ_∞(y)) = C Q(y)` on `[0,1)` -/
lemma limit_E {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (h0 : G 0 = 0)
    (hode : ∀ y ∈ ball (0 : ℂ) 1, V (G y) = deriv G y * (y * (1 + y) / (1 - y))) :
    ∃ c : ℂ, ∀ y ∈ Ico (0 : ℝ) 1, E (G y) = c * Qf y :=
  by
  have hmem : ∀ y ∈ Ico (0 : ℝ) 1, (y : ℂ) ∈ ball (0 : ℂ) 1 := fun y hy => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hy.1]; exact hy.2
  let g : ℝ → ℂ := fun y => E (G y) * ((1 + (y : ℂ)) ^ 2 / (4 * y))
  have hg : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt g 0 (Ioo 0 1) y :=
    by
    intro y hy
    have hy' := hmem y ⟨hy.1.le, hy.2⟩
    have h1 : HasDerivAt G (deriv G y) y :=
      (hG.differentiableAt (isOpen_ball.mem_nhds hy')).hasDerivAt
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
    have hy1 : (1 - y : ℂ) ≠ 0 :=
      by
      have : 1 - y ≠ 0 := by linarith [hy.2]
      exact_mod_cast this
    have h2 := (Passage.E_deriv (G y)).comp (y : ℂ) h1
    have h3 :
      HasDerivAt (fun y : ℂ => (1 + y) ^ 2 / (4 * y))
        (((2 * (1 + (y : ℂ)) * 1) * (4 * (y : ℂ)) - (1 + (y : ℂ)) ^ 2 * 4) /
          (4 * (y : ℂ)) ^ 2)
        (y : ℂ) :=
      by
      have a1 : HasDerivAt (fun y : ℂ => (1 + y) ^ 2) (2 * (1 + (y : ℂ)) * 1) (y : ℂ) := by
        simpa using ((hasDerivAt_id' (y : ℂ)).const_add 1).fun_pow 2
      have a2 : HasDerivAt (fun y : ℂ => 4 * y) 4 (y : ℂ) := by
        simpa using (hasDerivAt_id' (y : ℂ)).const_mul 4
      exact a1.div a2 (mul_ne_zero (by norm_num) hyc)
    have h4 := (h2.mul h3).comp_ofReal
    refine (h4.congr_deriv ?_).hasDerivWithinAt
    have h5 : E (G y) = 2 * π * I * exp (-(2 * π * I * G y)) * V (G y) :=
      by
      have h6 : exp (2 * π * I * G y) * exp (-(2 * π * I * G y)) = 1 := by rw [← exp_add]; simp
      have h7 := Passage.tpi_ne
      unfold E V; field_simp; linear_combination -h6
    simp only [Function.comp_apply]
    rw [h5, hode y hy']
    field_simp; ring
  refine ⟨g (1 / 2), fun y hy => ?_⟩
  rcases eq_or_lt_of_le hy.1 with h | h
  · rw [← h]; simp [h0, Qf, E]
  · have h1 :=
      (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg (C := 0)
        (fun _ _ => by simp) (x := 1 / 2) (y := y) (by norm_num) ⟨h, hy.2⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
    rw [← h1]; simp only [g, Qf]; push_cast
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have hy1 : (1 + y : ℂ) ≠ 0 :=
      by
      have : 1 + y ≠ 0 := by linarith
      exact_mod_cast this
    field_simp

lemma lift_eq {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (h0 : G 0 = 0) {ℓ : ℝ → ℂ}
    (hl : ContinuousOn ℓ (Ico 0 1)) (hl0 : ℓ 0 = 0)
    (he : ∀ y ∈ Ico (0 : ℝ) 1, exp (ℓ y) = 1 - E (G y)) :
    ∀ y ∈ Ico (0 : ℝ) 1, G y = -(1 / (2 * π * I)) * ℓ y :=
  by
  have hmem : ∀ y ∈ Ico (0 : ℝ) 1, (y : ℂ) ∈ ball (0 : ℂ) 1 := fun y hy => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hy.1]; exact hy.2
  intro y hy
  have h1 :=
    Passage.const_of_exp (U := Ico (0 : ℝ) 1) (f := fun y : ℝ => 2 * π * I * G y + ℓ y)
      isPreconnected_Ico
      ((continuousOn_const.mul
            (hG.continuousOn.comp continuous_ofReal.continuousOn hmem)).add
        hl)
      (fun y hy => by rw [exp_add, he y hy, E, sub_sub_cancel, ← exp_add]; simp) hy (t := 0)
      ⟨le_rfl, one_pos⟩
  simp only [ofReal_zero, h0, hl0, mul_zero, add_zero] at h1
  have := Passage.tpi_ne
  field_simp; linear_combination h1

/--
The limit in the proof of Lemma 16.2 is `L ∘ Q`. That the constant is `1` is proved here from
Proposition 15.5(c), in place of the comparison of inverse branches in the paper. -/
lemma limit_Phi (hC : 0 < C) (hS : Schottky) (U : Ultrafilter ℕ) {Z : ℕ → Sat C Λ}
    {t : ℕ → ℝ} {Φ : ℕ → ℂ → ℂ} (hk : Tendsto (fun ν => (Z ν).k) U atTop)
    (ht : Tendsto t U atBot) (hΦ : ∀ᶠ ν in U, PhiData (Z ν) (t ν) (Φ ν)) :
    ∀ (x : ℕ → ℝ) (y : ℝ),
      y ∈ Ico (0 : ℝ) 1 →
        Tendsto x U (𝓝 y) → Tendsto (fun ν => Φ ν (x ν)) U (𝓝 (L (Qf y))) :=
  by
  obtain ⟨G, hG, h0, hGc, hode⟩ := limit_ode hC hS U hk ht hΦ
  obtain ⟨c, hc⟩ := limit_E hG h0 hode
  have hmem : ∀ y ∈ Ico (0 : ℝ) 1, (y : ℂ) ∈ ball (0 : ℂ) 1 := fun y hy => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hy.1]; exact hy.2
  have hGc' :
    ∀ (x : ℕ → ℝ) (y : ℝ),
      y ∈ Ico (0 : ℝ) 1 → Tendsto x U (𝓝 y) → Tendsto (fun ν => Φ ν (x ν)) U (𝓝 (G y)) :=
    fun x y hy hx => hGc _ _ (hmem y hy) ((continuous_ofReal.tendsto y).comp hx)
  have hQc : ContinuousOn Qf (Ico 0 1) :=
    by
    have a1 : ContinuousOn (fun y : ℝ => 4 * y) (Ico 0 1) := by fun_prop
    have a2 : ContinuousOn (fun y : ℝ => (1 + y) ^ 2) (Ico 0 1) := by fun_prop
    exact a1.div a2 fun y hy => by
      have := hy.1
      positivity
          -- the limit is unbounded, by Proposition 15.5(c)
  have hunb : ∀ K : ℝ, 0 ≤ K → ∃ y ∈ Ico (0 : ℝ) 1, K ≤ ‖G y‖ :=
    by
    intro K hK
    obtain ⟨η, hη, h1⟩ := Cyc.prop_15_5_c (C := C) (Λ := Λ) hC hS hK
    have h2 :=
      (tendsto_lim (𝓕 := (U : Filter ℕ)) (Z := fun ν => (Z ν).toCyc) (s := fun ν =>
            (t ν : ℂ) + π * I) (fun _ => 0) hk
            (by simpa only [re_line] using ht)).eventually
        h1
    have hexp : Tendsto (fun ν => Real.exp (t ν)) U (𝓝 0) := Real.tendsto_exp_atBot.comp ht
    let m : ℕ → ℕ := fun ν => ⌊η / (2 * Real.exp (t ν))⌋₊
    have h3 :
      ∀ᶠ ν in U,
        Qf (orb (1 - Real.exp (t ν)) (m ν)) ∈ Icc (0 : ℝ) (Real.exp (-(η / 4))) ∧
          orb (1 - Real.exp (t ν)) (m ν) = Yf (Qf (orb (1 - Real.exp (t ν)) (m ν))) ∧
            K ≤ ‖Φ ν (orb (1 - Real.exp (t ν)) (m ν))‖ :=
      by
      filter_upwards [h2, hΦ, ht.eventually_lt_atBot 0, ht.eventually_lt_atBot Λ,
        hexp.eventually_lt_const (show (0 : ℝ) < η / 6 by positivity)] with ν h2 h3 h4 h5 h6
      have he := Real.exp_pos (t ν)
      have he1 := Real.exp_lt_one_iff.2 h4
      have hρ : 1 - Real.exp (t ν) < 1 := by linarith
      have hρ0 : 0 < 1 - Real.exp (t ν) := by linarith
      have a1 : (m ν : ℝ) * Real.exp (t ν) ≤ η / 2 :=
        by
        have := Nat.floor_le (show 0 ≤ η / (2 * Real.exp (t ν)) by positivity)
        calc
          _ ≤ η / (2 * Real.exp (t ν)) * Real.exp (t ν) := by gcongr
          _ = _ := by field_simp
      have a2 : η / 2 - Real.exp (t ν) ≤ (m ν : ℝ) * Real.exp (t ν) :=
        by
        have := Nat.lt_floor_add_one (η / (2 * Real.exp (t ν)))
        have a3 : η / 2 = η / (2 * Real.exp (t ν)) * Real.exp (t ν) := by field_simp
        rw [a3]; change _ ≤ (⌊η / (2 * Real.exp (t ν))⌋₊ : ℝ) * _
        nlinarith
      have hom := orb_mem hρ hρ0 (m ν)
      refine
        ⟨⟨Qf_nonneg hom.1, (Qorb_le hρ hρ0 _).trans ?_⟩,
          (Yf_Qf hom.1 (orb_lt hρ hρ0 _)).symm, ?_⟩
      · calc (1 - Real.exp (t ν)) ^ m ν ≤ (Real.exp (-Real.exp (t ν))) ^ m ν := by
              gcongr; linarith [Real.add_one_le_exp (-Real.exp (t ν))]
          _ = Real.exp (-(m ν * Real.exp (t ν))) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      · rw [h3.orbit h5 h4]
        exact
          (h2 (m ν)
              (by rw [exp_line, norm_neg, norm_real, Real.norm_of_nonneg he.le]; linarith)
              (m ν * (Z ν).n + 0) (by nlinarith [(Z ν).n_pos])).le
    obtain ⟨q, hq, hql⟩ := exists_ulim_mem U isCompact_Icc (h3.mono fun ν h => h.1)
    have hq1 : q < 1 := hq.2.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
    have h4 : Tendsto (fun ν => orb (1 - Real.exp (t ν)) (m ν)) U (𝓝 (Yf q)) :=
      ((Yf_cont.tendsto q).comp hql).congr' (h3.mono fun ν h => h.2.1.symm)
    have hY := Yf_mem hq.1 hq1
    exact
      ⟨Yf q, hY, ge_of_tendsto (hGc' _ _ hY h4).norm (h3.mono fun ν h => h.2.2)⟩
        -- the constant is `1`
  have hc1 : c = 1 := by
    by_contra hne
    have hslit : ∀ q ∈ Icc (0 : ℝ) 1, 1 - c * q ∈ slitPlane :=
      by
      intro q hq
      by_contra hns
      rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hns
      obtain ⟨h1, h2⟩ := hns
      set r := (c * q).re with hr
      have h3 : c * q = (r : ℂ) := by
        apply Complex.ext
        · simp [hr]
        · rw [ofReal_im]; rw [sub_im, one_im] at h2; linarith
      have h4 : 1 ≤ r := by rw [sub_re, one_re] at h1; linarith
      have hqr : q / r ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hq.1 (by linarith),
          div_le_one_of_le₀ (by linarith [hq.2]) (by linarith)⟩
      have h5 : c * (q / r : ℝ) = 1 :=
        by
        have : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
        push_cast; rw [← mul_div_assoc, h3, div_self this]
      rcases eq_or_lt_of_le hqr.2 with h6 | h6
      · rw [h6] at h5; exact hne (by simpa using h5)
      · have h7 := hc _ (Yf_mem hqr.1 h6)
        rw [Qf_Yf hqr.2, h5, E] at h7
        exact exp_ne_zero _ (sub_eq_self.1 h7)
    have hlc : ContinuousOn (fun q : ℝ => Complex.log (1 - c * q)) (Icc 0 1) :=
      ContinuousOn.clog (by fun_prop) hslit
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hlc).isBounded.exists_norm_le
    have hQm : ∀ y ∈ Ico (0 : ℝ) 1, Qf y ∈ Icc (0 : ℝ) 1 := fun y hy =>
      ⟨Qf_nonneg hy.1, (Qf_lt hy.1 hy.2).le⟩
    have h1 :=
      lift_eq hG h0 (ℓ := fun y => Complex.log (1 - c * Qf y)) (hlc.comp hQc hQm)
        (by simp [Qf])
        (fun y hy => by rw [exp_log (slitPlane_ne_zero (hslit _ (hQm y hy))), hc y hy])
    obtain ⟨y, hy, h2⟩ := hunb (‖(-(1 / (2 * π * I)) : ℂ)‖ * |B| + 1) (by positivity)
    rw [h1 y hy, norm_mul] at h2
    have h3 := (hB _ (mem_image_of_mem _ (hQm y hy))).trans (le_abs_self B)
    have := mul_le_mul_of_nonneg_left h3 (norm_nonneg (-(1 / (2 * π * I)) : ℂ))
    linarith
  have hGL : ∀ y ∈ Ico (0 : ℝ) 1, G y = L (Qf y) :=
    by
    have hpos : ∀ y ∈ Ico (0 : ℝ) 1, 0 < 1 - Qf y := fun y hy => by
      linarith [Qf_lt hy.1 hy.2]
    refine
      lift_eq hG h0 (ℓ := fun y => (Real.log (1 - Qf y) : ℝ)) ?_ (by simp [Qf])
        (fun y hy => ?_)
    · exact
        continuous_ofReal.comp_continuousOn
          ((continuousOn_const.sub hQc).log fun y hy => (hpos y hy).ne')
    · rw [← ofReal_exp, Real.exp_log (hpos y hy), hc y hy, hc1]; push_cast; ring
  intro x y hy hx
  rw [← hGL y hy]; exact hGc' x y hy hx

end

section
variable {C Λ : ℝ}

lemma L_cont {q : ℝ} (hq : q < 1) : ContinuousAt L q := by
  unfold L
  have h1 : ContinuousAt (fun q : ℝ => Real.log (1 - q)) q :=
    ContinuousAt.log (by fun_prop) (by linarith)
  exact continuousAt_const.mul (continuous_ofReal.continuousAt.comp h1)

/-- **Lemma 16.2** of [Jas26b]: at `μ = ρ = 1 - e^t`, uniformly for `ρ^m` in a compact subset of
`(0,1)`. -/
theorem lemma_16_2 (hC : 0 < C) (hS : Schottky) {a b : ℝ} (ha : 0 < a) (hb : b < 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (k₀ : ℕ) (t₀ : ℝ), ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ t : ℝ, t < t₀ → ∀ m : ℕ, (1 - Real.exp t)
        ^ m ∈ Icc a b →
      ‖vis Z.toCyc m 0 (t + π * I) - L ((1 - Real.exp t) ^ m)‖ ≤ δ := by
  by_contra hcon
  push Not at hcon
  choose Z hk t ht m hm hlt using fun ν : ℕ => hcon ν (-(ν : ℝ))
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hk' : Tendsto (fun ν => (Z ν).k) U atTop := (tendsto_atTop_mono hk tendsto_id).mono_left hU
  have ht' : Tendsto t U atBot :=
    (tendsto_atBot_mono (fun ν => (ht ν).le) (tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop)).mono_left hU
  have hex : ∀ ν, ∃ Φ : ℂ → ℂ, t ν < Λ → t ν < 0 → PhiData (Z ν) (t ν) Φ := fun ν => by
    by_cases h : t ν < Λ ∧ t ν < 0
    · obtain ⟨Φ, hΦ⟩ := exists_Phi (Z ν) h.1 h.2
      exact ⟨Φ, fun _ _ => hΦ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Φ hΦ using hex
  have hev : ∀ᶠ ν in U, t ν < Λ ∧ t ν < 0 := (ht'.eventually_lt_atBot Λ).and
      (ht'.eventually_lt_atBot 0)
  have hΦ' : ∀ᶠ ν in U, PhiData (Z ν) (t ν) (Φ ν) := hev.mono fun ν h => hΦ ν h.1 h.2
  obtain ⟨q, hq, hql⟩ := exists_ulim_mem U isCompact_Icc (Eventually.of_forall hm)
  have hexp : Tendsto (fun ν => Real.exp (t ν)) U (𝓝 0) := Real.tendsto_exp_atBot.comp ht'
  -- `Q(B^m(y_*)) - ρ^m → 0`
  set K := Real.log (1 / a)
  have h1 : Tendsto (fun ν => (1 - Real.exp (t ν)) ^ m ν - Qf (orb (1 - Real.exp (t ν)) (m ν)))
      U (𝓝 0) := by
    have h2 : Tendsto (fun ν => 2 * Real.exp (t ν) + (1 + K) * √K * √(Real.exp (t ν))) U (𝓝 0) := by
      have h3 := (hexp.const_mul 2).add (((Real.continuous_sqrt.tendsto 0).comp hexp).const_mul
          ((1 + K) * √K))
      simpa using h3
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [hev] with ν hν
      have he := Real.exp_pos (t ν)
      have he1 := Real.exp_lt_one_iff.2 hν.2
      linarith [Qorb_le (ρ := 1 - Real.exp (t ν)) (by linarith) (by linarith) (m ν)]
    · filter_upwards [hev] with ν hν
      have he := Real.exp_pos (t ν)
      have he1 := Real.exp_lt_one_iff.2 hν.2
      have h4 : Real.exp (t ν) * m ν ≤ K := by
        have h5 : a ≤ Real.exp (-(m ν * Real.exp (t ν))) := by
          refine (hm ν).1.trans ?_
          calc (1 - Real.exp (t ν)) ^ m ν ≤ (Real.exp (-Real.exp (t ν))) ^ m ν := by
                gcongr
                linarith [Real.add_one_le_exp (-Real.exp (t ν))]
            _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
        have h6 := (Real.log_le_iff_le_exp ha).2 h5
        have h7 : K = -Real.log a := by simp [K]
        rw [h7]; linarith
      have hK : 0 ≤ K := le_trans (by positivity) h4
      have h5 := Qorb_ge (ρ := 1 - Real.exp (t ν)) (K := K) (by linarith) (by linarith) (m ν)
        (by rw [sub_sub_cancel]; exact h4)
      rw [sub_sub_cancel] at h5
      refine h5.trans (add_le_add_right ?_ _)
      have h6 : Real.exp (t ν) * √(m ν) ≤ √K * √(Real.exp (t ν)) := by
        rw [← Real.sqrt_mul hK]
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      calc _ = (1 + K) * (Real.exp (t ν) * √(m ν)) := by ring
        _ ≤ (1 + K) * (√K * √(Real.exp (t ν))) := by gcongr
        _ = _ := by ring
  have h3 : Tendsto (fun ν => Qf (orb (1 - Real.exp (t ν)) (m ν))) U (𝓝 q) := by
    have := hql.sub h1
    simpa using this
  have hq0 : 0 ≤ q := ha.le.trans hq.1
  have hq1 : q < 1 := hq.2.trans_lt hb
  have h4 : Tendsto (fun ν => orb (1 - Real.exp (t ν)) (m ν)) U (𝓝 (Yf q)) := by
    refine ((Yf_cont.tendsto q).comp h3).congr' ?_
    filter_upwards [hev] with ν hν
    have he := Real.exp_pos (t ν)
    have he1 := Real.exp_lt_one_iff.2 hν.2
    exact Yf_Qf (orb_mem (by linarith) (by linarith) _).1 (orb_lt (by linarith) (by linarith) _)
  have h5 := limit_Phi hC hS U hk' ht' hΦ' _ _ (Yf_mem hq0 hq1) h4
  rw [Qf_Yf hq1.le] at h5
  have h6 := (h5.sub ((L_cont hq1).tendsto.comp hql)).norm
  rw [sub_self, norm_zero] at h6
  obtain ⟨ν, h7, h8⟩ := ((h6.eventually_lt_const hδ).and hev).exists
  have h9 := hlt ν
  rw [← (hΦ ν h8.1 h8.2).orbit h8.1 h8.2] at h9
  exact absurd h7 (not_lt.2 h9.le)

/-! ## Proposition 16.3 -/

/-- the holomorphic function of `σ = log a` in the proof of 16.3 -/
noncomputable def vs (Z : Cyc C Λ) (j : ℕ) (σ : ℂ) : ℂ := vis Z j 0 (br (σ - Real.log j))

lemma exp_sub_log {j : ℕ} (hj : 0 < j) (σ : ℂ) : exp (σ - Real.log j) = exp σ / j := by
  have : (0 : ℝ) < j := by exact_mod_cast hj
  rw [exp_sub, ← ofReal_exp, Real.exp_log this, ofReal_natCast]

lemma vis_diff {Z : Cyc C Λ} {s : ℂ} (hs : s.re < Λ) (j i : ℕ) :
    DifferentiableAt ℂ (vis Z j i) s :=
  by
  have h1 : DifferentiableAt ℂ (fun s => (f (Z.c s))^[j * Z.n + i] 0) s :=
    Cyc.iter_crit_diff hs
  have h2 :=
    (h1.sub (Z.w_diff i s hs)).div (Cyc.δ_diff (Z := Z) hs i) (Cyc.δ_ne (Z := Z) hs i)
  exact h2

/-- By Corollary 4.2(b) the function omits `0` and `1`. -/
lemma vs_spec (Z : Cyc C Λ) {j : ℕ} (hj : 1 ≤ j) {σ : ℂ} (hσ : σ.re < Λ - Real.log 6)
    (hσj : Real.exp σ.re ≤ j) :
    DifferentiableAt ℂ (vs Z j) σ ∧ vs Z j σ ≠ 0 ∧ vs Z j σ ≠ 1 :=
  by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : ‖exp (σ - Real.log j)‖ ≤ 1 := by
    rw [exp_sub_log hj, norm_div, norm_exp, norm_natCast];
    exact div_le_one_of_le₀ hσj (by positivity)
  have h2 := br_re h1
  rw [sub_re, ofReal_re] at h2
  have h3 : Real.log (((j - 1 : ℕ) : ℝ) + 3) ≤ Real.log j + Real.log 3 :=
    by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [Nat.cast_sub hj, Nat.cast_one]; linarith
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h4 : (br (σ - Real.log j)).re < Λ - Real.log (((j - 1 : ℕ) : ℝ) + 3) := by linarith
  have h5 : (br (σ - Real.log j)).re < Λ :=
    by
    have : 0 ≤ Real.log (((j - 1 : ℕ) : ℝ) + 3) :=
      Real.log_nonneg
        (by
          have : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith)
    linarith
  have hδ := Cyc.δ_ne (Z := Z) h5 ((0 : ℕ) : ℤ)
  have hfree := Z.free (j - 1) _ h4 (j * Z.n + 0) (by rw [Nat.sub_add_cancel hj]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · have h7 := vis_diff (Z := Z) h5 j 0
    have h8 : DifferentiableAt ℂ (fun σ : ℂ => br (σ - Real.log j)) σ :=
      DifferentiableAt.comp (g := br) (f := fun σ : ℂ => σ - Real.log j) σ
        (br_diff (h1.trans_lt one_lt_two_pi)) (by fun_prop)
    exact
      DifferentiableAt.comp (g := vis Z j 0) (f := fun σ : ℂ => br (σ - Real.log j)) σ h7 h8
  · exact div_ne_zero (sub_ne_zero.2 (hfree 0)) hδ
  · intro h7
    rw [vs, vis, div_eq_one_iff_eq hδ] at h7
    simp only [Cyc.δ, sub_left_inj] at h7
    exact hfree _ h7

/-- On the line `Im σ = π` the visits converge to `X`, by Lemma 16.2. -/
lemma vs_line (hC : 0 < C) (hS : Schottky) {U : Filter ℕ} {Z : ℕ → Sat C Λ} {j : ℕ → ℕ}
    (hk : Tendsto (fun ν => (Z ν).k) U atTop) (hj : Tendsto j U atTop) {x : ℝ}
    (hx : x < Real.log (2 * π)) :
    Tendsto (fun ν => vs (Z ν).toCyc (j ν) (x + π * I)) U (𝓝 (X (x + π * I))) :=
  by
  rw [X_line hx, Metric.tendsto_nhds]
  intro ε hε
  set q := Real.exp (-Real.exp x) with hq
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.exp_pos x])
  obtain ⟨k₀, t₀, h⟩ :=
    lemma_16_2 (C := C) (Λ := Λ) hC hS (Real.exp_pos (-Real.exp x)) hq1 (half_pos hε)
  have hjr : Tendsto (fun ν => (j ν : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hj
  have h1 : Tendsto (fun ν => Real.exp x / j ν) U (𝓝 0) := hjr.const_div_atTop _
  have h2 : Tendsto (fun ν => 1 - Real.exp (-(Real.exp x / j ν))) U (𝓝 0) :=
    by
    have := ((Real.continuous_exp.tendsto _).comp h1.neg).const_sub 1
    simpa using this
  filter_upwards [hk.eventually_ge_atTop k₀, hj.eventually_ge_atTop 1,
    h2.eventually_lt_const (Real.exp_pos t₀)] with ν h3 h4 h5
  have hj0 : (0 : ℝ) < j ν := by exact_mod_cast h4
  have hj1 : (1 : ℝ) ≤ j ν := by exact_mod_cast h4
  have hy : x - Real.log (j ν) < Real.log (2 * π) := by linarith [Real.log_nonneg hj1]
  have hexp : Real.exp (x - Real.log (j ν)) = Real.exp x / j ν := by
    rw [Real.exp_sub, Real.exp_log hj0]
  have h6 :
    br ((x : ℂ) + π * I - Real.log (j ν)) =
      (Real.log (1 - Real.exp (-(Real.exp x / j ν))) : ℝ) + π * I :=
    by rw [← hexp, ← br_real hy]; congr 1; push_cast; ring
  have hpos : 0 < 1 - Real.exp (-(Real.exp x / j ν)) :=
    by
    have : Real.exp (-(Real.exp x / j ν)) < 1 :=
      Real.exp_lt_one_iff.2
        (by
          have : 0 < Real.exp x / j ν := by positivity
          linarith)
    linarith
  have h7 : (1 - Real.exp (Real.log (1 - Real.exp (-(Real.exp x / j ν))))) ^ j ν = q := by
    rw [Real.exp_log hpos, sub_sub_cancel, ← Real.exp_nat_mul, hq]; congr 1; field_simp
  have h8 :=
    h (Z ν) h3 _ ((Real.log_lt_iff_lt_exp hpos).2 h5) (j ν)
      (by rw [h7]; exact ⟨le_rfl, le_rfl⟩)
  rw [h7, ← h6] at h8
  rw [dist_eq_norm]
  exact h8.trans_lt (by linarith)

/-- **Proposition 16.3, small `|a|`**. Schottky's theorem on one large disk centered on the line
`Im σ = π` and the
identity theorem replace Montel's theorem. -/
lemma vs_small (hC : 0 < C) (hS : Schottky) {x₀ : ℝ} (hx₀ : x₀ < Real.log (2 * π)) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hρ1 : x₀ + ρ ≤ Λ - Real.log 6) (hρ2 : x₀ + ρ / 2 ≤ Real.log (2 * π)) {K : Set ℂ}
        (hK : IsCompact K)
    (hKs : K ⊆ ball ((x₀ : ℂ) + π * I) (ρ / 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ j : ℕ, J₀ ≤ j → ∀ σ ∈ K, ‖vs Z.toCyc j σ - X σ‖ ≤ δ
        := by
  by_contra hcon
  push Not at hcon
  choose Z hk j hj σ hσ hlt using fun ν : ℕ => hcon ν ν
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hk' : Tendsto (fun ν => (Z ν).k) U atTop := (tendsto_atTop_mono hk tendsto_id).mono_left hU
  have hj' : Tendsto j U atTop := (tendsto_atTop_mono hj tendsto_id).mono_left hU
  set a : ℂ := x₀ + π * I with ha
  have hare : a.re = x₀ := by simp [ha]
  have hre : ∀ {r : ℝ} {z : ℂ}, z ∈ ball a r → z.re < x₀ + r := fun {r z} hz => by
    rw [mem_ball_iff_norm] at hz
    have := (Complex.re_le_norm (z - a)).trans_lt hz
    rw [sub_re, hare] at this; linarith
  have hgood : ∀ᶠ ν in U, ∀ z ∈ ball a ρ, DifferentiableAt ℂ (vs (Z ν).toCyc (j ν)) z ∧
      vs (Z ν).toCyc (j ν) z ≠ 0 ∧ vs (Z ν).toCyc (j ν) z ≠ 1 := by
    filter_upwards [hj'.eventually_ge_atTop 1, hj'.eventually_ge_atTop ⌈Real.exp (x₀ + ρ)⌉₊]
        with ν h1 h2 z hz
    refine vs_spec _ h1 ((hre hz).trans_le hρ1) ?_
    exact (Real.exp_le_exp.2 (hre hz).le).trans ((Nat.le_ceil _).trans (by exact_mod_cast h2))
  have hline := vs_line hC hS hk' hj' hx₀
  obtain ⟨S, hSc⟩ := hS.disk (‖X a‖ + 1)
  have hsub : ball a (ρ / 2) ⊆ ball a ρ := ball_subset_ball (by linarith)
  have hb : ∀ᶠ ν in U, ∀ z ∈ ball a (ρ / 2), ‖vs (Z ν).toCyc (j ν) z‖ ≤ S := by
    filter_upwards [hgood, ev_le hline] with ν h1 h2
    exact hSc _ a ρ hρ (fun z hz => (h1 z hz).1.differentiableWithinAt) (fun z hz => (h1 z hz).2) h2
  obtain ⟨G, hG, hG1, hG2⟩ := holo_limit U
    (hgood.mono fun ν h z hz => (h z (hsub hz)).1.differentiableWithinAt) hb
  have hcov : ball a (ρ / 2) ⊆ cover := fun z hz => (hre hz).trans_le hρ2
  -- the identity theorem
  have heq : EqOn G X (ball a (ρ / 2)) := by
    have hXd : DifferentiableOn ℂ X (ball a (ρ / 2)) := fun z hz =>
      (X_deriv (hcov hz)).differentiableAt.differentiableWithinAt
    have ha' : a ∈ ball a (ρ / 2) := mem_ball_self (by linarith)
    refine (hG.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (hXd.analyticOnNhd
        isOpen_ball)
      (convex_ball a (ρ / 2)).isPreconnected ha' ?_
    have h1 : Tendsto (fun x : ℝ => (x : ℂ) + π * I) (𝓝[≠] x₀) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + π * I).tendsto x₀).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        exact hx (by have := congrArg re h; simpa [ha] using this)
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ x : ℝ in 𝓝[≠] x₀, (x : ℂ) + π * I ∈ ball a (ρ / 2) :=
      (h1.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds ha')
    filter_upwards [h2] with x hx
    refine tendsto_nhds_unique (hG1 _ hx) (vs_line hC hS hk' hj' ?_)
    have := hcov hx
    simpa [cover] using this
  obtain ⟨σ₀, hσ₀, hσl⟩ := exists_ulim_mem U hK (Eventually.of_forall hσ)
  have h1 := hG2 σ σ₀ (hKs hσ₀) hσl
  rw [heq (hKs hσ₀)] at h1
  have h2 : Tendsto (fun ν => X (σ ν)) U (𝓝 (X σ₀)) :=
    (X_deriv (hcov (hKs hσ₀))).continuousAt.tendsto.comp hσl
  have h3 := (h1.sub h2).norm
  rw [sub_self, norm_zero] at h3
  obtain ⟨ν, h4⟩ := (h3.eventually_lt_const hδ).exists
  exact absurd h4 (not_lt.2 (hlt ν).le)

end

section
variable {C Λ : ℝ}

/-- for `a = e^σ` with `|a| < 2π` and large `J` the parameter is close to the root -/
lemma small_param (r : ℝ) :
    ∃ J₀ : ℕ,
      1 ≤ J₀ ∧
        ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ, s + Real.log J ∈ cover → ‖exp s‖ ≤ 1 ∧ (br s).re < r :=
  by
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (max (2 * π) (4 * π / Real.exp r))
  refine ⟨J₀ + 1, by omega, fun J hJ s hs => ?_⟩
  have h1 : (J₀ : ℝ) < J := by exact_mod_cast hJ
  have h2 := (le_max_left _ _).trans_lt (hJ₀.trans h1)
  have h3 := (le_max_right _ _).trans_lt (hJ₀.trans h1)
  have hJ0 : (0 : ℝ) < J := by linarith [Real.pi_pos]
  have h4 := Passage.norm_exp_lt hs
  rw [exp_add, ← ofReal_exp, Real.exp_log hJ0, norm_mul, norm_real,
    Real.norm_of_nonneg hJ0.le] at h4
  have h5 : ‖exp s‖ ≤ 1 := by by_contra! h; nlinarith
  refine ⟨h5, ?_⟩
  have h6 := br_re h5
  rw [div_lt_iff₀ (Real.exp_pos r)] at h3
  have h7 : ‖exp s‖ * 2 < Real.exp r := by by_contra! h; nlinarith
  rw [norm_exp] at h7
  refine h6.trans_lt ?_
  rw [← Real.exp_lt_exp, Real.exp_add, Real.exp_log two_pos]; exact h7

lemma deriv_V (x : ℂ) : HasDerivAt V (exp (2 * π * I * x)) x := MLC.Near.hasDerivAt_Vinf x

lemma add_log_div {j J : ℕ} (hj : 0 < j) (hJ : 0 < J) (s : ℂ) :
    s + Real.log J + Real.log ((j : ℝ) / J) = s + Real.log j := by
  have h1 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have h2 : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  rw [Real.log_div h1 h2]; push_cast; ring
private lemma translated_log_strip_subset_ball {K : Set ℂ} {W x₀ ρ : ℝ}
    (hW : ∀ σ ∈ K, ‖σ‖ ≤ W) (hρ : W + Real.log 2 + π < ρ / 2) :
    (fun p : ℂ × ℝ => p.1 + p.2) '' (K ×ˢ Icc x₀ (x₀ + Real.log 2)) ⊆
      ball ((x₀ : ℂ) + π * I) (ρ / 2) := by
  rintro _ ⟨⟨σ, t⟩, ⟨h1, h2⟩, rfl⟩
  rw [mem_ball_iff_norm]
  have h3 : ‖((t - x₀ : ℝ) : ℂ)‖ ≤ Real.log 2 := by
    rw [norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h2.1)]
    linarith [h2.2]
  have h4 : ‖(π * I : ℂ)‖ = π := by simp [abs_of_pos Real.pi_pos]
  calc
    ‖σ + (t : ℂ) - (x₀ + π * I)‖ = ‖σ + ((t - x₀ : ℝ) : ℂ) - π * I‖ := by
      congr 1
      push_cast
      ring
    _ ≤ ‖σ‖ + ‖((t - x₀ : ℝ) : ℂ)‖ + ‖(π * I : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ρ / 2 := by rw [h4]; linarith only [hW σ h1, h3, hρ]

private lemma bounded_flow_fields_on_disk (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℂ, ‖x‖ ≤ A + 1 → ‖V x‖ ≤ B ∧ ‖exp (2 * π * I * x)‖ ≤ B := by
  have hK := (isCompact_closedBall (0 : ℂ) (A + 1)).image
    (f := fun x => (V x, exp (2 * π * I * x))) (Passage.V_cont.prodMk (by fun_prop))
  obtain ⟨B', hB'⟩ := hK.isBounded.exists_norm_le
  refine ⟨|B'|, abs_nonneg _, fun x hx => ?_⟩
  have hx' : x ∈ closedBall (0 : ℂ) (A + 1) := by simpa using hx
  have h1 := (hB' _ (mem_image_of_mem _ hx')).trans (le_abs_self _)
  exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩

/-- **Proposition 16.3** of [Jas26b], formula (16.1). Here `s = log v` with `v = log μ`, the point
`a = Jv` of the
covering `𝒜` is `s + log J`, and `br s = log (μ - 1)`. -/
theorem prop_16_3 (hC : 0 < C) (hS : Schottky) {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover)
    {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ J₀ : ℕ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ,
        J₀ ≤ J → ∀ s : ℂ,
      s + Real.log J ∈ K → ∀ j : ℕ, r * J ≤ j → j ≤ J → ∀ i ≤ Z.n,
        ‖vis Z.toCyc j i (br s) - X (s + Real.log j)‖ ≤ δ := by
  have hpi := Real.pi_pos
  obtain ⟨W, hW⟩ := hK.isBounded.exists_norm_le
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the small region
  set ρ := 2 * (|W| + Real.log 2 + π + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  set θ := min r (Real.exp (min (Λ - Real.log 6) 0 - ρ)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθr : θ ≤ r := min_le_left _ _
  have hθ1 : θ ≤ 1 := hθr.trans hr1
  set x₀ := Real.log θ with hx₀
  have hx₀1 : x₀ ≤ min (Λ - Real.log 6) 0 - ρ := (Real.log_le_iff_le_exp hθ0).2 (min_le_right _ _)
  have hx₀2 : x₀ ≤ Λ - Real.log 6 - ρ := hx₀1.trans (by linarith [min_le_left (Λ - Real.log 6) 0])
  have hx₀3 : x₀ ≤ -ρ := hx₀1.trans (by linarith [min_le_right (Λ - Real.log 6) 0])
  have hl2pi : 0 < Real.log (2 * π) := Real.log_pos one_lt_two_pi
  set K₀ : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (K ×ˢ Icc x₀ (x₀ + Real.log 2)) with hK₀
  have hK₀c : IsCompact K₀ := (hK.prod isCompact_Icc).image (by fun_prop)
  have hK₀s : K₀ ⊆ ball ((x₀ : ℂ) + π * I) (ρ / 2) :=
    translated_log_strip_subset_ball hW (by linarith [le_abs_self W])
  -- the region of the flow
  set K₁ : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (K ×ˢ Icc x₀ 0) with hK₁
  have hK₁c : IsCompact K₁ := (hK.prod isCompact_Icc).image (by fun_prop)
  have hK₁s : K₁ ⊆ cover := by
    rintro _ ⟨⟨σ, t⟩, ⟨h1, h2⟩, rfl⟩
    have h3 : σ.re < Real.log (2 * π) := hKc h1
    change (σ + (t : ℂ)).re < Real.log (2 * π)
    rw [add_re, ofReal_re]; linarith [h2.2]
  obtain ⟨A', hA'⟩ := (hK₁c.image_of_continuousOn (Passage.X_contOn.mono
      hK₁s)).isBounded.exists_norm_le
  set A := |A'| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  have hAb : ∀ σ ∈ K₁, ‖X σ‖ ≤ A := fun σ h => (hA' _ (mem_image_of_mem X h)).trans (le_abs_self _)
  obtain ⟨B, hB0, hBb⟩ := bounded_flow_fields_on_disk A
  set Cg := 2 * π * B + 1 with hCg
  have hCg1 : 1 ≤ Cg := by have : 0 ≤ 2 * π * B := by positivity
                           linarith
  set δ₃ := min (δ / 2) (1 / 4) with hδ₃
  have hδ₃0 : 0 < δ₃ := by positivity
  set η := Real.exp (-Cg) * δ₃ / 4 with hη
  have hη0 : 0 < η := by positivity
  set ε₁ := min 1 (η / (4 * π)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  -- the cutoffs
  obtain ⟨k₁, J₁, h1⟩ := vs_small (C := C) (Λ := Λ) hC hS (x₀ := x₀) (by linarith)
      hρ0 (by linarith) (by linarith) hK₀c hK₀s hη0
  obtain ⟨k₂, r₂, h2⟩ := Cyc.eventually_lim.1 (Cyc.prop_15_6_a (C := C) (Λ := Λ) hC hS (A :=
      A + 1) (by linarith) hε₁0)
  obtain ⟨k₃, r₃, h3⟩ := Cyc.eventually_lim.1 (Cyc.prop_15_5_a (C := C) (Λ := Λ) hC hS (A :=
      A + 1) (by linarith) (half_pos hδ))
  obtain ⟨J₂, hJ₂, h4⟩ := small_param (min Λ (min r₂ r₃))
  obtain ⟨J₃, hJ₃⟩ := exists_nat_gt (max (1 / θ) (max (J₁ / θ) (max (Cg ^ 2 / η) (8 * π ^ 2 * (B +
      1) / η))))
  refine ⟨max k₁ (max k₂ k₃), max J₂ J₃, fun Z hk J hJ s hs j hj hjJ i hi => ?_⟩
  simp only [max_le_iff] at hk hJ
  have hJ1 : 1 ≤ J := hJ₂.trans hJ.1
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hJ' := hJ₃.trans_le (show (J₃ : ℝ) ≤ J by exact_mod_cast hJ.2)
  simp only [max_lt_iff] at hJ'
  obtain ⟨c1, c2, c3, c4⟩ := hJ'
  rw [div_lt_iff₀ hθ0] at c1 c2
  rw [div_lt_iff₀ hη0] at c3 c4
  obtain ⟨hs1, hs2⟩ := h4 J hJ.1 s (hKc hs)
  simp only [lt_min_iff] at hs2
  obtain ⟨hsΛ, hs3, hs4⟩ := hs2
  have h2 := h2 Z.toCyc (br s) 0 hk.2.1 hs3
  have h3 := h3 Z.toCyc (br s) 0 hk.2.2 hs4 i hi
  simp only at h2 h3
  set σ := s + Real.log J with hσ
  set a := exp σ with ha
  have ha2 : ‖a‖ ≤ 2 * π := (Passage.norm_exp_lt (hKc hs)).le
  have haJ : a = J * exp s := by
    rw [ha, hσ, exp_add, ← ofReal_exp, Real.exp_log hJ0, mul_comm, ofReal_natCast]
  -- the start
  set j₀ := ⌈θ * J⌉₊ with hj₀
  have hj₀1 : θ * J ≤ j₀ := Nat.le_ceil _
  have hj₀2 : (j₀ : ℝ) ≤ 2 * θ * J := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ θ * J by positivity)).le
    linarith
  have hj₀j : j₀ ≤ j := Nat.ceil_le.2 ((mul_le_mul_of_nonneg_right hθr hJ0.le).trans hj)
  have hj₀0 : 0 < j₀ := by
    have : (0 : ℝ) < j₀ := lt_of_lt_of_le (by positivity) hj₀1
    exact_mod_cast this
  have hj₀r : (0 : ℝ) < j₀ := by exact_mod_cast hj₀0
  have hθj : θ ≤ j₀ / J := by rw [le_div_iff₀ hJ0]; exact hj₀1
  have hstart : ‖vis Z.toCyc j₀ 0 (br s) - X (s + Real.log j₀)‖ ≤ η := by
    have := h1 Z hk.1 j₀ (by
      have : (J₁ : ℝ) ≤ j₀ := by linarith
      exact_mod_cast this) (s + Real.log j₀) (by
        refine ⟨(σ, Real.log ((j₀ : ℝ) / J)), ⟨hs, ?_, ?_⟩, add_log_div hj₀0 hJ1 s⟩
        · exact Real.log_le_log hθ0 hθj
        · rw [← Real.log_mul hθ0.ne' two_ne_zero]
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ hJ0]; linarith)
    rwa [vs, add_sub_cancel_right] at this
  -- the flow
  set s₁ : ℝ := 1 - j₀ / J with hs₁
  set x : ℝ → ℂ := fun τ => X (σ + Real.log (j₀ / J + τ)) with hx
  have hτ : ∀ τ ∈ Icc (0 : ℝ) s₁, 0 < j₀ / J + τ ∧ σ + Real.log (j₀ / J + τ) ∈ K₁ := fun τ hτ => by
    have h5 : 0 < j₀ / J + τ := by have := hτ.1; positivity
    refine ⟨h5, (σ, Real.log (j₀ / J + τ)), ⟨hs, Real.log_le_log hθ0 (by linarith [hτ.1]), ?_⟩, rfl⟩
    exact Real.log_nonpos h5.le (by linarith [hτ.2])
  have hxd : ∀ τ ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt x (a * V (x τ)) (Icc 0 s₁) τ := fun τ h => by
    obtain ⟨h5, h6⟩ := hτ τ h
    have h7 : HasDerivAt (fun τ : ℝ => ((Real.log (j₀ / J + τ) : ℝ) : ℂ)) (((j₀ / J + τ)⁻¹ : ℝ)
        : ℂ) τ := by
      have := ((hasDerivAt_id' τ).const_add ((j₀ : ℝ) / J)).log h5.ne'
      simpa using this.ofReal_comp
    have h8 := (X_deriv (hK₁s h6)).comp τ (h7.const_add σ)
    refine (h8.congr_deriv ?_).hasDerivWithinAt
    have h9 : ((j₀ / J + τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h5.ne'
    rw [exp_add, ← ofReal_exp, Real.exp_log h5, ofReal_inv]
    rw [mul_right_comm, mul_inv_cancel_right₀ h9]
  have hnb : Passage.pathNhd x s₁ (2 * (1 / 2)) ⊆ closedBall (0 : ℂ) (A + 1) := by
    rintro y ⟨τ, h5, h6⟩
    have h7 := hAb _ (hτ τ h5).2
    have h8 := norm_add_le (y - x τ) (x τ)
    rw [sub_add_cancel] at h8
    rw [mem_closedBall_zero_iff]; linarith
  have hN : ∀ y ∈ Passage.pathNhd x s₁ (2 * (1 / 2)), ‖y‖ ≤ A + 1 := fun y hy => by
      simpa using hnb hy
  have ht : ‖J * (exp (exp s) - 1) - a‖ ≤ 4 * π ^ 2 / J := by
    have h5 := Passage.mul_exp_sub hJ1 hs1
    rw [← haJ] at h5
    refine h5.trans ?_
    gcongr; nlinarith [norm_nonneg a]
  have hstep : ∀ y ∈ Passage.pathNhd x s₁ (2 * (1 / 2)),
      ‖Z.ret 0 Z.n (br s) y - y - a * V y / (J : ℝ)‖ ≤ η / J := fun y hy => by
    have h5 : ‖Z.V 0 (br s) y - V y‖ ≤ ε₁ := (h2 y (hN y hy)).1
    have h6 := (hBb y (hN y hy)).1
    have h7 : ‖Z.V 0 (br s) y‖ ≤ B + 1 := by
      have := norm_add_le (Z.V 0 (br s) y - V y) (V y)
      rw [sub_add_cancel] at this; linarith [min_le_left 1 (η / (4 * π))]
    have h8 : Z.ret 0 Z.n (br s) y - y = (exp (exp s) - 1) * Z.V 0 (br s) y := by
      rw [← exp_br (hs1.trans_lt one_lt_two_pi), Cyc.V, mul_div_cancel₀ _ (exp_ne_zero _)]
    have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
    have h9 : Z.ret 0 Z.n (br s) y - y - a * V y / (J : ℝ)
        = (a * (Z.V 0 (br s) y - V y) + (J * (exp (exp s) - 1) - a) * Z.V 0 (br s) y) / J := by
      rw [h8]; push_cast; field_simp; ring
    rw [h9, norm_div, Complex.norm_natCast]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h10 : ‖a‖ * ‖Z.V 0 (br s) y - V y‖ ≤ 2 * π * (η / (4 * π)) :=
      mul_le_mul ha2 (h5.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
    have h11 : ‖J * (exp (exp s) - 1) - a‖ * ‖Z.V 0 (br s) y‖ ≤ 4 * π ^ 2 / J * (B + 1) :=
      mul_le_mul ht h7 (norm_nonneg _) (by positivity)
    have h12 : 2 * π * (η / (4 * π)) = η / 2 := by field_simp; ring
    have h13 : 4 * π ^ 2 / J * (B + 1) ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hJ0]; linarith
    linarith
  have hsum : Real.exp Cg * (η + η + Cg ^ 2 / J) < δ₃ := by
    have h5 : Cg ^ 2 / J ≤ η := by rw [div_le_iff₀ hJ0]; linarith
    have h6 : Real.exp Cg * η = δ₃ / 4 := by
      rw [hη, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add]; simp
    calc _ ≤ Real.exp Cg * (η + η + η) := by gcongr
      _ = 3 * (δ₃ / 4) := by rw [← h6]; ring
      _ < _ := by linarith
  have hx0 : x 0 = X (s + Real.log j₀) := by
    simp only [hx]; rw [add_zero, add_log_div hj₀0 hJ1]
  have hjj : ((j - j₀ : ℕ) : ℝ) = j - j₀ := Nat.cast_sub hj₀j
  have hmain := Passage.lemma_16_1a (x := x) (g := fun y => a * V y) (G := Z.ret 0 Z.n (br s))
      (s₁ := s₁) (ϱ := 1 / 2)
    (Cg := Cg) (η := η) (d₀ := η) (N := J) isOpen_univ (by
      linarith [show 0 ≤ (j₀ : ℝ) / J by positivity])
    (by exact_mod_cast hJ1) hxd (subset_univ _)
    (fun y _ => ((deriv_V y).const_mul a).differentiableAt.differentiableWithinAt) hCg1
    (fun y hy => by
      rw [norm_mul]
      have := mul_le_mul ha2 (hBb y (hN y hy)).1 (norm_nonneg _) (by positivity)
      linarith)
    (fun y hy => by
      rw [((deriv_V y).const_mul a).deriv, norm_mul]
      have := mul_le_mul ha2 (hBb y (hN y hy)).2 (norm_nonneg _) (by positivity)
      linarith) hη0.le hstep (y₀ := vis Z.toCyc j₀ 0 (br s)) (by rw [hx0]; exact hstart)
    (hsum.trans_le ((min_le_right _ _).trans (by norm_num))) (j - j₀) (by
      rw [hjj, hs₁, mul_sub, mul_div_cancel₀ _ hJ0.ne', mul_one]
      have : (j : ℝ) ≤ J := by exact_mod_cast hjJ
      linarith)
  rw [← vis_iter hsΛ, Nat.add_sub_cancel' hj₀j] at hmain
  have hxj : x (((j - j₀ : ℕ) : ℝ) / J) = X (s + Real.log j) := by
    simp only [hx]
    rw [hjj, ← add_div, add_sub_cancel, add_log_div (hj₀0.trans_le hj₀j) hJ1]
  rw [hxj] at hmain
  have hmain' := hmain.trans hsum.le
  -- all phases
  have hXj : ‖X (s + Real.log j)‖ ≤ A := by
    have h5 : ((j - j₀ : ℕ) : ℝ) / J ∈ Icc (0 : ℝ) s₁ := by
      refine ⟨by positivity, ?_⟩
      rw [hjj, hs₁, div_le_iff₀ hJ0, sub_mul, div_mul_cancel₀ _ hJ0.ne', one_mul]
      have : (j : ℝ) ≤ J := by exact_mod_cast hjJ
      linarith
    rw [← hxj]; exact hAb _ (hτ _ h5).2
  have hv : ‖vis Z.toCyc j 0 (br s)‖ ≤ A + 1 := by
    have h5 := norm_add_le (vis Z.toCyc j 0 (br s) - X (s + Real.log j)) (X (s + Real.log j))
    rw [sub_add_cancel] at h5
    linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
  have h5 := h3.2.2 _ hv
  rw [vis_phase hsΛ]
  have h6 := norm_add_le (Z.ret 0 i (br s) (vis Z.toCyc j 0 (br s)) - vis Z.toCyc j 0 (br s))
    (vis Z.toCyc j 0 (br s) - X (s + Real.log j))
  rw [sub_add_sub_cancel] at h6
  linarith [min_le_left (δ / 2) (1 / 4 : ℝ)]

end

section
variable {C Λ : ℝ}

lemma exp_eq_one_small {a : ℂ} (ha : ‖a‖ < 2 * π) (h : exp a = 1) : a = 0 := by
  by_contra hne
  have h1 := Passage.hq_mul a
  rw [h, sub_self] at h1
  exact (mul_ne_zero hne (Passage.hq_ne ha)) h1

/-- (16.1) along a sequence -/
lemma vis_lim (hC : 0 < C) (hS : Schottky) {U : Filter ℕ} {Z : ℕ → Sat C Λ} {J j i : ℕ → ℕ}
    {σ : ℕ → ℂ} {σ₀ : ℂ} {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover)
    (hk : Tendsto (fun ν => (Z ν).k) U atTop) (hJ : Tendsto J U atTop)
    (hσK : ∀ᶠ ν in U, σ ν ∈ K) (hσ : Tendsto σ U (𝓝 σ₀)) (hσ₀ : σ₀ ∈ cover) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hj : ∀ᶠ ν in U, j ν ≤ J ν)
    (hjd : Tendsto (fun ν => (j ν : ℝ) / J ν) U (𝓝 d)) (hi : ∀ᶠ ν in U, i ν ≤ (Z ν).n) :
    Tendsto (fun ν => vis (Z ν).toCyc (j ν) (i ν) (br (σ ν - Real.log (J ν)))) U
      (𝓝 (X (σ₀ + Real.log d))) :=
  by
  have hX :
    Tendsto (fun ν => X (σ ν + Real.log ((j ν : ℝ) / J ν))) U (𝓝 (X (σ₀ + Real.log d))) :=
    by
    have h1 :
      Tendsto (fun ν => σ ν + ((Real.log ((j ν : ℝ) / J ν) : ℝ) : ℂ)) U
        (𝓝 (σ₀ + Real.log d)) :=
      hσ.add ((continuous_ofReal.tendsto _).comp (hjd.log hd.ne'))
    exact (X_deriv (cover_add_log hσ₀ hd hd1)).continuousAt.tendsto.comp h1
  have h0 :
    Tendsto
      (fun ν =>
        vis (Z ν).toCyc (j ν) (i ν) (br (σ ν - Real.log (J ν))) -
          X (σ ν + Real.log ((j ν : ℝ) / J ν)))
      U (𝓝 0) :=
    by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k₀, J₀, h⟩ :=
      prop_16_3 (C := C) (Λ := Λ) hC hS hK hKc (half_pos hd) (by linarith) (half_pos hε)
    filter_upwards [hk.eventually_ge_atTop k₀, hJ.eventually_ge_atTop (max J₀ 1), hσK, hj,
      hi, hjd.eventually_const_lt (half_lt_self hd)] with ν h1 h2 h3 h4 h5 h6
    have hJ1 : 0 < J ν := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h2)
    have hJ0 : (0 : ℝ) < J ν := by exact_mod_cast hJ1
    have hj0 : 0 < j ν := by
      rcases Nat.eq_zero_or_pos (j ν) with h | h
      · rw [h, Nat.cast_zero, zero_div] at h6; linarith
      · exact h
    rw [lt_div_iff₀ hJ0] at h6
    have h7 :=
      h (Z ν) h1 (J ν) ((le_max_left _ _).trans h2) (σ ν - Real.log (J ν))
        (by rwa [sub_add_cancel]) (j ν) h6.le h4 (i ν) h5
    have h8 := add_log_div hj0 hJ1 (σ ν - Real.log (J ν))
    rw [sub_add_cancel] at h8
    rw [dist_zero_right, h8]
    exact h7.trans_lt (by linarith)
  simpa using h0.add hX

lemma br_atBot {U : Filter ℕ} {J : ℕ → ℕ} {σ : ℕ → ℂ} (hJ : Tendsto J U atTop)
    (hσK : ∀ᶠ ν in U, σ ν ∈ cover) :
    Tendsto (fun ν => (br (σ ν - Real.log (J ν))).re) U atBot :=
  by
  rw [tendsto_atBot]
  intro r
  obtain ⟨J₀, -, h⟩ := small_param r
  filter_upwards [hJ.eventually_ge_atTop J₀, hσK] with ν h1 h2
  exact (h _ h1 _ (by rwa [sub_add_cancel])).2.le

lemma exp_br_eq {J : ℕ} (hJ : 0 < J) {σ : ℂ} (h : ‖exp (σ - Real.log J)‖ ≤ 1) :
    exp (br (σ - Real.log J)) = exp (exp σ / J) - 1 := by
  rw [exp_br (h.trans_lt one_lt_two_pi), exp_sub_log hJ]

/-- `J(μ - 1) → a` -/
lemma mul_param_lim {U : Filter ℕ} {J : ℕ → ℕ} {σ : ℕ → ℂ} {σ₀ : ℂ} (hJ : Tendsto J U atTop)
    (hσK : ∀ᶠ ν in U, σ ν ∈ cover) (hσ : Tendsto σ U (𝓝 σ₀)) :
    Tendsto (fun ν => (J ν : ℂ) * exp (br (σ ν - Real.log (J ν)))) U (𝓝 (exp σ₀)) := by
  have hJr : Tendsto (fun ν => (J ν : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hJ
  have h1 : Tendsto (fun ν => (J ν : ℂ) * exp (br (σ ν - Real.log (J ν))) - exp (σ ν)) U (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun ν => (2 * π) ^ 2 / (J ν : ℝ)) ?_ (hJr.const_div_atTop _)
    obtain ⟨J₀, hJ₀, h⟩ := small_param 0
    filter_upwards [hJ.eventually_ge_atTop J₀, hσK] with ν h2 h3
    have hJ1 : 0 < J ν := by omega
    have hJc : (J ν : ℂ) ≠ 0 := by exact_mod_cast hJ1.ne'
    have h4 := (h _ h2 _ (by rwa [sub_add_cancel])).1
    have h5 := Passage.mul_exp_sub hJ1 h4
    rw [exp_sub_log hJ1, mul_div_cancel₀ _ hJc] at h5
    rw [exp_br_eq hJ1 h4]
    refine h5.trans ?_
    have := Passage.norm_exp_lt h3
    gcongr
  simpa using h1.add ((continuous_exp.tendsto σ₀).comp hσ)

/-- the closed annulus `a₀ ≤ |a| ≤ A`, lifted to `𝒜` -/
noncomputable def ann (a₀ A : ℝ) : Set ℂ := Icc (Real.log a₀) (Real.log A) ×ℂ Icc (-π) π

lemma ann_compact (a₀ A : ℝ) : IsCompact (ann a₀ A) := isCompact_Icc.reProdIm isCompact_Icc

lemma ann_cover {a₀ A : ℝ} (hA0 : 0 < A) (hA : A < 2 * π) : ann a₀ A ⊆ cover := fun _ hσ =>
  lt_of_le_of_lt hσ.1.2 (Real.log_lt_log hA0 hA)

lemma log_mem_ann {a₀ A : ℝ} (ha₀ : 0 < a₀) {a : ℂ} (h1 : a₀ ≤ ‖a‖) (h2 : ‖a‖ ≤ A) :
    Complex.log a ∈ ann a₀ A :=
  by
  refine
    ⟨?_, by rw [mem_preimage, Complex.log_im]; exact ⟨(neg_pi_lt_arg a).le, arg_le_pi a⟩⟩
  rw [mem_preimage, Complex.log_re]
  exact ⟨Real.log_le_log ha₀ h1, Real.log_le_log (ha₀.trans_le h1) h2⟩
private lemma visit_not_at_zero_time {C Λ : ℝ} (hC : 0 < C) (hS : Schottky)
    {U : Ultrafilter ℕ} {Z : ℕ → Sat C Λ} {s : ℕ → ℂ} {J l i β : ℕ → ℕ} {a x : ℂ}
    (hk' : Tendsto (fun ν => (Z ν).k) U atTop) (hsb : Tendsto (fun ν => (s ν).re) U atBot)
    (hJr : Tendsto (fun ν => (J ν : ℝ)) U atTop) (hJ1 : ∀ᶠ ν in U, 0 < J ν)
    (hJs : Tendsto (fun ν => (J ν : ℂ) * exp (s ν)) U (𝓝 a))
    (huJ : Tendsto (fun ν => vis (Z ν).toCyc (J ν) 0 (s ν)) U (𝓝 x))
    (hli : ∀ ν, l ν * (Z ν).n + i ν = β ν)
    (hiN : ∀ ν, i ν < (Z ν).n)
    (heq : ∀ ν, (f ((Z ν).c (s ν)))^[J ν * (Z ν).n] 0 = (f ((Z ν).c (s ν)))^[β ν] 0)
    (hdl : Tendsto (fun ν => (l ν : ℝ) / J ν) U (𝓝 0)) : False := by
  obtain ⟨η, hη, h1⟩ := Cyc.prop_15_5_c (C := C) (Λ := Λ) hC hS (K := ‖x‖ + 1) (by positivity)
  have h2 := (tendsto_lim (𝓕 := (U : Filter ℕ)) (Z := fun ν => (Z ν).toCyc) (s := s)
      (fun _ => 0) hk' hsb).eventually h1
  have h3 : Tendsto (fun ν => ((l ν : ℝ) + 3) * ‖exp (s ν)‖) U (𝓝 0) := by
    have h4 : Tendsto (fun ν => ((l ν : ℝ) / J ν + 3 / J ν) * ‖(J ν : ℂ) * exp (s ν)‖)
        U (𝓝 ((0 + 0) * ‖a‖)) :=
      (hdl.add (hJr.const_div_atTop 3)).mul hJs.norm
    rw [add_zero, zero_mul] at h4
    refine h4.congr' (hJ1.mono fun ν h => ?_)
    have : (J ν : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [norm_mul, Complex.norm_natCast]; field_simp
  obtain ⟨ν, h4, h5, h6⟩ := (h2.and ((h3.eventually_lt_const hη).and (ev_le huJ))).exists
  have h7 := h4 (l ν) h5.le (β ν) (by
      rw [← hli ν]
      nlinarith [hiN ν])
  simp only at h7
  rw [vis, add_zero, heq ν] at h6
  exact absurd h6 (not_le.2 h7)

/-- The visit `u_J` is a new point, away from `a = 0`: the core of Lemma 16.4. -/
lemma visit_new (hC : 0 < C) (hS : Schottky) {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover) :
    ∃ k₀ J₀ : ℕ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ σ ∈ K, ∀ β : ℕ, β < J * Z.n →
      (f (Z.c (br (σ - Real.log J))))^[J * Z.n] 0 ≠ (f (Z.c (br (σ - Real.log J))))^[β] 0 := by
  by_contra hcon
  push Not at hcon
  choose Z hk J hJ σ hσ β hβ heq using fun ν : ℕ => hcon ν ν
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hk' : Tendsto (fun ν => (Z ν).k) U atTop := (tendsto_atTop_mono hk tendsto_id).mono_left hU
  have hJ' : Tendsto J U atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hU
  have hJr : Tendsto (fun ν => (J ν : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hJ'
  have hJ1 : ∀ᶠ ν in U, 0 < J ν := hJ'.eventually_gt_atTop 0
  obtain ⟨σ₀, hσ₀, hσl⟩ := exists_ulim_mem U hK (Eventually.of_forall hσ)
  have hσc : ∀ᶠ ν in U, σ ν ∈ cover := Eventually.of_forall fun ν => hKc (hσ ν)
  set s : ℕ → ℂ := fun ν => br (σ ν - Real.log (J ν)) with hs
  have hsb : Tendsto (fun ν => (s ν).re) U atBot := br_atBot hJ' hσc
  have hsΛ : ∀ᶠ ν in U, (s ν).re < Λ := hsb.eventually_lt_atBot Λ
  set a := exp σ₀ with ha
  have ha2 : ‖a‖ < 2 * π := Passage.norm_exp_lt (hKc hσ₀)
  have ha0 : a ≠ 0 := exp_ne_zero _
  have hJs : Tendsto (fun ν => (J ν : ℂ) * exp (s ν)) U (𝓝 a) := mul_param_lim hJ' hσc hσl
  have hlim : ∀ {j i : ℕ → ℕ} {d : ℝ}, 0 < d → d ≤ 1 → (∀ᶠ ν in U, j ν ≤ J ν) →
      Tendsto (fun ν => (j ν : ℝ) / J ν) U (𝓝 d) → (∀ᶠ ν in U, i ν ≤ (Z ν).n) →
      Tendsto (fun ν => vis (Z ν).toCyc (j ν) (i ν) (s ν)) U (𝓝 (X (σ₀ + Real.log d))) :=
    fun hd hd1 h1 h2 h3 => vis_lim hC hS hK hKc hk' hJ' (Eventually.of_forall hσ) hσl (hKc hσ₀)
        hd hd1 h1 h2 h3
  -- `u_J`
  have hJJ : Tendsto (fun ν => (J ν : ℝ) / J ν) U (𝓝 1) := by
    refine tendsto_const_nhds.congr' (hJ1.mono fun ν h => ?_)
    have : (J ν : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    exact (div_self this).symm
  have huJ : Tendsto (fun ν => vis (Z ν).toCyc (J ν) 0 (s ν)) U (𝓝 (X σ₀)) := by
    have := hlim (j := J) (i := fun _ => 0) one_pos le_rfl (Eventually.of_forall fun _ => le_rfl)
        hJJ
      (Eventually.of_forall fun _ => Nat.zero_le _)
    simpa using this
  -- `z_β = u_{l,i}`
  let l : ℕ → ℕ := fun ν => β ν / (Z ν).n
  let i : ℕ → ℕ := fun ν => β ν % (Z ν).n
  have hli : ∀ ν, l ν * (Z ν).n + i ν = β ν := fun ν => by rw [mul_comm]; exact Nat.div_add_mod _ _
  have hiN : ∀ ν, i ν < (Z ν).n := fun ν => Nat.mod_lt _ (Z ν).n_pos
  have hlJ : ∀ ν, l ν < J ν := fun ν => Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hβ ν)
  obtain ⟨d, hd, hdl⟩ := exists_ulim_mem U (x := fun ν => (l ν : ℝ) / J ν) (K := Icc 0 1)
      isCompact_Icc
    (hJ1.mono fun ν h => ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (hlJ ν).le)
        (by positivity)⟩)
  rcases eq_or_lt_of_le hd.1 with hd0 | hd0
  · rw [← hd0] at hdl
    exact visit_not_at_zero_time hC hS hk' hsb hJr hJ1 hJs huJ hli hiN heq hdl
  -- `d > 0`
  have hul : Tendsto (fun ν => vis (Z ν).toCyc (l ν) (i ν) (s ν)) U (𝓝 (X (σ₀ + Real.log d))) :=
    hlim hd0 hd.2 (Eventually.of_forall fun ν => (hlJ ν).le) hdl (Eventually.of_forall fun ν =>
        (hiN ν).le)
  set y₀ := X σ₀
  set y₁ := X (σ₀ + Real.log d)
  set A := ‖y₀‖ + ‖y₁‖ + 2 with hA
  have hA0 : 0 < A := by positivity
  have h1 := (tendsto_lim (𝓕 := (U : Filter ℕ)) (Z := fun ν => (Z ν).toCyc) (s := s) (fun _ => 0)
      hk' hsb).eventually
    (Cyc.prop_15_6_c (C := C) (Λ := Λ) hC hS hA0)
  have h2 : ∀ᶠ ν in U, ∃ m : ℤ, m ∈ Icc (-⌈2 * A + 1⌉) ⌈2 * A + 1⌉ ∧ ((Z ν).n : ℤ)
      ∣ i ν - (0 + m * (Z ν).h) := by
    filter_upwards [h1, ev_le huJ, ev_le hul, hsΛ] with ν h3 h4 h5 h6
    have hδ0 := norm_pos_iff.2 (Cyc.δ_ne (Z := (Z ν).toCyc) h6 0)
    have hδi := norm_pos_iff.2 (Cyc.δ_ne (Z := (Z ν).toCyc) h6 (i ν))
    rw [vis, hli ν, ← heq ν, norm_div, div_le_iff₀ hδi] at h5
    rw [vis, add_zero, norm_div] at h4
    rw [div_le_iff₀ (by exact hδ0)] at h4
    simp only [Nat.cast_zero] at h3 h4
    obtain ⟨m, hm, hdvd⟩ := h3 (i ν) (by
      set z := (f ((Z ν).c (s ν)))^[J ν * (Z ν).n] 0
      have h7 := norm_sub_le (z - (Z ν).w 0 (s ν)) (z - (Z ν).w (i ν) (s ν))
      rw [sub_sub_sub_cancel_left] at h7
      have h8 : (‖y₀‖ + 1) * ‖(Z ν).δ 0 (s ν)‖ < A * ‖(Z ν).δ 0 (s ν)‖ := by
        apply mul_lt_mul_of_pos_right _ hδ0; linarith [norm_nonneg y₁]
      have h9 : (‖y₁‖ + 1) * ‖(Z ν).δ (i ν) (s ν)‖ < A * ‖(Z ν).δ (i ν) (s ν)‖ := by
        apply mul_lt_mul_of_pos_right _ hδi; linarith [norm_nonneg y₀]
      linarith)
    refine ⟨m, ?_, hdvd⟩
    rw [mem_Icc, ← abs_le]
    exact_mod_cast hm.trans (Int.le_ceil _)
  have h3 : ∀ ν, ∃ m : ℤ, (∃ m : ℤ, m ∈ Icc (-⌈2 * A + 1⌉) ⌈2 * A + 1⌉ ∧ ((Z ν).n : ℤ)
      ∣ i ν - (0 + m * (Z ν).h)) →
      m ∈ Icc (-⌈2 * A + 1⌉) ⌈2 * A + 1⌉ ∧ ((Z ν).n : ℤ) ∣ i ν - (0 + m * (Z ν).h) := fun ν => by
    by_cases h : ∃ m : ℤ, m ∈ Icc (-⌈2 * A + 1⌉) ⌈2 * A + 1⌉ ∧ ((Z ν).n : ℤ) ∣ i ν - (0 + m * (Z
        ν).h)
    · obtain ⟨m, hm⟩ := h; exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using h3
  have hm' := h2.mono fun ν h => hm ν h
  obtain ⟨r, -, hr⟩ := exists_ulim_mem U (x := m) (finite_Icc _ _).isCompact (hm'.mono fun ν h =>
      h.1)
  rw [nhds_discrete, tendsto_pure] at hr
  have hdvd : ∀ᶠ ν in U, ((Z ν).n : ℤ) ∣ i ν - (0 + r * (Z ν).h) := by
    filter_upwards [hm', hr] with ν h4 h5
    rw [← h5]; exact h4.2
  -- `X(a) = r + X(da)`
  have hrel : y₀ = r + y₁ := by
    have hp := fun m : ℤ => (Cyc.pos_tendsto (C := C) (Λ := Λ) hC hS m).comp
      (tendsto_lim (𝓕 := (U : Filter ℕ)) (Z := fun ν => (Z ν).toCyc) (s := s) (fun _ => 0) hk' hsb)
    have h4 := (hp r).add (((hp (r + 1)).sub (hp r)).mul hul)
    have h5 : ((r : ℤ) : ℂ) + (((r + 1 : ℤ) : ℂ) - (r : ℤ)) * y₁ = r + y₁ := by push_cast; ring
    rw [h5] at h4
    refine tendsto_nhds_unique huJ (h4.congr' ?_)
    filter_upwards [hdvd, hsΛ] with ν h6 h7
    simp only [Function.comp_apply]
    have hδ0 := Cyc.δ_ne (Z := (Z ν).toCyc) h7 0
    have hδi := Cyc.δ_ne (Z := (Z ν).toCyc) h7 (0 + r * (Z ν).h)
    rw [vis, hli ν, ← heq ν, vis, add_zero, Cyc.w_congr h6, Cyc.δ_congr h6]
    simp only [Cyc.pos, Nat.cast_zero]
    rw [← sub_div, show (0 : ℤ) + (r + 1) * (Z ν).h = 0 + r * (Z ν).h + (Z ν).h by ring,
        sub_sub_sub_cancel_right]
    rw [show (Z ν).w (0 + r * (Z ν).h + (Z ν).h) (s ν) - (Z ν).w (0 + r * (Z ν).h) (s ν)
      = (Z ν).δ (0 + r * (Z ν).h) (s ν) from rfl]
    field_simp; ring
  -- `d = 1`
  have hE := congrArg E hrel
  rw [E_period, Passage.E_X (hKc hσ₀), Passage.E_X (cover_add_log (hKc hσ₀) hd0 hd.2), ← ha,
      exp_add,
    ← ofReal_exp, Real.exp_log hd0, ← ha] at hE
  have hd1 : d = 1 := by
    have h4 : exp (a * (1 - d : ℝ)) = 1 := by
      push_cast; rw [mul_sub, mul_one, exp_sub, hE, div_self (exp_ne_zero _)]
    have h5 := exp_eq_one_small (by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hd.2])]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by linarith)).trans_lt ha2) h4
    have h6 : (1 - d : ℝ) = 0 := by exact_mod_cast (mul_eq_zero.1 h5).resolve_left ha0
    linarith
  have hy : y₁ = y₀ := by simp only [y₁, y₀, hd1, Real.log_one, ofReal_zero, add_zero]
  have hr0 : r = 0 := by
    have h4 : (r : ℂ) = 0 := by rw [hy] at hrel; linear_combination -hrel
    exact_mod_cast h4
  have hi0 : ∀ᶠ ν in U, i ν = 0 := hdvd.mono fun ν h => by
    rw [hr0, zero_mul, add_zero, sub_zero, Int.natCast_dvd_natCast] at h
    exact Nat.eq_zero_of_dvd_of_lt h (hiN ν)
  -- the steps from `u_l` to `u_J`
  set b := a * V y₀ with hb
  have hb0 : b ≠ 0 := by
    refine mul_ne_zero ha0 fun h => ?_
    have h4 : exp (2 * π * I * y₀) = 1 := by
      have := Passage.tpi_ne
      unfold V at h
      exact sub_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right this)
    have h5 : E y₀ = 0 := by rw [E, exp_neg, h4]; simp
    rw [Passage.E_X (hKc hσ₀)] at h5
    exact exp_ne_zero _ h5
  have hstep : ∀ᶠ ν in U, ∀ q : ℕ, l ν ≤ q → q ≤ J ν →
      ‖(J ν : ℂ) * (vis (Z ν).toCyc (q + 1) 0 (s ν) - vis (Z ν).toCyc q 0 (s ν)) - b‖ ≤ ‖b‖ / 2 :=
          by
    by_contra hns
    rw [← Ultrafilter.eventually_not] at hns
    push Not at hns
    have h4 : ∀ ν, ∃ q : ℕ, (∃ q : ℕ, l ν ≤ q ∧ q ≤ J ν ∧ ‖b‖ / 2 <
        ‖(J ν : ℂ) * (vis (Z ν).toCyc (q + 1) 0 (s ν) - vis (Z ν).toCyc q 0 (s ν)) - b‖)
            → l ν ≤ q ∧ q ≤ J ν ∧ ‖b‖ / 2 <
        ‖(J ν : ℂ) * (vis (Z ν).toCyc (q + 1) 0 (s ν) - vis (Z ν).toCyc q 0 (s ν)) - b‖ :=
            fun ν => by
      by_cases h : ∃ q : ℕ, l ν ≤ q ∧ q ≤ J ν ∧ ‖b‖ / 2 <
        ‖(J ν : ℂ) * (vis (Z ν).toCyc (q + 1) 0 (s ν) - vis (Z ν).toCyc q 0 (s ν)) - b‖
      · obtain ⟨q, hq⟩ := h; exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose q hq using h4
    have hq' := hns.mono fun ν h => hq ν h
    have hqd : Tendsto (fun ν => (q ν : ℝ) / J ν) U (𝓝 1) := by
      rw [hd1] at hdl
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdl tendsto_const_nhds ?_ ?_
      · filter_upwards [hq'] with ν h
        have : (l ν : ℝ) ≤ q ν := by exact_mod_cast h.1
        gcongr
      · filter_upwards [hq'] with ν h
        exact div_le_one_of_le₀ (by exact_mod_cast h.2.1) (by positivity)
    have h5 := hlim (j := q) (i := fun _ => 0) one_pos le_rfl (hq'.mono fun ν h => h.2.1) hqd
      (Eventually.of_forall fun _ => Nat.zero_le _)
    rw [Real.log_one, ofReal_zero, add_zero] at h5
    have h6 := V_lim (𝓕 := U) hC hS (Z := fun ν => (Z ν).toCyc) (s := s) (fun _ => 0) hk' hsb h5
    have h7 := ((hJs.mul h6).sub_const b).norm
    rw [← hb, sub_self, norm_zero] at h7
    obtain ⟨ν, h8, h9, h10⟩ := ((h7.eventually_lt_const (half_pos (norm_pos_iff.2 hb0))).and
        (hq'.and hsΛ)).exists
    refine absurd h8 (not_lt.2 ?_)
    have h11 := h9.2.2.le
    rw [vis_succ h10] at h11
    rw [Cyc.V, mul_assoc, mul_div_cancel₀ _ (exp_ne_zero _)]; exact h11
  obtain ⟨ν, h4, h5, h6⟩ := (hstep.and (hi0.and hsΛ)).exists
  have h7 : vis (Z ν).toCyc (J ν) 0 (s ν) = vis (Z ν).toCyc (l ν) 0 (s ν) := by
    have := hli ν
    rw [h5, add_zero] at this
    rw [vis, vis, add_zero, add_zero, heq ν, this]
  have h8 := Finset.sum_range_sub (fun q => vis (Z ν).toCyc (l ν + q) 0 (s ν)) (J ν - l ν)
  rw [Nat.add_sub_cancel' (hlJ ν).le, add_zero, h7, sub_self] at h8
  set N := J ν - l ν with hN
  have hN0 : 0 < N := Nat.sub_pos_of_lt (hlJ ν)
  have h9 : ∑ q ∈ Finset.range N, ((J ν : ℂ) * (vis (Z ν).toCyc (l ν + (q + 1)) 0 (s ν)
      - vis (Z ν).toCyc (l ν + q) 0 (s ν)) - b) = -(N * b) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h8]; simp
  have h10 := (norm_sum_le (Finset.range N) (fun q => (J ν : ℂ) * (vis (Z ν).toCyc (l ν + (q + 1))
      0 (s ν)
      - vis (Z ν).toCyc (l ν + q) 0 (s ν)) - b)).trans (Finset.sum_le_card_nsmul _ _ (‖b‖ / 2)
          fun q hq => by
        have := Finset.mem_range.1 hq
        exact h4 (l ν + q) (by omega) (by omega))
  rw [h9, norm_neg, norm_mul, Complex.norm_natCast, Finset.card_range, nsmul_eq_mul] at h10
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hbp := norm_pos_iff.2 hb0
  nlinarith [mul_pos hNr hbp]

/-- **Lemma 16.4** of [Jas26b], first assertion, away from the root -/
lemma distinct_annulus (hC : 0 < C) (hS : Schottky) {K : Set ℂ} (hK : IsCompact K)
    (hKc : K ⊆ cover) :
    ∃ k₀ J₀ : ℕ,
      ∀ Z : Sat C Λ,
        k₀ ≤ Z.k →
          ∀ J : ℕ,
            J₀ ≤ J →
              ∀ σ ∈ K,
                InjOn (fun l : ℕ => (f (Z.c (br (σ - Real.log J))))^[l] 0)
                  (Iic (J * Z.n)) :=
  by
  obtain ⟨k₀, J₀, h⟩ := visit_new (C := C) (Λ := Λ) hC hS hK hKc
  refine ⟨k₀, J₀, fun Z hk J hJ σ hσ => ?_⟩
  have key :
    ∀ α α' : ℕ,
      α < α' →
        α' ≤ J * Z.n →
          (f (Z.c (br (σ - Real.log J))))^[α] 0 ≠ (f (Z.c (br (σ - Real.log J))))^[α'] 0 :=
    by
    intro α α' h1 h2 h3
    have h4 := congrArg (f (Z.c (br (σ - Real.log J))))^[J * Z.n - α'] h3
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel h2] at h4
    exact h Z hk J hJ σ hσ (J * Z.n - α' + α) (by omega) h4.symm
  intro α h1 α' h2 h3
  rcases lt_trichotomy α α' with h4 | h4 | h4
  · exact absurd h3 (key _ _ h4 h2)
  · exact h4
  · exact absurd h3.symm (key _ _ h4 h1)

end

/-! ## Lemma 16.4 -/

/-- The height of the critical point from a bound on one iterate. -/
lemma green_bound {c : ℂ} (hc : ‖c‖ ≤ 3) {R : ℝ} (hR : 3 ≤ R) {N : ℕ}
    (hN : ‖(f c)^[N] 0‖ ≤ R) {g : ℝ} (hg : Crossing.IsGreen c g) :
    g ≤ Real.log (4 * R / 3) * (2 : ℝ) ^ (-(N : ℝ)) :=
  by
  have h1 : (1 : ℝ) ≤ 4 * R / 3 := by linarith
  have hlow : ∀ m : ℕ, R ≤ 3 / 4 * (4 * R / 3) ^ 2 ^ m := fun m =>
    by
    have := le_self_pow₀ h1 (pow_ne_zero m two_ne_zero)
    linarith
  have hb : ∀ m : ℕ, ‖(f c)^[m + N] 0‖ ≤ 3 / 4 * (4 * R / 3) ^ 2 ^ m :=
    by
    intro m
    induction m with
    | zero => rw [zero_add, pow_zero, pow_one]; linarith
    | succ m ih =>
      rw [Nat.succ_add, Function.iterate_succ_apply', f]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      have h2 := hlow m
      have h3 : ‖(f c)^[m + N] 0‖ ^ 2 ≤ (3 / 4 * (4 * R / 3) ^ 2 ^ m) ^ 2 := by gcongr
      rw [pow_succ 2 m, pow_mul]
      nlinarith
  refine
    le_of_tendsto (hg.comp (tendsto_add_atTop_nat N)) (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply]
  have h2 : max 1 ‖(f c)^[m + N] 0‖ ≤ (4 * R / 3) ^ 2 ^ m :=
    by
    refine max_le (one_le_pow₀ h1) ((hb m).trans ?_)
    have : 0 < (4 * R / 3) ^ 2 ^ m := by positivity
    linarith
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  push_cast at h3
  rw [div_le_iff₀ (by positivity), Real.rpow_neg two_pos.le, Real.rpow_natCast, pow_add]
  refine h3.trans (le_of_eq ?_)
  field_simp

lemma maxp {G : ℂ → ℂ} {A δ : ℝ} (hA : 0 < A) (hd : ∀ v : ℂ, ‖v‖ ≤ A → DifferentiableAt ℂ G v)
    (hb : ∀ v : ℂ, ‖v‖ = A → ‖G v‖ ≤ δ) {v : ℂ} (hv : ‖v‖ ≤ A) : ‖G v‖ ≤ δ := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := G) (U := ball 0 A) isBounded_ball
    (DifferentiableOn.diffContOnCl ?_) (fun a ha => ?_) ?_
  · rw [closure_ball _ hA.ne']
    exact fun a ha => (hd a (by simpa using ha)).differentiableWithinAt
  · rw [frontier_ball _ hA.ne', mem_sphere_zero_iff_norm] at ha; exact hb a ha
  · rw [closure_ball _ hA.ne', mem_closedBall_zero_iff]; exact hv

section
variable {C Λ : ℝ}

/-- a periodic point lies in `|z| ≤ 5` -/
lemma w_le (Z : Sat C Λ) {s : ℂ} (hs : s.re < Λ) (i : ℤ) : ‖Z.w i s‖ ≤ 5 :=
  by
  have hc : ‖Z.c s‖ ≤ 3 := by
    rw [Z.c_eq s hs]
    refine Z.c_le _ ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_exp]; exact Real.exp_lt_exp.2 hs
  by_contra! h
  have h1 :=
    MLC.escape (c := Z.c s) (z := Z.w i s) (r := 4) (by norm_num) (by linarith)
      (by linarith) Z.n
  rw [Cyc.iter_w hs, Z.per] at h1
  have h2 : (4 : ℝ) ≤ 4 ^ Z.n := le_self_pow₀ (by norm_num) Z.n_pos.ne'
  nlinarith

/-- the absolute radius in the variable `v` -/
noncomputable def rad (Λ : ℝ) : ℝ := min 1 (Real.exp Λ / 4)

lemma rad_pos : 0 < rad Λ := by unfold rad; positivity

lemma exp_mem {v : ℂ} (hv : ‖v‖ < rad Λ) : exp v ∈ ball (1 : ℂ) (Real.exp Λ) := by
  have h1 := norm_exp_sub_one_le (hv.le.trans (min_le_left _ _))
  have h2 := hv.trans_le (min_le_right _ _)
  rw [mem_ball_iff_norm]; linarith [Real.exp_pos Λ]

lemma br_lt {s : ℂ} (hs : ‖exp s‖ < rad Λ) : (br s).re < Λ :=
  by
  have h1 := exp_mem hs
  rw [mem_ball_iff_norm, ← exp_br ((hs.trans_le (min_le_left _ _)).trans one_lt_two_pi),
    norm_exp] at h1
  exact Real.exp_lt_exp.1 h1

lemma c_br (Z : Sat C Λ) {s : ℂ} (hs : ‖exp s‖ < rad Λ) : Z.c (br s) = Z.ψ (exp (exp s)) := by
  rw [Z.c_eq _ (br_lt hs), one_add_exp_br ((hs.trans_le (min_le_left _ _)).trans one_lt_two_pi)]

/-- the visit `u_{j,i}` as a function of `v`, at `c = ψ_H(e^v)` -/
noncomputable def uu (Z : Sat C Λ) (j i : ℕ) (v : ℂ) : ℂ := (f (Z.ψ (exp v)))^[j * Z.n + i] 0

lemma iter_an (Z : Sat C Λ) (m : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (f (Z.ψ (exp p.1)))^[m] p.2) (ball 0 (rad Λ) ×ˢ univ) := by
  induction m with
  | zero => exact analyticOnNhd_snd
  | succ m ih =>
    intro p hp
    have hp1 : ‖p.1‖ < rad Λ := by simpa using hp.1
    have h1 : AnalyticAt ℂ Z.ψ (exp p.1) := Z.ψ_diff.analyticAt (isOpen_ball.mem_nhds (exp_mem hp1))
    have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => exp p.1) p := analyticAt_fst.cexp
    have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => Z.ψ (exp p.1)) p := AnalyticAt.comp (g := Z.ψ) h1 h2
    have h4 := ((ih p hp).pow 2).add h3
    refine h4.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.iterate_succ_apply']; rfl

lemma iter_an_comp (Z : Sat C Λ) (m : ℕ) {b : ℂ → ℂ} {v : ℂ} (hv : ‖v‖ < rad Λ)
    (hb : AnalyticAt ℂ b v) : AnalyticAt ℂ (fun v => (f (Z.ψ (exp v)))^[m] (b v)) v :=
  AnalyticAt.comp (g := fun p : ℂ × ℂ => (f (Z.ψ (exp p.1)))^[m] p.2) (f := fun v =>
    (v, b v)) (iter_an Z m (v, b v) ⟨by simpa using hv, mem_univ _⟩) (analyticAt_id.prod hb)

lemma uu_an (Z : Sat C Λ) (j i : ℕ) {v : ℂ} (hv : ‖v‖ < rad Λ) : AnalyticAt ℂ (uu Z j i) v :=
  iter_an_comp Z _ hv analyticAt_const

/-- `|v| ≤ 2π/J` is small -/
lemma small_v {r : ℝ} (hr : 0 < r) :
    ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ 2 * π → ‖v‖ < r :=
  by
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (2 * π / r)
  refine ⟨J₀ + 1, by omega, fun J hJ v hv => ?_⟩
  have h1 : (J₀ : ℝ) < J := by exact_mod_cast hJ
  have h2 := hJ₀.trans h1
  rw [div_lt_iff₀ hr] at h2
  rw [norm_mul, Complex.norm_natCast] at hv
  have : (0 : ℝ) < J := (Nat.cast_nonneg _).trans_lt h1
  by_contra! h; nlinarith

/-- the logarithm of `v` on the circle or annulus -/
lemma log_mem {J : ℕ} (hJ : 0 < J) {a₀ A : ℝ} (ha₀ : 0 < a₀) {v : ℂ} (h1 : a₀ ≤ ‖J * v‖)
    (h2 : ‖J * v‖ ≤ A) :
    v ≠ 0 ∧ exp (Complex.log v) = v ∧ Complex.log v + Real.log J ∈ ann a₀ A :=
  by
  have hv : v ≠ 0 := by rintro rfl; simp at h1; linarith
  exact ⟨hv, exp_log hv, by rw [Passage.log_natMul hJ hv]; exact log_mem_ann ha₀ h1 h2⟩

/--
**Lemma 16.4** of [Jas26b]: coarse bounds through the root. `C_ε` depends on `ε` only (and on `C`,
`Λ`).
-/
theorem lemma_16_4 (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) :
    ∃ k₀ J₀ : ℕ,
      ∃ Cε : ℝ,
        ∀ Z : Sat C Λ,
          k₀ ≤ Z.k →
            ∀ J : ℕ,
              J₀ ≤ J →
                ∀ v : ℂ,
                  ‖J * v‖ ≤ 2 * π - ε →
                    InjOn (fun l : ℕ => (f (Z.ψ (exp v)))^[l] 0) (Iic (J * Z.n)) ∧
                      ∀ g,
                        Crossing.IsGreen (Z.ψ (exp v)) g →
                          g ≤ Cε * (2 : ℝ) ^ (-(J * Z.n : ℝ)) :=
  by
  set A := 2 * π - ε with hA
  have hA0 : 0 < A := by linarith
  have hA2 : A < 2 * π := by linarith
  set a₀ := Real.exp Λ / 4 with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  obtain ⟨k₁, J₁, h1⟩ :=
    distinct_annulus (C := C) (Λ := Λ) hC hS (ann_compact a₀ A) (ann_cover hA0 hA2)
  obtain ⟨k₂, J₂, h2⟩ :=
    prop_16_3 (C := C) (Λ := Λ) hC hS (ann_compact A A) (ann_cover hA0 hA2) one_pos le_rfl
      one_pos
  obtain ⟨B, hB⟩ :=
    ((ann_compact A A).image_of_continuousOn
        (Passage.X_contOn.mono (ann_cover hA0 hA2))).isBounded.exists_norm_le
  obtain ⟨J₃, hJ₃, h3⟩ := small_v (rad_pos (Λ := Λ))
  set R := 5 + 10 * (|B| + 1) with hR
  have hR3 : 3 ≤ R := by have := abs_nonneg B; linarith
  refine
    ⟨max k₁ k₂, max J₁ (max J₂ J₃), Real.log (4 * R / 3), fun Z hk J hJ v hv =>
      ⟨?_, fun g hg => ?_⟩⟩
  all_goals
    simp only [max_le_iff] at hk hJ
    have hJ1 : 1 ≤ J := hJ₃.trans hJ.2.2
    have hvr : ∀ v : ℂ, ‖J * v‖ ≤ A → ‖v‖ < rad Λ := fun v hv =>
      h3 J hJ.2.2 v (hv.trans hA2.le)
  · rcases le_total ‖J * v‖ a₀ with h | h
    · refine (Z.cor_4_2a J hJ1 _ ?_).1
      have h4 := norm_exp_sub_one_le ((hvr v hv).le.trans (min_le_left _ _))
      rw [norm_mul, Complex.norm_natCast] at h
      have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) J)
      linarith [Real.exp_pos Λ]
    · obtain ⟨hv0, h4, h5⟩ := log_mem hJ1 ha₀0 h hv
      have h6 := h1 Z hk.1 J hJ.1 _ h5
      rw [add_sub_cancel_right, c_br Z (by rw [h4]; exact hvr v hv), h4] at h6
      exact h6
  · -- the height
    have hcirc : ∀ v : ℂ, ‖J * v‖ = A → ‖uu Z J 0 v‖ ≤ R :=
      by
      intro v hv
      obtain ⟨hv0, h4, h5⟩ := log_mem hJ1 hA0 hv.ge hv.le
      have h6 := h2 Z hk.2 J hJ.2.1 _ h5 J (by simp) le_rfl 0 (Nat.zero_le _)
      have h7 := (hB _ (mem_image_of_mem X h5)).trans (le_abs_self B)
      have hr : ‖exp (Complex.log v)‖ < rad Λ := by rw [h4]; exact hvr v hv.le
      have hs := br_lt hr
      set s := br (Complex.log v)
      have h8 : ‖vis Z.toCyc J 0 s‖ ≤ |B| + 1 :=
        by
        have :=
          norm_add_le (vis Z.toCyc J 0 s - X (Complex.log v + Real.log J))
            (X (Complex.log v + Real.log J))
        rw [sub_add_cancel] at this; linarith
      have hδ := Cyc.δ_ne (Z := Z.toCyc) hs ((0 : ℕ) : ℤ)
      have h9 :
        uu Z J 0 v = Z.w ((0 : ℕ) : ℤ) s + Z.δ ((0 : ℕ) : ℤ) s * vis Z.toCyc J 0 s := by
        rw [vis, mul_div_cancel₀ _ hδ, add_sub_cancel, c_br Z hr, h4]; rfl
      have h10 : ‖Z.δ ((0 : ℕ) : ℤ) s‖ ≤ 10 :=
        (norm_sub_le _ _).trans
          (by linarith [w_le Z hs (((0 : ℕ) : ℤ) + Z.h), w_le Z hs ((0 : ℕ) : ℤ)])
      rw [h9]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_mul h10 h8 (norm_nonneg _) (by norm_num)
      linarith [w_le Z hs ((0 : ℕ) : ℤ)]
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJ1
    have hn : ∀ v : ℂ, ‖(J : ℂ) * v‖ = J * ‖v‖ := fun v => by
      rw [norm_mul, Complex.norm_natCast]
    have h4 : ‖uu Z J 0 v‖ ≤ R :=
      by
      refine maxp (A := A / J) (by positivity) (fun v hv => ?_) (fun v hv => ?_) ?_
      · rw [le_div_iff₀ hJr] at hv
        exact (uu_an Z J 0 (hvr v (by rw [hn]; linarith))).differentiableAt
      · refine hcirc v ?_
        rw [hn, hv, mul_div_cancel₀ _ hJr.ne']
      · rw [le_div_iff₀ hJr]; rw [hn] at hv; linarith
    have h5 := green_bound (Z.c_le _ (exp_mem (hvr v hv))) hR3 (N := J * Z.n) h4 hg
    push_cast at h5
    exact h5

end

/-! ## The hypotheses of the passage estimates -/

/-- The phase after `i` in the direction of `h`: `i' ≡ i + h (mod n)`, `0 ≤ i' < n`. -/
def nx {C Λ : ℝ} (Z : Sat C Λ) (i : ℕ) : ℕ := (i + Z.h) % Z.n

/--
The data of Section 16.5 for the component `Z` in the phase `i`. For `i = 0` it is the phase of
the critical
point; the other phases give Proposition 16.5 for all phases. -/
noncomputable def comp {C Λ : ℝ} (p : Σ Z : Sat C Λ, Fin Z.n) : Passage.Comp
    where
  k := p.1.k
  F := fun v => (f (p.1.ψ (exp v)))^[p.1.n]
  z0 := fun v => (f (p.1.ψ (exp v)))^[p.2] 0
  zh := fun v => (f (p.1.ψ (exp v)))^[nx p.1 p.2] 0
  w0 := fun s => p.1.w (p.2 : ℕ) (br s)
  wh := fun s => p.1.w ((p.2 : ℕ) + p.1.h) (br s)
  w2h := fun s => p.1.w ((p.2 : ℕ) + p.1.h + p.1.h) (br s)

section
variable {C Λ : ℝ}

lemma nx_lt (Z : Sat C Λ) (i : ℕ) : nx Z i < Z.n := Nat.mod_lt _ Z.n_pos

lemma nx_dvd (Z : Sat C Λ) (i : ℕ) : (Z.n : ℤ) ∣ (i + Z.h : ℤ) - (nx Z i : ℕ) := by
  unfold nx; push_cast; exact Int.dvd_self_sub_emod

lemma nx_ne (Z : Sat C Λ) {i : ℕ} : nx Z i ≠ i := fun h => by
  have h1 := nx_dvd Z i
  rw [h, add_sub_cancel_left] at h1
  exact Cyc.not_dvd_h Z.toCyc h1

lemma iter_visit (Z : Sat C Λ) (j i : ℕ) (v : ℂ) :
    ((f (Z.ψ (exp v)))^[Z.n])^[j] ((f (Z.ψ (exp v)))^[i] 0) = uu Z j i v := by
  rw [← Function.iterate_mul, ← Function.iterate_add_apply, uu, mul_comm]

lemma comp_u (p : Σ Z : Sat C Λ, Fin Z.n) (j : ℕ) (v : ℂ) :
    (comp p).u j v = uu p.1 j p.2 v :=
  iter_visit _ _ _ _
lemma comp_uh (p : Σ Z : Sat C Λ, Fin Z.n) (j : ℕ) (v : ℂ) :
    (comp p).uh j v = uu p.1 j (nx p.1 p.2) v :=
  iter_visit _ _ _ _
lemma comp_e (p : Σ Z : Sat C Λ, Fin Z.n) (j : ℕ) (v : ℂ) :
    (comp p).e j v = uu p.1 j (nx p.1 p.2) v - uu p.1 j p.2 v := by
  rw [Passage.Comp.e, comp_u, comp_uh]
lemma comp_d0 (p : Σ Z : Sat C Λ, Fin Z.n) (s : ℂ) : (comp p).d0 s = p.1.δ (p.2 : ℕ) (br s) := rfl
lemma comp_dh (p : Σ Z : Sat C Λ, Fin Z.n) (s : ℂ) :
    (comp p).dh s = p.1.δ ((p.2 : ℕ) + p.1.h) (br s) :=
  rfl

lemma comp_V0 (p : Σ Z : Sat C Λ, Fin Z.n) {s : ℂ} (hs : ‖exp s‖ < rad Λ) (x : ℂ) :
    (comp p).V0 s x = p.1.V (p.2 : ℕ) (br s) x := by
  have h1 := (hs.trans_le (min_le_left _ _)).trans one_lt_two_pi
  have hδ := Cyc.δ_ne (Z := p.1.toCyc) (br_lt hs) (p.2 : ℕ)
  have he := exp_ne_zero (br s)
  rw [Passage.Comp.V0, comp_d0, ← exp_br h1, Cyc.V, Cyc.ret_n, c_br _ hs]
  simp only [comp]
  field_simp; ring

/-- the directed coordinate of a visit -/
lemma vis_uu (Z : Sat C Λ) {s : ℂ} (hs : ‖exp s‖ < rad Λ) (j i : ℕ) :
    vis Z.toCyc j i (br s) = (uu Z j i (exp s) - Z.w (i : ℕ) (br s)) / Z.δ (i : ℕ) (br s) := by
  rw [vis, c_br Z hs]; rfl

/-- cutoffs in terms of `v` -/
lemma eventually_v {p : Cyc C Λ × ℂ × ℤ → Prop} (h : ∀ᶠ x in lim C Λ, p x) :
    ∃ k₀ : ℕ,
      ∃ η : ℝ,
        0 < η ∧
          η < rad Λ ∧
            ∀ (Z : Cyc C Λ), k₀ ≤ Z.k → ∀ s : ℂ, ‖exp s‖ ≤ η → ∀ i : ℤ, p (Z, br s, i) :=
  by
  obtain ⟨N, r, h⟩ := Cyc.eventually_lim.1 h
  have hr := rad_pos (Λ := Λ)
  refine
    ⟨N, min (rad Λ / 2) (Real.exp r / 4), by positivity,
      (min_le_left _ _).trans_lt (by linarith), fun Z hk s hs i => h Z _ i hk ?_⟩
  have h1 : ‖exp s‖ ≤ 1 :=
    hs.trans
      ((min_le_left _ _).trans
        (by
          have : rad Λ ≤ 1 := min_le_left _ _
          linarith))
  have h2 := hs.trans (min_le_right _ _)
  rw [norm_exp] at h2
  refine (br_re h1).trans_lt ?_
  rw [← Real.exp_lt_exp, Real.exp_add, Real.exp_log two_pos]; linarith [Real.exp_pos r]

/--
**The hypotheses of Sections 16.5 and 16.6 hold** for the family of all satellite components and
all phases, with
absolute constants (they depend on `C` and `Λ` only). -/
theorem passageHyp (hC : 0 < C) (hS : Schottky) :
    Passage.PassageHyp (comp : (Σ Z : Sat C Λ, Fin Z.n) → Passage.Comp) (rad Λ)
    where
  r_pos := rad_pos
  analytic := fun p => iter_an p.1 _
  analytic_z0 := fun p v hv => iter_an_comp p.1 _ (by simpa using hv) analyticAt_const
  analytic_zh := fun p v hv => iter_an_comp p.1 _ (by simpa using hv) analyticAt_const
  fixed := fun p s hs =>
    by
    have := Cyc.iter_w (Z := p.1.toCyc) (br_lt hs) (p.2 : ℕ) p.1.n
    rw [p.1.per, c_br _ hs] at this
    exact this
  mult := fun p s hs =>
    by
    have := (p.1.mult (p.2 : ℕ) _ (br_lt hs)).deriv
    rw [one_add_exp_br ((hs.trans_le (min_le_left _ _)).trans one_lt_two_pi),
      c_br _ hs] at this
    exact this
  d0_ne := fun p s hs => Cyc.δ_ne (Z := p.1.toCyc) (br_lt hs) _
  lemma_16_4 := fun ε hε hε' =>
    by
    obtain ⟨k₀, J₀, Cε, h⟩ := lemma_16_4 (C := C) (Λ := Λ) hC hS (half_pos hε) (by linarith)
    obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (4 * π / ε)
    refine ⟨k₀, max J₀ (J₁ + 1), fun p hk J hJ v hv => ?_⟩
    have hJ1 : (J₁ : ℝ) < J := by exact_mod_cast (le_max_right _ _).trans hJ
    have h1 := hJ₁.trans hJ1
    rw [div_lt_iff₀ hε] at h1
    have hJ0 : (0 : ℝ) < J := (Nat.cast_nonneg _).trans_lt hJ1
    rw [norm_mul, Complex.norm_natCast] at hv
    have h2 : ‖v‖ ≤ ε / 2 := by by_contra! h; nlinarith
    have h3 :=
      (h p.1 hk (J + 1) (((le_max_left _ _).trans hJ).trans (Nat.le_succ J)) v
          (by rw [norm_mul, Complex.norm_natCast]; push_cast; linarith)).1
    rw [comp_e, sub_ne_zero]
    intro h4
    have hi := p.2.2
    have h5 :=
      h3
        (show J * p.1.n + nx p.1 p.2 ∈ Iic ((J + 1) * p.1.n) by
          rw [mem_Iic, add_mul, one_mul]; exact Nat.add_le_add_left (nx_lt _ _).le _)
        (show J * p.1.n + p.2 ∈ Iic ((J + 1) * p.1.n) by
          rw [mem_Iic, add_mul, one_mul]; exact Nat.add_le_add_left hi.le _)
        h4
    exact nx_ne p.1 (Nat.add_left_cancel h5)
  prop_15_5b := fun δ hδ =>
    by
    obtain ⟨k₀, η, hη, -, h⟩ :=
      eventually_v
        ((Metric.tendsto_nhds.1 (Cyc.ratio_tendsto (C := C) (Λ := Λ) hC hS)) δ hδ)
    refine ⟨k₀, η, hη, fun p hk s hs => ?_⟩
    have := h p.1.toCyc hk s hs (p.2 : ℕ)
    rw [dist_eq_norm] at this
    exact this.le
  prop_15_6a := fun A δ hδ =>
    by
    obtain ⟨k₀, η, hη, hη', h⟩ :=
      eventually_v
        (Cyc.prop_15_6_a (C := C) (Λ := Λ) hC hS (A := max A 1) (le_max_right _ _) hδ)
    refine ⟨k₀, η, hη, fun p hk s hs x hx => ?_⟩
    rw [comp_V0 p (hs.trans_lt hη')]
    exact (h p.1.toCyc hk s hs (p.2 : ℕ) x (hx.trans (le_max_left _ _))).1
  prop_16_3 := fun K hK hKc r' hr' hr1 δ hδ =>
    by
    obtain ⟨k₀, J₀, h⟩ := prop_16_3 (C := C) (Λ := Λ) hC hS hK hKc hr' hr1 hδ
    obtain ⟨J₁, hJ₁, h1⟩ := small_v (rad_pos (Λ := Λ))
    refine ⟨k₀, max J₀ J₁, fun p hk J hJ s hs j hj hjJ => ?_⟩
    have hJ1 : 1 ≤ J := hJ₁.trans ((le_max_right _ _).trans hJ)
    have hsr : ‖exp s‖ < rad Λ :=
      h1 J ((le_max_right _ _).trans hJ) _
        (by
          have h2 := Passage.norm_exp_lt (hKc hs)
          have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
          rw [exp_add, ← ofReal_exp, Real.exp_log hJ0, mul_comm, ofReal_natCast] at h2
          exact h2.le)
    have h2 := h p.1 hk J ((le_max_left _ _).trans hJ) s hs j hj hjJ
    refine ⟨?_, ?_⟩
    · have h3 := h2 p.2 p.2.2.le
      rw [vis_uu _ hsr] at h3
      rw [comp_u]; exact h3
    · have h3 := h2 (nx p.1 p.2) (nx_lt _ _).le
      rw [vis_uu _ hsr] at h3
      have hd := nx_dvd p.1 p.2
      rw [comp_uh, comp_dh, Cyc.δ_congr hd]
      change ‖(_ - p.1.w ((p.2 : ℕ) + p.1.h) (br s)) / _ - _‖ ≤ δ
      rw [Cyc.w_congr hd]; exact h3

/-- The same for the phase of the critical point only: the family of all `Sat C Λ`. -/
theorem passageHyp_zero (hC : 0 < C) (hS : Schottky) :
    Passage.PassageHyp (fun Z : Sat C Λ => comp ⟨Z, 0, Z.n_pos⟩) (rad Λ) :=
  by
  have H := passageHyp (C := C) (Λ := Λ) hC hS
  exact
    ⟨H.r_pos, fun _ => H.analytic _, fun _ => H.analytic_z0 _, fun _ => H.analytic_zh _,
      fun _ => H.fixed _, fun _ => H.mult _, fun _ => H.d0_ne _, fun ε h h' =>
      (H.lemma_16_4 ε h h').imp fun _ h => h.imp fun _ h _ => h _, fun δ h =>
      (H.prop_15_5b δ h).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩, fun A δ h =>
      (H.prop_15_6a A δ h).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩,
      fun K h1 h2 r h3 h4 δ h5 =>
      (H.prop_16_3 K h1 h2 r h3 h4 δ h5).imp fun _ h => h.imp fun _ h _ => h _⟩

end

/-! ## Proposition 16.5 in all phases -/

section
variable {C Λ : ℝ}

/--
the unit `e_{j,i} = u_{j,i'} - u_{j,i}`, `i' ≡ i + h (mod n)`, of the chart at the turn `j` in the
phase `i`
-/
noncomputable def ee (Z : Sat C Λ) (j i : ℕ) (v : ℂ) : ℂ :=
  uu Z j (nx Z i) v - uu Z j i v

/-- the return `F` in the chart `z = u_{J,i} + e_{J,i} x` at the turn `J` in the phase `i` -/
noncomputable def rc (Z : Sat C Λ) (J i : ℕ) (v x : ℂ) : ℂ :=
  ((f (Z.ψ (exp v)))^[Z.n] (uu Z J i v + ee Z J i v * x) - uu Z J i v) / ee Z J i v

/-- the map `f^{i₁-i}` in the charts at the turn `J` in the phases `i` and `i₁` -/
noncomputable def pc (Z : Sat C Λ) (J i i₁ : ℕ) (v x : ℂ) : ℂ :=
  ((f (Z.ψ (exp v)))^[i₁ - i] (uu Z J i v + ee Z J i v * x) - uu Z J i₁ v) / ee Z J i₁ v

lemma ee_an (Z : Sat C Λ) (j i : ℕ) {v : ℂ} (hv : ‖v‖ < rad Λ) : AnalyticAt ℂ (ee Z j i) v :=
  (uu_an Z j _ hv).sub (uu_an Z j i hv)

lemma iter_entire (c : ℂ) (m : ℕ) : Differentiable ℂ (f c)^[m] := fun z =>
  (hasDerivAt_iterate m c z).differentiableAt

lemma rc_entire (Z : Sat C Λ) (J i : ℕ) (v : ℂ) : Differentiable ℂ (rc Z J i v) :=
  by
  have h :=
    (iter_entire (Z.ψ (exp v)) Z.n).comp
      (by fun_prop : Differentiable ℂ fun x => uu Z J i v + ee Z J i v * x)
  exact (h.sub_const _).div_const _

lemma pc_entire (Z : Sat C Λ) (J i i₁ : ℕ) (v : ℂ) : Differentiable ℂ (pc Z J i i₁ v) := by
  have h := (iter_entire (Z.ψ (exp v)) (i₁ - i)).comp
    (by fun_prop : Differentiable ℂ fun x => uu Z J i v + ee Z J i v * x)
  exact (h.sub_const _).div_const _

lemma g_entire (a : ℂ) : Differentiable ℂ (g a) := by unfold g; fun_prop

/--
**Proposition 16.5(a)** of [Jas26b], formula (16.2), in every phase, with the derivatives of (c)
-/
theorem prop_16_5_a (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ,
      1 ≤ J₀ ∧
        ∀ Z : Sat C Λ,
          k₀ ≤ Z.k →
            ∀ J : ℕ,
              J₀ ≤ J →
                ∀ v : ℂ,
                  ‖J * v‖ ≤ 2 * π - ε →
                    ∀ i < Z.n,
                      ‖v‖ < rad Λ ∧
                        ee Z J i v ≠ 0 ∧
                          ∀ x : ℂ,
                            ‖x‖ ≤ R →
                              ‖J * (rc Z J i v x - x) - g (J * v) x‖ ≤ δ ∧
                                ‖J * (deriv (rc Z J i v) x - 1) - deriv (g (J * v)) x‖ ≤
                                  δ :=
  by
  obtain ⟨k₀, J₀, hJ₀, h⟩ :=
    Passage.prop_16_5a (passageHyp (C := C) (Λ := Λ) hC hS) hε hε' (R + 1) hδ
  refine ⟨k₀, J₀, hJ₀, fun Z hk J hJ v hv i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h ⟨Z, i, hi⟩ hk J hJ v hv
  rw [comp_e] at h2
  have h4 : ∀ x : ℂ, ‖x‖ ≤ R + 1 → ‖J * (rc Z J i v x - x) - g (J * v) x‖ ≤ δ := fun x hx =>
    by
    have h5 := h3 x hx
    rw [Passage.Comp.D, Passage.Comp.ch, comp_u, comp_e] at h5
    have h6 :
      rc Z J i v x - x =
        ((f (Z.ψ (exp v)))^[Z.n] (uu Z J i v + ee Z J i v * x) -
            (uu Z J i v + ee Z J i v * x)) /
          ee Z J i v :=
      by
      have h7 : ee Z J i v ≠ 0 := h2
      rw [rc]; field_simp; ring
    rw [h6]; exact h5
  refine ⟨h1, h2, fun x hx => ⟨h4 x (by linarith), ?_⟩⟩
  have hd1 := rc_entire Z J i v
  have hd2 := g_entire (J * v)
  have h5 :=
    (MLC.Near.lip (h := fun x => J * (rc Z J i v x - x) - g (J * v) x)
          (((hd1.sub differentiable_id).const_mul _).sub hd2) h4).1
      x hx
  have h6 :
    HasDerivAt (fun x => J * (rc Z J i v x - x) - g (J * v) x)
      (J * (deriv (rc Z J i v) x - 1) - deriv (g (J * v)) x) x :=
    (((hd1 x).hasDerivAt.sub (hasDerivAt_id' x)).const_mul _).sub (hd2 x).hasDerivAt
  rwa [h6.deriv] at h5

/-- the positions of the visits and the units on the circle `|Jv| = A` -/
lemma on_circle (hC : 0 < C) (hS : Schottky) {A : ℝ} (hA0 : 0 < A) (hA : A < 2 * π) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ,
      1 ≤ J₀ ∧
        ∀ Z : Sat C Λ,
          k₀ ≤ Z.k →
            ∀ J : ℕ,
              J₀ ≤ J →
                ∀ v : ℂ,
                  ‖J * v‖ = A →
                    ∃ s : ℂ,
                      exp s = v ∧
                        ‖v‖ < rad Λ ∧
                          s + Real.log J ∈ ann A A ∧
                            ∀ i < Z.n,
                              ∀ j : ℕ,
                                r * J ≤ j →
                                  j ≤ J →
                                    ‖ee Z j i v / Z.δ (i : ℕ) (br s) - 1‖ ≤ δ ∧
                                      ‖vis Z.toCyc j i (br s) - X (s + Real.log j)‖ ≤ δ :=
  by
  obtain ⟨k₀, J₀, h⟩ :=
    Passage.e_div_d0 (passageHyp (C := C) (Λ := Λ) hC hS) (ann_compact A A)
      (ann_cover hA0 hA) hr hr1 hδ
  obtain ⟨J₁, hJ₁, h1⟩ := small_v (rad_pos (Λ := Λ))
  refine ⟨k₀, max J₀ J₁, hJ₁.trans (le_max_right _ _), fun Z hk J hJ v hv => ?_⟩
  have hJ1 : 1 ≤ J := hJ₁.trans ((le_max_right _ _).trans hJ)
  obtain ⟨-, h2, h3⟩ := log_mem hJ1 hA0 hv.ge hv.le
  have h4 := h1 J ((le_max_right _ _).trans hJ) v (by rw [hv]; exact hA.le)
  refine ⟨Complex.log v, h2, h4, h3, fun i hi j hj hjJ => ?_⟩
  have h5 := h ⟨Z, i, hi⟩ hk J ((le_max_left _ _).trans hJ) _ h3 j hj hjJ
  rw [comp_e, comp_u, h2] at h5
  rw [vis_uu Z (by rw [h2]; exact h4), h2]
  exact h5

/-- **Proposition 16.5(b)** of [Jas26b], with the derivatives of (c) -/
theorem prop_16_5_b (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ,
      ∀ Z : Sat C Λ,
        k₀ ≤ Z.k →
          ∀ J : ℕ,
            J₀ ≤ J →
              ∀ v : ℂ,
                ‖J * v‖ ≤ 2 * π - ε →
                  ∀ i i₁ : ℕ,
                    i < i₁ →
                      i₁ < Z.n →
                        ∀ x : ℂ,
                          ‖x‖ ≤ R →
                            ‖pc Z J i i₁ v x - x‖ ≤ δ ∧ ‖deriv (pc Z J i i₁ v) x - 1‖ ≤ δ :=
  by
  set A := 2 * π - ε with hA
  have hA0 : 0 < A := by linarith
  have hA2 : A < 2 * π := by linarith
  set R' := |R| + 1 with hR'
  have hR0 : 0 < R' := by positivity
  set δ₁ := min (1 / 2) (δ / (2 * (3 + 2 * R'))) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁1 : δ₁ ≤ 1 / 2 := min_le_left _ _
  have hδ₁2 : δ₁ * (2 * (3 + 2 * R')) ≤ δ :=
    by
    have := min_le_right (1 / 2) (δ / (2 * (3 + 2 * R')))
    rwa [← hδ₁, le_div_iff₀ (by positivity)] at this
  obtain ⟨B, hB⟩ :=
    ((ann_compact A A).image_of_continuousOn
        (Passage.X_contOn.mono (ann_cover hA0 hA2))).isBounded.exists_norm_le
  obtain ⟨k₁, J₁, hJ₁, h1⟩ := on_circle (C := C) (Λ := Λ) hC hS hA0 hA2 one_pos le_rfl hδ₁0
  obtain ⟨k₂, η, hη, hη', h2⟩ :=
    eventually_v
      (Cyc.prop_15_5_a (C := C) (Λ := Λ) hC hS (A := |B| + 1 + 2 * R')
        (by linarith [abs_nonneg B]) hδ₁0)
  obtain ⟨J₂, hJ₂, h3⟩ := small_v hη
  obtain ⟨k₃, J₃, hJ₃, h4⟩ := prop_16_5_a (C := C) (Λ := Λ) hC hS hε hε' 0 one_pos
  refine ⟨max k₁ (max k₂ k₃), max J₁ (max J₂ J₃), fun Z hk J hJ v hv i i₁ hi hi₁ => ?_⟩
  simp only [max_le_iff] at hk hJ
  have hJ1 : 1 ≤ J := hJ₁.trans hJ.1
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hn : ∀ v : ℂ, ‖(J : ℂ) * v‖ = J * ‖v‖ := fun v => by
    rw [norm_mul, Complex.norm_natCast]
  have hin : i < Z.n := hi.trans hi₁
  have hcirc : ∀ v : ℂ, ‖J * v‖ = A → ∀ x : ℂ, ‖x‖ ≤ R' → ‖pc Z J i i₁ v x - x‖ ≤ δ :=
    by
    intro v hv x hx
    obtain ⟨s, hs, hvr, hK, h5⟩ := h1 Z hk.1 J hJ.1 v hv
    obtain ⟨a1, a2⟩ := h5 i hin J (by simp) le_rfl
    obtain ⟨b1, b2⟩ := h5 i₁ hi₁ J (by simp) le_rfl
    have hsr : ‖exp s‖ < rad Λ := by rw [hs]; exact hvr
    have hsΛ := br_lt hsr
    have h6 :=
      h2 Z.toCyc hk.2.1 s (by rw [hs]; exact (h3 J hJ.2.1 v (by rw [hv]; exact hA2.le)).le)
        (i : ℕ) (i₁ - i) (show i₁ - i ≤ Z.n by omega)
    have h7 := (hB _ (mem_image_of_mem X hK)).trans (le_abs_self B)
    have hδi := Cyc.δ_ne (Z := Z.toCyc) hsΛ (i : ℕ)
    have hδi₁ := Cyc.δ_ne (Z := Z.toCyc) hsΛ (i₁ : ℕ)
    set y := vis Z.toCyc J i (br s) with hy
    set y₁ := vis Z.toCyc J i₁ (br s) with hy₁
    set ρ := ee Z J i v / Z.δ (i : ℕ) (br s) with hρ
    set ρ₁ := ee Z J i₁ v / Z.δ (i₁ : ℕ) (br s) with hρ₁
    have hρn : ‖ρ‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' ρ 1
      rw [norm_one] at this; linarith
    have hρ₁n : 1 / 2 ≤ ‖ρ₁‖ :=
      by
      have := norm_sub_norm_le (1 : ℂ) (1 - ρ₁)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
    have hρ₁0 : ρ₁ ≠ 0 := fun h => by rw [h, norm_zero] at hρ₁n; linarith
    have hYn : ‖y + ρ * x‖ ≤ |B| + 1 + 2 * R' :=
      by
      have e1 := norm_add_le (y - X (s + Real.log J)) (X (s + Real.log J))
      rw [sub_add_cancel] at e1
      have e2 : ‖ρ * x‖ ≤ 2 * R' := by rw [norm_mul]; gcongr
      linarith [norm_add_le y (ρ * x)]
    have h8 := h6.2.2 _ hYn
    simp only at h8
    set z := Z.ret (i : ℕ) (i₁ - i) (br s) (y + ρ * x) with hz
    have hu : uu Z J i v = Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * y := by
      rw [hy, vis_uu Z hsr, hs, mul_div_cancel₀ _ hδi]; ring
    have hu₁ : uu Z J i₁ v = Z.w (i₁ : ℕ) (br s) + Z.δ (i₁ : ℕ) (br s) * y₁ := by
      rw [hy₁, vis_uu Z hsr, hs, mul_div_cancel₀ _ hδi₁]; ring
    have he : ee Z J i v = Z.δ (i : ℕ) (br s) * ρ := by rw [hρ, mul_div_cancel₀ _ hδi]
    have he₁ : ee Z J i₁ v = Z.δ (i₁ : ℕ) (br s) * ρ₁ := by rw [hρ₁, mul_div_cancel₀ _ hδi₁]
    have h9 : pc Z J i i₁ v x = (z - y₁) / ρ₁ :=
      by
      have h10 := Cyc.phys (Z := Z.toCyc) hsΛ (i : ℕ) (i₁ - i) (y + ρ * x)
      rw [show ((i : ℕ) : ℤ) + ((i₁ - i : ℕ) : ℤ) = (i₁ : ℕ) by omega, c_br Z hsr,
        hs] at h10
      rw [pc, hu, he,
        show
          Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * y + Z.δ (i : ℕ) (br s) * ρ * x =
            Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * (y + ρ * x)
          by ring,
        ← h10, hu₁, he₁]
      field_simp; ring
    have h10 :
      pc Z J i i₁ v x - x =
        ((z - (y + ρ * x)) + (y - X (s + Real.log J)) - (y₁ - X (s + Real.log J)) +
              (ρ - 1) * x -
            (ρ₁ - 1) * x) /
          ρ₁ :=
      by rw [h9]; field_simp; ring
    rw [h10, norm_div, div_le_iff₀ (by linarith)]
    have e1 : ‖(ρ - 1) * x‖ ≤ δ₁ * R' := by rw [norm_mul]; gcongr
    have e2 : ‖(ρ₁ - 1) * x‖ ≤ δ₁ * R' := by rw [norm_mul]; gcongr
    have e3 :=
      norm_sub_le
        ((z - (y + ρ * x)) + (y - X (s + Real.log J)) - (y₁ - X (s + Real.log J)) +
          (ρ - 1) * x)
        ((ρ₁ - 1) * x)
    have e4 :=
      norm_add_le ((z - (y + ρ * x)) + (y - X (s + Real.log J)) - (y₁ - X (s + Real.log J)))
        ((ρ - 1) * x)
    have e5 :=
      norm_sub_le ((z - (y + ρ * x)) + (y - X (s + Real.log J))) (y₁ - X (s + Real.log J))
    have e6 := norm_add_le (z - (y + ρ * x)) (y - X (s + Real.log J))
    have e7 : δ * (1 / 2) ≤ δ * ‖ρ₁‖ := by gcongr
    linarith
  have hall : ∀ x : ℂ, ‖x‖ ≤ R' → ‖pc Z J i i₁ v x - x‖ ≤ δ :=
    by
    intro x hx
    refine
      maxp (G := fun v => pc Z J i i₁ v x - x) (A := A / J) (by positivity) (fun v hv => ?_)
        (fun v hv => ?_) ?_
    · rw [le_div_iff₀ hJr] at hv
      have hv' : ‖J * v‖ ≤ A := by rw [hn]; linarith
      obtain ⟨hvr, he, -⟩ := h4 Z hk.2.2 J hJ.2.2 v hv' i₁ hi₁
      have a1 :=
        iter_an_comp Z (i₁ - i) hvr
          ((uu_an Z J i hvr).add ((ee_an Z J i hvr).mul (analyticAt_const (v := x))))
      exact
        (((a1.sub (uu_an Z J i₁ hvr)).div (ee_an Z J i₁ hvr) he).sub
            analyticAt_const).differentiableAt
    · exact hcirc v (by rw [hn, hv, mul_div_cancel₀ _ hJr.ne']) x hx
    · rw [le_div_iff₀ hJr]; rw [hn] at hv; linarith
  intro x hx
  have hx' : ‖x‖ ≤ |R| := hx.trans (le_abs_self R)
  refine ⟨hall x (by linarith), ?_⟩
  have hd := pc_entire Z J i i₁ v
  have h5 :=
    (MLC.Near.lip (h := fun x => pc Z J i i₁ v x - x) (hd.sub differentiable_id) hall).1 x
      hx'
  have h6 : HasDerivAt (fun x => pc Z J i i₁ v x - x) (deriv (pc Z J i i₁ v) x - 1) x :=
    (hd x).hasDerivAt.sub (hasDerivAt_id' x)
  rwa [h6.deriv] at h5

/--
**Proposition 16.5(c)** of [Jas26b], last sentence: `u_{J+1,i}` has the coordinate `O_ε(1/J)` in
the chart at the
turn `J`, and `e_{J+1,i}/e_{J,i} = 1 + O_ε(1/J)`. -/
theorem prop_16_5_c (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) :
    ∃ k₀ J₀ : ℕ,
      ∃ Cε : ℝ,
        ∀ Z : Sat C Λ,
          k₀ ≤ Z.k →
            ∀ J : ℕ,
              J₀ ≤ J →
                ∀ v : ℂ,
                  ‖J * v‖ ≤ 2 * π - ε →
                    ∀ i < Z.n,
                      ‖(uu Z (J + 1) i v - uu Z J i v) / ee Z J i v‖ ≤ Cε / J ∧
                        ‖ee Z (J + 1) i v / ee Z J i v - 1‖ ≤ Cε / J :=
  by
  obtain ⟨k₀, J₀, hJ₀, h⟩ := prop_16_5_a (C := C) (Λ := Λ) hC hS hε hε' 1 one_pos
  have hgc :
    ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2)
      (closedBall 0 (2 * π - ε) ×ˢ closedBall 0 1) :=
    by
    have h1 :
      ContinuousOn (fun p : ℂ × ℂ => Passage.kap p.1)
        (closedBall 0 (2 * π - ε) ×ˢ closedBall 0 1) :=
      (Passage.kap_diffOn.continuousOn.mono (closedBall_subset_ball (by linarith))).comp
        continuousOn_fst fun p hp => hp.1
    unfold g
    exact ((h1.mul (by fun_prop)).sub continuousOn_fst).div_const _
  obtain ⟨B, hB⟩ :=
    (((isCompact_closedBall (0 : ℂ) (2 * π - ε)).prod
            (isCompact_closedBall (0 : ℂ) 1)).image_of_continuousOn
        hgc).isBounded.exists_norm_le
  refine ⟨k₀, J₀, 2 * (B + 1), fun Z hk J hJ v hv i hi => ?_⟩
  obtain ⟨hvr, he, h1⟩ := h Z hk J hJ v hv i hi
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ₀.trans hJ
  have hb : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖rc Z J i v x - x‖ ≤ (B + 1) / J := fun x hx =>
    by
    have h2 := (h1 x hx).1
    have h3 :=
      hB _
        (mem_image_of_mem _
          (show ((J : ℂ) * v, x) ∈ closedBall (0 : ℂ) (2 * π - ε) ×ˢ closedBall (0 : ℂ) 1
            from ⟨by simpa using hv, by simpa using hx⟩))
    have h4 := norm_add_le (J * (rc Z J i v x - x) - g (J * v) x) (g (J * v) x)
    rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at h4
    simp only at h3
    rw [le_div_iff₀ hJ0]; linarith
  have hstep : ∀ i, (f (Z.ψ (exp v)))^[Z.n] (uu Z J i v) = uu Z (J + 1) i v := fun i => by
    rw [uu, uu, ← Function.iterate_add_apply,
      show Z.n + (J * Z.n + i) = (J + 1) * Z.n + i by ring]
  have h0 := hb 0 (by simp)
  have h2 := hb 1 (by simp)
  have e0 : rc Z J i v 0 - 0 = (uu Z (J + 1) i v - uu Z J i v) / ee Z J i v := by
    rw [rc, mul_zero, add_zero, sub_zero, hstep]
  have e1 : rc Z J i v 1 = (uu Z (J + 1) (nx Z i) v - uu Z J i v) / ee Z J i v := by
    rw [rc, mul_one, show uu Z J i v + ee Z J i v = uu Z J (nx Z i) v by rw [ee]; ring,
      hstep]
  have hB1 : 0 ≤ (B + 1) / J := (norm_nonneg _).trans h0
  have hs : 2 * (B + 1) / J = (B + 1) / J + (B + 1) / J := by ring
  refine ⟨by rw [← e0, hs]; linarith, ?_⟩
  have e2 : ee Z (J + 1) i v / ee Z J i v - 1 = (rc Z J i v 1 - 1) - (rc Z J i v 0 - 0) :=
    by rw [e0, e1, ee]; ring
  rw [e2, hs]
  exact (norm_sub_le _ _).trans (add_le_add h2 h0)

/--
`X(mv) - X(Jv) = -(1/2πi) log((1-e^{mv})/(1-e^{Jv}))`, with the logarithm that is real at `v = 0`:
here
`(1-e^{mv})/(1-e^{Jv}) = (m/J) hq(mv)/hq(Jv)`, and `ell` is the logarithm of `hq` with `ell 0 = 0`.
-/
noncomputable def dX (m J : ℕ) (v : ℂ) : ℂ :=
  -(1 / (2 * π * I)) * ((Real.log ((m : ℝ) / J) : ℝ) + ell (m * v) - ell (J * v))

/-- `dX` is the difference of the values of `X` -/
lemma dX_eq {m J : ℕ} (hm : 0 < m) (hJ : 0 < J) (s : ℂ) :
    dX m J (exp s) = X (s + Real.log m) - X (s + Real.log J) :=
  by
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold dX X
  rw [exp_add, exp_add, ← ofReal_exp, ← ofReal_exp, Real.exp_log h1, Real.exp_log h2,
    Real.log_div h1.ne' h2.ne', ofReal_natCast, ofReal_natCast, mul_comm (exp s),
    mul_comm (exp s)]
  push_cast; ring

/-- **Proposition 16.5(d)** of [Jas26b], formula (16.3), in every phase (the paper has the phase
`0`). -/
theorem prop_16_5_d (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ m : ℕ, θ₁ * J ≤ m → m ≤ θ₂
        * J → ∀ v : ℂ,
      (max m J : ℕ) * ‖v‖ ≤ 2 * π - ε → ∀ i < Z.n, ‖(uu Z m i v - uu Z J i v) / ee Z J i v - dX m
          J v‖ ≤ δ := by
  set A := 2 * π - ε with hA
  have hA0 : 0 < A := by linarith
  have hA2 : A < 2 * π := by linarith
  set r := min 1 (min θ₁ (1 / θ₂)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrθ₁ : r ≤ θ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hrθ₂ : r * θ₂ ≤ 1 := by
    have := (min_le_right 1 (min θ₁ (1 / θ₂))).trans (min_le_right _ _)
    rwa [← hr, le_div_iff₀ hθ₂] at this
  -- the values of `X`
  set K₁ : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (ann A A ×ˢ Icc (Real.log r) 0) with hK₁
  have hK₁c : IsCompact K₁ := ((ann_compact A A).prod isCompact_Icc).image (by fun_prop)
  have hK₁s : K₁ ⊆ cover := by
    rintro _ ⟨⟨σ, t⟩, ⟨h1, h2⟩, rfl⟩
    have h3 : σ.re < Real.log (2 * π) := ann_cover hA0 hA2 h1
    change (σ + (t : ℂ)).re < Real.log (2 * π)
    rw [add_re, ofReal_re]; linarith [h2.2]
  obtain ⟨B', hB'⟩ := (hK₁c.image_of_continuousOn (Passage.X_contOn.mono
      hK₁s)).isBounded.exists_norm_le
  set B := |B'| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  set δ₁ := min (1 / 2) (δ / (2 * (2 + 2 * B))) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁1 : δ₁ ≤ 1 / 2 := min_le_left _ _
  have hδ₁2 : δ₁ * (2 * (2 + 2 * B)) ≤ δ := by
    have := min_le_right (1 / 2) (δ / (2 * (2 + 2 * B)))
    rwa [← hδ₁, le_div_iff₀ (by positivity)] at this
  obtain ⟨k₁, J₁, hJ₁, h1⟩ := on_circle (C := C) (Λ := Λ) hC hS hA0 hA2 hr0 hr1 hδ₁0
  obtain ⟨k₃, J₃, hJ₃, h4⟩ := prop_16_5_a (C := C) (Λ := Λ) hC hS hε hε' 0 one_pos
  refine ⟨max k₁ k₃, max J₁ J₃, hJ₁.trans (le_max_left _ _), fun Z hk J hJ m hm1 hm2 v hv i hi =>
      ?_⟩
  simp only [max_le_iff] at hk hJ
  have hJ1 : 1 ≤ J := hJ₁.trans hJ.1
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hmr : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  have hm0 : 0 < m := by exact_mod_cast hmr
  set N := max m J with hN
  have hNJ : J ≤ N := le_max_right _ _
  have hNm : m ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := hJ1.trans hNJ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNJr : (J : ℝ) ≤ N := by exact_mod_cast hNJ
  have hNmr : (m : ℝ) ≤ N := by exact_mod_cast hNm
  have hrNm : r * N ≤ m := by
    rcases le_total m J with h | h
    · rw [hN, max_eq_right h]; exact (mul_le_mul_of_nonneg_right hrθ₁ hJr.le).trans hm1
    · rw [hN, max_eq_left h]; exact mul_le_of_le_one_left hmr.le hr1
  have hrNJ : r * N ≤ J := by
    rcases le_total m J with h | h
    · rw [hN, max_eq_right h]; exact mul_le_of_le_one_left hJr.le hr1
    · rw [hN, max_eq_left h]
      calc r * m ≤ r * (θ₂ * J) := by gcongr
        _ = r * θ₂ * J := by ring
        _ ≤ 1 * J := by gcongr
        _ = J := one_mul _
  have hn : ∀ (q : ℕ) (v : ℂ), ‖(q : ℂ) * v‖ = q * ‖v‖ := fun q v => by rw [norm_mul,
      Complex.norm_natCast]
  have hcirc : ∀ v : ℂ, ‖N * v‖ = A → ‖(uu Z m i v - uu Z J i v) / ee Z J i v - dX m J v‖ ≤ δ := by
    intro v hv
    obtain ⟨s, hs, hvr, hK, h5⟩ := h1 Z hk.1 N (hJ.1.trans hNJ) v hv
    obtain ⟨-, a2⟩ := h5 i hi m hrNm hNm
    obtain ⟨b1, b2⟩ := h5 i hi J hrNJ hNJ
    have hsr : ‖exp s‖ < rad Λ := by rw [hs]; exact hvr
    have hδi := Cyc.δ_ne (Z := Z.toCyc) (br_lt hsr) (i : ℕ)
    have hXb : ∀ q : ℕ, 0 < q → r * N ≤ q → q ≤ N → ‖X (s + Real.log q)‖ ≤ B := fun q hq h6 h7 => by
      refine (hB' _ (mem_image_of_mem X ?_)).trans (le_abs_self _)
      have h8 : (q : ℝ) ≤ N := by exact_mod_cast h7
      have h9 : (0 : ℝ) < q := by exact_mod_cast hq
      refine ⟨(s + Real.log N, Real.log ((q : ℝ) / N)), ⟨hK, ?_, ?_⟩, add_log_div hq hN1 s⟩
      · exact Real.log_le_log hr0 (by rw [le_div_iff₀ hNr]; exact h6)
      · exact Real.log_nonpos (by positivity) (div_le_one_of_le₀ h8 hNr.le)
    have c1 := hXb m hm0 hrNm hNm
    have c2 := hXb J hJ1 hrNJ hNJ
    set y := vis Z.toCyc m i (br s) with hy
    set y₁ := vis Z.toCyc J i (br s) with hy₁
    set ρ := ee Z J i v / Z.δ (i : ℕ) (br s) with hρ
    have hρn : 1 / 2 ≤ ‖ρ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - ρ)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
    have hρ0 : ρ ≠ 0 := fun h => by rw [h, norm_zero] at hρn; linarith
    have hu : uu Z m i v = Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * y := by
      rw [hy, vis_uu Z hsr, hs, mul_div_cancel₀ _ hδi]; ring
    have hu₁ : uu Z J i v = Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * y₁ := by
      rw [hy₁, vis_uu Z hsr, hs, mul_div_cancel₀ _ hδi]; ring
    have he : ee Z J i v = Z.δ (i : ℕ) (br s) * ρ := by rw [hρ, mul_div_cancel₀ _ hδi]
    have h9 : (uu Z m i v - uu Z J i v) / ee Z J i v - dX m J v = ((y - X (s + Real.log m))
        - (y₁ - X (s + Real.log J))
        - (ρ - 1) * (X (s + Real.log m) - X (s + Real.log J))) / ρ := by
      rw [← hs, dX_eq hm0 hJ1, hs, hu, hu₁, he]; field_simp; ring
    rw [h9, norm_div, div_le_iff₀ (by linarith)]
    have e1 : ‖(ρ - 1) * (X (s + Real.log m) - X (s + Real.log J))‖ ≤ δ₁ * (2 * B) := by
      rw [norm_mul]; gcongr
      exact (norm_sub_le _ _).trans (by linarith)
    have e2 := norm_sub_le ((y - X (s + Real.log m)) - (y₁ - X (s + Real.log J)))
      ((ρ - 1) * (X (s + Real.log m) - X (s + Real.log J)))
    have e3 := norm_sub_le (y - X (s + Real.log m)) (y₁ - X (s + Real.log J))
    have e7 : δ * (1 / 2) ≤ δ * ‖ρ‖ := by gcongr
    linarith
  refine maxp (G := fun v => (uu Z m i v - uu Z J i v) / ee Z J i v - dX m J v) (A := A / N)
      (by positivity)
    (fun v hv => ?_) (fun v hv => ?_) ?_
  · rw [le_div_iff₀ hNr] at hv
    have hv1 : ‖(J : ℂ) * v‖ ≤ A := by rw [hn]; nlinarith [norm_nonneg v]
    have hv2 : ‖(m : ℂ) * v‖ ≤ A := by rw [hn]; nlinarith [norm_nonneg v]
    obtain ⟨hvr, he, -⟩ := h4 Z hk.2 J hJ.2 v hv1 i hi
    have a1 := ((uu_an Z m i hvr).sub (uu_an Z J i hvr)).div (ee_an Z J i hvr) he
    have hell : ∀ q : ℕ, ‖(q : ℂ) * v‖ ≤ A → DifferentiableAt ℂ (fun v => ell (q * v)) v :=
        fun q hq =>
      DifferentiableAt.comp (g := ell) (f := fun v => (q : ℂ) * v) v
        (Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by
          rw [mem_ball_zero_iff]; linarith))) (by fun_prop)
    have a2 : DifferentiableAt ℂ (dX m J) v := (((hell m hv2).const_add _).sub (hell J
        hv1)).const_mul _
    exact a1.differentiableAt.sub a2
  · exact hcirc v (by rw [hn, hv, mul_div_cancel₀ _ hNr.ne'])
  · rw [le_div_iff₀ hNr]; linarith

end

end MLC.Visits
