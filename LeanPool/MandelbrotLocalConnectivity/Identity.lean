/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PropositionA3
public import LeanPool.MandelbrotLocalConnectivity.SatChart
public import LeanPool.MandelbrotLocalConnectivity.SatRoot
public import LeanPool.MandelbrotLocalConnectivity.Vertex

/-!
# The identity lemma and extension at the root of a satellite component

Appendix A.1 to A.3 and A.8 of the satellite paper [Jas26b]; [Jas26d] is the nearly-neutral paper,
which [Jas26b] adapts.

Three files: Lemma A.2 is in `MLC/LemmaA2.lean`, Proposition A.3 in `MLC/PropositionA3.lean`,
Theorem A.1 here.

| paper | here |
|---|---|
| Lemma A.2 (a), (b), (c) | `lemma_A_2` (`ToId`, `PartB`, `PartC`) |
| Proposition A.3 | `proposition_A_3`, `proposition_A_3'` (all holomorphic continuations) |
| Theorem A.1, "The inverse branch" | `Dom.covering`, `Dom.lift`, `exists_branch` |
| Theorem A.1, "An omitted disk", (A.30) | `omitted_disk` |
| Theorem A.1, "Uniformity" | `uniform_inj`, with the explicit radius `kap κ₀` |
| Theorem A.1 | `theorem_A_1`; `theorem_A_1_of` from the statements of Propositions A.3 and A.8 |

All hypotheses of `lemma_A_2`, `proposition_A_3` and `theorem_A_1` are ACCEPTED textbook
statements; there is no NEW hypothesis:
* `Cusp.Uniformization`: cusp charts, and the hyperbolic area of a punctured plane (Gauss-Bonnet);
* `Near.Schottky`: Schottky's theorem;
* `RiemannMapping`: the Riemann mapping theorem;
* for `theorem_A_1` also `FinOrb.CuspUniformization` and `FinOrb.GaussBonnet` (the inputs of
  Proposition A.8) and `SatRoot.LeauFatou` (the
  flower theorem with the critical point theorem, the input of Proposition A.9).

Statements. The cycle is a `Quad.Cycle c p`, so its exact period is `p`; "stationary" is `B.dmult
= 0`, where `dmult` is the derivative of the
multiplier along the continuation of the cycle. In Theorem A.1 the paper says "for every satellite
component `H`". Here `ψ'` is a multiplier chart of
period `pq` on `𝔻` attached at `ψ(ξ)` (`SatRoot.Attached`), where `ξ` is a primitive `q`-th root
of unity, `q ≥ 2`, and `ψ` is holomorphic near `ξ`,
has `ψ'(ξ) ≠ 0` and carries a cycle of period `p` and multiplier `λ` over `λ` near `ξ`. The
existence of these data for a satellite component is
Douady-Hubbard theory together with [Jas26d, Theorem 1.3], and is not proved here.

Differences in the proofs of Proposition A.3. The case of finite `B_*` is settled by an estimate
at the end of the plane integrated over annuli. The case
`B_* = ℤ` uses squares and Fubini. Instead of the argument principle on polygons, `H = (f^p(z) -
z) Q (μ - (f^p)'(z))` is used: it is entire, and the
increments of its primitive along the cycle sum to zero, while after division by `(μ-1)²` they
tend to a number `κ ≠ 0`, uniformly.

Difference in the proof of Theorem A.1. "Uniformity" is quantitative (Harnack's inequality for
`log (M/|g'|)`, `g = 1/ψ̂`) instead of a normal family.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Ident
open Quad (Cycle)

open Bornology
open Cusp (Uniformization)

/-! ## Theorem A.1: uniformity -/
section uniformity

/--
A bounded holomorphic function without zeros: a lower bound at one point gives one on a disk
(Harnack).
-/
lemma lower_of_zero_free {k : ℂ → ℂ} {b a : ℂ} {ρ M δ : ℝ} (hρ : 0 < ρ)
    (hk : DifferentiableOn ℂ k (ball b ρ)) (h0 : ∀ z ∈ ball b ρ, k z ≠ 0)
    (hM : ∀ z ∈ ball b ρ, ‖k z‖ ≤ M) (hδ : 0 < δ) (ha : ‖a - b‖ ≤ 2 / 3 * ρ)
    (hka : δ ≤ ‖k a‖) {z : ℂ} (hz : ‖z - b‖ ≤ ρ / 2) : M * (δ / M) ^ 15 ≤ ‖k z‖ :=
  by
  have hmem : ∀ w : ℂ, ‖w‖ < 1 → b + ρ * w ∈ ball b ρ := fun w hw =>
    by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    nlinarith
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hback : ∀ w : ℂ, b + ρ * ((w - b) / ρ) = w := fun w => by field_simp; ring
  have hnw : ∀ w : ℂ, ‖(w - b) / ρ‖ = ‖w - b‖ / ρ := fun w => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  set u := (z - b) / ρ
  set v := (a - b) / ρ
  have hu : ‖u‖ ≤ 1 / 2 := by rw [hnw, div_le_iff₀ hρ]; linarith
  have hv : ‖v‖ ≤ 2 / 3 := by rw [hnw, div_le_iff₀ hρ]; linarith
  have haM : ‖k a‖ ≤ M := hM a (by rw [mem_ball_iff_norm]; linarith)
  have hM0 : 0 < M := by linarith
  obtain ⟨l, hl, hle⟩ :=
    exists_log (u := fun w => k (b + ρ * w))
      (hk.comp (by fun_prop) fun w hw => hmem w (mem_ball_zero_iff.1 hw)) fun w hw =>
      h0 _ (hmem w (mem_ball_zero_iff.1 hw))
  have hnorm : ∀ w : ℂ, ‖w‖ < 1 → ‖k (b + ρ * w)‖ = Real.exp (l w).re := fun w hw => by
    rw [← hle w (mem_ball_zero_iff.2 hw), Complex.norm_exp]
  have key :
    ∀ ε : ℝ, 0 < ε → Real.log M - (l u).re ≤ (Real.log M - (l v).re) * 15 + ε * 15 :=
    by
    intro ε hε
    set h : ℂ → ℂ := fun w => (Real.log M + ε : ℝ) - l w
    have hd : DifferentiableOn ℂ h (ball 0 1) := (differentiableOn_const _).sub hl
    have hre : ∀ w, (h w).re = Real.log M + ε - (l w).re := fun w => by
      simp only [h]
      rw [Complex.sub_re, Complex.ofReal_re]
    have hp : ∀ w : ℂ, ‖w‖ < 1 → 0 < (h w).re := fun w hw =>
      by
      rw [hre]
      have h1 := hM _ (hmem w hw)
      rw [hnorm w hw] at h1
      have h2 := (Real.le_log_iff_exp_le hM0).2 h1
      linarith
    have a1 := (Pick.harnack hd hp (u := u) (v := 0) (by linarith) (by simp)).1
    have a2 := (Pick.harnack hd hp (u := 0) (v := v) (by simp) (by linarith)).1
    have e1 : ‖Pick.φ 0 u‖ = ‖u‖ := by simp [Pick.φ]
    have e2 : ‖Pick.φ v 0‖ = ‖v‖ := by simp [Pick.φ]
    rw [e1] at a1; rw [e2] at a2
    have b1 : (1 + ‖u‖) / (1 - ‖u‖) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b2 : (1 + ‖v‖) / (1 - ‖v‖) ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
    have c0 := hp 0 (by simp)
    have c1 := hp v (by linarith)
    have a1' : (h u).re ≤ (h 0).re * 3 := a1.trans (by gcongr)
    have a2' : (h 0).re ≤ (h v).re * 5 := a2.trans (by gcongr)
    rw [hre] at a1' a2'
    rw [hre] at a1' a2'
    linarith
  have key' : Real.log M - (l u).re ≤ (Real.log M - (l v).re) * 15 :=
    by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / 15) (by positivity)
    linarith
  have h1 : Real.log δ ≤ (l v).re := by
    rw [Real.log_le_iff_le_exp hδ, ← hnorm v (by linarith), hback]; exact hka
  have h2 : ‖k z‖ = Real.exp (l u).re := by rw [← hnorm u (by linarith), hback]
  rw [h2, ← Real.log_le_iff_le_exp (by positivity), Real.log_mul hM0.ne' (by positivity),
    Real.log_pow, Real.log_div hδ.ne' hM0.ne']
  push_cast
  linarith

/-- the radius `κ₁` as a function of `κ₀` -/
noncomputable def kap (κ₀ : ℝ) : ℝ :=
  min (κ₀ / 8) (32 / κ₀ * ((κ₀ ^ 5 / 256) / (32 / κ₀)) ^ 15 * κ₀ ^ 2 / 1024)

lemma kap_pos {κ₀ : ℝ} (h : 0 < κ₀) : 0 < kap κ₀ := by unfold kap; positivity

/-- a univalence radius for a bounded function without critical points -/
lemma inj_of_lower {g : ℂ → ℂ} {κ₀ : ℝ} (hκ : 0 < κ₀) (hg : DifferentiableOn ℂ g (ball 1 κ₀))
    (hg8 : ∀ z ∈ ball (1 : ℂ) κ₀, ‖g z‖ ≤ 8)
    (hdg0 : ∀ z ∈ ball (1 : ℂ) κ₀, deriv g z ≠ 0) {a : ℂ} (ha1 : ‖a - 1‖ = κ₀ / 2)
        (hga : κ₀ ^ 5 / 256 ≤ ‖deriv g a‖) :
    InjOn g (ball 1 (kap κ₀)) := by
  have hdgd : DifferentiableOn ℂ (deriv g) (ball 1 κ₀) := hg.deriv isOpen_ball
  -- Cauchy
  have hc1 : ∀ z ∈ ball (1 : ℂ) (3 / 4 * κ₀), ‖deriv g z‖ ≤ 32 / κ₀ := fun z hz => by
    have hs : closedBall z (κ₀ / 5) ⊆ ball 1 κ₀ := closedBall_subset_ball' (by
        rw [mem_ball] at hz; linarith)
    have h1 : ∀ r : ℝ, 0 < r → r < κ₀ / 4 → ‖deriv g z‖ ≤ 8 / r := fun r hr hr4 => by
      have hs : closedBall z r ⊆ ball 1 κ₀ := closedBall_subset_ball'
        (by rw [mem_ball] at hz; linarith)
      exact norm_deriv_le_of_forall_mem_sphere_norm_le hr (DifferentiableOn.diffContOnCl (hg.mono
          (by rw [closure_ball _ hr.ne']; exact hs)))
        fun w hw => hg8 w (hs (sphere_subset_closedBall hw))
    have h2 : Tendsto (fun r : ℝ => 8 / r) (𝓝[<] (κ₀ / 4)) (𝓝 (8 / (κ₀ / 4))) :=
      ((continuousAt_const.div (continuousAt_id (x := κ₀ / 4)) (show κ₀ / 4 ≠ 0 by
          positivity)).tendsto).mono_left nhdsWithin_le_nhds
    have h3 : 8 / (κ₀ / 4) = 32 / κ₀ := by field_simp; norm_num
    rw [← h3]
    refine ge_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < κ₀ / 4 by positivity)] with r hr using h1 r
        hr.1 hr.2
  -- the lower bound at `1`
  set δ₁ := 32 / κ₀ * ((κ₀ ^ 5 / 256) / (32 / κ₀)) ^ 15
  have hδ₁ : 0 < δ₁ := by positivity
  have hsub34 : ball (1 : ℂ) (3 / 4 * κ₀) ⊆ ball 1 κ₀ := ball_subset_ball (by linarith)
  have hlow : δ₁ ≤ ‖deriv g 1‖ :=
    lower_of_zero_free (b := 1) (a := a) (ρ := 3 / 4 * κ₀) (by positivity) (hdgd.mono hsub34)
        (fun z hz => hdg0 z (hsub34 hz)) hc1
      (by positivity) (by rw [ha1]; linarith) hga (z := 1) (by rw [sub_self, norm_zero]; positivity)
  -- the second derivative
  have hc2 : ∀ z ∈ ball (1 : ℂ) (κ₀ / 4), ‖deriv (deriv g) z‖ ≤ 128 / κ₀ ^ 2 := fun z hz => by
    have hs : closedBall z (κ₀ / 4) ⊆ ball 1 (3 / 4 * κ₀) := closedBall_subset_ball' (by
        rw [mem_ball] at hz; linarith)
    have := norm_deriv_le_of_forall_mem_sphere_norm_le (f := deriv g) (c := z) (R := κ₀ / 4)
        (by positivity) (DifferentiableOn.diffContOnCl
      (hdgd.mono (by rw [closure_ball _ (by positivity)]; exact hs.trans hsub34)))
          fun w hw => hc1 w (hs (sphere_subset_closedBall hw))
    refine this.trans (le_of_eq ?_)
    field_simp; norm_num
  have hk8 : kap κ₀ ≤ κ₀ / 8 := min_le_left _ _
  have hkδ : kap κ₀ ≤ δ₁ * κ₀ ^ 2 / 1024 := min_le_right _ _
  have hk0 := kap_pos hκ
  have hsub4 : ball (1 : ℂ) (kap κ₀) ⊆ ball 1 (κ₀ / 4) := ball_subset_ball (by linarith)
  have hsub1 : ball (1 : ℂ) (κ₀ / 4) ⊆ ball 1 κ₀ := ball_subset_ball (by linarith)
  have hvar : ∀ z ∈ ball (1 : ℂ) (kap κ₀), ‖deriv g z - deriv g 1‖ ≤ δ₁ / 2 := fun z hz => by
    have h1 := (convex_ball (1 : ℂ) (κ₀ / 4)).norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (fun w hw => hdgd.differentiableAt (isOpen_ball.mem_nhds (hsub1 hw))) hc2 (mem_ball_self (by
          positivity)) (hsub4 hz)
    refine h1.trans ?_
    rw [mem_ball_iff_norm] at hz
    calc 128 / κ₀ ^ 2 * ‖z - 1‖ ≤ 128 / κ₀ ^ 2 * (δ₁ * κ₀ ^ 2 / 1024) := by gcongr; linarith
      _ = δ₁ / 8 := by field_simp; norm_num
      _ ≤ _ := by linarith
  intro x hx y hy hxy
  have hgxy : g x = g y := hxy
  have h1 := (convex_ball (1 : ℂ) (kap κ₀)).norm_image_sub_le_of_norm_hasDerivWithin_le (f :=
      fun z => g z - deriv g 1 * z) (C := δ₁ / 2)
    (f' := fun z => deriv g z - deriv g 1)
    (fun w hw => (((hg.differentiableAt (isOpen_ball.mem_nhds (hsub1 (hsub4
        hw)))).hasDerivAt).fun_sub
      (by simpa using (hasDerivAt_id' w).const_mul (deriv g 1))).hasDerivWithinAt) hvar hx hy
  rw [hgxy] at h1
  have h2 : g y - deriv g 1 * y - (g y - deriv g 1 * x) = -(deriv g 1 * (y - x)) := by ring
  rw [h2, norm_neg, norm_mul] at h1
  by_contra hne'
  have h3 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne'))
  have h4 := le_of_mul_le_mul_right h1 h3
  linarith

lemma lens_bound {ψ : ℂ → ℂ} {κ₀ : ℝ} (hκ : 0 < κ₀) (hκ1 : κ₀ < 1 / 2)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1)) {a : ℂ}
    (hna : ‖a‖ = 1 - κ₀ / 2) (hpos : 0 < ‖ψ a - ψ 0‖) :
    κ₀ ^ 5 / 256 ≤ ‖deriv ψ 0‖ * ‖deriv ψ a‖ / ‖ψ a - ψ 0‖ ^ 2 :=
  by
  have hl : ‖a‖ < 1 := by rw [hna]; linarith
  have hd0 : 0 ≤ ‖deriv ψ 0‖ := norm_nonneg _
  set d := deriv ψ 0
  have b1 := Koebe.growth hψ hi hl
  have b2 := (Koebe.distortion hψ hi hl).2
  rw [hna] at b1 b2
  have b1' : ‖ψ a - ψ 0‖ ≤ ‖d‖ * (4 / κ₀ ^ 2) :=
    by
    refine b1.trans ?_
    rw [show 1 - (1 - κ₀ / 2) = κ₀ / 2 by ring, div_le_iff₀ (by positivity)]
    have : ‖d‖ * (4 / κ₀ ^ 2) * (κ₀ / 2) ^ 2 = ‖d‖ := by field_simp; norm_num
    rw [this]; exact mul_le_of_le_one_right hd0 (by linarith)
  have b2' : ‖d‖ * (κ₀ / 16) ≤ ‖deriv ψ a‖ :=
    by
    refine le_trans ?_ b2
    rw [show 1 - (1 - κ₀ / 2) = κ₀ / 2 by ring,
      le_div_iff₀
        (by
          have : 0 < 1 + (1 - κ₀ / 2) := by linarith
          positivity)]
    have h1 : (1 + (1 - κ₀ / 2)) ^ 3 ≤ 8 := by
      calc
        (1 + (1 - κ₀ / 2)) ^ 3 ≤ 2 ^ 3 := by gcongr <;> linarith
        _ = 8 := by norm_num
    calc
      ‖d‖ * (κ₀ / 16) * (1 + (1 - κ₀ / 2)) ^ 3 ≤ ‖d‖ * (κ₀ / 16) * 8 := by gcongr
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  calc
    κ₀ ^ 5 / 256 * ‖ψ a - ψ 0‖ ^ 2 ≤ κ₀ ^ 5 / 256 * (‖d‖ * (4 / κ₀ ^ 2)) ^ 2 := by gcongr
    _ = ‖d‖ * (‖d‖ * (κ₀ / 16)) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- the omitted disk, by Koebe's quarter theorem -/
lemma omitted_lower {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hi : InjOn ψ (ball 0 1)) {w : ℂ} (h : ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → w ≠ ψ u) :
    ‖deriv ψ 0‖ / 8 ≤ ‖w - ψ 0‖ := by
  by_contra hlt
  push Not at hlt
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h1 :=
    Chart.Koebe.quarter koebe (f := ψ) (a := 0) (R := 1 / 2) (by norm_num) (hψ.mono hsub)
      (hi.mono hsub)
  have h2 : w ∈ ball (ψ 0) (1 / 2 * ‖deriv ψ 0‖ / 4) := by rw [mem_ball_iff_norm]; linarith
  obtain ⟨u, hu, hu2⟩ := h1 h2
  exact h u (mem_ball_zero_iff.1 hu).le hu2.symm

lemma deriv_recip {Ψ : ℂ → ℂ} {d e z : ℂ} (h : DifferentiableAt ℂ Ψ z) (h0 : Ψ z - e ≠ 0) :
    deriv (fun z => d / (Ψ z - e)) z = -(d * deriv Ψ z) / (Ψ z - e) ^ 2 := by
  have h2 : HasDerivAt (fun z => Ψ z - e) (deriv Ψ z) z := h.hasDerivAt.sub_const e
  have h1 := HasDerivAt.fun_div (hasDerivAt_const z d) h2 h0
  rw [h1.deriv, zero_mul, zero_sub]

/--
**"Uniformity"**, with an explicit radius instead of a normal family. `ψ` is univalent on `𝔻`, `Ψ`
extends it to `D(1, κ₀)`
without critical points, and `Ψ` omits `ψ(D(0, 1/2))` there. -/
theorem uniform_inj {ψ Ψ : ℂ → ℂ} {κ₀ : ℝ} (hκ : 0 < κ₀) (hκ1 : κ₀ < 1 / 2)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hΨ : DifferentiableOn ℂ Ψ (ball 1 κ₀)) (heq : EqOn Ψ ψ (ball 0 1 ∩ ball 1 κ₀))
    (hcrit : ∀ z ∈ ball (1 : ℂ) κ₀, deriv Ψ z ≠ 0)
    (hom : ∀ z ∈ ball (1 : ℂ) κ₀, ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → Ψ z ≠ ψ u) :
    InjOn Ψ (ball 1 (kap κ₀)) :=
  by
  have hd : deriv ψ 0 ≠ 0 :=
    Koebe.deriv_ne_zero_of_injOn isOpen_ball hψ hi (mem_ball_self one_pos)
  have hd0 : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 hd
  have hq : ∀ z ∈ ball (1 : ℂ) κ₀, ‖deriv ψ 0‖ / 8 ≤ ‖Ψ z - ψ 0‖ := fun z hz =>
    omitted_lower hψ hi (hom z hz)
  have hne : ∀ z ∈ ball (1 : ℂ) κ₀, Ψ z - ψ 0 ≠ 0 := fun z hz h => by
    have := hq z hz; rw [h, norm_zero] at this; linarith
  have hda : ∀ z ∈ ball (1 : ℂ) κ₀, DifferentiableAt ℂ Ψ z := fun z hz =>
    hΨ.differentiableAt (isOpen_ball.mem_nhds hz)
  have hg : DifferentiableOn ℂ (fun z => deriv ψ 0 / (Ψ z - ψ 0)) (ball 1 κ₀) :=
    (differentiableOn_const _).fun_div (hΨ.sub_const _) hne
  have hg8 : ∀ z ∈ ball (1 : ℂ) κ₀, ‖deriv ψ 0 / (Ψ z - ψ 0)‖ ≤ 8 := fun z hz => by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hne z hz))]; have := hq z hz; linarith
  have hdg0 : ∀ z ∈ ball (1 : ℂ) κ₀, deriv (fun z => deriv ψ 0 / (Ψ z - ψ 0)) z ≠ 0 :=
    fun z hz => by
      rw [deriv_recip (hda z hz) (hne z hz)]
      exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hd (hcrit z hz)))
        (pow_ne_zero 2 (hne z hz))
          -- a point of the lens
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ((1 - κ₀ / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hna : ‖a‖ = 1 - κ₀ / 2 := by
    rw [ha, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have ha1 : ‖a - 1‖ = κ₀ / 2 :=
    by
    have : a - 1 = -((κ₀ / 2 : ℝ) : ℂ) := by rw [ha]; push_cast; ring
    rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have haD : a ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hna]; linarith
  have haR : a ∈ ball (1 : ℂ) κ₀ := by rw [mem_ball_iff_norm, ha1]; linarith
  have hloc : Ψ =ᶠ[𝓝 a] ψ :=
    heq.eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨haD, haR⟩)
  have hv : Ψ a = ψ a := heq ⟨haD, haR⟩
  have hga : κ₀ ^ 5 / 256 ≤ ‖deriv (fun z => deriv ψ 0 / (Ψ z - ψ 0)) a‖ :=
    by
    have hpos : 0 < ‖ψ a - ψ 0‖ := by rw [← hv]; exact norm_pos_iff.2 (hne a haR)
    rw [deriv_recip (hda a haR) (hne a haR), hloc.deriv_eq, hv, norm_div, norm_neg,
      norm_mul, norm_pow]
    exact lens_bound hκ hκ1 hψ hi hna hpos
  have hinj := inj_of_lower hκ hg hg8 hdg0 ha1 hga
  intro x hx y hy hxy
  refine hinj hx hy ?_
  change deriv ψ 0 / (Ψ x - ψ 0) = deriv ψ 0 / (Ψ y - ψ 0)
  rw [hxy]

end uniformity

/-! ## Theorem A.1: the curve of cycles -/
section curve
open Vertex (simple_root exists_branch_near period_of_closure fix_of_period analyticAt_m
  contDiff_m contDiff_J)
open FinOrb (IsCycle)

/-- **The curve of cycles near one point**: `c` is a local coordinate, and where `μ' ≠ 0` the
multiplier is one. `(G(l), w(l))` is
the point of the curve with multiplier `l`; the second statement is uniqueness. -/
lemma local_section {n : ℕ} {c₀ z₀ l₀ : ℂ} (h : IsCycle c₀ n z₀ l₀) (h0 : l₀ ≠ 0) (h1 : l₀ ≠ 1)
    (hd : ∀ (_ : NeZero n) (B : Cycle c₀ n), B.mult = l₀ → B.dmult ≠ 0) :
    ∃ G w : ℂ → ℂ, AnalyticAt ℂ G l₀ ∧ AnalyticAt ℂ w l₀ ∧ G l₀ = c₀ ∧ w l₀ = z₀ ∧ deriv G l₀ ≠ 0 ∧
      (∀ᶠ l in 𝓝 l₀, IsCycle (G l) n (w l) l) ∧ ∀ᶠ y : ℂ × ℂ in 𝓝 (c₀, z₀), ∀ l, IsCycle y.1 n y.2
          l → y = (G l, w l) := by
  have hn := h.pos
  have : NeZero n := ⟨hn.ne'⟩
  have hid : AnalyticAt ℂ (fun c : ℂ => c) c₀ := analyticAt_id
  have hm : Vertex.m n c₀ z₀ = l₀ := h.mult
  obtain ⟨φ, p1, p2, p3⟩ := exists_branch_near hn (ψ := fun c => c) hid h.per (by rw [hm]; exact h1)
  obtain ⟨φ', -, -, -, q4⟩ := simple_root (n := n) (ψ := fun c => c) hid h.fix (by rw [hm]; exact
      h1)
  have cφ : Tendsto (fun c => (c, φ c)) (𝓝 c₀) (𝓝 (c₀, z₀)) := by
    have := (continuousAt_id.prodMk p1.continuousAt).tendsto (x := c₀); simpa [p2] using this
  have hφφ : ∀ᶠ c in 𝓝 c₀, φ' c = φ c := by
    filter_upwards [cφ.eventually q4, p3] with c a1 a2 using a1 (fix_of_period a2)
  -- uniqueness of the point
  have huniq : ∀ᶠ y : ℂ × ℂ in 𝓝 (c₀, z₀), ∀ l, IsCycle y.1 n y.2 l → y.2 = φ y.1 := by
    filter_upwards [q4, (continuous_fst.tendsto (c₀, z₀)).eventually hφφ] with y a1 a2 l hl
    rw [← a2]; exact (a1 hl.fix).symm
  -- the multiplier as a function of the parameter
  set μ : ℂ → ℂ := fun c => Vertex.m n c (φ c)
  have hμ : AnalyticAt ℂ μ c₀ := analyticAt_m hid p1
  have hμ0 : μ c₀ = l₀ := by simp only [μ, p2]; exact hm
  have hdμ : deriv μ c₀ ≠ 0 := by
    obtain ⟨B, hB, hBm, -⟩ := SatRoot.cycle_of_isCycle h
    have hB0 : B.b 0 = z₀ := by rw [hB]; simp
    obtain ⟨γ, hγ, hinj⟩ := B.exists_continuation (by rw [hBm]; exact h1)
    have cγ : Tendsto (fun c => (c, γ c 0)) (𝓝 c₀) (𝓝 (c₀, z₀)) := by
      have := (continuousAt_id.prodMk (hγ.diff 0).continuousAt).tendsto (x := c₀)
      simpa [hγ.base, hB0] using this
    have e : μ =ᶠ[𝓝 c₀] fun c => ∏ i, 2 * γ c i := by
      filter_upwards [hinj, hγ.step, cγ.eventually huniq] with c a1 a2 a3
      let B' : Cycle c n := ⟨γ c, a1, a2⟩
      have b1 := SatRoot.isCycle_of_cycle B' 0
      have b2 : γ c 0 = φ c := a3 _ b1
      simp only [μ]; rw [← b2]; exact b1.mult
    rw [e.deriv_eq, ← B.dmult_eq (by rw [hBm]; exact h0) (by rw [hBm]; exact h1) hγ]
    exact hd _ B hBm
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := SatRoot.exists_inverse hμ hdμ
  rw [hμ0] at g1 g2 g3 g5
  have cG : Tendsto G (𝓝 l₀) (𝓝 c₀) := by have := g1.continuousAt.tendsto; rwa [g2] at this
  refine ⟨G, fun l => φ (G l), g1, AnalyticAt.comp (g := φ) (f := G) (by rw [g2]; exact p1) g1,
      g2, by simp only [g2, p2], ?_, ?_, ?_⟩
  · rw [g3.deriv]; exact inv_ne_zero hdμ
  · filter_upwards [cG.eventually p3, g5] with l a1 a2
    exact ⟨hn, a1, a2⟩
  · filter_upwards [huniq, (continuous_fst.tendsto (c₀, z₀)).eventually g4] with y a1 a2 l hl
    have b1 := a1 l hl
    have b2 : μ y.1 = l := by simp only [μ]; rw [← b1]; exact hl.mult
    rw [← b2, a2, ← b1]

/-- The points of the cycles of exact period `n` with multiplier in `Δ`. -/
def Yn (n : ℕ) (Δ : Set ℂ) : Set (ℂ × ℂ) :=
  {y | IsCycle y.1 n y.2 (Vertex.m n y.1 y.2) ∧ Vertex.m n y.1 y.2 ∈ Δ}

/-- The set over which the multiplier is a covering. -/
structure Dom (n : ℕ) (Δ : Set ℂ) : Prop where
  pos : 0 < n
  isOpen : IsOpen Δ
  lt : ∀ l ∈ Δ, ‖l‖ < 2
  ne0 : ∀ l ∈ Δ, l ≠ 0
  ne1 : ∀ l ∈ Δ, l ≠ 1
  crit : ∀ (c : ℂ) (_ : NeZero n) (B : Cycle c n), B.mult ∈ Δ → B.dmult ≠ 0

lemma mem_Yn {n : ℕ} {Δ : Set ℂ} {c z l : ℂ} (h : IsCycle c n z l) (hl : l ∈ Δ) :
    (c, z) ∈ Yn n Δ := by
  have := h.mult
  refine ⟨?_, ?_⟩ <;> show _ <;> simp only [Vertex.m, this]
  · exact h
  · exact hl

variable {n : ℕ} {Δ : Set ℂ}

/-- the multiplier on the curve -/
noncomputable def muY (n : ℕ) (Δ : Set ℂ) (y : Yn n Δ) : Δ := ⟨Vertex.m n y.val.1 y.val.2,
    y.property.2⟩

lemma continuous_muY : Continuous (muY n Δ) :=
  Continuous.subtype_mk ((contDiff_m n).continuous.comp continuous_subtypeVal) _

lemma Dom.section (D : Dom n Δ) (y : Yn n Δ) :
    ∃ G w : ℂ → ℂ,
      AnalyticAt ℂ G (muY n Δ y) ∧
        AnalyticAt ℂ w (muY n Δ y) ∧
          G (muY n Δ y) = y.val.1 ∧
            w (muY n Δ y) = y.val.2 ∧
              deriv G (muY n Δ y) ≠ 0 ∧
                (∀ᶠ l in 𝓝 (muY n Δ y : ℂ), IsCycle (G l) n (w l) l) ∧
                  ∀ᶠ y' : ℂ × ℂ in 𝓝 (y : ℂ × ℂ),
                    ∀ l, IsCycle y'.1 n y'.2 l → y' = (G l, w l) :=
  local_section y.property.1 (D.ne0 _ y.property.2) (D.ne1 _ y.property.2) fun _ B hB =>
    D.crit _ _ B (by rw [hB]; exact y.property.2)

lemma Dom.isOpenMap (D : Dom n Δ) : IsOpenMap (muY n Δ) := by
  rw [isOpenMap_iff_nhds_le]
  intro y s hs
  rw [mem_map] at hs
  obtain ⟨G, w, g1, g2, g3, g4, -, g5, -⟩ := D.section y
  obtain ⟨T, hT, hTs⟩ := mem_nhds_subtype _ _ _ |>.1 hs
  have h1 : Tendsto (fun l => (G l, w l)) (𝓝 (muY n Δ y : ℂ)) (𝓝 (y : ℂ × ℂ)) := by
    have := (g1.continuousAt.prodMk g2.continuousAt).tendsto
    rwa [g3, g4] at this
  rw [nhds_subtype_eq_comap]
  filter_upwards [(h1.eventually hT).comap _, g5.comap _] with l a1 a2
  have hmem := mem_Yn a2 l.property
  have h2 : muY n Δ ⟨_, hmem⟩ = l := Subtype.ext a2.mult
  rw [← h2]
  exact hTs (show ((⟨_, hmem⟩ : Yn n Δ) : ℂ × ℂ) ∈ T from a1)

lemma Dom.locInj (D : Dom n Δ) (y : Yn n Δ) : ∃ U ∈ 𝓝 y, InjOn (muY n Δ) U := by
  obtain ⟨G, w, -, -, -, -, -, -, g6⟩ := D.section y
  refine ⟨_, (continuous_subtypeVal.tendsto y).eventually g6, fun a ha b hb hab => ?_⟩
  have h1 := ha _ a.property.1
  have h2 := hb _ b.property.1
  have h3 : Vertex.m n a.val.1 a.val.2 = Vertex.m n b.val.1 b.val.2 := congrArg Subtype.val hab
  rw [h3] at h1
  exact Subtype.ext (h1.trans h2.symm)

lemma Dom.localHomeo (D : Dom n Δ) : IsLocalHomeomorph (muY n Δ) :=
  by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro y
  obtain ⟨U, hU, hi⟩ := D.locInj y
  obtain ⟨V, hVU, hV, hyV⟩ := _root_.mem_nhds_iff.1 hU
  exact
    ⟨V, hV.mem_nhds hyV,
      .of_continuous_injective_isOpenMap (continuous_muY.comp continuous_subtypeVal)
        (injOn_iff_injective.1 (hi.mono hVU)) (D.isOpenMap.domRestrict hV)⟩

/-- properness ([Jas26d, Lemma 9.1]) -/
lemma Dom.compact (D : Dom n Δ) (u : ℕ → Yn n Δ) (l : Δ)
    (h : Tendsto (fun k => muY n Δ (u k)) atTop (𝓝 l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, Tendsto (u ∘ φ) atTop (𝓝 y) ∧ muY n Δ y = l :=
  by
  have hn := D.pos
  have : NeZero n := ⟨hn.ne'⟩
  have hK : IsCompact (closedBall (0 : ℂ) 4 ×ˢ closedBall (0 : ℂ) 3) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨y, -, φ, hφ, hl⟩ :=
    hK.tendsto_subseq (x := fun k => (u k : ℂ × ℂ)) fun k =>
      by
      obtain ⟨B, hB, hBm, -⟩ := SatRoot.cycle_of_isCycle (u k).property.1
      obtain ⟨b1, b2⟩ := Quad.cycle_bound B (by rw [hBm]; exact D.lt _ (u k).property.2)
      refine ⟨mem_closedBall_zero_iff.2 b1.le, mem_closedBall_zero_iff.2 ?_⟩
      have := b2 0; rw [hB] at this; simpa using this.le
  have hm : Vertex.m n y.1 y.2 = l :=
    by
    refine tendsto_nhds_unique (((contDiff_m n).continuous.tendsto y).comp hl) ?_
    exact ((continuous_subtypeVal.tendsto l).comp h).comp hφ.tendsto_atTop
  have hfix : (f y.1)^[n] y.2 = y.2 :=
    by
    have h1 : Tendsto (fun k => Vertex.J n (u (φ k) : ℂ × ℂ)) atTop (𝓝 (Vertex.J n y)) :=
      ((contDiff_J n).continuous.tendsto y).comp hl
    have h2 : Tendsto (fun k => (u (φ k) : ℂ × ℂ).2) atTop (𝓝 y.2) :=
      (continuous_snd.tendsto y).comp hl
    exact tendsto_nhds_unique h1 (h2.congr fun k => (u (φ k)).property.1.fix.symm)
  have hper :=
    period_of_closure hn (ψ := fun c => c) (E := Yn n Δ) (fun p hp => hp.1.per) (μ₀ := y.1)
      (z₀ := y.2) (mem_closure_of_tendsto hl (.of_forall fun k => (u (φ k)).property))
      analyticAt_id hfix (by rw [hm]; exact D.ne1 _ l.property)
  have hy : y ∈ Yn n Δ := ⟨⟨hn, hper, rfl⟩, by rw [hm]; exact l.property⟩
  exact ⟨φ, hφ, ⟨y, hy⟩, tendsto_subtype_rng.2 hl, Subtype.ext hm⟩

/-- **The multiplier is a covering.** -/
theorem Dom.covering (D : Dom n Δ) : IsCoveringMap (muY n Δ) := by
  have hclosed : IsClosedMap (muY n Δ) := by
    intro C hC
    refine IsSeqClosed.isClosed fun u y hu hy => ?_
    choose v hv hvu using hu
    obtain ⟨φ, hφ, x, h1, h2⟩ := D.compact v y (hy.congr fun n => (hvu n).symm)
    exact ⟨x, hC.mem_of_tendsto h1 (.of_forall fun n => hv _), h2⟩
  have hfib : ∀ y ∈ (univ : Set Δ), (muY n Δ ⁻¹' {y}).Finite := by
    intro y _
    have h1 : IsCompact (muY n Δ ⁻¹' {y}) := by
      refine IsSeqCompact.isCompact fun u hu => ?_
      obtain ⟨φ, hφ, x, h1, h2⟩ := D.compact u y (tendsto_const_nhds.congr fun n => (hu n).symm)
      exact ⟨x, h2, φ, hφ, h1⟩
    refine h1.finite (IsDiscrete.of_openPartialHomeomorph (muY n Δ) subset_rfl fun e he => ?_)
    obtain ⟨φ, hφ, h⟩ := D.localHomeo e
    exact ⟨φ, hφ, h.symm⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfib
    ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 D.localHomeo).mono (subset_univ _))

/-- **Lifting over a convex open set.** -/
theorem Dom.lift (D : Dom n Δ) {A : Set ℂ} (hA : IsOpen A) (hAc : Convex ℝ A) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h A) (hAD : MapsTo h A Δ) {s₀ c₀ z₀ : ℂ} (hs₀ : s₀ ∈ A)
    (h₀ : IsCycle c₀ n z₀ (h s₀)) :
    ∃ Φ w : ℂ → ℂ,
      DifferentiableOn ℂ Φ A ∧
        DifferentiableOn ℂ w A ∧
          Φ s₀ = c₀ ∧ w s₀ = z₀ ∧ ∀ s ∈ A, IsCycle (Φ s) n (w s) (h s) :=
  by
  classical
  have : ContractibleSpace A := hAc.contractibleSpace ⟨_, hs₀⟩
  have : LocallyPathConnectedSpace A := hA.locallyPathConnectedSpace
  let H : C(A, Δ) :=
    ⟨fun s => ⟨h s, hAD s.property⟩, Continuous.subtype_mk (hh.continuousOn.domRestrict) _⟩
  have hmem := mem_Yn h₀ (hAD hs₀)
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ :=
    D.covering.existsUnique_continuousMap_lifts H ⟨s₀, hs₀⟩ ⟨(c₀, z₀), hmem⟩
      (Subtype.ext h₀.mult)
  let Y : ℂ → ℂ × ℂ := fun s => if hs : s ∈ A then (g ⟨s, hs⟩ : ℂ × ℂ) else 0
  have hY : ∀ s (hs : s ∈ A), Y s = (g ⟨s, hs⟩ : ℂ × ℂ) := fun s hs => dite_eq_left hs
  have hYc : ContinuousOn Y A :=
    by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp g.continuous).congr fun s => ?_
    rw [domRestrict_apply, hY _ s.property]; rfl
  have hcyc : ∀ s ∈ A, IsCycle (Y s).1 n (Y s).2 (h s) := fun s hs =>
    by
    have h1 : muY n Δ (g ⟨s, hs⟩) = ⟨h s, hAD hs⟩ := congrFun hg ⟨s, hs⟩
    have h2 : Vertex.m n (Y s).1 (Y s).2 = h s := by rw [hY s hs]; exact congrArg Subtype.val h1
    have h3 := (g ⟨s, hs⟩).property.1
    rw [← hY s hs, h2] at h3; exact h3
  have hdiff :
    ∀ s ∈ A,
      DifferentiableAt ℂ (fun s => (Y s).1) s ∧ DifferentiableAt ℂ (fun s => (Y s).2) s :=
    fun s hs => by
    have h1 := hcyc s hs
    obtain ⟨G, w, g1, g2, g3, g4, -, -, g6⟩ :=
      local_section h1 (D.ne0 _ (hAD hs)) (D.ne1 _ (hAD hs)) fun _ B hB =>
        D.crit _ _ B (by rw [hB]; exact hAD hs)
    have hsn := hA.mem_nhds hs
    have h2 : ∀ᶠ t in 𝓝 s, Y t = (G (h t), w (h t)) := by
      filter_upwards [(hYc.continuousAt hsn).eventually (show ∀ᶠ y in 𝓝 (Y s), _ from g6),
        hsn] with t a1 a2 using a1 _ (hcyc t a2)
    have h3 := hh.differentiableAt hsn
    exact
      ⟨(g1.differentiableAt.comp s h3).congr_of_eventuallyEq
          (h2.mono fun t ht => by show _ = _; dsimp only [Function.comp]; rw [ht]),
        (g2.differentiableAt.comp s h3).congr_of_eventuallyEq
          (h2.mono fun t ht => by show _ = _; dsimp only [Function.comp]; rw [ht])⟩
  exact
    ⟨fun s => (Y s).1, fun s => (Y s).2, fun s hs => (hdiff s hs).1.differentiableWithinAt,
      fun s hs => (hdiff s hs).2.differentiableWithinAt,
      by
        change (Y s₀).1 = c₀
        rw [hY _ hs₀, hg0],
      by
        change (Y s₀).2 = z₀
        rw [hY _ hs₀, hg0], hcyc⟩

end curve

/-! ## Theorem A.1: the omitted disk -/
section omitted
open Function Vertex FinOrb SatRoot

/-! The next four lemmas are also in `MLC.SatFamily`, which imports this file. -/

/--
a quadratic polynomial with an attracting cycle has no cycle of multiplier a root of unity (Fatou,
from `LeauFatou`)
-/
lemma attr_mult_ne_one (hP : LeauFatou) {c w z l : ℂ} {p n : ℕ} (hw : IsCycle c p w l)
    (hl : ‖l‖ < 1) (hn : 0 < n) (hz : (f c)^[n] z = z) : m n c z ≠ 1 := fun h1 =>
  by
  have hd : HasDerivAt (f c)^[n] 1 z := by rw [← h1]; exact (hasDerivAt_iter n c
      z).differentiableAt.hasDerivAt
  obtain ⟨N, g, hN, -, hg0, -, hO⟩ := exists_expansion hn hz hd
  obtain ⟨v, -, hv⟩ := exists_attr hN hg0
  obtain ⟨e, he, -, hc⟩ := hP.conv hn hN hg0 hO hv
  have a1 := hc.lim hN
  have hp := hw.pos
  obtain ⟨j, a2⟩ :=
    attracts hw.fix
      (by rw [show m p c w = l from hw.mult]; exact hl)
        -- a point of the cycle of `z` is a point of the cycle of `w`
  have hj : j ≤ p * j := Nat.le_mul_of_pos_left _ hp
  have key : (f c)^[p * j] z = (f c)^[e + p * j - j] w :=
    by
    have b1 :=
      ((cont_iter c (p * j)).tendsto z).comp (a1.comp (tendsto_id.const_mul_atTop' hp))
    have b2 :=
      ((cont_iter c (e + p * j - j)).tendsto w).comp
        (a2.comp (tendsto_id.const_mul_atTop' hn))
    refine tendsto_nhds_unique b1 (b2.congr fun k => ?_)
    simp only [Function.comp, id]
    rw [← iterate_add_apply, ← iterate_add_apply]; congr 1
    have : n * (p * k) = p * (n * k) := by ring
    omega
  set d := minimalPeriod (f c) z
  have hdn : d ∣ n := IsPeriodicPt.minimalPeriod_dvd hz
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hcz : IsCycle c d z (m d c z) := ⟨hd0, rfl, rfl⟩
  have c1 := isCycle_shift hcz (p * j)
  have c2 := isCycle_shift hw (e + p * j - j)
  rw [key] at c1
  have e1 : d = p := by rw [← c1.per, c2.per]
  have e2 : m d c z = l := by
    have := c1.mult; rw [e1, c2.mult] at this; rw [e1]
    exact this.symm
  obtain ⟨r, hr⟩ := hdn
  have h3 :=
    HasDerivAt.iterate _
      (show HasDerivAt (f c)^[d] (m d c z) z from
        (hasDerivAt_iter d c z).differentiableAt.hasDerivAt)
      hcz.fix r
  rw [← iterate_mul, ← hr] at h3
  have h4 := h3.unique hd
  have hr0 : r ≠ 0 := by rintro rfl; omega
  have := congrArg norm h4
  rw [norm_pow, e2, norm_one] at this
  exact absurd this (pow_lt_one₀ (norm_nonneg _) hl hr0).ne

section disk
variable {n : ℕ} {ψ : ℂ → ℂ}

/-- the multipliers stay away from `1` on smaller disks -/
lemma away_of_one (hn : 0 < n) (hψ : ContinuousOn ψ (ball 0 1))
    (hm : ∀ μ ∈ ball (0 : ℂ) 1, ∀ z, (f (ψ μ))^[n] z = z → m n (ψ μ) z ≠ 1) {s : ℝ}
    (hs : s < 1) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ μ ∈ closedBall (0 : ℂ) s, ∀ z, (f (ψ μ))^[n] z = z → δ ≤ ‖m n (ψ μ) z - 1‖ :=
  by
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs
  have hK : IsCompact (closedBall (0 : ℂ) s) := isCompact_closedBall _ _
  obtain ⟨B₀, hB₀⟩ := (hK.image_of_continuousOn (hψ.mono hsub)).isBounded.exists_norm_le
  set B := max 3 B₀
  set Q := closedBall (0 : ℂ) s ×ˢ closedBall (0 : ℂ) B
  have hQ : IsCompact Q := hK.prod (isCompact_closedBall _ _)
  have hpair : ContinuousOn (fun q : ℂ × ℂ => (ψ q.1, q.2)) Q :=
    ((hψ.mono hsub).comp continuousOn_fst fun (q : ℂ × ℂ) (hq : q ∈ Q) => hq.1).prodMk
      continuousOn_snd
  have hJ : ContinuousOn (fun q : ℂ × ℂ => (f (ψ q.1))^[n] q.2 - q.2) Q :=
    ((contDiff_J n).continuous.comp_continuousOn hpair).sub continuousOn_snd
  set E : Set (ℂ × ℂ) := Q ∩ {q | (f (ψ q.1))^[n] q.2 - q.2 = 0} with hEdef
  have hE : IsCompact E :=
    hQ.of_isClosed_subset (hJ.preimage_isClosed_of_isClosed hQ.isClosed isClosed_singleton)
      inter_subset_left
  have hmc : ContinuousOn (fun q : ℂ × ℂ => ‖m n (ψ q.1) q.2 - 1‖) E :=
    (((contDiff_m n).continuous.comp_continuousOn hpair).sub continuousOn_const).norm.mono
      inter_subset_left
  have hin : ∀ μ ∈ closedBall (0 : ℂ) s, ∀ z, (f (ψ μ))^[n] z = z → (μ, z) ∈ E :=
    fun μ hμ z hz =>
    by
    have h1 : ‖z‖ ≤ B :=
      periodic_le hn hz (le_max_left _ _)
        ((hB₀ _ (mem_image_of_mem ψ hμ)).trans (le_max_right _ _))
    exact ⟨⟨hμ, mem_closedBall_zero_iff.2 h1⟩, sub_eq_zero.2 hz⟩
  clear_value E
  rcases E.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun μ hμ z hz => absurd (hin μ hμ z hz) (h0 ▸ notMem_empty _)⟩
  · obtain ⟨q, hq, hmin⟩ := hE.exists_isMinOn h0 hmc
    have hq' : q ∈ Q ∩ {q | (f (ψ q.1))^[n] q.2 - q.2 = 0} := hEdef ▸ hq
    have h1 : m n (ψ q.1) q.2 ≠ 1 := hm q.1 (hsub hq'.1.1) q.2 (sub_eq_zero.1 hq'.2)
    refine ⟨‖m n (ψ q.1) q.2 - 1‖, norm_pos_iff.2 (sub_ne_zero.2 h1), fun μ hμ z hz => ?_⟩
    exact isMinOn_iff.1 hmin (μ, z) (hin μ hμ z hz)

/--
**Continuation over the whole disk** of a point of exact period `n`, if no multiplier is `1`
-/
theorem cont_disk₀ (hn : 0 < n) (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hm : ∀ μ ∈ ball (0 : ℂ) 1, ∀ z, (f (ψ μ))^[n] z = z → m n (ψ μ) z ≠ 1) {z₀ : ℂ}
    (hz : minimalPeriod (f (ψ 0)) z₀ = n) : ∃ V, Branch ψ n (ball 0 1) V ∧ V 0 = z₀ :=
  by
  have hstep : ∀ s : ℝ, ∃ V, 0 < s → s < 1 → Branch ψ n (ball 0 s) V ∧ V 0 = z₀ := fun s =>
    by
    by_cases h : 0 < s ∧ s < 1
    · obtain ⟨δ, hδ, H⟩ := away_of_one hn hψ.continuousOn hm h.2
      obtain ⟨V, h1⟩ :=
        continuation hn h.1 h.2 hδ hψ hz
          (H 0 (mem_closedBall_self h.1.le) _ (fix_of_period hz))
          fun r' _ hr' φ hφ _ μ hμ =>
          H μ (ball_subset_closedBall (ball_subset_ball hr' hμ)) _
            (fix_of_period (hφ.per μ hμ))
      exact ⟨V, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose F hF using hstep
  let r : ℂ → ℝ := fun μ => (1 + ‖μ‖) / 2
  have hr : ∀ μ ∈ ball (0 : ℂ) 1, 0 < r μ ∧ r μ < 1 ∧ ‖μ‖ < r μ := fun μ hμ =>
    by
    rw [mem_ball_zero_iff] at hμ
    have := norm_nonneg μ
    refine ⟨?_, ?_, ?_⟩ <;> simp only [r] <;> linarith
  have hag : ∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → EqOn (F s) (F t) (ball 0 s) :=
    fun s t h1 h2 h3 => by
    obtain ⟨a1, a2⟩ := hF s h1 (h2.trans_lt h3)
    obtain ⟨b1, b2⟩ := hF t (h1.trans_le h2) h3
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self h1
    exact
      Root.unique isOpen_ball (convex_ball _ _).isPreconnected
        (hψ.mono (ball_subset_ball (h2.trans h3.le))) a1.root
        (b1.root.mono (ball_subset_ball h2)) h0 (by rw [a2, b2])
        (hm 0 (by simp) _ (a1.root.fix 0 h0))
  have hloc : ∀ μ ∈ ball (0 : ℂ) 1, ∀ ν ∈ ball (0 : ℂ) (r μ), F (r ν) ν = F (r μ) ν :=
    fun μ hμ ν hν => by
    obtain ⟨h1, h2, h3⟩ := hr μ hμ
    have hν' : ν ∈ ball (0 : ℂ) 1 := ball_subset_ball h2.le hν
    obtain ⟨h4, h5, h6⟩ := hr ν hν'
    rcases le_total (r ν) (r μ) with h | h
    · exact hag _ _ h4 h h2 (mem_ball_zero_iff.2 h6)
    · exact (hag _ _ h1 h h5 hν).symm
  refine ⟨fun μ => F (r μ) μ, ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hr μ hμ
    have h4 := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h3 : μ ∈ ball (0 : ℂ) (r μ))
    exact
      (((hF _ h1 h2).1.diff.differentiableAt h4).congr_of_eventuallyEq
          (by filter_upwards [h4] with ν hν using hloc μ hμ ν hν)).differentiableWithinAt
  · obtain ⟨h1, h2, h3⟩ := hr μ hμ
    exact (hF _ h1 h2).1.per μ (mem_ball_zero_iff.2 h3)
  · obtain ⟨h1, h2, -⟩ := hr 0 (by simp)
    exact (hF _ h1 h2).2

theorem cont_disk (hn : 0 < n) (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hm : ∀ μ ∈ ball (0 : ℂ) 1, ∀ z, (f (ψ μ))^[n] z = z → m n (ψ μ) z ≠ 1) {b z₀ : ℂ}
    (hb : ‖b‖ < 1) (hz : minimalPeriod (f (ψ b)) z₀ = n) :
    ∃ V, Branch ψ n (ball 0 1) V ∧ V b = z₀ :=
  by
  have hb' : ‖-b‖ < 1 := by simpa using hb
  have a1 : DifferentiableOn ℂ (ψ ∘ Cusp.mob b) (ball 0 1) :=
    hψ.comp (Cusp.differentiableOn_mob hb) (Cusp.mapsTo_mob hb)
  have a2 :
    ∀ μ ∈ ball (0 : ℂ) 1,
      ∀ z, (f ((ψ ∘ Cusp.mob b) μ))^[n] z = z → m n ((ψ ∘ Cusp.mob b) μ) z ≠ 1 :=
    fun μ hμ z h => hm _ (Cusp.mapsTo_mob hb hμ) z h
  have a3 : minimalPeriod (f ((ψ ∘ Cusp.mob b) 0)) z₀ = n := by
    rw [comp_apply, Cusp.mob_zero]; exact hz
  obtain ⟨V, h1, h2⟩ := cont_disk₀ hn a1 a2 a3
  refine
    ⟨V ∘ Cusp.mob (-b),
      ⟨h1.diff.comp (Cusp.differentiableOn_mob hb') (Cusp.mapsTo_mob hb'), fun μ hμ => ?_⟩,
      ?_⟩
  · have := h1.per _ (Cusp.mapsTo_mob hb' hμ)
    rw [comp_apply, Cusp.mob_neg_mob hb (mem_ball_zero_iff.1 hμ)] at this; exact this
  · rw [comp_apply, show Cusp.mob (-b) b = 0 by simp [Cusp.mob]]; exact h2

end disk

/-- **(A.30), the estimate**: in a component of period `n` with chart `ψ'`, for `|u| ≤ 1/2`, a
cycle of exact period `n` of `f_{ψ'(u)}` that
is not the attracting one (`|λ| > 1/2`) has `|λ| ≥ e^{ε₁/3}`. -/
theorem omitted_disk {ε₁ : ℝ} (hP : LeauFatou)
    (h8 : ∀ (c : ℂ) (p : ℕ), 0 < p → minimalPeriod (f c) 0 = p → ∀ z m : ℂ, IsCycle c p z m → (0 :
        ℂ) ∉ cyc c p z → ε₁ ≤ Real.log ‖m‖)
    {n : ℕ} [NeZero n] {ψ' : ℂ → ℂ} (H : Quad.MultChart n ψ') {u z l : ℂ} (hu : ‖u‖ ≤ 1 / 2)
        (hz : IsCycle (ψ' u) n z l) (hl : 1 / 2 < ‖l‖) :
    Real.exp (ε₁ / 3) ≤ ‖l‖ := by
  have hn : 0 < n := hz.pos
  have hu1 : ‖u‖ < 1 := by linarith
  have hatt : ∀ v ∈ ball (0 : ℂ) 1, ∃ w, IsCycle (ψ' v) n w v := fun v hv => by
    obtain ⟨B, hB⟩ := H.mult v hv
    exact ⟨B.b 0, by have := isCycle_of_cycle B 0; rwa [hB] at this⟩
  obtain ⟨V, hV, hVu⟩ := cont_disk hn H.diff (fun v hv x hx => by
    obtain ⟨w, hw⟩ := hatt v hv
    exact attr_mult_ne_one hP hw (mem_ball_zero_iff.1 hv) hn hx) hu1 hz.per
  set μ : ℂ → ℂ := fun v => m n (ψ' v) (V v)
  have hcyc : ∀ v ∈ ball (0 : ℂ) 1, IsCycle (ψ' v) n (V v) (μ v) := fun v hv => ⟨hn, hV.per v hv,
      rfl⟩
  have hμa : ∀ v ∈ ball (0 : ℂ) 1, AnalyticAt ℂ μ v := fun v hv =>
    analyticAt_m (H.diff.analyticAt (isOpen_ball.mem_nhds hv)) (hV.diff.analyticAt
        (isOpen_ball.mem_nhds hv))
  have hμu : μ u = l := by simp only [μ]; rw [hVu]; exact hz.mult
  have huD : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hu1
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the cycle is never attracting
  have hge : ∀ v ∈ ball (0 : ℂ) 1, 1 ≤ ‖μ v‖ := fun v hv => by
    by_contra hlt
    push Not at hlt
    have h1 : μ =ᶠ[𝓝 v] fun v => v := by
      filter_upwards [(hμa v hv).continuousAt.norm.eventually_lt continuousAt_const hlt,
          isOpen_ball.mem_nhds hv] with x hx hx1
      obtain ⟨w, hw⟩ := hatt x hx1
      exact (attracting_cyc (hcyc x hx1) hw hx (mem_ball_zero_iff.1 hx1)).2
    have h2 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := μ) (g := fun v => v)
        (fun x hx => hμa x hx) (fun x _ => analyticAt_id)
      (convex_ball (0 : ℂ) 1).isPreconnected hv h1 huD
    simp only at h2
    rw [hμu] at h2
    rw [h2] at hl; linarith
  have hμd : DifferentiableOn ℂ μ (ball 0 1) := fun v hv => (hμa v
      hv).differentiableAt.differentiableWithinAt
  have hμ0 : ∀ v ∈ ball (0 : ℂ) 1, μ v ≠ 0 := fun v hv h => by
    have := hge v hv; rw [h, norm_zero] at this; linarith
  obtain ⟨g, hg, hge'⟩ := exists_log hμd hμ0
  have hre : ∀ v ∈ ball (0 : ℂ) 1, (g v).re = Real.log ‖μ v‖ := fun v hv => by
    rw [← hge' v hv, Complex.norm_exp, Real.log_exp]
  -- the center
  have hc : ε₁ ≤ (g 0).re := by
    rw [hre 0 h00]
    obtain ⟨w, hw⟩ := hatt 0 h00
    have h1 : (0 : ℂ) ∈ cyc (ψ' 0) n w := hw.mult_eq_zero.1 rfl
    have h2 : minimalPeriod (f (ψ' 0)) 0 = n := by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h1
      have := (isCycle_shift hw j).per
      rwa [show (f (ψ' 0))^[j] w = 0 from hj] at this
    refine h8 _ n hn h2 _ _ (hcyc 0 h00) fun h3 => ?_
    exact hμ0 0 h00 ((hcyc 0 h00).mult_eq_zero.2 h3)
  -- Harnack
  have key : ∀ ε : ℝ, 0 < ε → ε₁ / 3 ≤ Real.log ‖l‖ + ε := fun ε hε => by
    set h : ℂ → ℂ := fun v => g v + (ε : ℝ)
    have hd : DifferentiableOn ℂ h (ball 0 1) := hg.add_const _
    have hr : ∀ v, (h v).re = (g v).re + ε := fun v => by simp only [h]; rw [Complex.add_re,
        Complex.ofReal_re]
    have hp : ∀ v : ℂ, ‖v‖ < 1 → 0 < (h v).re := fun v hv => by
      have hv' := mem_ball_zero_iff.2 hv
      rw [hr, hre v hv']
      have := Real.log_nonneg (hge v hv'); linarith
    have a1 := (Pick.harnack hd hp (u := 0) (v := u) (by simp) hu1).1
    have e1 : ‖Pick.φ u 0‖ = ‖u‖ := by simp [Pick.φ]
    rw [e1] at a1
    have b1 : (1 + ‖u‖) / (1 - ‖u‖) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have c0 := hp u hu1
    have a2 : (h 0).re ≤ (h u).re * 3 := a1.trans (by gcongr)
    rw [hr, hr, hre u huD, hμu] at a2
    linarith
  have h1 : ε₁ / 3 ≤ Real.log ‖l‖ := le_of_forall_pos_le_add key
  exact (Real.le_log_iff_exp_le (by linarith)).1 h1

end omitted

/-! ## Theorem A.1: the inverse branch on `D(1, κ₀)` -/
section extension
open FinOrb (IsCycle)
open SatRoot (A9)

/-- the left half plane `Re s < log κ` -/
def Lh (κ : ℝ) : Set ℂ := {s | s.re < Real.log κ}

lemma isOpen_Lh (κ : ℝ) : IsOpen (Lh κ) := isOpen_lt Complex.continuous_re continuous_const
lemma convex_Lh (κ : ℝ) : Convex ℝ (Lh κ) := convex_halfSpace_re_lt _

lemma mem_Lh {κ : ℝ} (hκ : 0 < κ) {s : ℂ} : s ∈ Lh κ ↔ ‖Complex.exp s‖ < κ := by
  rw [Complex.norm_exp]; exact Real.lt_log_iff_exp_lt hκ

lemma exp_mem {κ : ℝ} (hκ : 0 < κ) {s : ℂ} (hs : s ∈ Lh κ) :
    1 + Complex.exp s ∈ ball (1 : ℂ) κ ∧ 1 + Complex.exp s ≠ 1 :=
  ⟨by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact (mem_Lh hκ).1 hs, fun h =>
    Complex.exp_ne_zero s (by linear_combination h)⟩

/-- a function on the half plane with period `2πi` descends to the punctured disk -/
lemma descend {κ : ℝ} (hκ : 0 < κ) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (Lh κ))
    (hper : ∀ s ∈ Lh κ, Φ (s + 2 * π * I) = Φ s) :
    ∃ Ψ : ℂ → ℂ,
      DifferentiableOn ℂ Ψ (ball 1 κ \ { 1 }) ∧ ∀ s ∈ Lh κ, Ψ (1 + Complex.exp s) = Φ s :=
  by
  have hint : ∀ (k : ℕ), ∀ s ∈ Lh κ, Φ (s + k * (2 * π * I)) = Φ s := fun k => by
    induction k with
    | zero => intro s _; simp
    | succ k ih =>
      intro s hs
      have h1 : s + k * (2 * π * I) ∈ Lh κ := by
        rw [mem_Lh hκ, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one];
        exact (mem_Lh hκ).1 hs
      have := hper _ h1
      rw [ih s hs] at this
      rw [← this]; congr 1; push_cast; ring
  have hexp : ∀ a ∈ Lh κ, ∀ b ∈ Lh κ, Complex.exp a = Complex.exp b → Φ a = Φ b :=
    fun a ha b hb hab =>
    by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [hn]; exact_mod_cast hint k b hb
    · have : b = a + k * (2 * π * I) := by rw [hn]; push_cast; ring
      rw [this]; exact (hint k a ha).symm
  have hlogm : ∀ l ∈ ball (1 : ℂ) κ, ∀ s, Complex.exp s = l - 1 → s ∈ Lh κ :=
    fun l hl s hs => by rw [mem_Lh hκ, hs]; exact mem_ball_iff_norm.1 hl
  have hval : ∀ s ∈ Lh κ, Φ (Complex.log (1 + Complex.exp s - 1)) = Φ s := fun s hs =>
    by
    have h1 := exp_mem hκ hs
    have h2 : Complex.exp (Complex.log (1 + Complex.exp s - 1)) = 1 + Complex.exp s - 1 :=
      Complex.exp_log (sub_ne_zero.2 h1.2)
    exact hexp _ (hlogm _ h1.1 _ h2) _ hs (by rw [h2]; ring)
  refine ⟨fun l => Φ (Complex.log (l - 1)), fun l hl => ?_, hval⟩
  have hl1 : l - 1 ≠ 0 :=
    sub_ne_zero.2
      hl.2
        -- a branch of the logarithm near `l`
  obtain ⟨L, hL, hLe⟩ :
    ∃ L : ℂ → ℂ, DifferentiableAt ℂ L l ∧ ∀ᶠ x in 𝓝 l, Complex.exp (L x) = x - 1 :=
    by
    have hnn : ∀ᶠ x : ℂ in 𝓝 l, (x - 1) / (l - 1) ≠ 0 :=
      by
      have hc : ContinuousAt (fun x : ℂ => (x - 1) / (l - 1)) l := by fun_prop
      exact hc.eventually_ne (by rw [div_self hl1]; exact one_ne_zero)
    refine ⟨fun x => Complex.log ((x - 1) / (l - 1)) + Complex.log (l - 1), ?_, ?_⟩
    · refine DifferentiableAt.add_const _ (DifferentiableAt.clog (by fun_prop) ?_)
      rw [div_self hl1]; exact Complex.one_mem_slitPlane
    · filter_upwards [hnn] with x hx
      rw [Complex.exp_add, Complex.exp_log hx, Complex.exp_log hl1, div_mul_cancel₀ _ hl1]
  have hLl : L l ∈ Lh κ := hlogm l hl.1 _ hLe.self_of_nhds
  have hev : (fun l => Φ (Complex.log (l - 1))) =ᶠ[𝓝 l] Φ ∘ L :=
    by
    filter_upwards [hLe, (isOpen_ball.mem_nhds hl.1), isOpen_ne.mem_nhds hl.2] with x a1 a2
      a3
    have h1 := hlogm x a2 _ a1
    have h2 := hval _ h1
    rw [a1] at h2
    rw [show (1 : ℂ) + (x - 1) - 1 = x - 1 by ring] at h2
    exact h2
  exact
    (((hΦ.differentiableAt ((isOpen_Lh κ).mem_nhds hLl)).comp l hL).congr_of_eventuallyEq
        hev).differentiableWithinAt

lemma ev_ne {g h : ℂ → ℂ} {s : ℂ} (hg : ContinuousAt g s) (hh : ContinuousAt h s)
    (hne : g s ≠ h s) : ∀ᶠ t in 𝓝 s, g t ≠ h t := by
  filter_upwards [(hg.sub hh).eventually_ne (sub_ne_zero.2 hne)] with t ht using
    sub_ne_zero.1 ht

/-- a lift agrees near `-∞` with the continuation of [Jas26b, Prop. A.9] -/
lemma lift_eq {n : ℕ} {Δ : Set ℂ} (D : Dom n Δ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρD : ∀ s ∈ Lh ρ, 1 + Complex.exp s ∈ Δ) {Φ w F : ℂ → ℂ} {Z : ℂ → Set ℂ}
    (hΦ : ContinuousOn Φ (Lh ρ)) (hw : ContinuousOn w (Lh ρ))
    (hcyc : ∀ s ∈ Lh ρ, IsCycle (Φ s) n (w s) (1 + Complex.exp s))
    (hF : ContinuousOn F (ball 1 ρ))
    (hZ : ∀ l ∈ ball (1 : ℂ) ρ, l ≠ 1 → ∀ z ∈ Z (F l), IsCycle (F l) n z l)
    (hhol :
      ∀ l ∈ ball (1 : ℂ) ρ,
        l ≠ 1 →
          ∃ (ι : Type) (_ : Finite ι) (z : ι → ℂ → ℂ),
            (∀ i, ContinuousAt (z i) (F l)) ∧
              ∀ᶠ c in 𝓝 (F l), Z c = range fun i => z i c)
    {s₀ : ℂ} (hs₀ : s₀ ∈ Lh ρ) (h1 : Φ s₀ = F (1 + Complex.exp s₀))
    (h2 : w s₀ ∈ Z (F (1 + Complex.exp s₀))) :
    ∀ s ∈ Lh ρ, Φ s = F (1 + Complex.exp s) :=
  by
  set E : Set ℂ :=
    {s | Φ s = F (1 + Complex.exp s) ∧ w s ∈ Z (F (1 + Complex.exp s))} with hE
  have hhc : ∀ s ∈ Lh ρ, ContinuousAt (fun t => F (1 + Complex.exp t)) s :=
    fun s hs =>
    ContinuousAt.comp (g := F) (f := fun t => 1 + Complex.exp t)
      (hF.continuousAt (isOpen_ball.mem_nhds (exp_mem hρ hs).1)) (by fun_prop)
  have hopen : ∀ s ∈ Lh ρ, s ∈ E → ∀ᶠ t in 𝓝 s, t ∈ E := fun s hs hsE =>
    by
    have hsn := (isOpen_Lh ρ).mem_nhds hs
    obtain ⟨m1, m2⟩ := exp_mem hρ hs
    obtain ⟨ι, hι, z, z1, z2⟩ := hhol _ m1 m2
    have h3 := hsE.2
    rw [z2.self_of_nhds] at h3
    obtain ⟨i, hi⟩ := h3
    obtain ⟨G, w', -, -, -, -, -, -, g6⟩ :=
      local_section (hcyc s hs) (D.ne0 _ (hρD s hs)) (D.ne1 _ (hρD s hs))
        fun _ B hB => D.crit _ _ B (by rw [hB]; exact hρD s hs)
    have t1 : Tendsto (fun t => (Φ t, w t)) (𝓝 s) (𝓝 (Φ s, w s)) :=
      ((hΦ.continuousAt hsn).prodMk (hw.continuousAt hsn)).tendsto
    have t2 :
      Tendsto (fun t => (F (1 + Complex.exp t), z i (F (1 + Complex.exp t))))
        (𝓝 s) (𝓝 (Φ s, w s)) :=
      by
      have :=
        ((hhc s hs).prodMk
            (ContinuousAt.comp (g := z i) (f := fun t => F (1 + Complex.exp t))
              (z1 i) (hhc s hs))).tendsto
      simp only [Function.comp] at this
      rw [hsE.1, ← hi]; exact this
    filter_upwards [t1.eventually g6, t2.eventually g6,
      (hhc s hs).eventually z2, hsn] with t a1 a2 a3 a4
    obtain ⟨m1, m2⟩ := exp_mem hρ a4
    have hmem : z i (F (1 + Complex.exp t)) ∈ Z (F (1 + Complex.exp t)) := by
      rw [a3]; exact ⟨i, rfl⟩
    have b1 := a1 _ (hcyc t a4)
    have b2 := a2 _ (hZ _ m1 m2 _ hmem)
    have b3 := b1.trans b2.symm
    have b4 : Φ t = F (1 + Complex.exp t) := congrArg Prod.fst b3
    have b5 : w t = z i (F (1 + Complex.exp t)) := congrArg Prod.snd b3
    exact ⟨b4, by rw [b5]; exact hmem⟩
  have hclosed : ∀ s ∈ Lh ρ, (∃ᶠ t in 𝓝 s, t ∈ E) → s ∈ E := fun s hs hsE =>
    by
    have hsn := (isOpen_Lh ρ).mem_nhds hs
    obtain ⟨m1, m2⟩ := exp_mem hρ hs
    obtain ⟨ι, hι, z, z1, z2⟩ := hhol _ m1 m2
    have h3 : Φ s = F (1 + Complex.exp s) :=
      by
      by_contra hne
      have h4 : ∀ᶠ t in 𝓝 s, Φ t ≠ F (1 + Complex.exp t) :=
        ev_ne (hΦ.continuousAt hsn) (hhc s hs) hne
      obtain ⟨t, a1, a2⟩ := (hsE.and_eventually h4).exists
      exact a2 a1.1
    refine ⟨h3, ?_⟩
    by_contra hne
    rw [z2.self_of_nhds] at hne
    have h5 : ∀ i, ∀ᶠ t in 𝓝 s, w t ≠ z i (F (1 + Complex.exp t)) := fun i =>
      ev_ne (hw.continuousAt hsn)
        (ContinuousAt.comp (g := z i) (f := fun t => F (1 + Complex.exp t))
          (z1 i) (hhc s hs))
        fun h => hne ⟨i, h.symm⟩
    obtain ⟨t, a1, a2, a3⟩ :=
      (hsE.and_eventually
          ((eventually_all.2 h5).and ((hhc s hs).eventually z2))).exists
    have := a1.2
    rw [a3] at this
    obtain ⟨i, hi⟩ := this
    exact a2 i hi.symm
  have hpre : IsPreconnected (Lh ρ) := (convex_Lh ρ).isPreconnected
  have :=
    hpre.subset_of_closure_inter_subset (u := interior E) isOpen_interior
      ⟨s₀, hs₀, mem_interior_iff_mem_nhds.2 (hopen s₀ hs₀ ⟨h1, h2⟩)⟩
      (by
        rintro s ⟨a1, a2⟩
        refine mem_interior_iff_mem_nhds.2 (hopen s a2 (hclosed s a2 ?_))
        exact
          (mem_closure_iff_frequently.1 a1).mono fun t ht => interior_subset ht)
  exact fun s hs => (interior_subset (this hs)).1

/-- **The inverse branch on `D(1, κ₀)`** ([Jas26b, proof of Theorem A.1]). -/
theorem exists_branch {Ψ₀ : ℂ → ℂ} {p q : ℕ} [NeZero (p * q)] {ξ : ℂ} {ψ' : ℂ → ℂ}
    {Z : ℂ → Set ℂ} {M F : ℂ → ℂ} {r : ℝ}
    (A : A9 Ψ₀ p q ξ ψ' Z M F r) {κ₀ : ℝ} (hκ : 0 < κ₀) (D : Dom (p * q) (ball 1 κ₀ \ {1})) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (ball 1 κ₀) ∧ EqOn Ψ F (ball 0 1 ∩ ball 1 κ₀) ∧ Ψ 1 =
        Ψ₀ ξ ∧ (∀ l ∈ ball (1 : ℂ) κ₀, deriv Ψ l ≠ 0) ∧
      ∀ l ∈ ball (1 : ℂ) κ₀, l ≠ 1 → ∃ z, IsCycle (Ψ l) (p * q) z l := by
  have hr := A.pos
  have hFr : DifferentiableOn ℂ F (ball 1 r) := A.diff.mono subset_union_right
  -- a small disk
  obtain ⟨ρ, hρ, hρr, hρκ, hρF⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ρ ≤ κ₀ ∧ ∀ l ∈ ball (1 : ℂ) ρ,
      F l ∈ ball (Ψ₀ ξ) r := by
    have h1 := (hFr.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self
        hr))).eventually (by rw [A.root]; exact ball_mem_nhds _ hr)
    obtain ⟨ρ, h2, h3⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨min ρ (min r κ₀), by positivity, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _),
      fun l hl => h3 l (ball_subset_ball (min_le_left _ _) hl)⟩
  have hρsub : ball (1 : ℂ) ρ ⊆ ball 1 r := ball_subset_ball hρr
  have hFne : ∀ l ∈ ball (1 : ℂ) ρ, l ≠ 1 → F l ≠ Ψ₀ ξ := fun l hl hl1 h =>
    hl1 (A.inj (hρsub hl) (mem_ball_self hr) (by rw [h, A.root]))
  have hZ : ∀ l ∈ ball (1 : ℂ) ρ, l ≠ 1 → ∀ z ∈ Z (F l), IsCycle (F l) (p * q) z l :=
      fun l hl hl1 z hz => by
    obtain ⟨B, hB, hBm⟩ := A.cycle _ (hρF l hl) (hFne l hl hl1)
    rw [← hB] at hz
    obtain ⟨i, rfl⟩ := hz
    have := SatRoot.isCycle_of_cycle B i
    rwa [hBm, A.M_ext l (hρsub hl)] at this
  have hLsub : Lh ρ ⊆ Lh κ₀ := fun s hs => (mem_Lh hκ).2 (((mem_Lh hρ).1 hs).trans_le hρκ)
  -- the starting point
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, s₀ ∈ Lh ρ := ⟨((Real.log ρ - 1 : ℝ) : ℂ), by
    change (((Real.log ρ - 1 : ℝ) : ℂ)).re < Real.log ρ; rw [Complex.ofReal_re]; linarith⟩
  obtain ⟨m1, m2⟩ := exp_mem hρ hs₀
  obtain ⟨z₀, hz₀⟩ : (Z (F (1 + Complex.exp s₀))).Nonempty := by
    obtain ⟨B, hB, -⟩ := A.cycle _ (hρF _ m1) (hFne _ m1 m2); rw [← hB]; exact range_nonempty _
  obtain ⟨Φ, w, hΦ, hw, hΦ0, hw0, hcyc⟩ := D.lift (isOpen_Lh κ₀) (convex_Lh κ₀) (h :=
      fun s => 1 + Complex.exp s) (by fun_prop)
    (fun s hs => exp_mem hκ hs) (hLsub hs₀) (hZ _ m1 m2 z₀ hz₀)
  have hΦF := lift_eq D hρ (fun s hs => exp_mem hκ (hLsub hs)) (Z := Z) (hΦ.continuousOn.mono
      hLsub) (hw.continuousOn.mono hLsub)
    (fun s hs => hcyc s (hLsub hs)) (hFr.continuousOn.mono hρsub) hZ (fun l hl hl1 => by
      obtain ⟨z, h1, h2⟩ := A.hol _ (hρF l hl) (hFne l hl hl1)
      exact ⟨ZMod (p * q), inferInstance, z, fun i => (h1 i).continuousAt, h2⟩)
          hs₀ hΦ0 (by rw [hw0]; exact hz₀)
  -- the period
  have hshift : ∀ (κ : ℝ), 0 < κ → ∀ s ∈ Lh κ, s + 2 * π * I ∈ Lh κ := fun κ hκ' s hs => by
    rw [mem_Lh hκ', Complex.exp_periodic]; exact (mem_Lh hκ').1 hs
  have hper : ∀ s ∈ Lh κ₀, Φ (s + 2 * π * I) = Φ s := by
    have a1 : AnalyticOnNhd ℂ (fun s => Φ (s + 2 * π * I)) (Lh κ₀) :=
      DifferentiableOn.analyticOnNhd (hΦ.comp (by fun_prop) fun s hs => hshift κ₀ hκ s hs)
          (isOpen_Lh κ₀)
    refine a1.eqOn_of_preconnected_of_eventuallyEq (hΦ.analyticOnNhd (isOpen_Lh κ₀))
        (convex_Lh κ₀).isPreconnected (hLsub hs₀) ?_
    filter_upwards [(isOpen_Lh ρ).mem_nhds hs₀] with s hs
    rw [hΦF _ (hshift ρ hρ s hs), hΦF s hs, Complex.exp_periodic]
  obtain ⟨Ψ₁, hΨ₁, hΨ₁Φ⟩ := descend hκ hΦ hper
  have hsurj : ∀ (κ : ℝ), 0 < κ → ∀ l ∈ ball (1 : ℂ) κ, l ≠ 1 → ∃ s ∈ Lh κ, 1 + Complex.exp s
      = l := fun κ hκ' l hl hl1 => by
    refine ⟨Complex.log (l - 1), ?_, ?_⟩
    · rw [mem_Lh hκ', Complex.exp_log (sub_ne_zero.2 hl1)]; exact mem_ball_iff_norm.1 hl
    · rw [Complex.exp_log (sub_ne_zero.2 hl1)]; ring
  have hΨ₁F : ∀ l ∈ ball (1 : ℂ) ρ, l ≠ 1 → Ψ₁ l = F l := fun l hl hl1 => by
    obtain ⟨s, hs, rfl⟩ := hsurj ρ hρ l hl hl1
    rw [hΨ₁Φ s (hLsub hs), hΦF s hs]
  -- the extension to `1`
  set Ψ : ℂ → ℂ := Function.update Ψ₁ 1 (F 1)
  have hΨne : ∀ l, l ≠ 1 → Ψ l = Ψ₁ l := fun l hl => Function.update_of_ne hl _ _
  have hΨ1 : Ψ 1 = F 1 := Function.update_self _ _ _
  have hΨF : EqOn Ψ F (ball 1 ρ) := fun l hl => by
    by_cases h : l = 1
    · rw [h, hΨ1]
    · rw [hΨne l h, hΨ₁F l hl h]
  have hpo : IsOpen (ball (1 : ℂ) κ₀ \ {1}) := isOpen_ball.sdiff isClosed_singleton
  have hΨev : ∀ l ∈ ball (1 : ℂ) κ₀, l ≠ 1 → Ψ =ᶠ[𝓝 l] Ψ₁ := fun l _ hl1 => by
    filter_upwards [isOpen_ne.mem_nhds hl1] with x hx using hΨne x hx
  have hΨd : DifferentiableOn ℂ Ψ (ball 1 κ₀) := fun l hl => by
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h : l = 1
    · subst h
      exact (hFr.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).congr_of_eventuallyEq
        (hΨF.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)))
    · exact (hΨ₁.differentiableAt (hpo.mem_nhds ⟨hl, h⟩)).congr_of_eventuallyEq (hΨev l hl h)
  refine ⟨Ψ, hΨd, ?_, by rw [hΨ1, A.root], fun l hl => ?_, fun l hl hl1 => ?_⟩
  · -- the lens
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / 2) (ρ / 2) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; positivity
    have ht1 : t ≤ 1 / 2 := by rw [ht]; exact min_le_left _ _
    have ht2 : t ≤ ρ / 2 := by rw [ht]; exact min_le_right _ _
    have b1 : ((1 - t : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have b2 : ((1 - t : ℝ) : ℂ) ∈ ball (1 : ℂ) ρ := by
      rw [mem_ball_iff_norm, show ((1 - t : ℝ) : ℂ) - 1 = -(t : ℂ) by push_cast; ring,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      linarith
    have a1 : AnalyticOnNhd ℂ Ψ (ball 0 1 ∩ ball 1 κ₀) := (hΨd.mono
        inter_subset_right).analyticOnNhd (isOpen_ball.inter isOpen_ball)
    have a2 : AnalyticOnNhd ℂ F (ball 0 1 ∩ ball 1 κ₀) :=
      (A.diff.mono (inter_subset_left.trans subset_union_left)).analyticOnNhd
          (isOpen_ball.inter isOpen_ball)
    exact a1.eqOn_of_preconnected_of_eventuallyEq a2 ((convex_ball _ _).inter (convex_ball _
        _)).isPreconnected
      ⟨b1, ball_subset_ball hρκ b2⟩ (hΨF.eventuallyEq_of_mem (isOpen_ball.mem_nhds b2))
  · by_cases h : l = 1
    · subst h
      rw [(hΨF.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ))).deriv_eq]
      exact Koebe.deriv_ne_zero_of_injOn isOpen_ball hFr A.inj (mem_ball_self hr)
    · obtain ⟨s, hs, rfl⟩ := hsurj κ₀ hκ l hl h
      have hsn := (isOpen_Lh κ₀).mem_nhds hs
      obtain ⟨G, w', g1, -, -, -, g5, -, g6⟩ := local_section (hcyc s hs) (D.ne0 _ ⟨hl, h⟩)
          (D.ne1 _ ⟨hl, h⟩)
        fun _ B hB => D.crit _ _ B (by rw [hB]; exact ⟨hl, h⟩)
      have t1 : Tendsto (fun t => (Φ t, w t)) (𝓝 s) (𝓝 (Φ s, w s)) :=
        ((hΦ.continuousOn.continuousAt hsn).prodMk (hw.continuousOn.continuousAt hsn)).tendsto
      have e : (fun t => Ψ (1 + Complex.exp t)) =ᶠ[𝓝 s] fun t => G (1 + Complex.exp t) := by
        filter_upwards [t1.eventually g6, hsn] with t a1 a2
        rw [hΨne _ (exp_mem hκ a2).2, hΨ₁Φ t a2]
        exact congrArg Prod.fst (a1 _ (hcyc t a2))
      have he : HasDerivAt (fun t => 1 + Complex.exp t) (Complex.exp s) s :=
          (Complex.hasDerivAt_exp s).const_add 1
      have d1 : HasDerivAt (fun t => Ψ (1 + Complex.exp t)) (deriv Ψ (1 + Complex.exp s)
          * Complex.exp s) s :=
        HasDerivAt.comp s (h₂ := Ψ) (h := fun t => 1 + Complex.exp t) (hΨd.differentiableAt
            (isOpen_ball.mem_nhds hl)).hasDerivAt he
      have d2 : HasDerivAt (fun t => G (1 + Complex.exp t)) (deriv G (1 + Complex.exp s)
          * Complex.exp s) s :=
        HasDerivAt.comp s (h₂ := G) (h := fun t => 1 + Complex.exp t)
            g1.differentiableAt.hasDerivAt he
      have := (d1.congr_of_eventuallyEq e.symm).unique d2
      rw [mul_right_cancel₀ (Complex.exp_ne_zero s) this]
      exact g5
  · obtain ⟨s, hs, rfl⟩ := hsurj κ₀ hκ l hl hl1
    exact ⟨w s, by rw [hΨne _ hl1, hΨ₁Φ s hs]; exact hcyc s hs⟩

end extension

/-! ## Theorem A.1 -/
section theoremA1
open FinOrb (IsCycle cyc)
open SatRoot (LeauFatou Attached)

/--
**[Jas26b, Theorem A.1]** from the statements of Propositions A.3 and A.8 (Proposition A.9 is
`SatRoot.prop_A_9_core`, which needs only
the accepted input `LeauFatou`). -/
theorem theorem_A_1_of (hP : LeauFatou)
    (h3 :
      ∃ η₀ : ℝ,
        0 < η₀ ∧
          η₀ < 1 ∧
            ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p),
              0 < ‖B.mult - 1‖ → ‖B.mult - 1‖ < η₀ → B.dmult ≠ 0)
    (h8 :
      ∃ ε₁ : ℝ,
        0 < ε₁ ∧
          ∀ (c : ℂ) (p : ℕ),
            0 < p →
              Function.minimalPeriod (f c) 0 = p →
                ∀ z m : ℂ, IsCycle c p z m → (0 : ℂ) ∉ cyc c p z → ε₁ ≤ Real.log ‖m‖) :
    ∃ κ₁ : ℝ,
      0 < κ₁ ∧
        ∀ (p q : ℕ) [NeZero (p * q)] (ξ : ℂ) (ψ ψ' : ℂ → ℂ),
          2 ≤ q →
            IsPrimitiveRoot ξ q →
              AnalyticAt ℂ ψ ξ →
                deriv ψ ξ ≠ 0 →
                  FinOrb.Good ψ p ξ → Attached p q (ψ ξ) ψ' → SatChart.ExtAt ψ' 1 κ₁ :=
  by
  obtain ⟨η₀, hη, -, h3⟩ := h3
  obtain ⟨ε₁, hε, h8⟩ := h8
  have he : 0 < Real.exp (ε₁ / 3) - 1 := by
    have := Real.add_one_lt_exp (show ε₁ / 3 ≠ 0 by positivity); linarith
  obtain ⟨κ₀, hκ, hκη, hκ2, hκε⟩ :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < η₀ ∧ κ₀ < 1 / 2 ∧ κ₀ < Real.exp (ε₁ / 3) - 1 :=
    by
    obtain ⟨κ₀, h1, h2⟩ :=
      exists_between (show 0 < min η₀ (min (1 / 2) (Real.exp (ε₁ / 3) - 1)) by positivity)
    exact
      ⟨κ₀, h1, h2.trans_le (min_le_left _ _),
        h2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨kap κ₀, kap_pos hκ, fun p q _ ξ ψ ψ' hq hξ hψ hdψ hG hA => ?_⟩
  have hn : 0 < p * q := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨Z, M, F, r, A⟩ := SatRoot.prop_A_9_core hP hq hξ hψ hdψ hG hA
  have hball : ∀ l ∈ ball (1 : ℂ) κ₀, 1 / 2 < ‖l‖ ∧ ‖l‖ < 1 + κ₀ := fun l hl =>
    by
    rw [mem_ball_iff_norm] at hl
    have h1 := norm_sub_norm_le (1 : ℂ) l
    have h2 := norm_sub_norm_le l (1 : ℂ)
    rw [norm_sub_rev, norm_one] at h1
    rw [norm_one] at h2
    constructor <;> linarith
  have D : Dom (p * q) (ball (1 : ℂ) κ₀ \ { 1 }) :=
    { pos := hn
      isOpen := isOpen_ball.sdiff isClosed_singleton
      lt := fun l hl => by have := (hball l hl.1).2; linarith
      ne0 := fun l hl h => by have := (hball l hl.1).1; rw [h, norm_zero] at this; linarith
      ne1 := fun l hl => hl.2
      crit := fun c _ B hB =>
        h3 c (p * q) B (norm_pos_iff.2 (sub_ne_zero.2 hB.2))
          ((mem_ball_iff_norm.1 hB.1).trans hκη) }
  obtain ⟨Ψ, hΨ, hΨF, hΨ1, hcrit, hcyc⟩ := exists_branch A hκ D
  have heq : EqOn Ψ ψ' (ball 0 1 ∩ ball 1 κ₀) := fun x hx =>
    (hΨF hx).trans
      (A.ext hx.1)
        -- the omitted disk
  have hom : ∀ z ∈ ball (1 : ℂ) κ₀, ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → Ψ z ≠ ψ' u := fun l hl u hu h =>
    by
    by_cases hl1 : l = 1
    · rw [hl1, hΨ1] at h
      obtain ⟨w, -, hw⟩ := hG
      have hw := hw.self_of_nhds
      have hu1 : ‖u‖ < 1 := by linarith
      obtain ⟨b, hBc⟩ : ∃ b, IsCycle (ψ' u) (p * q) b u :=
        by
        obtain ⟨B, hB⟩ := hA.chart.mult u (mem_ball_zero_iff.2 hu1)
        exact ⟨B.b 0, by have := SatRoot.isCycle_of_cycle B 0; rwa [hB] at this⟩
      rw [← h] at hBc
      have hfix : (f (ψ ξ))^[p * q] (w ξ) = w ξ := by
        rw [Function.iterate_mul]
        exact Function.iterate_fixed hw.fix q
      refine attr_mult_ne_one hP hBc hu1 hn hfix ?_
      have h1 : HasDerivAt (f (ψ ξ))^[p] ξ (w ξ) := by
        have h2 := (Vertex.hasDerivAt_iter p (ψ ξ) (w ξ)).differentiableAt.hasDerivAt
        rwa [hw.mult] at h2
      have h2 := HasDerivAt.iterate _ h1 hw.fix q
      rw [← Function.iterate_mul, hξ.pow_eq_one] at h2
      exact h2.deriv
    · obtain ⟨z, hz⟩ := hcyc l hl hl1
      rw [h] at hz
      have h1 := omitted_disk hP h8 hA.chart hu hz (hball l hl).1
      have h2 := (hball l hl).2
      linarith
  have hinj := uniform_inj hκ hκ2 hA.chart.diff hA.chart.inj hΨ heq hcrit hom
  have hk : kap κ₀ ≤ κ₀ :=
    (min_le_left _ _).trans
      (by linarith)
  -- Glue the two analytic branches on their overlap.
  classical
  set G : ℂ → ℂ := fun x => if x ∈ ball (0 : ℂ) 1 then ψ' x else Ψ x
  have hG1 : EqOn G ψ' (ball 0 1) := fun x hx => ite_eq_left hx
  have hG2 : EqOn G Ψ (ball 1 κ₀) := fun x hx =>
    by
    by_cases h : x ∈ ball (0 : ℂ) 1
    · rw [hG1 h, heq ⟨h, hx⟩]
    · exact ite_eq_right h
  refine ⟨G, ?_, hG1, (hinj.congr fun x hx => (hG2 (ball_subset_ball hk hx)).symm)⟩
  rintro x (hx | hx)
  · exact
      ((hA.chart.diff.differentiableAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq
          (hG1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))).differentiableWithinAt
  · have hx' := ball_subset_ball hk hx
    exact
      ((hΨ.differentiableAt (isOpen_ball.mem_nhds hx')).congr_of_eventuallyEq
          (hG2.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx'))).differentiableWithinAt

/--
**[Jas26b, Theorem A.1].** There is an absolute `κ₁ > 0` such that the chart `ψ'` of every
satellite component extends to a holomorphic
function on `𝔻 ∪ D(1, κ₁)` that is univalent on `D(1, κ₁)`. Every hypothesis is a textbook
statement (ACCEPTED); Propositions A.3, A.8 and A.9
are proved. The conclusion is, unfolded, `SatFam.RootExt κ₁`. -/
theorem theorem_A_1 (hU : Cusp.Uniformization) (hS : Near.Schottky) (RM : RiemannMapping)
    (hU' : FinOrb.CuspUniformization) (hGB : FinOrb.GaussBonnet) (hP : LeauFatou) :
    ∃ κ₁ : ℝ,
      0 < κ₁ ∧
        ∀ (p q : ℕ) [NeZero (p * q)] (ξ : ℂ) (ψ ψ' : ℂ → ℂ),
          2 ≤ q →
            IsPrimitiveRoot ξ q →
              AnalyticAt ℂ ψ ξ →
                deriv ψ ξ ≠ 0 →
                  FinOrb.Good ψ p ξ → Attached p q (ψ ξ) ψ' → SatChart.ExtAt ψ' 1 κ₁ :=
  theorem_A_1_of hP (proposition_A_3 hU hS RM) (FinOrb.proposition_A_8 hU' hGB)

end theoremA1

end MLC.Ident
