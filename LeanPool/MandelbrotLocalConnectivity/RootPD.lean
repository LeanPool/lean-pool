/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootPC
public import LeanPool.MandelbrotLocalConnectivity.HybridCharts
public import LeanPool.MandelbrotLocalConnectivity.RootActual
public import LeanPool.MandelbrotLocalConnectivity.DynRF

/-!
# Perturbed parabolic points, IV: the families

Paper proof: notes-review/WakeRoot-proof.md, Section 3.1.
* `family`: near a parabolic point `y` of `f_{c₀}` of period `p`, multiplier a primitive `q`-th
  root of unity, every small `s` is `(f_c^(pq))'(z) - 1` for some `(c, z)` near `(c₀, y)` with
  `f_c^p(z) = z`;
* `fam`: **the filter of these `(c, z)`, with `s` in the sector, is not trivial, and is a family
  `Fam`.**
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics

namespace MLC.RootP
open MLC.DynR

variable {c₀ y a : ℂ} {p q : ℕ}

lemma ms_an (n : ℕ) (x : ℂ × ℂ) : AnalyticAt ℂ (Ms n) x :=
  by
  have e : Ms n = fun p : ℂ × ℂ => (∏ j ∈ Finset.range n, 2 * (f p.1)^[j] p.2) - 1 :=
    funext fun p => by rw [Ms, (FinOrb.iter_deriv p.1 p.2 n).deriv]
  have h : ContDiff ℂ ⊤ (Ms n) := by
    rw [e]
    exact (contDiff_prod fun j _ => contDiff_const.mul (FinOrb.contDiff_iter j)).sub contDiff_const
  exact h.contDiffAt.analyticAt

/-- the coefficient of order `q + 1` -/
lemma coeff_q {n : ℕ} (hq : 0 < q)
    (hO :
      (fun u => (f c₀)^[n] (y + u) - y - u - a * u ^ (q + 1)) =O[𝓝 0] fun u : ℂ =>
        u ^ (q + 2)) :
    (Pn c₀ y n).coeff (q + 1) = a :=
  by
  have h2 :=
    coeff_of_bigO (P := Pn c₀ y n - Polynomial.X - Polynomial.C a * Polynomial.X ^ (q + 1))
      (m := q + 2)
      (by
        refine hO.congr_left fun u => ?_
        rw [Polynomial.eval_sub, Polynomial.eval_sub, pn_eval, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow])
      (q + 1) (by omega)
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_of_ne_one (by omega),
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, sub_zero,
    sub_eq_zero] at h2
  exact h2

/-- the second derivative -/
lemma ms_deriv {n : ℕ} (h : (Pn c₀ y n).coeff 2 = a) :
    HasDerivAt (fun z => Ms n (c₀, z)) (2 * a) y :=
  by
  have e :
    (fun z => Ms n (c₀, z)) = fun z =>
      (Polynomial.derivative (Pn c₀ y n)).eval (z - y) - 1 :=
    funext fun z =>
      by
      have h1 :
        HasDerivAt (f c₀)^[n] ((Polynomial.derivative (Pn c₀ y n)).eval (z - y)) z :=
        by
        have h2 :=
          (((Pn c₀ y n).hasDerivAt (z - y)).comp z
                ((hasDerivAt_id z).sub_const y)).add_const
            y
        rw [mul_one] at h2
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        simp [pn_eval]
      rw [Ms, h1.deriv]
  have h3 : (Polynomial.derivative (Polynomial.derivative (Pn c₀ y n))).eval 0 = 2 * a := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative, h];
    push_cast; ring
  rw [e]
  have h4 :=
    (HasDerivAt.comp (h₂ := fun u => (Polynomial.derivative (Pn c₀ y n)).eval u) (h :=
          fun z : ℂ => z - y) y ((Polynomial.derivative (Pn c₀ y n)).hasDerivAt (y - y))
          ((hasDerivAt_id y).sub_const y)).sub_const
      1
  rwa [mul_one, sub_self, h3] at h4

/-- zeros in one variable, for all small values of the other one -/
lemma zer {H : ℂ × ℂ → ℂ} (hH : AnalyticAt ℂ H (c₀, 0)) (h0 : H (c₀, 0) = 0)
    (hne : ¬∀ᶠ c in 𝓝 c₀, H (c, 0) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∃ c ∈ ball c₀ ε, H (c, s) = 0 :=
  by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 hH.eventually_analyticAt
  have h2 : ∀ c ∈ ball c₀ r, ∀ s ∈ ball (0 : ℂ) r, AnalyticAt ℂ H (c, s) := fun c hc s hs =>
    h1 _ (by rw [← ball_prod_same]; exact ⟨hc, hs⟩)
  have hd : ∀ s ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (fun c => H (c, s)) (ball c₀ r) :=
    fun s hs c hc =>
    ((h2 c hc s hs).comp₂ (f := fun c => c) (g := fun _ => s) analyticAt_id
        analyticAt_const).differentiableAt.differentiableWithinAt
  refine
    HC.hurwitz (F := fun s c => H (c, s)) (g := fun c => H (c, 0)) hr ?_ (fun t ht => ?_)
      (hd 0 (mem_ball_self hr)) h0 hne hε
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with s hs using hd s hs
  · have h3 : ContinuousAt H (t, 0) := (h2 t ht 0 (mem_ball_self hr)).continuousAt
    rw [← nhds_prod_eq]
    exact
      ContinuousAt.tendsto (x := ((0, t) : ℂ × ℂ)) (f := fun q : ℂ × ℂ => H (q.2, q.1))
        (ContinuousAt.comp (g := H) (f := Prod.swap) h3 continuous_swap.continuousAt)

/-- **All small values are taken.** -/
theorem family (hp : 0 < p) (hq : 0 < q) (hfix : (f c₀)^[p] y = y)
    (h0 : deriv (f c₀)^[p] y ^ q = 1) (h1 : ∀ j, 0 < j → j < q → deriv (f c₀)^[p] y ^ j ≠ 1)
    (ha : a ≠ 0)
    (hO :
      (fun u => (f c₀)^[p * q] (y + u) - y - u - a * u ^ (q + 1)) =O[𝓝 0] fun u : ℂ =>
        u ^ (q + 2))
    {U : Set (ℂ × ℂ)} (hU : U ∈ 𝓝 (c₀, y)) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∃ x ∈ U, (f x.1)^[p] x.2 = x.2 ∧ Ms (p * q) x = s :=
  by
  have hM0 : Ms (p * q) (c₀, y) = 0 := by rw [Ms, mult_pow hfix, h0, sub_self]
  have hfin :=
    par_finite
      (Nat.mul_pos hp hq)
        -- it is enough to have a function `H` with the right zeros
  have key :
    ∀ (H k : ℂ × ℂ → ℂ),
      AnalyticAt ℂ H (c₀, 0) →
        ContinuousAt k (c₀, 0) →
          k (c₀, 0) = y →
            H (c₀, 0) = 0 →
              (¬∀ᶠ c in 𝓝 c₀, H (c, 0) = 0) →
                (∀ᶠ x : ℂ × ℂ in 𝓝 (c₀, 0),
                    H x = 0 → (f x.1)^[p] (k x) = k x ∧ Ms (p * q) (x.1, k x) = x.2) →
                  ∀ᶠ s in 𝓝 (0 : ℂ), ∃ x ∈ U, (f x.1)^[p] x.2 = x.2 ∧ Ms (p * q) x = s :=
    by
    intro H k hH hk hk0 hH0 hne hz
    have h2 : ∀ᶠ x : ℂ × ℂ in 𝓝 (c₀, 0), (x.1, k x) ∈ U :=
      (continuousAt_fst.prodMk hk).preimage_mem_nhds
        (by change U ∈ 𝓝 (c₀, k (c₀, 0)); rwa [hk0])
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and hz)
    filter_upwards [zer hH hH0 hne hε, ball_mem_nhds (0 : ℂ) hε] with s ⟨c, hc, hcs⟩ hs
    obtain ⟨h4, h5⟩ := h3 (c, s) (by rw [← ball_prod_same]; exact ⟨hc, hs⟩)
    exact ⟨_, h4, h5 hcs⟩
  have hline : ContinuousAt (fun c : ℂ => (c, (0 : ℂ))) c₀ := by fun_prop
  rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
  · -- the primitive case
    simp only [mul_one] at *
    have hd := ms_deriv (coeff_q one_pos hO)
    obtain ⟨k, hk1, hk2⟩ :=
      imp (F := Ms p) (ms_an p (c₀, y)) hd (mul_ne_zero two_ne_zero ha)
    rw [hM0] at hk1 hk2
    have hka := hk2.self_of_nhds.1
    refine
      key (fun x => (f x.1)^[p] (k x) - k x) k ?_ hka.continuousAt hk1
        (by simp only [hk1, hfix, sub_self]) (fun h => ?_) ?_
    · exact
        ((iter_an p (c₀, k (c₀, 0))).comp₂ (f := fun x => x.1) (g := k) analyticAt_fst
              hka).sub
          hka
    · refine infinite_of_mem_nhds c₀ (?_ : _ ∈ 𝓝 c₀) hfin
      filter_upwards [h, hline.eventually hk2] with c h3 h4
      exact ⟨k (c, 0), sub_eq_zero.1 h3, sub_eq_zero.1 h4.2⟩
    · filter_upwards [hk2] with x hx h3 using ⟨sub_eq_zero.1 h3, hx.2⟩
  · -- the satellite case
    have hd : HasDerivAt (fun z => (f c₀)^[p] z - z) (deriv (f c₀)^[p] y - 1) y :=
      (iter_hd p c₀ y).sub (hasDerivAt_id y)
    have hl : deriv (f c₀)^[p] y - 1 ≠ 0 :=
      sub_ne_zero.2 (by have := h1 1 one_pos (by omega); rwa [pow_one] at this)
    obtain ⟨k, hk1, hk2⟩ :=
      imp (F := fun x : ℂ × ℂ => (f x.1)^[p] x.2 - x.2)
        ((iter_an p (c₀, y)).sub analyticAt_snd) hd hl
    simp only [hfix, sub_self] at hk1 hk2
    have hka : AnalyticAt ℂ (fun x : ℂ × ℂ => k (x.1, 0)) (c₀, 0) :=
      AnalyticAt.comp₂ (h := k) (f := fun x : ℂ × ℂ => x.1) (g := fun _ => (0 : ℂ))
        hk2.self_of_nhds.1 analyticAt_fst analyticAt_const
    have hline' : ContinuousAt (fun x : ℂ × ℂ => (x.1, (0 : ℂ))) (c₀, 0) := by fun_prop
    have hkf : ∀ᶠ x : ℂ × ℂ in 𝓝 (c₀, 0), (f x.1)^[p] (k (x.1, 0)) = k (x.1, 0) :=
      (hline'.eventually hk2).mono fun x hx => sub_eq_zero.1 hx.2
    refine
      key (fun x => Ms (p * q) (x.1, k (x.1, 0)) - x.2) (fun x => k (x.1, 0)) ?_
        hka.continuousAt hk1 (by simp only [hk1, hM0, sub_self]) (fun h => ?_) ?_
    · exact
        ((ms_an (p * q) (c₀, k (c₀, 0))).comp₂ (f := fun x : ℂ × ℂ => x.1) (g := fun x =>
              k (x.1, 0)) analyticAt_fst hka).sub
          analyticAt_snd
    · refine infinite_of_mem_nhds c₀ (?_ : _ ∈ 𝓝 c₀) hfin
      filter_upwards [h, hline.eventually hkf] with c h3 h4
      refine ⟨k (c, 0), ?_, ?_⟩
      · rw [Function.iterate_mul]; exact Function.iterate_fixed h4 q
      · rw [sub_zero] at h3; exact sub_eq_zero.1 h3
    · filter_upwards [hkf] with x hx h3 using ⟨hx, sub_eq_zero.1 h3⟩

/-- the filter of the perturbed fixed points -/
noncomputable def Lf (c₀ y : ℂ) (p q : ℕ) : Filter (ℂ × ℂ) :=
  𝓝 (c₀, y) ⊓
    𝓟
      {x |
        (f x.1)^[p] x.2 = x.2 ∧
          0 < (Ms (p * q) x).re ∧ |(Ms (p * q) x).im| ≤ (Ms (p * q) x).re / 20}

/-- **The family at a parabolic point.** -/
theorem fam (hp : 0 < p) (hq : 0 < q) (hfix : (f c₀)^[p] y = y)
    (h0 : deriv (f c₀)^[p] y ^ q = 1)
    (h1 : ∀ j, 0 < j → j < q → deriv (f c₀)^[p] y ^ j ≠ 1) (ha : a ≠ 0)
    (hO :
      (fun u => (f c₀)^[p * q] (y + u) - y - u - a * u ^ (q + 1)) =O[𝓝 0] fun u : ℂ =>
        u ^ (q + 2)) :
    (Lf c₀ y p q).NeBot ∧ Fam c₀ y (p * q) a q (Lf c₀ y p q) :=
  by
  have hl : Lf c₀ y p q ≤ 𝓝 (c₀, y) := inf_le_left
  have hS :
    ∀ᶠ x in Lf c₀ y p q,
      (f x.1)^[p] x.2 = x.2 ∧
        0 < (Ms (p * q) x).re ∧ |(Ms (p * q) x).im| ≤ (Ms (p * q) x).re / 20 :=
    mem_inf_of_right (mem_principal_self _)
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hit : ∀ {c z : ℂ}, (f c)^[p] z = z → (f c)^[p * q] z = z := fun h => by
    rw [Function.iterate_mul]; exact Function.iterate_fixed h q
  refine
    ⟨?_, hq, ha, hit hfix, by rw [mult_pow hfix, h0], fun ε hε => ?_, hl,
      hS.mono fun x hx => hit hx.1, hS.mono fun x hx => hx.2,
      err_of hl (hS.mono fun x hx => hx.1) hq h1 ha hO⟩
  · rw [Lf, inf_principal_neBot_iff]
    intro U hU
    obtain ⟨r, hr, h2⟩ :=
      Metric.eventually_nhds_iff_ball.1 (family hp hq hfix h0 h1 ha hO hU)
    obtain ⟨x, hxU, hx1, hx2⟩ :=
      h2 ((r / 2 : ℝ) : ℂ)
        (by
          rw [mem_ball_zero_iff, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)];
          linarith)
    exact
      ⟨x, hxU, hx1, by rw [hx2, Complex.ofReal_re]; positivity, by
        rw [hx2, Complex.ofReal_re, Complex.ofReal_im, abs_zero]; positivity⟩
  · obtain ⟨B, hB0, hB⟩ := hO.exists_pos
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 hB.bound
    refine ⟨min δ (ε * ‖a‖ / B), lt_min hδ (by positivity), fun u hu => ?_⟩
    have h3 := h2 u (mem_ball_zero_iff.2 (hu.trans_le (min_le_left _ _)))
    have h4 := (hu.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hB0] at h4
    rw [show u * (a * u ^ q) = a * u ^ (q + 1) by ring]
    refine h3.trans ?_
    rw [norm_pow, norm_mul, norm_pow]
    calc
      B * ‖u‖ ^ (q + 2) = (‖u‖ * B) * (‖u‖ * ‖u‖ ^ q) := by ring
      _ ≤ (ε * ‖a‖) * (‖u‖ * ‖u‖ ^ q) := by gcongr
      _ = _ := by ring

end MLC.RootP
