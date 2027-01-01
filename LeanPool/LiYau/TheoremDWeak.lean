/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import LeanPool.LiYau.TheoremD

/-!
# Theorem `local-characterizations`(c) for weak solutions: the limit passage

The paper (proof of Proposition `hub-LY`(a), "General solutions") extends the local Li–Yau
inequality from regular to arbitrary positive weak solutions `u` on `Qbar_R(t₀,x₀)`:
time mollifications `u_ε` are regular on interior cylinders `Qbar_{R'}(t₀',x₀)`,
`Γ(log u_ε) → Γ(log u)` in `L¹_loc(ds dμ)` and `∂ₜ log u_ε → ∂ₜ log u` weakly-* in `L^∞_loc`;
the inequality passes to the limit `ds dμ`-a.e. on `Q_{R'/4}(t₀',x₀)`, and one lets
`R' ↑ R`, `t₀' ↑ t₀`.

The analytic input of the mollification (Hölder continuity [Sturm96, Prop. 3.1], regularity
of `u_ε`, the two convergences) enters as hypotheses: a double sequence of positive regular
solutions `u j n` on cylinders `Qbar_{R_j}(t_j,x₀)`, `R_j → R`, `t_j → t₀`, whose energy
densities and logarithmic time derivatives converge against all indicator functions to the
given functions `g = Γ(log u)` and `w = ∂ₜ log u` on `Q_{R_j/4}(t_j,x₀)`. Everything else —
the passage from time slices to `ds dμ` (Fubini), the limit passage, and the exhaustion — is
proved here.

* `ae_le_of_setIntegral_tendsto`: passage to the limit in `g_n - δ w_n ≤ K`.
* `SolClass.locLY_weak`: under (c) of Theorem `local-characterizations`,
  `Γ(log u) - δ ∂ₜ log u ≤ C/R²` `ds dμ`-a.e. on `Q_{R/4}(t₀,x₀)`.
-/

@[expose] public section

open Set Metric Filter Topology MeasureTheory

namespace LiYau

/-- Passage to the limit in a differential inequality `g_n - δ w_n ≤ K` when `g_n → g` and
`w_n → w` against indicator functions (finite measure). -/
lemma ae_le_of_setIntegral_tendsto {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsFiniteMeasure m] {g w : α → ℝ} {gn wn : ℕ → α → ℝ} {δ K : ℝ}
    (hg : Integrable g m) (hw : Integrable w m) (hgn : ∀ n, Integrable (gn n) m)
    (hwn : ∀ n, Integrable (wn n) m)
    (hlg : ∀ A, MeasurableSet A →
      Tendsto (fun n => ∫ a in A, gn n a ∂m) atTop (𝓝 (∫ a in A, g a ∂m)))
    (hlw : ∀ A, MeasurableSet A →
      Tendsto (fun n => ∫ a in A, wn n a ∂m) atTop (𝓝 (∫ a in A, w a ∂m)))
    (hineq : ∀ n, ∀ᵐ a ∂m, gn n a - δ * wn n a ≤ K) :
    ∀ᵐ a ∂m, g a - δ * w a ≤ K := by
  have hdw : Integrable (fun a => δ * w a) m := hw.const_mul δ
  have hf : Integrable (fun a => g a - δ * w a) m := hg.sub hdw
  have key := ae_le_of_forall_setIntegral_le hf (integrable_const K) fun A hA _ => by
    have hlim : Tendsto (fun n => ∫ a in A, gn n a ∂m - δ * ∫ a in A, wn n a ∂m) atTop
        (𝓝 (∫ a in A, (g a - δ * w a) ∂m)) := by
      rw [integral_sub hg.integrableOn hdw.integrableOn, integral_const_mul]
      exact (hlg A hA).sub ((hlw A hA).const_mul δ)
    refine le_of_tendsto' hlim fun n => ?_
    have hdwn : Integrable (fun a => δ * wn n a) m := (hwn n).const_mul δ
    have hfn : Integrable (fun a => gn n a - δ * wn n a) m := (hgn n).sub hdwn
    rw [← integral_const_mul, ← integral_sub (hgn n).integrableOn hdwn.integrableOn]
    exact setIntegral_mono_ae_restrict hfn.integrableOn (integrable_const K).integrableOn
      (ae_restrict_of_ae (hineq n))
  filter_upwards [key] with a ha
  exact ha

/-- The open parabolic cylinder `Q_r(t,x) = (t - r², t) × B(x,r)`. -/
def ocyl {X : Type*} [MetricSpace X] (t : ℝ) (x : X) (r : ℝ) : Set (ℝ × X) :=
  Ioo (t - r ^ 2) t ×ˢ ball x r

namespace SolClass

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (S : SolClass X)
  [OpensMeasurableSpace X]

/-- **Theorem `local-characterizations`(c) for weak solutions** (limit passage).
Under (c), if `g = Γ(log u)` and `w = ∂ₜ log u` are limits, in the sense of set integrals on the
open cylinders `Q_{R_j/4}(t_j,x₀)`, of the corresponding quantities of positive regular
solutions on `Qbar_{R_j}(t_j,x₀)`, `R_j ≤ R ≤ R₀`, `R_j → R`, `t_j → t₀`, then
`g - δ w ≤ C/R²` `ds dμ`-a.e. on `Q_{R/4}(t₀,x₀)`. -/
theorem locLY_weak [SFinite S.μ] {R0 C δ : ℝ} (hL : S.LocLY R0 C δ)
    {t0 : ℝ} {x0 : X} {R : ℝ} (hR : 0 < R) {g w : ℝ × X → ℝ}
    (Rj tj : ℕ → ℝ) (hRj : ∀ j, 0 < Rj j) (hRjR0 : ∀ j, Rj j ≤ R0)
    (hRlim : Tendsto Rj atTop (𝓝 R)) (htlim : Tendsto tj atTop (𝓝 t0))
    (u ut : ℕ → ℕ → ℝ → X → ℝ)
    (hsol : ∀ j n, S.Sol (cyl (tj j) x0 (Rj j)) (u j n) (ut j n))
    (hpos : ∀ j n, ∀ q ∈ cyl (tj j) x0 (Rj j), 0 < u j n q.1 q.2)
    (hmG : ∀ j n, Measurable (fun p : ℝ × X => S.Γ (fun y => Real.log (u j n p.1 y)) p.2))
    (hmW : ∀ j n, Measurable (fun p : ℝ × X => ut j n p.1 p.2 / u j n p.1 p.2))
    (hfin : ∀ j, ((volume : Measure ℝ).prod S.μ) (ocyl (tj j) x0 (Rj j / 4)) < ⊤)
    (hg : ∀ j, Integrable g (((volume : Measure ℝ).prod S.μ).restrict (ocyl (tj j) x0 (Rj j / 4))))
    (hw : ∀ j, Integrable w (((volume : Measure ℝ).prod S.μ).restrict (ocyl (tj j) x0 (Rj j / 4))))
    (hiG : ∀ j n, Integrable (fun p : ℝ × X => S.Γ (fun y => Real.log (u j n p.1 y)) p.2)
      (((volume : Measure ℝ).prod S.μ).restrict (ocyl (tj j) x0 (Rj j / 4))))
    (hiW : ∀ j n, Integrable (fun p : ℝ × X => ut j n p.1 p.2 / u j n p.1 p.2)
      (((volume : Measure ℝ).prod S.μ).restrict (ocyl (tj j) x0 (Rj j / 4))))
    (hlG : ∀ j A, MeasurableSet A → Tendsto
      (fun n => ∫ p in A, S.Γ (fun y => Real.log (u j n p.1 y)) p.2
        ∂(((volume : Measure ℝ).prod S.μ).restrict (ocyl (tj j) x0 (Rj j / 4)))) atTop
      (𝓝 (∫ p in A, g p ∂(((volume : Measure ℝ).prod S.μ).restrict (ocyl (tj j) x0 (Rj j / 4))))))
    (hlW : ∀ j A, MeasurableSet A → Tendsto
      (fun n => ∫ p in A, ut j n p.1 p.2 / u j n p.1 p.2
        ∂(((volume : Measure ℝ).prod S.μ).restrict (ocyl (tj j) x0 (Rj j / 4)))) atTop
      (𝓝 (∫ p in A, w p ∂(((volume : Measure ℝ).prod S.μ).restrict (ocyl (tj j) x0 (Rj j / 4)))))) :
    ∀ᵐ p ∂((volume : Measure ℝ).prod S.μ).restrict (ocyl t0 x0 (R / 4)),
      g p - δ * w p ≤ C / R ^ 2 := by
  set ν := (volume : Measure ℝ).prod S.μ with hν
  have hmO : ∀ (t : ℝ) (r : ℝ), MeasurableSet (ocyl t x0 r) := fun t r =>
    measurableSet_Ioo.prod measurableSet_ball
  -- Step 1: on each interior cylinder, the limit inequality with the constant `C / R_j²`.
  have step1 : ∀ j, ∀ᵐ p ∂ν.restrict (ocyl (tj j) x0 (Rj j / 4)),
      g p - δ * w p ≤ C / Rj j ^ 2 := by
    intro j
    have : IsFiniteMeasure (ν.restrict (ocyl (tj j) x0 (Rj j / 4))) :=
      isFiniteMeasure_restrict.mpr (ne_of_lt (hfin j))
    refine ae_le_of_setIntegral_tendsto _ (hg j) (hw j) (hiG j) (hiW j) (hlG j) (hlW j)
      fun n => ?_
    have hms : MeasurableSet {p : ℝ × X | S.Γ (fun y => Real.log (u j n p.1 y)) p.2 -
        δ * (ut j n p.1 p.2 / u j n p.1 p.2) ≤ C / Rj j ^ 2} :=
      measurableSet_le ((hmG j n).sub (measurable_const.mul (hmW j n))) measurable_const
    have e : ν.restrict (ocyl (tj j) x0 (Rj j / 4)) =
        ((volume : Measure ℝ).restrict (Ioo (tj j - (Rj j / 4) ^ 2) (tj j))).prod
          (S.μ.restrict (ball x0 (Rj j / 4))) := (Measure.prod_restrict _ _).symm
    rw [e, Measure.ae_prod_iff_ae_ae hms]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    have hs1 : tj j - Rj j ^ 2 / 16 < s := by have := hs.1; nlinarith
    exact hL (tj j) x0 (Rj j) (hRj j) (hRjR0 j) _ _ (hsol j n) (hpos j n) s hs1 hs.2.le
  -- Step 2: all interior cylinders at once.
  have step2 : ∀ᵐ p ∂ν, ∀ j, p ∈ ocyl (tj j) x0 (Rj j / 4) → g p - δ * w p ≤ C / Rj j ^ 2 :=
    ae_all_iff.2 fun j => (ae_restrict_iff' (hmO _ _)).1 (step1 j)
  filter_upwards [ae_restrict_of_ae step2, ae_restrict_mem (hmO t0 (R / 4))] with p hp hpO
  obtain ⟨⟨h1, h2⟩, h3⟩ := hpO
  rw [mem_ball] at h3
  -- Step 3: exhaustion.
  have hev : ∀ᶠ j in atTop, p ∈ ocyl (tj j) x0 (Rj j / 4) := by
    have ha : Tendsto (fun j => tj j - (Rj j / 4) ^ 2) atTop (𝓝 (t0 - (R / 4) ^ 2)) :=
      htlim.sub ((hRlim.div_const 4).pow 2)
    filter_upwards [ha.eventually (eventually_lt_nhds h1), htlim.eventually (eventually_gt_nhds h2),
      (hRlim.div_const 4).eventually (eventually_gt_nhds h3)] with j hj1 hj2 hj3
    exact ⟨⟨hj1, hj2⟩, mem_ball.2 hj3⟩
  have hlim : Tendsto (fun j => C / Rj j ^ 2) atTop (𝓝 (C / R ^ 2)) :=
    tendsto_const_nhds.div (hRlim.pow 2) (by positivity)
  exact ge_of_tendsto hlim (hev.mono fun j hj => hp j hj)

end SolClass

end LiYau
