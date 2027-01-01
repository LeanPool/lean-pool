/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import LeanPool.LiYau.Bridge
public import LeanPool.LiYau.Gaussian

/-!
# The upper bound for `∂ₜ log pₜ` (paper, Lemma `bridge-estimates`(b), Lemma `log-time-kernel`)

`EntropyKernel` adds two inputs:
* (bridge-cross): `∂ₜ p_t(x,y) = -∫ Γ(p_s(x,·), p_{t-s}(y,·)) dμ` (Lemma `bridge`(a), from
  (kernel-time-derivatives) and (IBP));
* the derivative step of the proof of Lemma `phi-interpolation` for `Φ = F_ε`,
  `F_ε(v) = v log(v + ε)`, paired with a kernel:
  `d/ds ∫ p_{t-s}(y,·) F_ε(p_s(x,·)) dμ = -∫ p_{t-s}(y,·) F_ε''(p_s(x,·)) Γ(p_s(x,·)) dμ`
  (chain and product rules; `F_ε'' = (v + 2ε)/(v + ε)²`).

We prove (sup-kernel), and the entropy-dissipation estimate in the integrated form used in
the proof of Lemma `log-time-kernel` (upper bound):
`t |∂ₜ p_t(x,y)| ≤ p_t(x,y) log(S_x S_y / p_t(x,y)²)` whenever `p_{t/4}(x,·) ≤ S_x`,
`p_{t/4}(y,·) ≤ S_y`. The paper's Tonelli and monotone convergence arguments are replaced by the
fundamental theorem of calculus in `s` for each `ε`, followed by dominated convergence (in `z`
for each `s`, then in `s`) as `ε ↓ 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped Interval

namespace LiYau



/-- `F_ε(v) = v log(v + ε)`. -/
noncomputable def Fe (ε v : ℝ) : ℝ := v * Real.log (v + ε)

/-- `F_ε'(v) = log(v + ε) + v/(v + ε)`. -/
noncomputable def Fe1 (ε v : ℝ) : ℝ := Real.log (v + ε) + v / (v + ε)

/-- `F_ε''(v) = (v + 2ε)/(v + ε)²`. -/
noncomputable def Fe2 (ε v : ℝ) : ℝ := (v + 2 * ε) / (v + ε) ^ 2

/-- The inputs of Lemma `bridge-estimates`(b). -/
structure EntropyKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends BridgeKernel X where
  /-- Integration by parts for the kernel (generator identity, Lemma `kernel-L2`):
  `∂ᵣ ∫ p_r(x,·) p_t(y,·) dμ = -∫ Γ(p_r(x,·), p_t(y,·)) dμ`. -/
  ibp_kernel : ∀ t > 0, ∀ x y : X, ∀ r > 0,
    HasDerivAt (fun r => ∫ z, p r x z * p t y z ∂μ) (-∫ z, Γb (p r x) (p t y) z ∂μ) r
  /-- Γ-calculus, chain rule [FOT, Thm 3.2.2]: `Γ(b, Φ(u)) = Φ'(u)Γ(b,u)` for continuous
  `b, u ∈ 𝓕_loc(X)` and `Φ` of class `C¹` on an open half-line containing the range of `u`. -/
  Γb_chain : ∀ (c : ℝ) (Φ Φ' : ℝ → ℝ) (b u : X → ℝ), Floc univ b → Floc univ u → Continuous b →
    Continuous u → (∀ z, c < u z) → (∀ r, c < r → HasDerivAt Φ (Φ' r) r) →
    ContinuousOn Φ' (Ioi c) → ∀ᵐ z ∂μ, Γb b (fun z => Φ (u z)) z = Φ' (u z) * Γb b u z
  /-- Γ-calculus, product and chain rules: `Γ(bΨ(u), u) = Ψ(u)Γ(b,u) + bΨ'(u)Γ(u)`. -/
  Γb_prod_chain : ∀ (c : ℝ) (Ψ Ψ' : ℝ → ℝ) (b u : X → ℝ), Floc univ b → Floc univ u →
    Continuous b → Continuous u → (∀ z, c < u z) → (∀ r, c < r → HasDerivAt Ψ (Ψ' r) r) →
    ContinuousOn Ψ' (Ioi c) →
    ∀ᵐ z ∂μ, Γb (fun z => b z * Ψ (u z)) u z = Ψ (u z) * Γb b u z + b z * Ψ' (u z) * Γ u z
  /-- Semigroup calculus in `L²` with integration by parts (proof of Lemma `phi-interpolation`
  with `Φ = F_ε`, paired with `b_s = p_{t-s}(y,·)`, `u_s = p_s(x,·)`):
  `∂ₛ⟨b_s, F_ε(u_s)⟩ = -⟨Lb_s, F_ε(u_s)⟩ + ⟨b_s F_ε'(u_s), Lu_s⟩
  = ∫(Γ(b_s, F_ε(u_s)) - Γ(b_s F_ε'(u_s), u_s)) dμ`. -/
  ent_pair_deriv : ∀ ε > 0, ∀ t > 0, ∀ x y : X, ∀ s ∈ Ioo 0 t,
    HasDerivAt (fun s => ∫ z, p (t - s) y z * Fe ε (p s x z) ∂μ)
      (∫ z, (Γb (p (t - s) y) (fun z => Fe ε (p s x z)) z -
        Γb (fun z => p (t - s) y z * Fe1 ε (p s x z)) (p s x) z) ∂μ) s

/-! ### Real-variable lemmas on `F_ε` -/

lemma Fe_hasDerivAt {ε u : ℝ} (hu : 0 < u + ε) : HasDerivAt (Fe ε) (Fe1 ε u) u := by
  have h := (hasDerivAt_id' u).mul (((hasDerivAt_id' u).add_const ε).log (ne_of_gt hu))
  refine h.congr_deriv ?_
  simp only [Fe1]; ring

lemma Fe1_mono {ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hab : a ≤ b) : Fe1 ε a ≤ Fe1 ε b := by
  simp only [Fe1]
  have h1 : Real.log (a + ε) ≤ Real.log (b + ε) := Real.log_le_log (by linarith) (by linarith)
  have h2 : a / (a + ε) ≤ b / (b + ε) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hab hε.le]
  linarith

/-- Tangent-line inequality (convexity of `F_ε` on `[0, ∞)`). -/
lemma Fe_tangent {ε m v : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) (hv : 0 ≤ v) :
    Fe ε m + Fe1 ε m * (v - m) ≤ Fe ε v := by
  set h : ℝ → ℝ := fun u => Fe ε u - Fe ε m - Fe1 ε m * (u - m) with hh
  have hd : ∀ u, 0 ≤ u → HasDerivAt h (Fe1 ε u - Fe1 ε m) u := by
    intro u hu
    have := ((Fe_hasDerivAt (ε := ε) (u := u) (by linarith)).sub_const (Fe ε m)).sub
      (((hasDerivAt_id' u).sub_const m).const_mul (Fe1 ε m))
    exact this.congr_deriv (by ring)
  rcases le_total m v with hmv | hvm
  · have hmono : MonotoneOn h (Ici m) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici m) ?_ ?_ ?_
        (f' := fun u => Fe1 ε u - Fe1 ε m)
      · exact fun u hu => (hd u (le_trans hm hu)).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Ici] at hu
        exact (hd u (le_trans hm hu.le)).hasDerivWithinAt
      · intro u hu; rw [interior_Ici] at hu
        have := Fe1_mono hε hm hu.le
        linarith
    have k := hmono (show m ∈ Ici m from le_refl m) (show v ∈ Ici m from hmv) hmv
    simp only [hh] at k
    linarith
  · have hanti : AntitoneOn h (Icc 0 m) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 m) ?_ ?_ ?_
        (f' := fun u => Fe1 ε u - Fe1 ε m)
      · exact fun u hu => (hd u hu.1).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (hd u hu.1.le).hasDerivWithinAt
      · intro u hu; rw [interior_Icc] at hu
        have := Fe1_mono hε hu.1.le hu.2.le
        linarith
    have k := hanti (show v ∈ Icc 0 m from ⟨hv, hvm⟩) (show m ∈ Icc 0 m from ⟨hm, le_refl m⟩)
      hvm
    simp only [hh] at k
    linarith

lemma Fe_le {ε v S : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) (hvS : v ≤ S) :
    Fe ε v ≤ v * Real.log (S + ε) :=
  mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hv

lemma Fe_abs_le {ε v S : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) (hvS : v ≤ S) :
    |Fe ε v| ≤ (|Real.log ε| + |Real.log (S + ε)|) * v := by
  have h1 : Real.log ε ≤ Real.log (v + ε) := Real.log_le_log hε (by linarith)
  have h2 : Real.log (v + ε) ≤ Real.log (S + ε) := Real.log_le_log (by linarith) (by linarith)
  have hL : |Real.log (v + ε)| ≤ |Real.log ε| + |Real.log (S + ε)| := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log (S + ε))]
    · linarith [le_abs_self (Real.log (S + ε)), abs_nonneg (Real.log ε)]
  change |v * Real.log (v + ε)| ≤ _
  calc |v * Real.log (v + ε)| = v * |Real.log (v + ε)| := by rw [abs_mul, abs_of_nonneg hv]
    _ ≤ v * (|Real.log ε| + |Real.log (S + ε)|) := mul_le_mul_of_nonneg_left hL hv
    _ = _ := mul_comm _ _

lemma Fe_comp_cont {Y : Type*} [TopologicalSpace Y] {ε : ℝ} (hε : 0 < ε) {f : Y → ℝ}
    (hc : Continuous f) (hf : ∀ z, 0 ≤ f z) : Continuous fun z => Fe ε (f z) := by
  change Continuous fun z => f z * Real.log (f z + ε)
  exact hc.mul ((hc.add continuous_const).log fun z =>
    (show (0:ℝ) < f z + ε by linarith [hf z]).ne')

lemma Fe2_nonneg {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) : 0 ≤ Fe2 ε v := by
  unfold Fe2; positivity

lemma Fe2_le {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v) : Fe2 ε v ≤ 1 / v := by
  unfold Fe2
  rw [div_le_div_iff₀ (by positivity) hv]
  nlinarith [sq_nonneg ε]

lemma Fe2_tendsto {v : ℝ} (hv : 0 < v) : Tendsto (fun ε => Fe2 ε v) (𝓝 0) (𝓝 (1 / v)) := by
  have hc : ContinuousAt (fun ε : ℝ => (v + 2 * ε) / (v + ε) ^ 2) 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id')).continuousAt).div
      ((continuous_const.add continuous_id').pow 2).continuousAt
      (by change (v + 0) ^ 2 ≠ 0; rw [add_zero]; exact pow_ne_zero 2 hv.ne')
  have e : (v + 2 * 0) / (v + 0) ^ 2 = 1 / v := by
    rw [mul_zero, add_zero, pow_two, div_mul_eq_div_div, div_self hv.ne']
  have h2 : Tendsto (fun ε : ℝ => (v + 2 * ε) / (v + ε) ^ 2) (𝓝 0)
      (𝓝 ((v + 2 * 0) / (v + 0) ^ 2)) := hc.tendsto
  rw [e] at h2
  exact h2

/-- `2√X√Y ≤ Xg/f + Yf/g` for `f, g > 0`. -/
lemma amgm2 {X Y f g : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hf : 0 < f) (hg : 0 < g) :
    Real.sqrt X * Real.sqrt Y ≤ (X * g / f + Y * f / g) / 2 := by
  have hsX := Real.sq_sqrt hX
  have hsY := Real.sq_sqrt hY
  have e : (g * Real.sqrt X - f * Real.sqrt Y) ^ 2 =
      X * g ^ 2 + Y * f ^ 2 - 2 * f * g * (Real.sqrt X * Real.sqrt Y) := by
    rw [sub_sq, mul_pow, mul_pow, hsX, hsY]; ring
  have key : 2 * f * g * (Real.sqrt X * Real.sqrt Y) ≤ X * g ^ 2 + Y * f ^ 2 := by
    nlinarith [sq_nonneg (g * Real.sqrt X - f * Real.sqrt Y)]
  rw [div_add_div _ _ (ne_of_gt hf) (ne_of_gt hg), div_div, le_div_iff₀ (by positivity)]
  nlinarith [key]

namespace EntropyKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : EntropyKernel X)

lemma Fe1_hasDerivAt {ε u : ℝ} (hu : 0 < u + ε) : HasDerivAt (Fe1 ε) (Fe2 ε u) u := by
  have h1 := ((hasDerivAt_id' u).add_const ε).log (ne_of_gt hu)
  have h2 := (hasDerivAt_id' u).div ((hasDerivAt_id' u).add_const ε) (ne_of_gt hu)
  refine (h1.add h2).congr_deriv ?_
  simp only [Fe2]
  field_simp
  ring

lemma Fe1_continuousOn {ε : ℝ} : ContinuousOn (Fe1 ε) (Ioi (-ε)) := fun u hu =>
  (Fe1_hasDerivAt (by simp only [mem_Ioi] at hu; linarith)).continuousAt.continuousWithinAt

lemma Fe2_continuousOn {ε : ℝ} : ContinuousOn (Fe2 ε) (Ioi (-ε)) := by
  change ContinuousOn (fun v => (v + 2 * ε) / (v + ε) ^ 2) (Ioi (-ε))
  refine ContinuousOn.div (continuousOn_id.add continuousOn_const)
    ((continuousOn_id.add continuousOn_const).pow 2) fun u hu => ?_
  simp only [mem_Ioi] at hu
  exact pow_ne_zero 2 (show u + ε ≠ 0 from ne_of_gt (by linarith))

omit [OpensMeasurableSpace X] in
/-- **(bridge-cross)**: `∂ₜp_t(x,y) = -∫ Γ(p_s(x,·), p_{t-s}(y,·)) dμ` for `0 < s < t`
(field `ibp_kernel`, the semigroup identity, and uniqueness of the derivative). -/
theorem bridge_cross (t : ℝ) (ht : t > 0) (x y : X) (s : ℝ) (hs : s ∈ Ioo 0 t) :
    G.p' t x y = -∫ z, G.Γb (G.p s x) (G.p (t - s) y) z ∂G.μ := by
  have hts : 0 < t - s := sub_pos.2 hs.2
  have h1 := G.ibp_kernel (t - s) hts x y s hs.1
  have hev : (fun r => ∫ z, G.p r x z * G.p (t - s) y z ∂G.μ) =ᶠ[𝓝 s]
      fun r => G.p (r + (t - s)) x y := by
    filter_upwards [Ioi_mem_nhds hs.1] with r hr
    rw [G.semigroup r hr (t - s) hts x y]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only; rw [G.symm (t - s) z y])
  have h2 : HasDerivAt (fun r => G.p (r + (t - s)) x y) (G.p' t x y) s := by
    have h0 : HasDerivAt (fun r => G.p r x y) (G.p' t x y) (s + (t - s)) := by
      rw [show s + (t - s) = t by ring]; exact G.hasDerivAt t ht x y
    exact h0.comp_add_const s (t - s)
  exact (h2.congr_of_eventuallyEq hev).unique h1

omit [OpensMeasurableSpace X] in
/-- **Lemma `phi-interpolation`, `Φ = F_ε`, derivative step** paired with `p_{t-s}(y,·)`:
`∂ₛ ∫ p_{t-s}(y,·) F_ε(p_s(x,·)) = -∫ p_{t-s}(y,·) F_ε''(p_s(x,·)) Γ(p_s(x,·))`
(fields `ent_pair_deriv`, `Γb_chain`, `Γb_prod_chain`, `kernel_Floc`). -/
theorem entropy_deriv (ε : ℝ) (hε : ε > 0) (t : ℝ) (ht : t > 0) (x y : X) (s : ℝ)
    (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun s => ∫ z, G.p (t - s) y z * Fe ε (G.p s x z) ∂G.μ)
      (-∫ z, G.p (t - s) y z * (Fe2 ε (G.p s x z) * G.Γ (G.p s x) z) ∂G.μ) s := by
  have hts : 0 < t - s := sub_pos.2 hs.2
  have hu : ∀ z, -ε < G.p s x z := fun z => by linarith [G.pos s hs.1 x z]
  have hd1 : ∀ r, -ε < r → HasDerivAt (Fe ε) (Fe1 ε r) r := fun r hr =>
    Fe_hasDerivAt (by linarith)
  have hd2 : ∀ r, -ε < r → HasDerivAt (Fe1 ε) (Fe2 ε r) r := fun r hr =>
    Fe1_hasDerivAt (by linarith)
  have hbF := G.kernel_Floc (t - s) hts y
  have huF := G.kernel_Floc s hs.1 x
  have hbc := G.p_cont hts y
  have huc := G.p_cont hs.1 x
  refine (G.ent_pair_deriv ε hε t ht x y s hs).congr_deriv ?_
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [G.Γb_chain (-ε) (Fe ε) (Fe1 ε) _ _ hbF huF hbc huc hu hd1 Fe1_continuousOn,
    G.Γb_prod_chain (-ε) (Fe1 ε) (Fe2 ε) _ _ hbF huF hbc huc hu hd2 Fe2_continuousOn]
    with z h1 h2
  rw [h1, h2]
  ring

/-- Paper, Lemma `bridge-estimates`(a), in the form with `1/p`:
`∫ p_{t-s}(y,·) Γ(p_s(x,·))/p_s(x,·) dμ ≤ (q_t(x,y) + A/s) p_t(x,y)`. -/
lemma fisher0 {A Λ δ : ℝ} (hA : 0 < A) (hLY : G.LY A Λ δ) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (x y : X) :
    Integrable (fun z => G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z)) G.μ ∧
    ∫ z, G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z) ∂G.μ ≤
      (G.q A Λ δ t x y + A / s) * G.p t x y := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  obtain ⟨hI1, hJ1⟩ := G.bridge_mass hs hst x y
  obtain ⟨hI2, hJ2⟩ := G.bridge_deriv_mass hs hst x y
  have hA2 : Integrable (fun z => δ * (G.p' s x z * G.p (t - s) y z)) G.μ := hI2.const_mul _
  have hA3 : Integrable (fun z => (Λ + A / s) * (G.p s x z * G.p (t - s) y z)) G.μ :=
    hI1.const_mul _
  have hbI : Integrable (fun z => δ * (G.p' s x z * G.p (t - s) y z) +
      (Λ + A / s) * (G.p s x z * G.p (t - s) y z)) G.μ := hA2.add hA3
  have hfnn : ∀ z, 0 ≤ G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z) := fun z =>
    mul_nonneg (G.pos _ hts y z).le
      (mul_nonneg (one_div_nonneg.mpr (G.pos s hs x z).le) (G.Γ_nonneg _ _))
  have hpt : ∀ᵐ z ∂G.μ, G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z) ≤
      δ * (G.p' s x z * G.p (t - s) y z) + (Λ + A / s) * (G.p s x z * G.p (t - s) y z) := by
    filter_upwards [G.chain_log s hs x, (hLY s hs x).2] with z h3 h4
    have hp := G.pos s hs x z
    have hw := (G.pos (t - s) hts y z).le
    have h4' : G.Γ (fun y => Real.log (G.p s x y)) z ≤
        δ * (G.p' s x z / G.p s x z) + Λ + A / s := h4
    have hinv : 1 / G.p s x z * G.p s x z = 1 := one_div_mul_cancel hp.ne'
    have e : 1 / G.p s x z * G.Γ (G.p s x) z =
        G.p s x z * G.Γ (fun y => Real.log (G.p s x y)) z := by
      rw [h3]
      calc 1 / G.p s x z * (G.p s x z ^ 2 * G.Γ (fun y => Real.log (G.p s x y)) z)
          = (1 / G.p s x z * G.p s x z) *
              (G.p s x z * G.Γ (fun y => Real.log (G.p s x y)) z) := by ring
        _ = _ := by rw [hinv, one_mul]
    rw [e]
    have hcancel : G.p s x z * (G.p' s x z / G.p s x z) = G.p' s x z := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hp.ne']
    have k : G.p s x z * G.Γ (fun y => Real.log (G.p s x y)) z ≤
        δ * G.p' s x z + (Λ + A / s) * G.p s x z := by
      have e2 : G.p s x z * (δ * (G.p' s x z / G.p s x z) + Λ + A / s) =
          δ * (G.p s x z * (G.p' s x z / G.p s x z)) + (Λ + A / s) * G.p s x z := by ring
      rw [hcancel] at e2
      linarith [mul_le_mul_of_nonneg_left h4' hp.le, e2]
    nlinarith [mul_le_mul_of_nonneg_left k hw]
  have hf : Integrable (fun z => G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z)) G.μ := by
    refine hbI.mono' ((G.p_cont hts y).measurable.mul ((measurable_const.div
      (G.p_cont hs x).measurable).mul (G.Γ_measurable _))).aestronglyMeasurable ?_
    filter_upwards [hpt] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnn z)]
    exact hz
  refine ⟨hf, ?_⟩
  have hpq := G.p_mul_q A Λ δ ht x y
  have hAt : 0 ≤ A / t * G.p t x y := mul_nonneg (div_pos hA ht).le (G.pos t ht x y).le
  calc ∫ z, G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z) ∂G.μ
      ≤ ∫ z, (δ * (G.p' s x z * G.p (t - s) y z) +
          (Λ + A / s) * (G.p s x z * G.p (t - s) y z)) ∂G.μ := integral_mono_ae hf hbI hpt
    _ = δ * G.p' t x y + (Λ + A / s) * G.p t x y := by
        rw [integral_add hA2 hA3, integral_const_mul, integral_const_mul, hJ1, hJ2]
    _ ≤ (G.q A Λ δ t x y + A / s) * G.p t x y := by nlinarith

/-- Proof of Lemma `log-time-kernel` (upper bound), first display: by (bridge-cross),
Cauchy–Schwarz and `ab ≤ (a²+b²)/2`,
`2|∂ₜp_t(x,y)| ≤ ∫ p_{t-s}(y,·) Γ(p_s(x,·))/p_s(x,·) + ∫ p_s(x,·) Γ(p_{t-s}(y,·))/p_{t-s}(y,·)`. -/
lemma deriv_le_fisher {A Λ δ : ℝ} (hA : 0 < A) (hLY : G.LY A Λ δ) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (x y : X) :
    2 * |G.p' t x y| ≤ ∫ z, G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z) ∂G.μ +
      ∫ z, G.p (t - (t - s)) x z * (1 / G.p (t - s) y z * G.Γ (G.p (t - s) y) z) ∂G.μ := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  obtain ⟨hI1, -⟩ := G.fisher0 hA hLY hs hst x y
  obtain ⟨hI2, -⟩ := G.fisher0 hA hLY hts (sub_lt_self t hs) y x
  rw [G.bridge_cross t ht x y s ⟨hs, hst⟩, abs_neg]
  have hbI : Integrable (fun z => (1 / 2) * (G.p (t - s) y z *
      (1 / G.p s x z * G.Γ (G.p s x) z) + G.p (t - (t - s)) x z *
      (1 / G.p (t - s) y z * G.Γ (G.p (t - s) y) z))) G.μ := (hI1.add hI2).const_mul _
  have hbd : ∀ᵐ z ∂G.μ, ‖G.Γb (G.p s x) (G.p (t - s) y) z‖ ≤ (1 / 2) * (G.p (t - s) y z *
      (1 / G.p s x z * G.Γ (G.p s x) z) + G.p (t - (t - s)) x z *
      (1 / G.p (t - s) y z * G.Γ (G.p (t - s) y) z)) := by
    filter_upwards [G.cs (G.p s x) (G.p (t - s) y)] with z hz
    rw [show t - (t - s) = s by ring, Real.norm_eq_abs]
    calc |G.Γb (G.p s x) (G.p (t - s) y) z|
        ≤ Real.sqrt (G.Γ (G.p s x) z) * Real.sqrt (G.Γ (G.p (t - s) y) z) := hz
      _ ≤ (G.Γ (G.p s x) z * G.p (t - s) y z / G.p s x z +
            G.Γ (G.p (t - s) y) z * G.p s x z / G.p (t - s) y z) / 2 :=
          amgm2 (G.Γ_nonneg _ _) (G.Γ_nonneg _ _) (G.pos s hs x z) (G.pos _ hts y z)
      _ = _ := by ring
  have h := norm_integral_le_of_norm_le hbI hbd
  rw [integral_const_mul, integral_add hI1 hI2, Real.norm_eq_abs] at h
  linarith

/-- As `ε ↓ 0` (along `ε_n = 1/(n+1)`), `∫ p_{t-s}(y,·) F_ε''(p_s(x,·)) Γ(p_s(x,·))` converges to
`∫ p_{t-s}(y,·) Γ(p_s(x,·))/p_s(x,·)` (dominated convergence, `F_ε''(v) ≤ 1/v`). -/
lemma Ix_tendsto {A Λ δ : ℝ} (hA : 0 < A) (hLY : G.LY A Λ δ) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (x y : X) :
    Tendsto (fun n : ℕ => ∫ z, G.p (t - s) y z *
        (Fe2 (1 / ((n : ℝ) + 1)) (G.p s x z) * G.Γ (G.p s x) z) ∂G.μ) atTop
      (𝓝 (∫ z, G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z) ∂G.μ)) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  obtain ⟨hI, -⟩ := G.fisher0 hA hLY hs hst x y
  have hεpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hεlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpm := (G.p_cont hs x).measurable
  refine tendsto_integral_of_dominated_convergence
    (fun z => G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z)) (fun n => ?_) hI
    (fun n => ?_) ?_
  · have hm : Measurable fun z => Fe2 (1 / ((n : ℝ) + 1)) (G.p s x z) := by
      unfold Fe2
      exact (hpm.add measurable_const).div ((hpm.add measurable_const).pow_const 2)
    exact ((G.p_cont hts y).measurable.mul (hm.mul (G.Γ_measurable _))).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    have hp := G.pos s hs x z
    have hw := (G.pos (t - s) hts y z).le
    have hΓ := G.Γ_nonneg (G.p s x) z
    have h1 := Fe2_le (hεpos n) hp
    have h0 := Fe2_nonneg (hεpos n) hp.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (mul_nonneg h0 hΓ))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hΓ) hw
  · refine Eventually.of_forall fun z => ?_
    exact (((Fe2_tendsto (G.pos s hs x z)).comp hεlim).mul_const
      (G.Γ (G.p s x) z)).const_mul (G.p (t - s) y z)

/-- Upper bound at the endpoint `s = t/4`: if `p_{t/4}(x,·) ≤ S`, then
`∫ p_{3t/4}(y,·) F_ε(p_{t/4}(x,·)) dμ ≤ log(S + ε) p_t(x,y)`. -/
lemma end_upper {ε S : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 < t) (x y : X)
    (hS : ∀ z, G.p (t / 4) x z ≤ S) :
    Integrable (fun z => G.p (3 * t / 4) y z * Fe ε (G.p (t / 4) x z)) G.μ ∧
    ∫ z, G.p (3 * t / 4) y z * Fe ε (G.p (t / 4) x z) ∂G.μ ≤ Real.log (S + ε) * G.p t x y := by
  have hs : 0 < t / 4 := by positivity
  have hst : t / 4 < t := by linarith
  obtain ⟨hI, hJ⟩ := G.bridge_mass hs hst x y
  rw [show t - t / 4 = 3 * t / 4 by ring] at hI hJ
  have h3 : 0 < 3 * t / 4 := by positivity
  have hfI : Integrable (fun z => G.p (3 * t / 4) y z * Fe ε (G.p (t / 4) x z)) G.μ := by
    refine (hI.const_mul (|Real.log ε| + |Real.log (S + ε)|)).mono'
      ((G.p_cont h3 y).mul (Fe_comp_cont hε (G.p_cont hs x)
        fun z => (G.pos _ hs x z).le)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hw := G.pos (3 * t / 4) h3 y z
    have k := Fe_abs_le hε (G.pos _ hs x z).le (hS z)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
    nlinarith [mul_le_mul_of_nonneg_left k hw.le]
  refine ⟨hfI, ?_⟩
  calc ∫ z, G.p (3 * t / 4) y z * Fe ε (G.p (t / 4) x z) ∂G.μ
      ≤ ∫ z, Real.log (S + ε) * (G.p (t / 4) x z * G.p (3 * t / 4) y z) ∂G.μ := by
        refine integral_mono hfI (hI.const_mul _) fun z => ?_
        change G.p (3 * t / 4) y z * Fe ε (G.p (t / 4) x z) ≤
          Real.log (S + ε) * (G.p (t / 4) x z * G.p (3 * t / 4) y z)
        have k := Fe_le hε (G.pos _ hs x z).le (hS z)
        have hw := (G.pos (3 * t / 4) h3 y z).le
        nlinarith [mul_le_mul_of_nonneg_left k hw]
    _ = Real.log (S + ε) * G.p t x y := by rw [integral_const_mul, hJ]

variable [ProperSpace X]

/-- Lower bound at the endpoint `s = 3t/4` (Jensen's inequality, via the tangent line):
`F_ε(p_t(x,y)) ≤ ∫ p_{t/4}(y,·) F_ε(p_{3t/4}(x,·)) dμ`, if `p_{3t/4}(x,·) ≤ S`. -/
lemma end_lower {ε S : ℝ} (hε : 0 < ε) {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) {t : ℝ} (ht : 0 < t) (x y : X) (hS : ∀ z, G.p (3 * t / 4) x z ≤ S) :
    Fe ε (G.p t x y) ≤ ∫ z, G.p (t / 4) y z * Fe ε (G.p (3 * t / 4) x z) ∂G.μ := by
  have hs : 0 < 3 * t / 4 := by positivity
  have hst : 3 * t / 4 < t := by linarith
  have h4 : 0 < t / 4 := by positivity
  obtain ⟨hI, hJ⟩ := G.bridge_mass hs hst x y
  rw [show t - 3 * t / 4 = t / 4 by ring] at hI hJ
  have hw := G.integrable _ h4 y
  have hcons := (G.moment hA hΛ hδ hLY h4 y).1
  have hfI : Integrable (fun z => G.p (t / 4) y z * Fe ε (G.p (3 * t / 4) x z)) G.μ := by
    refine (hI.const_mul (|Real.log ε| + |Real.log (S + ε)|)).mono'
      ((G.p_cont h4 y).mul (Fe_comp_cont hε (G.p_cont hs x)
        fun z => (G.pos _ hs x z).le)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hw0 := G.pos (t / 4) h4 y z
    have k := Fe_abs_le hε (G.pos _ hs x z).le (hS z)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw0]
    nlinarith [mul_le_mul_of_nonneg_left k hw0.le]
  set m := G.p t x y with hm
  have hA1 : Integrable (fun z => Fe ε m * G.p (t / 4) y z) G.μ := hw.const_mul _
  have hA2' : Integrable (fun z => G.p (3 * t / 4) x z * G.p (t / 4) y z -
      m * G.p (t / 4) y z) G.μ := hI.sub (hw.const_mul _)
  have hA2 : Integrable (fun z => Fe1 ε m * (G.p (3 * t / 4) x z * G.p (t / 4) y z -
      m * G.p (t / 4) y z)) G.μ := hA2'.const_mul _
  have hpt : ∀ z, Fe ε m * G.p (t / 4) y z + Fe1 ε m * (G.p (3 * t / 4) x z *
      G.p (t / 4) y z - m * G.p (t / 4) y z) ≤ G.p (t / 4) y z * Fe ε (G.p (3 * t / 4) x z) := by
    intro z
    have k := Fe_tangent hε (G.pos t ht x y).le (G.pos _ hs x z).le
    have hw0 := (G.pos (t / 4) h4 y z).le
    nlinarith [mul_le_mul_of_nonneg_left k hw0]
  have hA12 : Integrable (fun z => Fe ε m * G.p (t / 4) y z + Fe1 ε m *
      (G.p (3 * t / 4) x z * G.p (t / 4) y z - m * G.p (t / 4) y z)) G.μ := hA1.add hA2
  have hint := integral_mono hA12 hfI hpt
  rw [integral_add hA1 hA2, integral_const_mul, integral_const_mul,
    integral_sub hI (hw.const_mul _), integral_const_mul, hJ, hcons] at hint
  have e : Fe ε m * 1 + Fe1 ε m * (m - m * 1) = Fe ε m := by ring
  linarith

/-- Paper, Lemma `bridge-estimates`(b) combined with the first display of the proof of the upper
bound in Lemma `log-time-kernel`: if `p_{t/4}(x,·) ≤ S_x`, `p_{t/4}(y,·) ≤ S_y` (and
`p_{3t/4}(x,·)`, `p_{3t/4}(y,·)` are bounded), then
`t |∂ₜ p_t(x,y)| ≤ p_t(x,y) (log S_x + log S_y - 2 log p_t(x,y))`. -/
theorem time_deriv_entropy {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) {t : ℝ} (ht : 0 < t) (x y : X) {Sx Sy Sx' Sy' : ℝ}
    (hSx : ∀ z, G.p (t / 4) x z ≤ Sx) (hSy : ∀ z, G.p (t / 4) y z ≤ Sy)
    (hSx' : ∀ z, G.p (3 * t / 4) x z ≤ Sx') (hSy' : ∀ z, G.p (3 * t / 4) y z ≤ Sy') :
    t * |G.p' t x y| ≤ G.p t x y * (Real.log Sx + Real.log Sy - 2 * Real.log (G.p t x y)) := by
  have h4 : 0 < t / 4 := by positivity
  have hSx0 : 0 < Sx := (G.pos _ h4 x x).trans_le (hSx x)
  have hSy0 : 0 < Sy := (G.pos _ h4 y y).trans_le (hSy y)
  have hp0 : 0 < G.p t x y := G.pos t ht x y
  have hab : t / 4 ≤ 3 * t / 4 := by linarith
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Ψ : ℕ → ℝ → ℝ := fun n s =>
    -(∫ z, G.p (t - s) y z * Fe (ε n) (G.p s x z) ∂G.μ) +
      ∫ z, G.p (t - (t - s)) x z * Fe (ε n) (G.p (t - s) y z) ∂G.μ with hΨ
  set Ψ' : ℕ → ℝ → ℝ := fun n s =>
    (∫ z, G.p (t - s) y z * (Fe2 (ε n) (G.p s x z) * G.Γ (G.p s x) z) ∂G.μ) +
      ∫ z, G.p (t - (t - s)) x z * (Fe2 (ε n) (G.p (t - s) y z) * G.Γ (G.p (t - s) y) z) ∂G.μ
    with hΨ'
  have hΨd : ∀ n, ∀ s ∈ Ioo 0 t, HasDerivAt (Ψ n) (Ψ' n s) s := by
    intro n s hs
    have hts : t - s ∈ Ioo 0 t := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
    have h1 := G.entropy_deriv (ε n) (hεpos n) t ht x y s hs
    have h2 := G.entropy_deriv (ε n) (hεpos n) t ht y x (t - s) hts
    have h3 := h2.comp s ((hasDerivAt_id' s).const_sub t)
    exact (h1.neg.add h3).congr_deriv (by simp only [hΨ']; ring)
  have hΨ'nn : ∀ n, ∀ s ∈ Ioo 0 t, 0 ≤ Ψ' n s := by
    intro n s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    simp only [hΨ']
    refine add_nonneg (integral_nonneg fun z => ?_) (integral_nonneg fun z => ?_)
    · exact mul_nonneg (G.pos _ hts y z).le (mul_nonneg
        (Fe2_nonneg (hεpos n) (G.pos _ hs.1 x z).le) (G.Γ_nonneg _ _))
    · exact mul_nonneg (G.pos _ (by linarith [hs.1] : (0:ℝ) < t - (t - s)) x z).le
        (mul_nonneg (Fe2_nonneg (hεpos n) (G.pos _ hts y z).le) (G.Γ_nonneg _ _))
  have hsub : ∀ s ∈ Icc (t / 4) (3 * t / 4), s ∈ Ioo 0 t := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hint : ∀ n, IntervalIntegrable (Ψ' n) volume (t / 4) (3 * t / 4) := by
    intro n
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact intervalIntegral.integrableOn_deriv_of_nonneg
      (fun s hs => (hΨd n s (hsub s hs)).continuousAt.continuousWithinAt)
      (fun s hs => hΨd n s (hsub s (Ioo_subset_Icc_self hs)))
      (fun s hs => hΨ'nn n s (hsub s (Ioo_subset_Icc_self hs)))
  have hFTC : ∀ n, ∫ s in (t / 4)..(3 * t / 4), Ψ' n s = Ψ n (3 * t / 4) - Ψ n (t / 4) :=
    fun n => intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hΨd n s (hsub s (by rwa [uIcc_of_le hab] at hs))) (hint n)
  -- the endpoint estimates
  have hU : ∀ n, Ψ n (3 * t / 4) - Ψ n (t / 4) ≤ Real.log (Sx + ε n) * G.p t x y +
      Real.log (Sy + ε n) * G.p t x y - 2 * Fe (ε n) (G.p t x y) := by
    intro n
    have u1 := (G.end_upper (hεpos n) ht x y hSx).2
    have u2 := (G.end_upper (hεpos n) ht y x hSy).2
    have l1 := G.end_lower (hεpos n) hA hΛ hδ hLY ht x y hSx'
    have l2 := G.end_lower (hεpos n) hA hΛ hδ hLY ht y x hSy'
    rw [G.symm t y x] at u2 l2
    simp only [hΨ]
    rw [show t - 3 * t / 4 = t / 4 by ring, show t - t / 4 = 3 * t / 4 by ring,
      show t - 3 * t / 4 = t / 4 by ring]
    linarith
  have hl : ∀ S : ℝ, 0 < S → Tendsto (fun n => Real.log (S + ε n)) atTop (𝓝 (Real.log S)) := by
    intro S hS
    have : Tendsto (fun n => S + ε n) atTop (𝓝 (S + 0)) := tendsto_const_nhds.add hεlim
    rw [add_zero] at this
    exact (Real.continuousAt_log hS.ne').tendsto.comp this
  have hUlim : Tendsto (fun n => Real.log (Sx + ε n) * G.p t x y +
      Real.log (Sy + ε n) * G.p t x y - 2 * Fe (ε n) (G.p t x y)) atTop
      (𝓝 (Real.log Sx * G.p t x y + Real.log Sy * G.p t x y -
        2 * (G.p t x y * Real.log (G.p t x y)))) :=
    (((hl Sx hSx0).mul_const _).add ((hl Sy hSy0).mul_const _)).sub
      ((tendsto_const_nhds.mul (hl _ hp0)).const_mul 2)
  -- the truncated derivatives and their limit
  set c := 2 * |G.p' t x y| with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hmin : ∀ n, ∀ s ∈ Ι (t / 4) (3 * t / 4), 0 ≤ min (Ψ' n s) c ∧ min (Ψ' n s) c ≤ c := by
    intro n s hs
    rw [uIoc_of_le hab] at hs
    exact ⟨le_min (hΨ'nn n s (hsub s (Ioc_subset_Icc_self hs))) hc0, min_le_right _ _⟩
  have hhint : ∀ n, IntervalIntegrable (fun s => min (Ψ' n s) c) volume (t / 4) (3 * t / 4) := by
    intro n
    refine (intervalIntegrable_const (c := c)).mono_fun'
      ((hint n).def'.aestronglyMeasurable.aemeasurable.min aemeasurable_const).aestronglyMeasurable
      ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hmin n s hs
    change ‖min (Ψ' n s) c‖ ≤ c
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hlim : Tendsto (fun n => ∫ s in (t / 4)..(3 * t / 4), min (Ψ' n s) c) atTop
      (𝓝 (∫ s in (t / 4)..(3 * t / 4), c)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => c)
      (Eventually.of_forall fun n => (hhint n).def'.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun s hs => ?_)
      intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
    · obtain ⟨h0, h1⟩ := hmin n s hs
      change ‖min (Ψ' n s) c‖ ≤ c
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    · rw [uIoc_of_le hab] at hs
      have hs' := hsub s (Ioc_subset_Icc_self hs)
      have hts : 0 < t - s := sub_pos.mpr hs'.2
      have hJ := G.deriv_le_fisher hA hLY hs'.1 hs'.2 x y
      have hconv : Tendsto (fun n => Ψ' n s) atTop
          (𝓝 (∫ z, G.p (t - s) y z * (1 / G.p s x z * G.Γ (G.p s x) z) ∂G.μ +
            ∫ z, G.p (t - (t - s)) x z * (1 / G.p (t - s) y z * G.Γ (G.p (t - s) y) z) ∂G.μ)) :=
        (G.Ix_tendsto hA hLY hs'.1 hs'.2 x y).add
          (G.Ix_tendsto hA hLY hts (sub_lt_self t hs'.1) y x)
      have := hconv.min (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c))
      rw [min_eq_right (show c ≤ _ from hJ)] at this
      exact this
  have hlow : ∀ n, ∫ s in (t / 4)..(3 * t / 4), min (Ψ' n s) c ≤
      Real.log (Sx + ε n) * G.p t x y + Real.log (Sy + ε n) * G.p t x y -
        2 * Fe (ε n) (G.p t x y) := by
    intro n
    calc ∫ s in (t / 4)..(3 * t / 4), min (Ψ' n s) c
        ≤ ∫ s in (t / 4)..(3 * t / 4), Ψ' n s :=
          intervalIntegral.integral_mono_on hab (hhint n) (hint n) (fun s _ => min_le_left _ _)
      _ = Ψ n (3 * t / 4) - Ψ n (t / 4) := hFTC n
      _ ≤ _ := hU n
  have hfin := le_of_tendsto_of_tendsto hlim hUlim (Eventually.of_forall hlow)
  rw [intervalIntegral.integral_const, smul_eq_mul, hc] at hfin
  nlinarith [hfin]

variable [SecondCountableTopology X] [GeodesicSpace X]

omit [ProperSpace X] in
/-- Paper (sup-kernel), general time: `p_s(x,z) V(x, 2√s) ≤ 2^{A/δ} e^{Λs/δ + δ}`.
With `s = t/4` this is (sup-kernel). -/
theorem _root_.LiYau.GradientKernel.row_sup (G : GradientKernel X) {A Λ δ : ℝ} (hδ : 0 < δ)
  (hLY : G.LY A Λ δ) {s : ℝ} (hs : 0 < s)
    (x z : X) :
    G.p s x z * G.V x (2 * Real.sqrt s) ≤ 2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) := by
  have hC0 : 0 < 2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
  have h2s : 0 < 2 * s := by linarith
  have hpt : ∀ w ∈ ball x (2 * Real.sqrt s),
      G.p s x z ≤ 2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) * G.p (2 * s) w z := by
    intro w hw
    have h := G.kernel_harnack_of_LY hδ hLY hs (by linarith : s < 2 * s) x w z
    have hd : dist x w ^ 2 < 4 * s := by
      have h1 : dist x w < 2 * Real.sqrt s := by rw [dist_comm]; exact hw
      have h0 : 0 ≤ dist x w := dist_nonneg
      have hsq := Real.sq_sqrt hs.le
      nlinarith [mul_self_lt_mul_self h0 h1]
    have e1 : 2 * s / s = 2 := by rw [mul_div_assoc, div_self hs.ne', mul_one]
    have e2 : Λ * (2 * s - s) / δ + δ * dist x w ^ 2 / (4 * (2 * s - s)) ≤ Λ * s / δ + δ := by
      have k : δ * dist x w ^ 2 / (4 * (2 * s - s)) ≤ δ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hd.le hδ.le]
      have : Λ * (2 * s - s) / δ = Λ * s / δ := by ring
      linarith
    calc G.p s x z ≤ G.p (2 * s) w z * (2 * s / s) ^ (A / δ) *
          Real.exp (Λ * (2 * s - s) / δ + δ * dist x w ^ 2 / (4 * (2 * s - s))) := h
      _ ≤ G.p (2 * s) w z * 2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e2)
            (mul_nonneg (G.pos _ h2s w z).le (Real.rpow_nonneg (by norm_num) _))
      _ = _ := by ring
  have hB : MeasurableSet (ball x (2 * Real.sqrt s)) := measurableSet_ball
  have hI : Integrable (fun w => G.p (2 * s) w z) G.μ := by
    refine (G.integrable (2 * s) h2s z).congr (Eventually.of_forall fun w => ?_)
    simp only [G.symm (2 * s) z w]
  have hfin : G.μ (ball x (2 * Real.sqrt s)) ≠ ⊤ := (G.measure_ball_lt_top x _).ne
  calc G.p s x z * G.V x (2 * Real.sqrt s)
      = ∫ w in ball x (2 * Real.sqrt s), G.p s x z ∂G.μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    _ ≤ ∫ w in ball x (2 * Real.sqrt s),
          2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) * G.p (2 * s) w z ∂G.μ :=
        setIntegral_mono_on (integrableOn_const hfin) (hI.const_mul _).integrableOn hB hpt
    _ ≤ ∫ w, 2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) * G.p (2 * s) w z ∂G.μ :=
        setIntegral_le_integral (hI.const_mul _) (Eventually.of_forall fun w =>
          mul_nonneg hC0.le (G.pos _ h2s w z).le)
    _ = 2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) * ∫ w, G.p (2 * s) z w ∂G.μ := by
        rw [integral_const_mul]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun w => G.symm (2 * s) w z)
    _ ≤ 2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) * 1 :=
        mul_le_mul_of_nonneg_left (G.mass_le_one _ h2s z) hC0.le
    _ = _ := mul_one _

omit [ProperSpace X] in
theorem sup_kernel {A Λ δ : ℝ} (hδ : 0 < δ) (hLY : G.LY A Λ δ) {s : ℝ} (hs : 0 < s)
    (x z : X) :
    G.p s x z * G.V x (2 * Real.sqrt s) ≤ 2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) :=
  G.toGradientKernel.row_sup hδ hLY hs x z



/-- Paper, Lemma `log-time-kernel`, upper bound, with explicit constants: for `θ` as in
Theorem A(b),
`t ∂ₜ log p_t(x,y) ≤ 2 log C₁ - 2 log c₀ + 2 log 4 + 2Λt/δ + δ d(x,y)²/t`, where
`C₁ = 2^{A/δ} e^{Λt/(4δ) + δ}` (sup-kernel) and `c₀ = (2θ/(1+√(Λt)))^{A/δ}` (Gaussian lower
bound). Since `log C₁ ≤ C(1 + Λt)` and `-log c₀ ≤ C(1 + Λt)`, this is
`t ∂ₜ log p_t ≤ C(1 + Λt + d²/t)`. -/
theorem log_time_upper {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    t * G.logp' x t y ≤ 2 * Real.log (2 ^ (A / δ) * Real.exp (Λ * (t / 4) / δ + δ)) -
      2 * Real.log ((2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ)) + 2 * Real.log 4 +
      2 * Λ * t / δ + δ * dist x y ^ 2 / t := by
  have h4 : 0 < t / 4 := by positivity
  have h34 : 0 < 3 * t / 4 := by positivity
  have hsq : 2 * Real.sqrt (t / 4) = Real.sqrt t := by
    rw [Real.sqrt_div' t (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hC1 : 0 < 2 ^ (A / δ) * Real.exp (Λ * (t / 4) / δ + δ) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
  have hVx := G.V_pos x (Real.sqrt_pos.mpr ht)
  have hVy := G.V_pos y (Real.sqrt_pos.mpr ht)
  have hS : ∀ w z : X, G.p (t / 4) w z ≤
      2 ^ (A / δ) * Real.exp (Λ * (t / 4) / δ + δ) / G.V w (Real.sqrt t) := by
    intro w z
    have := G.sup_kernel hδ hLY h4 w z
    rw [hsq] at this
    rw [le_div_iff₀ (G.V_pos w (Real.sqrt_pos.mpr ht))]
    exact this
  have hS' : ∀ w z : X, G.p (3 * t / 4) w z ≤
      2 ^ (A / δ) * Real.exp (Λ * (3 * t / 4) / δ + δ) / G.V w (2 * Real.sqrt (3 * t / 4)) := by
    intro w z
    rw [le_div_iff₀ (G.V_pos w (by positivity))]
    exact G.sup_kernel hδ hLY h34 w z
  have hmain := G.time_deriv_entropy hA hΛ hδ hLY ht x y (hS x) (hS y) (hS' x) (hS' y)
  have hp := G.pos t ht x y
  have h1 : t * G.logp' x t y ≤ t * |G.p' t x y| / G.p t x y := by
    change t * (G.p' t x y / G.p t x y) ≤ _
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le) hp.le
  have h2 : t * |G.p' t x y| / G.p t x y ≤
      Real.log (2 ^ (A / δ) * Real.exp (Λ * (t / 4) / δ + δ) / G.V x (Real.sqrt t)) +
      Real.log (2 ^ (A / δ) * Real.exp (Λ * (t / 4) / δ + δ) / G.V y (Real.sqrt t)) -
      2 * Real.log (G.p t x y) := by
    rw [div_le_iff₀ hp]; linarith
  rw [Real.log_div hC1.ne' hVx.ne', Real.log_div hC1.ne' hVy.ne'] at h2
  have hlow := G.gaussian_lower hA hΛ hδ hθ hθ4 hθA hLY ht x y
  have hc0 : 0 < (2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hsqrt : 0 < Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) :=
    Real.sqrt_pos.mpr (mul_pos hVx hVy)
  have hden : 0 < 4 * Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) :=
    mul_pos (by norm_num) hsqrt
  have hLpos : 0 < (2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ) /
      (4 * Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t))) *
      Real.exp (-(Λ * t / δ) - δ * dist x y ^ 2 / (2 * t)) :=
    mul_pos (div_pos hc0 hden) (Real.exp_pos _)
  have hlog := Real.log_le_log hLpos hlow
  rw [Real.log_mul (div_pos hc0 hden).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_div hc0.ne' hden.ne', Real.log_mul (by norm_num) hsqrt.ne',
    Real.log_sqrt (mul_pos hVx hVy).le, Real.log_mul hVx.ne' hVy.ne'] at hlog
  have e : δ * dist x y ^ 2 / (2 * t) = δ * dist x y ^ 2 / t / 2 := by ring
  have e2 : 2 * Λ * t / δ = 2 * (Λ * t / δ) := by ring
  rw [e] at hlog
  rw [e2]
  linarith


/-- Paper, Corollary `score` (explicit form): for `t > 0`, `x ∈ X` and almost every `y`,
`Γ_y(log p_t(x,y)) ≤ q_t(x,y) ≤ (δ/t) U_t(x,y) + Λ + A/t`, with `U_t(x,y)` the right-hand side of
`log_time_upper`; that is `Γ_y(log p_t(x,y)) ≤ C(Λ + 1/t + d(x,y)²/t²)`. -/
theorem score {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x : X) :
    ∀ᵐ y ∂G.μ, G.Γ (G.logp x t) y ≤
      δ / t * (2 * Real.log (2 ^ (A / δ) * Real.exp (Λ * (t / 4) / δ + δ)) -
        2 * Real.log ((2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ)) + 2 * Real.log 4 +
        2 * Λ * t / δ + δ * dist x y ^ 2 / t) + Λ + A / t := by
  filter_upwards [(hLY t ht x).2] with y hy
  have hU := G.log_time_upper hA hΛ hδ hθ hθ4 hθA hLY ht x y
  have k := mul_le_mul_of_nonneg_left hU (div_pos hδ ht).le
  have e : δ / t * (t * G.logp' x t y) = δ * G.logp' x t y := by
    rw [← mul_assoc, div_mul_cancel₀ δ ht.ne']
  rw [e] at k
  linarith

end EntropyKernel

end LiYau
