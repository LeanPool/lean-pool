/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import LeanPool.LiYau.LogTimeUpper
public import LeanPool.LiYau.Positive

/-!
# Proposition `positive`, Step 2: regularity of `u = ∫ p_t(·,z) dμ₀(z)`

From the two bounds of Lemma `log-time-kernel`, for `a ≤ s ≤ b < c < c'` and `x` near `o`,
both `p_s(x,z)` and `|∂ₛp_s(x,z)|` are bounded by `C p_{c'}(o,z)`:
* `p_s(x,z) ≤ p_c(x,z) e^{(5A/δ)log(c/s) + Λ(c-s)/δ - d(x,z)²(1/s-1/c)/(8δ)}` (`time_gauss`,
  integrating the lower bound of `∂_v log p_v` over `[s,c]`);
* `|∂ₛp_s| ≤ p_s(B₀ + B₁d²)` (both bounds), and `d²e^{-κd²} ≤ 1/κ`;
* `p_c(x,z) ≤ C p_{c'}(o,z)` (Corollary `kernel-Harnack`).
Dominated convergence then gives continuity of `u`, `∂ₜu` and the derivative under the integral.
Combined with Step 3 (`HeatKernelSpace.positive_LY`): every `u = ∫ p_t(·,z)dμ₀(z)`, `μ₀ ≠ 0`,
finite on `(0,T) × X`, satisfies the Li–Yau inequality with the kernel's constants.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



namespace EntropyKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : EntropyKernel X)

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- Integrated lower bound of `∂_v log p_v`. -/
lemma time_gauss {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {s c : ℝ} (hs : 0 < s) (hsc : s ≤ c) (x z : X) :
    G.p s x z ≤ G.p c x z * Real.exp (5 * A / δ * (Real.log c - Real.log s) +
      Λ * (c - s) / δ - dist x z ^ 2 / (8 * δ) * (1 / s - 1 / c)) := by
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = dist x z ^ 2 / (8 * δ) := ⟨_, rfl⟩
  set φ : ℝ → ℝ := fun v => Real.log (G.p v x z) + D2 * v⁻¹ + 5 * A / δ * Real.log v +
    Λ / δ * v with hφ
  have hφd : ∀ v > 0, HasDerivAt φ (G.logp' x v z + D2 * (-(v ^ 2)⁻¹) + 5 * A / δ * v⁻¹ +
      Λ / δ * 1) v := fun v hv =>
    ((((G.hasDerivAt v hv x z).log (G.pos v hv x z).ne').add
      ((hasDerivAt_inv hv.ne').const_mul D2)).add
      ((Real.hasDerivAt_log hv.ne').const_mul _)).add ((hasDerivAt_id' v).const_mul _)
  have hnn : ∀ v > 0, 0 ≤ G.logp' x v z + D2 * (-(v ^ 2)⁻¹) + 5 * A / δ * v⁻¹ + Λ / δ * 1 := by
    intro v hv
    have h := G.log_time_lower hA hΛ hδ hLY hv x z
    have hvne := hv.ne'
    have hδne := hδ.ne'
    have e : G.logp' x v z + D2 * (-(v ^ 2)⁻¹) + 5 * A / δ * v⁻¹ + Λ / δ * 1 =
        (v * G.logp' x v z - (dist x z ^ 2 / (8 * δ * v) - (5 * A + Λ * v) / δ)) / v := by
      rw [hD2]; field_simp; ring
    rw [e]; exact div_nonneg (sub_nonneg.2 h) hv.le
  have hmono : MonotoneOn φ (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (f' := fun v => G.logp' x v z + D2 * (-(v ^ 2)⁻¹) + 5 * A / δ * v⁻¹ + Λ / δ * 1)
      (fun v hv => (hφd v hv).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun v hv => (hφd v hv).hasDerivWithinAt
    · rw [interior_Ioi]; exact fun v hv => hnn v hv
  have h := hmono hs (hs.trans_le hsc) hsc
  simp only [hφ] at h
  have hE : 5 * A / δ * (Real.log c - Real.log s) + Λ * (c - s) / δ -
      dist x z ^ 2 / (8 * δ) * (1 / s - 1 / c) =
      D2 * c⁻¹ - D2 * s⁻¹ + 5 * A / δ * Real.log c - 5 * A / δ * Real.log s +
        Λ / δ * c - Λ / δ * s := by rw [hD2]; ring
  calc G.p s x z = Real.exp (Real.log (G.p s x z)) := (Real.exp_log (G.pos s hs x z)).symm
    _ ≤ Real.exp (Real.log (G.p c x z) + (5 * A / δ * (Real.log c - Real.log s) +
          Λ * (c - s) / δ - dist x z ^ 2 / (8 * δ) * (1 / s - 1 / c))) :=
        Real.exp_le_exp.2 (by rw [hE]; linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (G.pos c (hs.trans_le hsc) x z)]

/-- The constant in Lemma `log-time-kernel` (upper bound). -/
noncomputable def K0 (A Λ δ θ s : ℝ) : ℝ :=
  2 * Real.log (2 ^ (A / δ) * Real.exp (Λ * (s / 4) / δ + δ)) -
    2 * Real.log ((2 * θ / (1 + Real.sqrt (Λ * s))) ^ (A / δ)) + 2 * Real.log 4 + 2 * Λ * s / δ

lemma K0_mono {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ) {s b : ℝ}
    (_hs : 0 ≤ s) (hsb : s ≤ b) : K0 A Λ δ θ s ≤ K0 A Λ δ θ b := by
  unfold K0
  have h1 : Real.log (2 ^ (A / δ) * Real.exp (Λ * (s / 4) / δ + δ)) ≤
      Real.log (2 ^ (A / δ) * Real.exp (Λ * (b / 4) / δ + δ)) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
  have hb1 : 0 < 1 + Real.sqrt (Λ * s) := by positivity
  have hb2 : 0 < 1 + Real.sqrt (Λ * b) := by positivity
  have h2 : Real.log ((2 * θ / (1 + Real.sqrt (Λ * b))) ^ (A / δ)) ≤
      Real.log ((2 * θ / (1 + Real.sqrt (Λ * s))) ^ (A / δ)) := by
    refine Real.log_le_log (by positivity) ?_
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    refine div_le_div_of_nonneg_left (by positivity) hb1 ?_
    gcongr
  have h3 : 2 * Λ * s / δ ≤ 2 * Λ * b / δ := by gcongr
  linarith

/-- `|∂ₛp_s(x,z)| ≤ p_s(x,z)(B₀ + B₁ d(x,z)²)` for `a ≤ s ≤ b`. -/
lemma deriv_dom {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {a b s : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (x z : X) :
    |G.p' s x z| ≤ G.p s x z * ((|K0 A Λ δ θ b| + (5 * A + Λ * b) / δ) / a +
      δ / a ^ 2 * dist x z ^ 2) := by
  have hs : 0 < s := ha.trans_le has
  have hp := G.pos s hs x z
  have hu := G.log_time_upper hA hΛ hδ hθ hθ4 hθA hLY hs x z
  have hl := G.log_time_lower hA hΛ hδ hLY hs x z
  have hK := K0_mono hA hΛ hδ hθ (θ := θ) hs.le hsb
  have hK' : K0 A Λ δ θ s ≤ |K0 A Λ δ θ b| := hK.trans (le_abs_self _)
  have hu' : s * G.logp' x s z ≤ K0 A Λ δ θ s + δ * dist x z ^ 2 / s := hu
  have hd0 : 0 ≤ dist x z ^ 2 / (8 * δ * s) := by positivity
  have hΛsb : (5 * A + Λ * s) / δ ≤ (5 * A + Λ * b) / δ := by gcongr
  have hb0 : 0 ≤ b := by linarith
  have hX0 : 0 ≤ |K0 A Λ δ θ b| + (5 * A + Λ * b) / δ :=
    add_nonneg (abs_nonneg _) (div_nonneg (by nlinarith) hδ.le)
  have habs : |s * G.logp' x s z| ≤
      |K0 A Λ δ θ b| + (5 * A + Λ * b) / δ + δ * dist x z ^ 2 / s := by
    have hdd : 0 ≤ δ * dist x z ^ 2 / s := by positivity
    have h5 : 0 ≤ (5 * A + Λ * b) / δ := div_nonneg (by nlinarith) hδ.le
    have hab := abs_nonneg (K0 A Λ δ θ b)
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hs] at habs
  have hpl : G.p' s x z = G.p s x z * G.logp' x s z := by
    unfold HeatKernelSpace.logp'; field_simp
  rw [hpl, abs_mul, abs_of_pos hp]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  -- `|l| ≤ (X0 + δd²/s)/s ≤ X0/a + δd²/a²`
  have h1 : |G.logp' x s z| ≤ (|K0 A Λ δ θ b| + (5 * A + Λ * b) / δ + δ
    * dist x z ^ 2 / s) / s := by
    rw [le_div_iff₀ hs, mul_comm]; exact habs
  refine h1.trans ?_
  rw [div_le_iff₀ hs]
  have h2 : |K0 A Λ δ θ b| + (5 * A + Λ * b) / δ ≤
      (|K0 A Λ δ θ b| + (5 * A + Λ * b) / δ) / a * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
  have h3 : δ * dist x z ^ 2 / s ≤ δ / a ^ 2 * dist x z ^ 2 * s := by
    rw [div_le_iff₀ hs, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    have hd : 0 ≤ δ * dist x z ^ 2 := by positivity
    have has2 : a ^ 2 ≤ s * s := by nlinarith
    nlinarith
  nlinarith

private theorem gaussianEnvelope_bound {p derivative major d κ B0 B1 : ℝ}
    (major_nonneg : 0 ≤ major) (κ_pos : 0 < κ) (B0_nonneg : 0 ≤ B0) (B1_nonneg : 0 ≤ B1)
    (kernel_bound : p ≤ major * Real.exp (-(κ * d ^ 2)))
    (derivative_bound : |derivative| ≤ p * (B0 + B1 * d ^ 2)) :
    p ≤ major * (1 + B0 + B1 / κ) ∧
      |derivative| ≤ major * (1 + B0 + B1 / κ) := by
  have exp_le_one : Real.exp (-(κ * d ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg κ_pos.le (sq_nonneg d)))
  have square_exp_le : d ^ 2 * Real.exp (-(κ * d ^ 2)) ≤ 1 / κ := by
    rw [le_div_iff₀ κ_pos]
    have exp_bound : κ * d ^ 2 ≤ Real.exp (κ * d ^ 2) := by
      linarith [Real.add_one_le_exp (κ * d ^ 2)]
    have multiplied := mul_le_mul_of_nonneg_right exp_bound (Real.exp_pos (-(κ * d ^ 2))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at multiplied
    calc d ^ 2 * Real.exp (-(κ * d ^ 2)) * κ = κ * d ^ 2 * Real.exp (-(κ * d ^ 2)) := by ring
      _ ≤ 1 := multiplied
  have ratio_nonneg := div_nonneg B1_nonneg κ_pos.le
  constructor
  · exact kernel_bound.trans (mul_le_mul_of_nonneg_left
      (exp_le_one.trans (by linarith)) major_nonneg)
  calc
    |derivative| ≤ p * (B0 + B1 * d ^ 2) := derivative_bound
    _ ≤ major * Real.exp (-(κ * d ^ 2)) * (B0 + B1 * d ^ 2) :=
      mul_le_mul_of_nonneg_right kernel_bound (by positivity)
    _ = major * (B0 * Real.exp (-(κ * d ^ 2)) + B1 * (d ^ 2 * Real.exp (-(κ * d ^ 2)))) :=
      by ring
    _ ≤ major * (B0 * 1 + B1 * (1 / κ)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left exp_le_one B0_nonneg)
          (mul_le_mul_of_nonneg_left square_exp_le B1_nonneg)) major_nonneg
    _ ≤ major * (1 + B0 + B1 / κ) :=
      mul_le_mul_of_nonneg_left (by rw [mul_one, mul_one_div]; linarith) major_nonneg

/-- Domination of `p_s(x,·)` and `∂ₛp_s(x,·)` by `p_{c'}(o,·)` near `(t₀, o)`. -/
lemma dom {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t0 T : ℝ} (ht0 : 0 < t0) (hT : t0 < T) (o : X) :
    ∃ a b c', 0 < a ∧ a < t0 ∧ t0 < b ∧ b < c' ∧ c' < T ∧ ∃ Mb : ℝ,
      ∀ s ∈ Icc a b, ∀ x ∈ closedBall o 1, ∀ z,
        G.p s x z ≤ Mb * G.p c' o z ∧ |G.p' s x z| ≤ Mb * G.p c' o z := by
  obtain ⟨a, ha⟩ : ∃ a, a = t0 / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = t0 + (T - t0) / 4 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = t0 + (T - t0) / 2 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = t0 + 3 * (T - t0) / 4 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  have hab : a < b := by rw [ha, hb]; linarith
  have hbc : b < c := by rw [hb, hc]; linarith
  have hcc : c < c' := by rw [hc, hc']; linarith
  have hb0 : 0 < b := ha0.trans hab
  have hc0 : 0 < c := hb0.trans hbc
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 / b - 1 / c) / (8 * δ) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]; exact div_pos (sub_pos.2 (one_div_lt_one_div_of_lt hb0 hbc)) (by positivity)
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = Real.exp (5 * A / δ * (Real.log c - Real.log a) + Λ * c / δ) :=
    ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ H1, H1 = (c' / c) ^ (A / δ) *
      Real.exp (Λ * (c' - c) / δ + δ * 1 / (4 * (c' - c))) := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = (|K0 A Λ δ θ b| + (5 * A + Λ * b) / δ) / a := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1, B1 = δ / a ^ 2 := ⟨_, rfl⟩
  have hE10 : 0 < E1 := hE1 ▸ Real.exp_pos _
  have hH10 : 0 < H1 := hH1 ▸ mul_pos (Real.rpow_pos_of_pos (div_pos (hc0.trans hcc) hc0) _)
    (Real.exp_pos _)
  have hB00 : 0 ≤ B0 := hB0 ▸ div_nonneg (add_nonneg (abs_nonneg _)
    (div_nonneg (by nlinarith) hδ.le)) ha0.le
  have hB10 : 0 ≤ B1 := hB1 ▸ div_nonneg hδ.le (sq_nonneg _)
  refine ⟨a, b, c', ha0, by rw [ha]; linarith, by rw [hb]; linarith, hbc.trans hcc,
    by rw [hc']; linarith, H1 * E1 * (1 + B0 + B1 / κ), fun s hs x hx z => ?_⟩
  have hs0 : 0 < s := ha0.trans_le hs.1
  have hsc : s ≤ c := hs.2.trans hbc.le
  obtain ⟨d, hd⟩ : ∃ d, d = dist x z := ⟨_, rfl⟩
  -- time comparison
  have htg := G.time_gauss hA hΛ hδ hLY hs0 hsc x z
  rw [← hd] at htg
  have hexp : 5 * A / δ * (Real.log c - Real.log s) + Λ * (c - s) / δ -
      d ^ 2 / (8 * δ) * (1 / s - 1 / c) ≤
      (5 * A / δ * (Real.log c - Real.log a) + Λ * c / δ) + -(κ * d ^ 2) := by
    have hls : Real.log a ≤ Real.log s := Real.log_le_log ha0 hs.1
    have h1 : 5 * A / δ * (Real.log c - Real.log s) ≤ 5 * A / δ * (Real.log c - Real.log a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : Λ * (c - s) / δ ≤ Λ * c / δ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΛ) hδ.le
    have h3 : d ^ 2 / (8 * δ) * (1 / b - 1 / c) ≤ d ^ 2 / (8 * δ) * (1 / s - 1 / c) :=
      mul_le_mul_of_nonneg_left (by have := one_div_le_one_div_of_le hs0 hs.2; linarith)
        (by positivity)
    have e : κ * d ^ 2 = d ^ 2 / (8 * δ) * (1 / b - 1 / c) := by rw [hκ]; ring
    linarith
  have hp1 : G.p s x z ≤ G.p c x z * (E1 * Real.exp (-(κ * d ^ 2))) := by
    refine htg.trans (mul_le_mul_of_nonneg_left ?_ (G.pos c hc0 x z).le)
    rw [hE1, ← Real.exp_add]; exact Real.exp_le_exp.2 hexp
  -- Harnack
  have hhar := G.kernel_harnack_of_LY hδ hLY hc0 hcc x o z
  have hxo : dist x o ^ 2 ≤ 1 := by
    have := mem_closedBall.1 hx
    nlinarith [dist_nonneg (x := x) (y := o)]
  have hp2 : G.p c x z ≤ G.p c' o z * H1 := by
    refine hhar.trans ?_
    rw [hH1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg (G.pos c' (hc0.trans hcc) o z).le
        (Real.rpow_nonneg (div_nonneg (hc0.trans hcc).le hc0.le) _))
    have hcc' : 0 < 4 * (c' - c) := by linarith
    have : δ * dist x o ^ 2 / (4 * (c' - c)) ≤ δ * 1 / (4 * (c' - c)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxo hδ.le) hcc'.le
    linarith
  have hP : G.p s x z ≤ G.p c' o z * H1 * E1 * Real.exp (-(κ * d ^ 2)) := by
    calc G.p s x z ≤ G.p c x z * (E1 * Real.exp (-(κ * d ^ 2))) := hp1
      _ ≤ G.p c' o z * H1 * (E1 * Real.exp (-(κ * d ^ 2))) :=
          mul_le_mul_of_nonneg_right hp2 (by positivity)
      _ = _ := by ring
  have major_nonneg : 0 ≤ G.p c' o z * H1 * E1 := by
    exact mul_nonneg (mul_nonneg (G.pos c' (hc0.trans hcc) o z).le hH10.le) hE10.le
  have derivative_bound := G.deriv_dom hA hΛ hδ hθ hθ4 hθA hLY ha0 hs.1 hs.2 x z
  rw [← hd, ← hB0, ← hB1] at derivative_bound
  obtain ⟨kernel, derivative⟩ :=
    gaussianEnvelope_bound major_nonneg hκ0 hB00 hB10 hP derivative_bound
  constructor
  · convert kernel using 1
    ring
  · convert derivative using 1
    ring

/-- **Proposition `positive`**, Step 2: `u = ∫ p_t(·,z)dμ₀(z)` and `∫ ∂ₜp_t(·,z)dμ₀(z)` are
continuous on `(0,T) × X`, and the latter is the time derivative of the former. -/
theorem positive_regular {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {T : ℝ} (μ₀ : Measure X) (hint : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (G.p t x) μ₀) :
    ContinuousOn (fun q : ℝ × X => ∫ z, G.p q.1 q.2 z ∂μ₀) (Ioo 0 T ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × X => ∫ z, G.p' q.1 q.2 z ∂μ₀) (Ioo 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => ∫ z, G.p s x z ∂μ₀) (∫ z, G.p' t x z ∂μ₀) t := by
  have hp'c : ∀ t > 0, ∀ x, Continuous fun z => G.p' t x z := fun t ht x =>
    G.cont'.comp_continuous (f := fun z : X => (t, x, z)) (by fun_prop)
      fun z => ⟨ht, mem_univ _⟩
  have hjc : ∀ t0 > 0, ∀ (x0 z : X),
      ContinuousAt (fun q : ℝ × X => G.p q.1 q.2 z) (t0, x0) ∧
      ContinuousAt (fun q : ℝ × X => G.p' q.1 q.2 z) (t0, x0) := by
    intro t0 ht0 x0 z
    have hn : Ioi (0 : ℝ) ×ˢ (univ : Set (X × X)) ∈ 𝓝 ((t0, x0, z) : ℝ × X × X) :=
      prod_mem_nhds (Ioi_mem_nhds ht0) univ_mem
    have hf : ContinuousAt (fun q : ℝ × X => ((q.1, q.2, z) : ℝ × X × X)) (t0, x0) := by
      fun_prop
    exact ⟨ContinuousAt.comp (x := (t0, x0)) (G.cont.continuousAt hn) hf,
      ContinuousAt.comp (x := (t0, x0)) (G.cont'.continuousAt hn) hf⟩
  have hcont : ∀ t0 ∈ Ioo 0 T, ∀ x0 : X,
      ContinuousAt (fun q : ℝ × X => ∫ z, G.p q.1 q.2 z ∂μ₀) (t0, x0) ∧
      ContinuousAt (fun q : ℝ × X => ∫ z, G.p' q.1 q.2 z ∂μ₀) (t0, x0) := by
    intro t0 ht0 x0
    obtain ⟨a, b, c', ha0, hat, htb, hbc, hcT, Mb, hdom⟩ :=
      G.dom hA hΛ hδ hθ hθ4 hθA hLY ht0.1 ht0.2 x0
    have hci := (hint c' ⟨ha0.trans (hat.trans (htb.trans hbc)), hcT⟩ x0).const_mul Mb
    have hev : ∀ᶠ q : ℝ × X in 𝓝 (t0, x0), q ∈ Ioo a b ×ˢ ball x0 1 :=
      prod_mem_nhds (Ioo_mem_nhds hat htb) (ball_mem_nhds x0 one_pos)
    have hpos : ∀ᶠ q : ℝ × X in 𝓝 (t0, x0), 0 < q.1 :=
      continuousAt_fst.eventually (lt_mem_nhds ht0.1)
    constructor
    · refine continuousAt_of_dominated (bound := fun z => Mb * G.p c' x0 z) ?_ ?_ hci ?_
      · filter_upwards [hpos] with q hq
        exact (G.p_cont hq q.2).measurable.aestronglyMeasurable
      · filter_upwards [hev] with q hq
        refine ae_of_all _ fun z => ?_
        rw [Real.norm_of_nonneg (G.pos q.1 (ha0.trans hq.1.1) q.2 z).le]
        exact (hdom q.1 (Ioo_subset_Icc_self hq.1) q.2 (ball_subset_closedBall hq.2) z).1
      · exact ae_of_all _ fun z => (hjc t0 ht0.1 x0 z).1
    · refine continuousAt_of_dominated (bound := fun z => Mb * G.p c' x0 z) ?_ ?_ hci ?_
      · filter_upwards [hpos] with q hq
        exact (hp'c q.1 hq q.2).measurable.aestronglyMeasurable
      · filter_upwards [hev] with q hq
        refine ae_of_all _ fun z => ?_
        rw [Real.norm_eq_abs]
        exact (hdom q.1 (Ioo_subset_Icc_self hq.1) q.2 (ball_subset_closedBall hq.2) z).2
      · exact ae_of_all _ fun z => (hjc t0 ht0.1 x0 z).2
  refine ⟨fun q hq => (hcont q.1 hq.1 q.2).1.continuousWithinAt,
    fun q hq => (hcont q.1 hq.1 q.2).2.continuousWithinAt, fun t0 ht0 x0 => ?_⟩
  obtain ⟨a, b, c', ha0, hat, htb, hbc, hcT, Mb, hdom⟩ :=
    G.dom hA hΛ hδ hθ hθ4 hθA hLY ht0.1 ht0.2 x0
  have hci := (hint c' ⟨ha0.trans (hat.trans (htb.trans hbc)), hcT⟩ x0).const_mul Mb
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ₀) (x₀ := t0)
    (F := fun s z => G.p s x0 z) (F' := fun s z => G.p' s x0 z)
    (bound := fun z => Mb * G.p c' x0 z) (Ioo_mem_nhds hat htb)
    ((eventually_gt_nhds ht0.1).mono fun s hs => (G.p_cont hs x0).measurable.aestronglyMeasurable)
    (hint t0 ht0 x0) (hp'c t0 ht0.1 x0).measurable.aestronglyMeasurable
    (ae_of_all _ fun z s hs => by
      rw [Real.norm_eq_abs]
      exact (hdom s (Ioo_subset_Icc_self hs) x0 (mem_closedBall_self zero_le_one) z).2)
    hci (ae_of_all _ fun z s hs => G.hasDerivAt s (ha0.trans hs.1) x0 z)
  exact key.2

/-- **Proposition `positive`** (Steps 2–3): every `u(t,x) = ∫ p_t(x,z) dμ₀(z)` with `μ₀ ≠ 0`,
finite on `(0,T) × X`, satisfies the Li–Yau inequality with the kernel's constants. -/
theorem positive_LY_of_rep {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {T : ℝ} (μ₀ : Measure X) (hμ₀ : μ₀ ≠ 0) (hint : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (G.p t x) μ₀) :
    ∀ t ∈ Ioo 0 T, G.Floc univ (fun x => Real.log (∫ z, G.p t x z ∂μ₀)) ∧
      ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (∫ z, G.p t x z ∂μ₀)) y ≤
        δ * ((∫ z, G.p' t y z ∂μ₀) / ∫ z, G.p t y z ∂μ₀) + Λ + A / t := by
  obtain ⟨h1, h2, h3⟩ := G.positive_regular hA hΛ hδ hθ hθ4 hθA hLY μ₀ hint
  exact HeatKernelSpace.positive_LY G.toHeatKernelSpace hδ hLY μ₀ hμ₀ hint
    (fun t x => ∫ z, G.p' t x z ∂μ₀) h1 h2 h3

end EntropyKernel

end LiYau
