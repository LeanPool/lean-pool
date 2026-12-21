/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.CylindricalSobolevIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Cylindrical sobolev -/

@[expose] public section

/-!
# Gaussian Sobolev calculus

Exports the eight cylindrical-core Sobolev providers and proves the unbounded
exponential, logarithm and product rules by graph limits; pinned ZH-E6 §7.5.
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff Convolution

namespace GaussianAnalysis.GaussianSobolev

/-- Exponentiation through smooth bounded truncations and graph closure; pinned ZH-E6 §7.5, (16). -/
theorem exponential_provider {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (f : Ω → ℝ) (D : Ω → H)
    (hf : has_malliavin_derivative P W f D) (he : MemLp (fun s => Real.exp (f s)) 2 P)
    (hDe : MemLp (fun s => Real.exp (f s) • D s) 2 P) :
    has_malliavin_derivative P W (fun s => Real.exp (f s))
      (fun s => Real.exp (f s) • D s) := by
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let q (n : ℕ) (x : ℝ) := Real.exp x / (1 + r n * Real.exp x)
  have hp (n : ℕ) (x : ℝ) : 0 < 1 + r n * Real.exp x := by positivity
  have h1 (n : ℕ) (x : ℝ) : 1 ≤ 1 + r n * Real.exp x :=
    le_add_of_nonneg_right (mul_nonneg (hr n).le (Real.exp_pos x).le)
  have hd (n : ℕ) (x : ℝ) : deriv (q n) x = Real.exp x / (1 + r n * Real.exp x)^2 := by
    have hden : HasDerivAt (fun y => 1 + r n * Real.exp y) (r n * Real.exp x) x :=
      ((Real.hasDerivAt_exp x).const_mul (r n)).const_add 1
    have ht := (Real.hasDerivAt_exp x).fun_div hden (hp n x).ne'
    have hc : (Real.exp x * (1 + r n * Real.exp x) - Real.exp x * (r n * Real.exp x)) = Real.exp x
      := by ring
    simpa only [q, hc] using ht.deriv
  have hq (n : ℕ) : ContDiff ℝ 1 (q n) := Real.contDiff_exp.div
    (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)) (fun x => (hp n x).ne')
  have hvb (n : ℕ) (x : ℝ) : 0 ≤ q n x ∧ q n x ≤ Real.exp x :=
    ⟨div_nonneg (Real.exp_pos x).le (hp n x).le, div_le_self (Real.exp_pos x).le (h1 n x)⟩
  have hdb (n : ℕ) (x : ℝ) : 0 ≤ deriv (q n) x ∧ deriv (q n) x ≤ Real.exp x ∧ deriv (q n) x
    ≤ (r n)⁻¹ := by
    rw [hd]
    have hle : Real.exp x / (1 + r n * Real.exp x)^2 ≤ q n x := by
      apply div_le_div_of_nonneg_left (Real.exp_pos x).le (hp n x)
      simpa only [pow_two] using le_mul_of_one_le_left (hp n x).le (h1 n x)
    refine ⟨div_nonneg (Real.exp_pos x).le (sq_nonneg _), hle.trans (hvb n x).2, hle.trans ?_⟩
    rw [← one_div (r n)]
    change Real.exp x / (1 + r n * Real.exp x) ≤ 1 / r n
    apply (div_le_div_iff₀ (hp n x) (hr n)).mpr
    simp only [one_mul]
    linarith only [show 0 ≤ r n * Real.exp x from by positivity]
  have hn (n : ℕ) : has_malliavin_derivative P W (fun s => q n (f s)) (fun s => deriv (q n) (f s) •
    D s) :=
    scalar_chain P W hW f D hf (q n) (hq n) ⟨(r n)⁻¹, fun x => by
      rw [Real.norm_of_nonneg (hdb n x).1]; exact (hdb n x).2.2⟩
  have htl (x : ℝ) : Tendsto (fun n => q n x) atTop (𝓝 (Real.exp x)) ∧
      Tendsto (fun n => deriv (q n) x) atTop (𝓝 (Real.exp x)) := by
    have ht : Tendsto r atTop (𝓝 0) := by simpa only [r, one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add (ht.mul_const (Real.exp x))
    constructor
    · simpa only [q, mul_zero, zero_mul, add_zero, div_one, Pi.div_def] using
        (tendsto_const_nhds (x := Real.exp x)).div hden (by norm_num)
    · simpa only [hd, zero_mul, add_zero, one_pow, div_one, Pi.div_def] using
        (tendsto_const_nhds (x := Real.exp x)).div (hden.pow 2) (by norm_num)
  have hv : Tendsto (fun n => eLpNorm (fun s => q n (f s) - Real.exp (f s)) 2 P) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_dominated _ (fun s => 2 * Real.exp (f s))
      (fun n => (hn n).1.aestronglyMeasurable.sub he.aestronglyMeasurable) (he.const_mul 2)
    · intro n
      apply Eventually.of_forall
      intro s
      calc
        ‖q n (f s) - Real.exp (f s)‖ ≤ ‖q n (f s)‖ + ‖Real.exp (f s)‖ := norm_sub_le _ _
        _ ≤ Real.exp (f s) + Real.exp (f s) := by
          rw [Real.norm_of_nonneg (hvb n _).1, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact add_le_add (hvb n _).2 le_rfl
        _ = ‖2 * Real.exp (f s)‖ := by rw [Real.norm_of_nonneg (by positivity)]; ring
    · exact Eventually.of_forall fun s => by
        change Tendsto (fun n => q n (f s) - Real.exp (f s)) atTop (𝓝 0)
        simpa only [sub_self] using (htl (f s)).1.sub (tendsto_const_nhds (x := Real.exp (f s)))
  have hdlim : Tendsto (fun n => eLpNorm (fun s => deriv (q n) (f s) • D s - Real.exp (f s) • D s) 2
    P) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_dominated _ (fun s => 2 * ‖Real.exp (f s) • D s‖)
      (fun n => (hn n).2.1.aestronglyMeasurable.sub hDe.aestronglyMeasurable) (hDe.norm.const_mul 2)
    · intro n
      apply Eventually.of_forall
      intro s
      have hb : ‖deriv (q n) (f s) • D s‖ ≤ ‖Real.exp (f s) • D s‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hdb n _).1, Real.norm_of_nonneg (Real.exp_pos
          _).le]
        exact mul_le_mul_of_nonneg_right (hdb n _).2.1 (norm_nonneg _)
      calc
        ‖deriv (q n) (f s) • D s - Real.exp (f s) • D s‖ ≤ ‖deriv (q n) (f s) • D s‖ + ‖Real.exp (f
          s) • D s‖ := norm_sub_le _ _
        _ ≤ ‖Real.exp (f s) • D s‖ + ‖Real.exp (f s) • D s‖ := add_le_add hb le_rfl
        _ = ‖2 * ‖Real.exp (f s) • D s‖‖ := by rw [Real.norm_of_nonneg (by positivity)]; ring
    · exact Eventually.of_forall fun s => by
        change Tendsto (fun n => deriv (q n) (f s) • D s - Real.exp (f s) • D s) atTop (𝓝 0)
        simpa only [sub_self] using ((htl (f s)).2.smul_const (D s)).sub
          (tendsto_const_nhds (x := Real.exp (f s) • D s))
  exact closed_graph_provider P W hW _ _ hn _ _ he hDe hv hdlim


/-- A bounded-derivative extension of the shifted logarithm; pinned ZH-E6 §7.5, proof of (15). -/
theorem log_regularization (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧ (∀ x, 0 ≤ deriv q x ∧ deriv q x ≤ δ⁻¹) ∧
      ∀ x, 0 ≤ x → q x = Real.log (x + δ) ∧ deriv q x = (x + δ)⁻¹ := by
  let d (x : ℝ) := (δ + max x 0)⁻¹
  have hp (x : ℝ) : 0 < δ + max x 0 := add_pos_of_pos_of_nonneg hδ (le_max_right _ _)
  have hc : Continuous d := (continuous_const.add (continuous_id.max continuous_const)).inv₀ (fun x
    => (hp x).ne')
  let q (x : ℝ) := Real.log δ +
    let u : {u : ℝ → ℝ // IntervalIntegrable u volume 0 x} := ⟨d, hc.intervalIntegrable 0 x⟩
    ∫ t in 0..x, u.val t
  have hd (x : ℝ) : HasDerivAt q (d x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (Real.log δ)
  have hd' : deriv q = d := funext fun x => (hd x).deriv
  refine ⟨q, contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, by rw [hd']; exact hc⟩,
    ?_, ?_⟩
  · intro x
    rw [hd']
    exact ⟨inv_nonneg.mpr (hp x).le, inv_anti₀ hδ (le_add_of_nonneg_right (le_max_right _ _))⟩
  · intro x hx
    have he : (∫ t in 0..x, d t) = Real.log (x + δ) - Real.log δ := by
      convert intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => Real.log (t + δ)) (f' := d) _ (hc.intervalIntegrable 0 x) using 1
      · simp only [zero_add]
      intro t ht
      have ht0 : 0 ≤ t := (show t ∈ Set.Icc 0 x from by simpa only [Set.uIcc_of_le hx] using ht).1
      simpa only [d, max_eq_left ht0, add_comm, one_div, id_eq] using
        ((hasDerivAt_id t).add_const δ).log (add_pos_of_nonneg_of_pos ht0 hδ).ne'
    constructor
    · change Real.log δ + (∫ t in 0..x, d t) = _
      rw [he]
      ring
    · rw [hd']
      simp only [d, max_eq_left hx, add_comm]
/-- The logarithmic derivative on the positive domain, obtained by shifted logarithms and graph
closure; pinned ZH-E6 §7.5, (15). -/
theorem logarithm_provider {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (f : Ω → ℝ) (D : Ω → H)
    (hf : has_malliavin_derivative P W f D) (hp : ∀ᵐ s ∂P, 0 < f s)
    (hl : MemLp (fun s => Real.log (f s)) 2 P) (hDl : MemLp (fun s => (f s)⁻¹ • D s) 2 P) :
    has_malliavin_derivative P W (fun s => Real.log (f s)) (fun s => (f s)⁻¹ • D s) := by
  have := hW.2.1.isProbabilityMeasure
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr1 (n : ℕ) : r n ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hrt : Tendsto r atTop (𝓝 0) := by simpa only [r, one_div] using
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- Apply the bounded-derivative chain rule to global extensions of the shifted logarithm.
  choose q hq hqb hqp using fun n => log_regularization (r n) (hr n)
  have hn (n : ℕ) : has_malliavin_derivative P W (fun s => q n (f s)) (fun s => deriv (q n) (f s) •
    D s) :=
    scalar_chain P W hW f D hf (q n) (hq n) ⟨(r n)⁻¹, fun x => by
      rw [Real.norm_of_nonneg (hqb n x).1]; exact (hqb n x).2⟩
  have hval (n : ℕ) (x : ℝ) (hx : 0 < x) : ‖q n x‖ ≤ ‖Real.log x‖ + ‖x‖ + 1 := by
    rw [(hqp n x hx.le).1, Real.norm_eq_abs]
    have hlo : Real.log x ≤ Real.log (x + r n) := Real.log_le_log hx (le_add_of_nonneg_right (hr
      n).le)
    have hhi : Real.log (x + r n) ≤ x + 1 := (Real.log_le_self (by positivity)).trans (add_le_add
      le_rfl (hr1 n))
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi, neg_abs_le (Real.log x), le_abs_self (Real.log x),
      le_abs_self x, norm_nonneg x, Real.norm_eq_abs (Real.log x), Real.norm_eq_abs x]
  have hder (n : ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ deriv (q n) x ∧ deriv (q n) x ≤ x⁻¹ := by
    rw [(hqp n x hx.le).2]
    exact ⟨inv_nonneg.mpr (by positivity), inv_anti₀ hx (le_add_of_nonneg_right (hr n).le)⟩
  have hvt (x : ℝ) (hx : 0 < x) : Tendsto (fun n => q n x) atTop (𝓝 (Real.log x)) := by
    have harg : Tendsto (fun n => x + r n) atTop (𝓝 x) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hrt
    have ht := (Real.continuousAt_log hx.ne').tendsto.comp harg
    simpa only [add_zero, hqp _ x hx.le |>.1, Function.comp_def] using ht
  have hdt (x : ℝ) (hx : 0 < x) : Tendsto (fun n => deriv (q n) x) atTop (𝓝 x⁻¹) := by
    have ht := ((tendsto_const_nhds (x := x)).add hrt).inv₀ (by simpa only [add_zero] using hx.ne')
    simpa only [add_zero, hqp _ x hx.le |>.2] using ht
  -- The positive-domain estimates give convergence of both graph coordinates.
  have hv : Tendsto (fun n => eLpNorm (fun s => q n (f s) - Real.log (f s)) 2 P) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_dominated _ (fun s => 2 * ‖Real.log (f s)‖ + ‖f s‖ + 1)
      (fun n => (hn n).1.aestronglyMeasurable.sub hl.aestronglyMeasurable)
      (((hl.norm.const_mul 2).add hf.1.norm).add (memLp_const 1))
    · intro n
      filter_upwards [hp] with s hs
      calc
        ‖q n (f s) - Real.log (f s)‖ ≤ ‖q n (f s)‖ + ‖Real.log (f s)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖Real.log (f s)‖ + ‖f s‖ + 1 := by linarith only [hval n (f s) hs]
        _ = ‖2 * ‖Real.log (f s)‖ + ‖f s‖ + 1‖ := (Real.norm_of_nonneg (by positivity)).symm
    · filter_upwards [hp] with s hs
      change Tendsto (fun n => q n (f s) - Real.log (f s)) atTop (𝓝 0)
      simpa only [sub_self] using (hvt (f s) hs).sub (tendsto_const_nhds (x := Real.log (f s)))
  have hdlim : Tendsto (fun n => eLpNorm (fun s => deriv (q n) (f s) • D s - (f s)⁻¹ • D s) 2 P)
    atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_dominated _ (fun s => 2 * ‖(f s)⁻¹ • D s‖)
      (fun n => (hn n).2.1.aestronglyMeasurable.sub hDl.aestronglyMeasurable) (hDl.norm.const_mul 2)
    · intro n
      filter_upwards [hp] with s hs
      have hb : ‖deriv (q n) (f s) • D s‖ ≤ ‖(f s)⁻¹ • D s‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hder n _ hs).1, Real.norm_of_nonneg
          (inv_nonneg.mpr hs.le)]
        exact mul_le_mul_of_nonneg_right (hder n _ hs).2 (norm_nonneg _)
      calc
        ‖deriv (q n) (f s) • D s - (f s)⁻¹ • D s‖ ≤ ‖deriv (q n) (f s) • D s‖ + ‖(f s)⁻¹ • D s‖
          := norm_sub_le _ _
        _ ≤ ‖(f s)⁻¹ • D s‖ + ‖(f s)⁻¹ • D s‖ := add_le_add hb le_rfl
        _ = ‖2 * ‖(f s)⁻¹ • D s‖‖ := by
          rw [Real.norm_of_nonneg (show 0 ≤ 2 * ‖(f s)⁻¹ • D s‖ from by positivity)]
          ring
    · filter_upwards [hp] with s hs
      change Tendsto (fun n => deriv (q n) (f s) • D s - (f s)⁻¹ • D s) atTop (𝓝 0)
      simpa only [sub_self] using ((hdt (f s) hs).smul_const (D s)).sub
        (tendsto_const_nhds (x := (f s)⁻¹ • D s))
  exact closed_graph_provider P W hW _ _ hn _ _ hl hDl hv hdlim

/-- Smooth bounded truncations with contractive values and derivatives; pinned ZH-E6 §7.5, product
approximation before (17). -/
theorem smooth_bounded_truncations : ∃ a : ℕ → ℝ → ℝ,
    (∀ n, ContDiff ℝ 1 (a n) ∧ (∃ K : ℝ, ∀ x, ‖a n x‖ ≤ K) ∧
      (∀ x, ‖a n x‖ ≤ ‖x‖) ∧ ∀ x, ‖deriv (a n) x‖ ≤ 1) ∧
      ∀ x, Tendsto (fun n => a n x) atTop (𝓝 x) ∧ Tendsto (fun n => deriv (a n) x) atTop (𝓝 1) := by
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr1 (n : ℕ) : r n ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  let a (n : ℕ) (x : ℝ) := x / (1 + r n * x^2)
  have hp (n : ℕ) (x : ℝ) : 0 < 1 + r n * x^2 := by positivity
  have h1 (n : ℕ) (x : ℝ) : 1 ≤ 1 + r n * x^2 := le_add_of_nonneg_right (mul_nonneg (hr n).le
    (sq_nonneg x))
  have hd (n : ℕ) (x : ℝ) : deriv (a n) x = (1 - r n * x^2) / (1 + r n * x^2)^2 := by
    have ht : HasDerivAt (fun y => 1 + r n * y^2) (r n * (2 * x)) x := by
      simpa only [Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat] using ((hasDerivAt_pow 2
        x).const_mul (r n)).const_add 1
    have hq := (hasDerivAt_id x).fun_div ht (hp n x).ne'
    have he : 1 * (1 + r n * x^2) - x * (r n * (2 * x)) = 1 - r n * x^2 := by ring
    simpa only [a, id_eq, he] using hq.deriv
  have hs (n : ℕ) : ContDiff ℝ 1 (a n) := contDiff_id.div
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))) (fun x => (hp n x).ne')
  have hval (n : ℕ) (x : ℝ) : ‖a n x‖ ≤ ‖x‖ := by
    change ‖x / (1 + r n * x^2)‖ ≤ ‖x‖
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp n x), Real.norm_eq_abs]
    exact div_le_self (abs_nonneg _) (h1 n x)
  have hbound (n : ℕ) (x : ℝ) : ‖a n x‖ ≤ (r n)⁻¹ := by
    change ‖x / (1 + r n * x^2)‖ ≤ (r n)⁻¹
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp n x), ← one_div (r n)]
    apply (div_le_div_iff₀ (hp n x) (hr n)).mpr
    have habs : |x| ≤ 1 + x^2 := by nlinarith only [sq_nonneg (|x| - 1), sq_abs x]
    have hb := mul_le_mul_of_nonneg_left habs (hr n).le
    nlinarith only [hb, hr1 n]
  have hder (n : ℕ) (x : ℝ) : ‖deriv (a n) x‖ ≤ 1 := by
    rw [hd, Real.norm_eq_abs, abs_div]
    rw [show |(1 + r n * x^2)^2| = (1 + r n * x^2)^2 from abs_of_nonneg (sq_nonneg _)]
    apply (div_le_one₀ (sq_pos_of_pos (hp n x))).mpr
    have ht : 0 ≤ r n * x^2 := mul_nonneg (hr n).le (sq_nonneg x)
    have habs : |1 - r n * x^2| ≤ 1 + r n * x^2 := abs_le.mpr ⟨by linarith only [ht], by linarith
      only [ht]⟩
    exact habs.trans (by simpa only [pow_two] using le_mul_of_one_le_left (hp n x).le (h1 n x))
  refine ⟨a, fun n => ⟨hs n, ⟨(r n)⁻¹, hbound n⟩, hval n, hder n⟩, ?_⟩
  intro x
  have ht : Tendsto r atTop (𝓝 0) := by simpa only [r, one_div] using
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hdent := (tendsto_const_nhds (x := (1 : ℝ))).add (ht.mul_const (x^2))
  constructor
  · simpa only [a, zero_mul, add_zero, div_one, Pi.div_def] using
      (tendsto_const_nhds (x := x)).div hdent (by norm_num)
  · simpa only [hd, zero_mul, sub_zero, add_zero, one_pow, div_one, Pi.div_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.mul_const (x^2))).div (hdent.pow 2) (by norm_num)
/-- The product rule under the separate absolute derivative majorant; pinned ZH-E6 §7.5, (17). -/
theorem product_provider {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (f g : Ω → ℝ) (Df Dg : Ω → H)
    (hf : has_malliavin_derivative P W f Df) (hg : has_malliavin_derivative P W g Dg)
    (hp : MemLp (fun s => f s * g s) 2 P)
    (hDp : MemLp (fun s => |g s| * ‖Df s‖ + |f s| * ‖Dg s‖) 2 P) :
    has_malliavin_derivative P W (fun s => f s * g s)
      (fun s => g s • Df s + f s • Dg s) := by
  classical
  -- Truncate both factors with contractive smooth bounded functions.
  obtain ⟨a, ha, hat⟩ := smooth_bounded_truncations
  choose K hK using fun n => (ha n).2.1
  have hK0 (n : ℕ) : 0 ≤ K n := (norm_nonneg _).trans (hK n 0)
  let q (n : ℕ) (x : Fin 2 → ℝ) := a n (x 0) * a n (x 1)
  have hq (n : ℕ) : ContDiff ℝ 1 (q n) :=
    ((ha n).1.comp (contDiff_pi.mp contDiff_id 0)).mul ((ha n).1.comp (contDiff_pi.mp contDiff_id
      1))
  have hdq (n : ℕ) (x : Fin 2 → ℝ) : fderiv ℝ (q n) x =
      (a n (x 0) * deriv (a n) (x 1)) • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
      (a n (x 1) * deriv (a n) (x 0)) • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) := by
    have h0 := ((ha n).1.differentiable one_ne_zero (x 0)).hasDerivAt.comp_hasFDerivAt x
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have h1 := ((ha n).1.differentiable one_ne_zero (x 1)).hasDerivAt.comp_hasFDerivAt x
      (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    simpa only [q, Function.comp_def, ContinuousLinearMap.proj_apply, smul_smul, smul_eq_mul] using
      (h0.fun_mul h1).fderiv
  have hqb (n : ℕ) (x : Fin 2 → ℝ) : ‖fderiv ℝ (q n) x‖ ≤ 2 * K n := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (hK0 n))
    intro v
    rw [hdq]
    change ‖a n (x 0) * deriv (a n) (x 1) * v 1 + a n (x 1) * deriv (a n) (x 0) * v 0‖ ≤ _
    have hterm (y z : ℝ) (i : Fin 2) :
        ‖a n y‖ * ‖deriv (a n) z‖ * ‖v i‖ ≤ K n * 1 * ‖v‖ :=
      mul_le_mul (mul_le_mul (hK n y) ((ha n).2.2.2 z) (norm_nonneg _) (hK0 n))
        (norm_le_pi_norm v i) (norm_nonneg _) (mul_nonneg (hK0 n) zero_le_one)
    calc
      _ ≤ ‖a n (x 0)‖ * ‖deriv (a n) (x 1)‖ * ‖v 1‖ + ‖a n (x 1)‖ * ‖deriv (a n) (x 0)‖ * ‖v 0‖
        := by
        simpa only [norm_mul] using norm_add_le (a n (x 0) * deriv (a n) (x 1) * v 1) (a n (x 1) *
          deriv (a n) (x 0) * v 0)
      _ ≤ K n * 1 * ‖v‖ + K n * 1 * ‖v‖ := by
        exact add_le_add (hterm (x 0) (x 1) 1) (hterm (x 1) (x 0) 0)
      _ = (2 * K n) * ‖v‖ := by ring
  let Q (n : ℕ) : BoundedGradientTest 2 := ⟨q n, hq n, 2 * K n, hqb n⟩
  let V (n : ℕ) (s : Ω) := (a n (g s) * deriv (a n) (f s)) • Df s +
    (a n (f s) * deriv (a n) (g s)) • Dg s
  let U (s : Ω) := g s • Df s + f s • Dg s
  let G (s : Ω) := |g s| * ‖Df s‖ + |f s| * ‖Dg s‖
  -- The bounded-gradient two-variable chain rule gives the bounded product rule.
  have hn (n : ℕ) : has_malliavin_derivative P W (fun s => a n (f s) * a n (g s)) (V n) := by
    have ht := chain_provider P W hW ![f, g] ![Df, Dg] (fun j => by
      fin_cases j
      · exact hf
      · exact hg) (Q n)
    simpa only [Q, q, testPartial, Fin.sum_univ_two, hdq, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_zero, mul_one, add_zero,
        zero_add, V] using ht
  have hUb (s : Ω) : ‖U s‖ ≤ G s := by
    simpa only [U, G, norm_smul, Real.norm_eq_abs] using norm_add_le (g s • Df s) (f s • Dg s)
  have hU : MemLp U 2 P := hDp.mono'
    ((hg.1.aestronglyMeasurable.smul hf.2.1.aestronglyMeasurable).add
      (hf.1.aestronglyMeasurable.smul hg.2.1.aestronglyMeasurable)) (Eventually.of_forall hUb)
  have hVb (n : ℕ) (s : Ω) : ‖V n s‖ ≤ G s := by
    calc
      ‖V n s‖ ≤ ‖a n (g s)‖ * ‖deriv (a n) (f s)‖ * ‖Df s‖ +
          ‖a n (f s)‖ * ‖deriv (a n) (g s)‖ * ‖Dg s‖ := by
        simpa only [V, norm_smul, norm_mul] using norm_add_le
          ((a n (g s) * deriv (a n) (f s)) • Df s) ((a n (f s) * deriv (a n) (g s)) • Dg s)
      _ ≤ ‖g s‖ * 1 * ‖Df s‖ + ‖f s‖ * 1 * ‖Dg s‖ := by
        gcongr
        · exact (ha n).2.2.1 _
        · exact (ha n).2.2.2 _
        · exact (ha n).2.2.1 _
        · exact (ha n).2.2.2 _
      _ = G s := by simp only [G, mul_one, Real.norm_eq_abs]
  -- Separate absolute derivative bounds dominate the two graph limits.
  have hv : Tendsto (fun n => eLpNorm (fun s => a n (f s) * a n (g s) - f s * g s) 2 P) atTop (𝓝 0)
    := by
    apply tendsto_eLpNorm_two_of_dominated _ (fun s => 2 * ‖f s * g s‖)
      (fun n => (hn n).1.aestronglyMeasurable.sub hp.aestronglyMeasurable) (hp.norm.const_mul 2)
    · intro n
      apply Eventually.of_forall
      intro s
      have hb : ‖a n (f s) * a n (g s)‖ ≤ ‖f s * g s‖ := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul ((ha n).2.2.1 _) ((ha n).2.2.1 _) (norm_nonneg _) (norm_nonneg _)
      calc
        _ ≤ ‖a n (f s) * a n (g s)‖ + ‖f s * g s‖ := norm_sub_le _ _
        _ ≤ ‖f s * g s‖ + ‖f s * g s‖ := add_le_add hb le_rfl
        _ = ‖2 * ‖f s * g s‖‖ := by
          rw [Real.norm_of_nonneg (show 0 ≤ 2 * ‖f s * g s‖ by positivity)]
          ring
    · exact Eventually.of_forall fun s => by
        change Tendsto (fun n => a n (f s) * a n (g s) - f s * g s) atTop (𝓝 0)
        simpa only [sub_self, Pi.mul_def] using ((hat (f s)).1.mul (hat (g s)).1).sub
          (tendsto_const_nhds (x := f s * g s))
  have hd : Tendsto (fun n => eLpNorm (fun s => V n s - U s) 2 P) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_dominated _ (fun s => 2 * G s)
      (fun n => (hn n).2.1.aestronglyMeasurable.sub hU.aestronglyMeasurable) (hDp.const_mul 2)
    · intro n
      apply Eventually.of_forall
      intro s
      calc
        ‖V n s - U s‖ ≤ ‖V n s‖ + ‖U s‖ := norm_sub_le _ _
        _ ≤ G s + G s := add_le_add (hVb n s) (hUb s)
        _ = ‖2 * G s‖ := by
          have hG : 0 ≤ 2 * G s := by
            dsimp [G]
            positivity
          rw [Real.norm_of_nonneg hG]
          ring
    · exact Eventually.of_forall fun s => by
        have ht := (((hat (g s)).1.mul (hat (f s)).2).smul_const (Df s)).add
          (((hat (f s)).1.mul (hat (g s)).2).smul_const (Dg s))
        change Tendsto (fun n => V n s - U s) atTop (𝓝 0)
        simpa only [V, U, mul_one, Pi.mul_def, sub_self]
          using ht.sub (tendsto_const_nhds (x := U s))
  exact closed_graph_provider P W hW _ _ hn _ U hp hU hv hd

end GaussianAnalysis.GaussianSobolev
