/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import LeanPool.BBLWealth.GrowthRate
public import LeanPool.BBLWealth.Spectral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Upstream: https://github.com/alexisakira/BBL-lean
Commit: f4f821850156143ea9b523378f3431f5a2ceb331
-/

/-!
# Theorem 2: relative wealth

Let `W_n = E[a_n]` be aggregate (mean) wealth, `x_n = a_n / W_n` relative wealth,
`D = diag(R(z)^T)` and `λ = ρ(P D)`. `Economy.Assumptions.theorem_2` is Theorem 2 as stated in the
paper: under the conditions of Theorem 1, if `P` has strictly positive diagonal entries, `R(z)` is
nonconstant and `0 < E[a_0] < ∞`, then

* `lim log W_n / n = log λ > T ∑ ϖ log R = lim log a_n / n` almost surely (9);
* `x_n → 0` almost surely, although `E[x_n] = 1` for every `n`;
* for every `p ∈ (0, 1)`, the wealth share of the richest fraction `p` converges to one.

The steps are `exists_pos_eigenvector_mul_diagonal` (`PDv = λv`), `sum_log_lt_log_specRad`
(strict Jensen), `Assumptions.meanWealth_bounds` and `tendsto_log_div_of_bounds` (growth of
`W_n`), and `tendsto_topShare`. `theorem_2_general` allows type-specific lifetimes `T(z)`, with
`G(z) = R(z)^{T(z)}` in place of `R(z)^T`.

The wealth share of the richest fraction `p` is `topShare μ x p`, the supremum of `E[x 1_B]` over
events `B` of probability at most `p`; for an atomless distribution this is the usual
`∫_{1-p}^1 F^{-1}(u) du`.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset Real Matrix
open scoped ENNReal

namespace BBL

/-! ### Real-analysis lemmas -/

/-- If `W_n ≤ C λ^n` eventually and, for every `ε ∈ (0, 1)`, `W_n ≥ c ((1-ε)λ)^n` eventually
with `c > 0`, then `log W_n / n → log λ`. -/
lemma tendsto_log_div_of_bounds {W : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hup : ∃ C, ∀ᶠ n in atTop, W n ≤ C * lam ^ n)
    (hlow : ∀ ε, 0 < ε → ε < 1 → ∃ c, 0 < c ∧ ∀ᶠ n in atTop, c * ((1 - ε) * lam) ^ n ≤ W n) :
    Tendsto (fun n : ℕ => log (W n) / n) atTop (𝓝 (log lam)) := by
  have hWpos : ∀ᶠ n in atTop, 0 < W n := by
    obtain ⟨c, hc, hn⟩ := hlow (1 / 2) (by norm_num) (by norm_num)
    filter_upwards [hn] with n hn
    exact lt_of_lt_of_le (mul_pos hc (pow_pos (by positivity) n)) hn
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower bound
    set a' := (a + log lam) / 2
    set ε := 1 - exp (a' - log lam)
    have hε0 : 0 < ε := by
      have : exp (a' - log lam) < 1 := exp_lt_one_iff.2 (by simp only [a']; linarith)
      simp only [ε]; linarith
    have hε1 : ε < 1 := by simp only [ε]; linarith [exp_pos (a' - log lam)]
    obtain ⟨c, hc, hn⟩ := hlow ε hε0 hε1
    have hq : (1 - ε) * lam = exp a' := by
      simp only [ε, sub_sub_cancel]
      rw [exp_sub, exp_log hlam]; field_simp
    have hlim : Tendsto (fun n : ℕ => log c / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hev := (tendsto_order.1 hlim).1 (a - a') (by simp only [a']; linarith)
    filter_upwards [hn, hev, eventually_gt_atTop 0] with n hn hev hn0
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    rw [hq, ← exp_natCast_mul] at hn
    have h1 : log c + n * a' ≤ log (W n) := by
      have := log_le_log (by positivity) hn
      rwa [log_mul hc.ne' (exp_pos _).ne', log_exp] at this
    rw [lt_div_iff₀ hnpos]
    rw [lt_div_iff₀ hnpos] at hev
    nlinarith
  · -- upper bound
    obtain ⟨C, hC⟩ := hup
    have hlim : Tendsto (fun n : ℕ => log C / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hev := (tendsto_order.1 hlim).2 (b - log lam) (by linarith)
    filter_upwards [hC, hWpos, hev, eventually_gt_atTop 0] with n hC hW hev hn0
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hCpos : 0 < C := by
      by_contra h
      have : C * lam ^ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
      linarith
    have h1 : log (W n) ≤ log C + n * log lam := by
      have := log_le_log hW hC
      rwa [log_mul hCpos.ne' (by positivity), log_pow] at this
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hnpos] at hev
    nlinarith

/-- If `x_n > 0` and `log x_n / n → L < 0`, then `x_n → 0`. -/
lemma tendsto_zero_of_log_div {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) {L : ℝ} (hL : L < 0)
    (h : Tendsto (fun n : ℕ => log (x n) / n) atTop (𝓝 L)) : Tendsto x atTop (𝓝 0) := by
  have hev := (tendsto_order.1 h).2 (L / 2) (by linarith)
  have hexp : Tendsto (fun n : ℕ => exp (L / 2 * n)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
  refine squeeze_zero' (Eventually.of_forall fun n => (hx n).le) ?_ hexp
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [div_lt_iff₀ hnpos] at hn
  rw [← exp_log (hx n)]
  exact exp_le_exp.2 (by linarith)

/-! ### Top wealth shares -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The wealth share of the richest fraction `p` of a population with relative wealth `x`
(`E[x] = 1`): the largest `E[x 1_B]` over events `B` with `μ(B) ≤ p`. -/
noncomputable def topShare (μ : Measure Ω) (x : Ω → ℝ) (p : ℝ) : ℝ :=
  sSup ((fun B => ∫ ω in B, x ω ∂μ) '' {B | MeasurableSet B ∧ μ B ≤ ENNReal.ofReal p})

/-- If `x_n ≥ 0`, `E[x_n] = 1` and `x_n → 0` almost surely, then every top share converges
to one. -/
theorem tendsto_topShare {μ : Measure Ω} [IsProbabilityMeasure μ] {x : ℕ → Ω → ℝ}
    (hxm : ∀ n, Measurable (x n)) (hxi : ∀ n, Integrable (x n) μ) (hx0 : ∀ n ω, 0 ≤ x n ω)
    (hx1 : ∀ n, ∫ ω, x n ω ∂μ = 1) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p) : Tendsto (fun n => topShare μ (x n) p) atTop (𝓝 1) := by
  have hne : ∀ n, ((fun B => ∫ ω in B, x n ω ∂μ) ''
      {B | MeasurableSet B ∧ μ B ≤ ENNReal.ofReal p}).Nonempty :=
    fun n => ⟨_, ∅, ⟨MeasurableSet.empty, by simp⟩, rfl⟩
  have hbdd : ∀ n, ∀ y ∈ (fun B => ∫ ω in B, x n ω ∂μ) ''
      {B | MeasurableSet B ∧ μ B ≤ ENNReal.ofReal p}, y ≤ 1 := by
    rintro n _ ⟨B, -, rfl⟩
    rw [← hx1 n]
    exact setIntegral_le_integral (hxi n) (Eventually.of_forall (hx0 n))
  have hle : ∀ n, topShare μ (x n) p ≤ 1 := fun n => csSup_le (hne n) (hbdd n)
  have hmeas := tendstoInMeasure_of_tendsto_ae (fun n => (hxm n).aestronglyMeasurable) hlim
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · set δ := (1 - a) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have h1 := (tendsto_order.1 (hmeas (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ0))).2
      (ENNReal.ofReal p) (ENNReal.ofReal_pos.2 hp)
    filter_upwards [h1] with n hn
    set B := {ω | δ < x n ω}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (hxm n)
    have hBp : μ B ≤ ENNReal.ofReal p := by
      refine le_trans (measure_mono fun ω hω => ?_) hn.le
      simp only [B, Set.mem_ofPred_eq] at hω
      simp only [Set.mem_ofPred_eq]
      rw [edist_dist, Real.dist_eq, sub_zero]
      exact ENNReal.ofReal_le_ofReal (le_trans hω.le (le_abs_self _))
    have hcompl : ∫ ω in Bᶜ, x n ω ∂μ ≤ δ := by
      calc ∫ ω in Bᶜ, x n ω ∂μ ≤ ∫ ω in Bᶜ, δ ∂μ :=
            setIntegral_mono_on (hxi n).integrableOn (integrableOn_const) hB.compl
              fun ω hω => by simpa [B] using hω
        _ = μ.real Bᶜ * δ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right measureReal_le_one hδ0.le
        _ = δ := one_mul δ
    have hsplit := integral_add_compl hB (hxi n)
    rw [hx1 n] at hsplit
    have hmem : ∫ ω in B, x n ω ∂μ ∈ (fun B => ∫ ω in B, x n ω ∂μ) ''
        {B | MeasurableSet B ∧ μ B ≤ ENNReal.ofReal p} := ⟨B, ⟨hB, hBp⟩, rfl⟩
    have := le_csSup ⟨1, hbdd n⟩ hmem
    calc a < 1 - δ := by rw [hδ]; linarith
      _ ≤ ∫ ω in B, x n ω ∂μ := by linarith
      _ ≤ topShare μ (x n) p := this
  · exact Eventually.of_forall fun n => lt_of_le_of_lt (hle n) hb

/-! ### Aggregate wealth -/

variable {Z : Type*} [Fintype Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
  [Nonempty Z]

namespace Economy

variable {E : Economy Z} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {z : ℕ → Ω → Z} {a₀ : Ω → ℝ}

variable (E) in
/-- Aggregate wealth `W_n = E[a_n]`. -/
noncomputable def meanWealth (μ : Measure Ω) (a₀ : Ω → ℝ) (z : ℕ → Ω → Z) (n : ℕ) : ℝ :=
  ∫ ω, E.wealth a₀ z n ω ∂μ

variable (E) in
/-- Relative wealth `x_n = a_n / W_n`. -/
noncomputable def relWealth (μ : Measure Ω) (a₀ : Ω → ℝ) (z : ℕ → Ω → Z) (n : ℕ) (ω : Ω) : ℝ :=
  E.wealth a₀ z n ω / E.meanWealth μ a₀ z n

namespace Assumptions

variable (hE : E.Assumptions)
include hE

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] [Nonempty Z] in
/-- `T f_v (a, i) = ∑_j P(i, j) g(a, j) v(j)` for `f_v(a, i) = a v(i)`. -/
lemma trans_fv {v : Z → ℝ} (hv : ∀ i, 0 < v i) {a : ℝ} (ha : 0 < a) (i : Z) :
    E.trans (fun x => ENNReal.ofReal (x.1 * v x.2)) (a, i) =
      ENNReal.ofReal (∑ j, E.P i j * (E.g a j * v j)) := by
  simp only [trans]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
    mul_nonneg (hE.nonneg i j) (mul_pos (hE.g_pos ha j) (hv j)).le]
  exact sum_congr rfl fun j _ => (ENNReal.ofReal_mul (hE.nonneg i j)).symm

omit [Fintype Z] [Nonempty Z] hE in
lemma measurable_fv {v : Z → ℝ} : Measurable fun x : ℝ × Z => ENNReal.ofReal (x.1 * v x.2) :=
  ENNReal.measurable_ofReal.comp (measurable_fst.mul ((Measurable.of_discrete).comp measurable_snd))

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] [Nonempty Z] in
private theorem weighted_bequest_sum_le {v : Z → ℝ} (hv : ∀ i, 0 < v i) {lam : ℝ}
    (heig : ∀ i, ∑ j, E.P i j * (E.G j * v j) = lam * v i) {x : ℝ} (i : Z)
    (hx : 0 < x) :
    ∑ j, E.P i j * (E.g x j * v j) ≤ lam * (x * v i) + ∑ j, (E.L j).Y * v j := by
  calc ∑ j, E.P i j * (E.g x j * v j)
      ≤ ∑ j, (E.P i j * (E.G j * v j) * x + E.P i j * ((E.L j).Y * v j)) := by
        refine sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_right (hE.g_le hx j) (hv j).le
        have := mul_le_mul_of_nonneg_left this (hE.nonneg i j)
        nlinarith
    _ = lam * (x * v i) + ∑ j, E.P i j * ((E.L j).Y * v j) := by
        rw [sum_add_distrib, ← sum_mul, heig i]; ring
    _ ≤ lam * (x * v i) + ∑ j, (E.L j).Y * v j := by
        refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
        have hP1 : E.P i j ≤ 1 := by
          rw [← hE.rowsum i]
          exact single_le_sum (fun k _ => hE.nonneg i k) (mem_univ j)
        exact mul_le_of_le_one_left (mul_pos ((hE.life j).Y_pos) (hv j)).le hP1

omit hE in
private theorem geometric_upper_bound {B : ℕ → ℝ≥0∞} {lam C : ℝ}
    (hlam : 1 < lam) (hC : 0 ≤ C) (hB0 : B 0 < ⊤)
    (hBstep : ∀ n, B (n + 1) ≤ ENNReal.ofReal lam * B n + ENNReal.ofReal C) :
    ∃ K, 0 ≤ K ∧ ∀ n, B n ≤ ENNReal.ofReal (lam ^ n * K) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hgap : 0 < lam - 1 := sub_pos.2 hlam
  set K := C / (lam - 1)
  have hK : lam * K = C + K := by
    simp only [K]; field_simp [hgap.ne']; ring
  have hBiter : ∀ n, B n + ENNReal.ofReal K ≤
      ENNReal.ofReal lam ^ n * (B 0 + ENNReal.ofReal K) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc B (n + 1) + ENNReal.ofReal K ≤ ENNReal.ofReal lam * B n + ENNReal.ofReal C +
            ENNReal.ofReal K := by gcongr; exact hBstep n
        _ = ENNReal.ofReal lam * (B n + ENNReal.ofReal K) := by
            rw [mul_add, ← ENNReal.ofReal_mul hlam0.le, hK,
              ENNReal.ofReal_add hC (div_nonneg hC hgap.le), add_assoc]
        _ ≤ ENNReal.ofReal lam * (ENNReal.ofReal lam ^ n * (B 0 + ENNReal.ofReal K)) := by
            gcongr
        _ = ENNReal.ofReal lam ^ (n + 1) * (B 0 + ENNReal.ofReal K) := by
            rw [pow_succ', mul_assoc]
  refine ⟨(B 0 + ENNReal.ofReal K).toReal, ENNReal.toReal_nonneg, fun n => ?_⟩
  rw [ENNReal.ofReal_mul (pow_nonneg hlam0.le n), ENNReal.ofReal_toReal
      (ENNReal.add_ne_top.2 ⟨hB0.ne, ENNReal.ofReal_ne_top⟩),
    ENNReal.ofReal_pow hlam0.le]
  exact le_trans le_self_add (hBiter n)

/-- The growth bounds on `W_n` in the proof of Theorem 2. -/
theorem meanWealth_bounds [IsProbabilityMeasure μ] (hz : IsMarkovChain μ ℱ E.P z)
    (ha₀m : Measurable[ℱ 0] a₀) (ha₀ : ∀ ω, 0 < a₀ ω) (ha₀i : Integrable a₀ μ) {zs : Z}
    (hdiag : 0 < E.P zs zs) (hL : (E.L zs).Lc < (E.L zs).Y) {v : Z → ℝ} (hv : ∀ i, 0 < v i)
    {lam : ℝ} (hlam : 1 < lam) (heig : ∀ i, ∑ j, E.P i j * (E.G j * v j) = lam * v i) :
    (∀ n, Integrable (E.wealth a₀ z n) μ) ∧ (∀ n, 0 < E.meanWealth μ a₀ z n) ∧
      (∃ C, ∀ n, E.meanWealth μ a₀ z n ≤ C * lam ^ n) ∧
      (∀ ε, 0 < ε → ε < 1 → ∃ c, 0 < c ∧
        ∀ᶠ n in atTop, c * ((1 - ε) * lam) ^ n ≤ E.meanWealth μ a₀ z n) := by
  set a := E.wealth a₀ z with ha_def
  have hapos : ∀ n ω, 0 < a n ω := fun n ω => hE.wealth_pos ha₀ n ω
  have ham : ∀ n, Measurable (a n) := fun n =>
    (hE.measurable_wealth hz ha₀m n).mono (ℱ.le n) le_rfl
  set vmin := univ.inf' univ_nonempty v
  set vmax := univ.sup' univ_nonempty v
  have hvmin : 0 < vmin := (lt_inf'_iff univ_nonempty).2 fun j _ => hv j
  have hvmin_le : ∀ j, vmin ≤ v j := fun j => inf'_le _ (mem_univ j)
  have hle_vmax : ∀ j, v j ≤ vmax := fun j => le_sup' v (mem_univ j)
  have hvmax : 0 < vmax := lt_of_lt_of_le (hv (Classical.arbitrary Z)) (hle_vmax _)
  set fv : ℝ × Z → ℝ≥0∞ := fun x => ENNReal.ofReal (x.1 * v x.2)
  have hfv : Measurable fv := measurable_fv
  set A : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ENNReal.ofReal (a n ω) ∂μ
  set B : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, fv (a n ω, z n ω) ∂μ
  -- `B_n` and `A_n` are comparable
  have hAB : ∀ n, ENNReal.ofReal vmin * A n ≤ B n := by
    intro n
    simp only [A, B]
    rw [← lintegral_const_mul _ (f := fun ω => ENNReal.ofReal (a n ω))
      (ENNReal.measurable_ofReal.comp (ham n))]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul hvmin.le]
    exact ENNReal.ofReal_le_ofReal (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hvmin_le _) (hapos n ω).le)
  have hBA : ∀ n, B n ≤ ENNReal.ofReal vmax * A n := by
    intro n
    simp only [A, B]
    rw [← lintegral_const_mul _ (f := fun ω => ENNReal.ofReal (a n ω))
      (ENNReal.measurable_ofReal.comp (ham n))]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul hvmax.le]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp only; rw [mul_comm vmax]; exact mul_le_mul_of_nonneg_left (hle_vmax _) (hapos n ω).le)
  -- the recursion `B_{n+1} = E[(T f_v)(a_n, z_n)]`
  have hrec : ∀ n (X : Ω → ℝ≥0∞), Measurable[ℱ n] X →
      ∫⁻ ω, X ω * fv (a (n + 1) ω, z (n + 1) ω) ∂μ =
        ∫⁻ ω, X ω * ENNReal.ofReal (∑ j, E.P (z n ω) j * (E.g (a n ω) j * v j)) ∂μ := by
    intro n X hX
    rw [hE.lintegral_mul_trans hz ha₀m n hX hfv]
    refine lintegral_congr fun ω => ?_
    rw [hE.trans_fv hv (hapos n ω)]
  -- upper bound
  set C := ∑ j, (E.L j).Y * v j
  have hC : 0 ≤ C := sum_nonneg fun j _ => mul_nonneg ((hE.life j).Y_pos).le (hv j).le
  have hBstep : ∀ n, B (n + 1) ≤ ENNReal.ofReal lam * B n + ENNReal.ofReal C := by
    intro n
    have h := hrec n (fun _ => 1) measurable_const
    simp only [one_mul] at h
    simp only [B]
    rw [h]
    calc ∫⁻ ω, ENNReal.ofReal (∑ j, E.P (z n ω) j * (E.g (a n ω) j * v j)) ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal lam * fv (a n ω, z n ω) + ENNReal.ofReal C) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add
            (mul_nonneg (by linarith) (mul_pos (hapos n ω) (hv _)).le) hC]
          exact ENNReal.ofReal_le_ofReal (hE.weighted_bequest_sum_le hv heig _ (hapos n ω))
      _ = ENNReal.ofReal lam * ∫⁻ ω, fv (a n ω, z n ω) ∂μ + ENNReal.ofReal C := by
          rw [lintegral_add_right (fun ω => ENNReal.ofReal lam * fv (a n ω, z n ω))
            measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (f := fun ω => fv (a n ω, z n ω))
            (hfv.comp ((ham n).prodMk (hz.measurable n)))]
  have hB0 : B 0 < ⊤ := by
    refine lt_of_le_of_lt (hBA 0) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    simp only [A, a, wealth]
    exact ha₀i.lintegral_lt_top
  obtain ⟨K, hK, hBn⟩ := geometric_upper_bound hlam hC hB0 hBstep
  have hAfin : ∀ n, A n < ⊤ := by
    intro n
    have h1 := le_trans (hAB n) (hBn n)
    have h2 : ENNReal.ofReal vmin ≠ 0 := (ENNReal.ofReal_pos.2 hvmin).ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top h2] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
  have hint : ∀ n, Integrable (a n) μ := by
    intro n
    refine ⟨(ham n).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral]
    exact lt_of_eq_of_lt (lintegral_congr fun ω => Real.eNorm_eq_ofReal (hapos n ω).le) (hAfin n)
  have hWA : ∀ n, ENNReal.ofReal (E.meanWealth μ a₀ z n) = A n := fun n =>
    ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall fun ω => (hapos n ω).le)
  have hWpos : ∀ n, 0 < E.meanWealth μ a₀ z n := by
    intro n
    simp only [meanWealth]
    refine (integral_pos_iff_support_of_nonneg (fun ω => (hapos n ω).le) (hint n)).2 ?_
    rw [Set.eq_univ_of_forall fun ω => Function.mem_support.2 (hapos n ω).ne', measure_univ]
    exact zero_lt_one
  refine ⟨hint, hWpos, ⟨K / vmin, fun n => ?_⟩, ?_⟩
  · -- upper bound on `W_n`
    have h1 := le_trans (hAB n) (hBn n)
    rw [← hWA n, ← ENNReal.ofReal_mul hvmin.le] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (pow_nonneg (by linarith) n) hK)).1 h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hvmin]
    nlinarith
  · -- lower bound on `W_n`
    intro ε hε0 hε1
    obtain ⟨H, hH, hlow⟩ := hE.eventually_lower hε0
    set H' := max H (E.Mbar + 1)
    have hH'M : E.Mbar < H' := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hH'pos : 0 < H' := lt_of_lt_of_le hH (le_max_left _ _)
    set Ev : ℕ → Set Ω := fun m => {ω | H' ≤ a m ω}
    have hEvℱ : ∀ m, MeasurableSet[ℱ m] (Ev m) := fun m =>
      hE.measurable_wealth hz ha₀m m measurableSet_Ici
    -- some `E_m` has positive probability
    obtain ⟨m, hm⟩ : ∃ m, μ (Ev m) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have h1 : ∀ᵐ ω ∂μ, ∀ m, ω ∉ Ev m := by
        rw [ae_all_iff]
        exact fun m => measure_eq_zero_iff_ae_notMem.1 (hcon m)
      obtain ⟨ω, hω1, hω2⟩ := (h1.and (hE.tendsto_wealth_ae hz ha₀m ha₀ hdiag hL)).exists
      obtain ⟨k, hk⟩ := (hω2.eventually_ge_atTop H').exists
      exact hω1 k hk
    -- on `E_m`, wealth stays above `H'`
    have hstay : ∀ k ω, ω ∈ Ev m → H' ≤ a (m + k) ω := by
      intro k ω hω
      induction k with
      | zero => exact hω
      | succ k ih =>
        rw [← add_assoc]
        exact le_trans ih (hE.lt_g (lt_of_lt_of_le hH'M ih) _).le
    set X := (Ev m).indicator (1 : Ω → ℝ≥0∞)
    set Lb : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, X ω * fv (a (m + k) ω, z (m + k) ω) ∂μ
    have hXm : ∀ k, Measurable[ℱ (m + k)] X := fun k =>
      Measurable.indicator (m := ℱ (m + k)) measurable_const
        (ℱ.mono (Nat.le_add_right m k) _ (hEvℱ m))
    set q := (1 - ε) * lam
    have hq : 0 < q := mul_pos (by linarith) (by linarith)
    have hLstep : ∀ k, ENNReal.ofReal q * Lb k ≤ Lb (k + 1) := by
      intro k
      simp only [Lb]
      rw [← add_assoc, hrec (m + k) X (hXm k), ← lintegral_const_mul _
        (f := fun ω => X ω * fv (a (m + k) ω, z (m + k) ω))
        ((Measurable.indicator measurable_const (ℱ.le m _ (hEvℱ m))).mul
          (hfv.comp ((ham _).prodMk (hz.measurable _))))]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ Ev m
      · simp only [X, Set.indicator_of_mem hω, Pi.one_apply, one_mul]
        rw [← ENNReal.ofReal_mul hq.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx := hstay k ω hω
        calc q * (a (m + k) ω * v (z (m + k) ω))
            = ∑ j, E.P (z (m + k) ω) j * ((1 - ε) * E.G j * a (m + k) ω * v j) := by
              rw [show q * (a (m + k) ω * v (z (m + k) ω)) =
                (1 - ε) * a (m + k) ω * (lam * v (z (m + k) ω)) by simp only [q]; ring,
                ← heig, mul_sum]
              exact sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j, E.P (z (m + k) ω) j * (E.g (a (m + k) ω) j * v j) := by
              refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hE.nonneg _ j)
              exact mul_le_mul_of_nonneg_right
                (hlow _ (le_trans (le_max_left _ _) hx) j) (hv j).le
      · simp [X, Set.indicator_of_notMem hω]
    have hLiter : ∀ k, ENNReal.ofReal q ^ k * Lb 0 ≤ Lb k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc ENNReal.ofReal q ^ (k + 1) * Lb 0 = ENNReal.ofReal q * (ENNReal.ofReal q ^ k * Lb 0) :=
              by ring
          _ ≤ ENNReal.ofReal q * Lb k := by gcongr
          _ ≤ Lb (k + 1) := hLstep k
    have hLB : ∀ k, Lb k ≤ B (m + k) := fun k => lintegral_mono fun ω => by
      simp only [X]
      by_cases hω : ω ∈ Ev m
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω]
    have hL0pos : 0 < Lb 0 := by
      have : ENNReal.ofReal (H' * vmin) * μ (Ev m) ≤ Lb 0 := by
        simp only [Lb, add_zero]
        rw [← lintegral_indicator_const (ℱ.le m _ (hEvℱ m))]
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ Ev m
        · simp only [X, Set.indicator_of_mem hω, Pi.one_apply, one_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul hω (hvmin_le _) hvmin.le (hapos m ω).le
        · simp [X, Set.indicator_of_notMem hω]
      refine lt_of_lt_of_le ?_ this
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (mul_pos hH'pos hvmin)).ne' hm
    have hL0fin : Lb 0 < ⊤ := lt_of_le_of_lt (hLB 0) (lt_of_le_of_lt (hBn m)
      ENNReal.ofReal_lt_top)
    refine ⟨(Lb 0).toReal / (vmax * q ^ m), div_pos (ENNReal.toReal_pos hL0pos.ne' hL0fin.ne)
      (mul_pos hvmax (pow_pos hq m)), ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 := le_trans (hLiter k) (le_trans (hLB k) (hBA (m + k)))
    rw [← hWA (m + k), ← ENNReal.ofReal_mul hvmax.le, ← ENNReal.ofReal_toReal hL0fin.ne,
      ← ENNReal.ofReal_pow hq.le, ← ENNReal.ofReal_mul (pow_pos hq k).le] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_pos hvmax (hWpos _)).le).1 h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hvmax (pow_pos hq m)), pow_add]
    nlinarith [pow_pos hq m, pow_pos hq k]

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] [Nonempty Z] in
/-- With a common lifetime `T`, `R` nonconstant implies `G = R^T` nonconstant. -/
lemma G_ne_of_R_ne {T : ℕ} (hT : ∀ j, (E.L j).T = T) {i j : Z} (hR : (E.L i).R ≠ (E.L j).R) :
    E.G i ≠ E.G j := by
  intro h
  have hT0 : T ≠ 0 := by have := (hE.life i).one_le_T; rw [hT i] at this; omega
  simp only [G, LifeCycle.G, hT] at h
  exact hR ((pow_left_inj₀ (hE.life i).R_pos.le (hE.life j).R_pos.le hT0).1 h)

/-- Theorem 2 with type-specific lifetimes: suppose the conditions of Theorem 1 hold, `P` has
positive diagonal entries, `G(z) = R(z)^{T(z)}` is nonconstant and `E[a_0] < ∞`. Let `λ = ρ(P D)`.
Then (i) `log W_n / n → log λ`, (ii) `log λ > ∑ ϖ log G`,
(iii) `log a_n / n → ∑ ϖ log G` almost surely, (iv) `x_n → 0` almost
surely, (v) `E[x_n] = 1` for every `n`, and (vi) for every `p ∈ (0, 1)` the wealth share of the
richest fraction `p` converges to one. -/
theorem theorem_2_general [DecidableEq Z] [IsProbabilityMeasure μ] (hz : IsMarkovChain μ ℱ E.P z)
    (ha₀m : Measurable[ℱ 0] a₀) (ha₀ : ∀ ω, 0 < a₀ ω) (ha₀i : Integrable a₀ μ)
    (hdiag : ∀ i, 0 < E.P i i) {zs : Z} (hL : (E.L zs).Lc < (E.L zs).Y)
    (hnc : ∃ i j, E.G i ≠ E.G j) {ϖ : Z → ℝ} (hϖ : IsStationaryDist E.P ϖ) :
    Tendsto (fun n : ℕ => log (E.meanWealth μ a₀ z n) / n) atTop
        (𝓝 (log (specRad (E.P * diagonal E.G)))) ∧
      ∑ j, ϖ j * log (E.G j) < log (specRad (E.P * diagonal E.G)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (E.wealth a₀ z n ω) / n) atTop
        (𝓝 (∑ j, ϖ j * log (E.G j)))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => E.relWealth μ a₀ z n ω) atTop (𝓝 0)) ∧
      (∀ n, ∫ ω, E.relWealth μ a₀ z n ω ∂μ = 1) ∧
      ∀ p, 0 < p → p < 1 →
        Tendsto (fun n => topShare μ (E.relWealth μ a₀ z n) p) atTop (𝓝 1) := by
  obtain ⟨v, hv, heigv⟩ :=
    exists_pos_eigenvector_mul_diagonal hE.nonneg hE.irreducible hE.G_pos
  set lam := specRad (E.P * diagonal E.G)
  have heig : ∀ i, ∑ j, E.P i j * (E.G j * v j) = lam * v i := by
    intro i
    have := congrFun heigv i
    simp only [mulVec, dotProduct, mul_diagonal, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact sum_congr rfl fun j _ => by ring
  have hlam0 : 0 < lam := by
    obtain ⟨i⟩ := ‹Nonempty Z›
    have h1 : E.P i i * (E.G i * v i) ≤ lam * v i := by
      rw [← heig i]
      exact single_le_sum (f := fun j => E.P i j * (E.G j * v j))
        (fun j _ => mul_nonneg (hE.nonneg i j) (mul_pos (hE.G_pos j) (hv j)).le) (mem_univ i)
    have h2 : 0 < E.P i i * (E.G i * v i) := mul_pos (hdiag i) (mul_pos (hE.G_pos i) (hv i))
    by_contra h
    have : lam * v i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hv i).le
    linarith
  have hjensen := sum_log_lt_log_specRad hE.isStochastic hE.irreducible hdiag hE.G_pos hnc hϖ
  have hlam1 : 1 < lam := by
    by_contra h
    have := Real.log_nonpos hlam0.le (not_lt.1 h)
    linarith [hE.rate_pos hϖ]
  obtain ⟨hint, hWpos, ⟨C, hC⟩, hlow⟩ :=
    hE.meanWealth_bounds hz ha₀m ha₀ ha₀i (hdiag zs) hL hv hlam1 heig
  have hW := tendsto_log_div_of_bounds hlam0 ⟨C, Eventually.of_forall hC⟩ hlow
  have hrate := hE.tendsto_log_wealth_div hz ha₀m ha₀ (hdiag zs) hL hϖ
  have hapos := hE.wealth_pos (z := z) ha₀
  have hxlim : ∀ᵐ ω ∂μ, Tendsto (fun n => E.relWealth μ a₀ z n ω) atTop (𝓝 0) := by
    filter_upwards [hrate] with ω hω
    refine tendsto_zero_of_log_div (fun n => div_pos (hapos n ω) (hWpos n))
      (sub_neg.2 hjensen) ((hω.sub hW).congr fun n => ?_)
    simp only [relWealth]
    rw [Real.log_div (hapos n ω).ne' (hWpos n).ne', sub_div]
  have hx1 : ∀ n, ∫ ω, E.relWealth μ a₀ z n ω ∂μ = 1 := by
    intro n
    simp only [relWealth]
    rw [integral_div]
    exact div_self (hWpos n).ne'
  refine ⟨hW, hjensen, hrate, hxlim, hx1, fun p hp _ => ?_⟩
  exact tendsto_topShare
    (fun n => ((hE.measurable_wealth hz ha₀m n).mono (ℱ.le n) le_rfl).div_const _)
    (fun n => (hint n).div_const _) (fun n ω => (div_pos (hapos n ω) (hWpos n)).le) hx1
    hxlim hp

/-- **Theorem 2.** Suppose all types have the same lifetime `T`, the conditions of Theorem 1 hold,
`P` has strictly positive diagonal entries, and `R(z)` is nonconstant. Let
`D = diag(R(z)^T)` and `λ = ρ(P D)`. If `0 < E[a_0] < ∞`, then
`lim log W_n / n = log λ > T ∑_z ϖ(z) log R(z) = lim log a_n / n` almost surely (9).
Consequently, `x_n → 0` almost surely, although `E[x_n] = 1` for every `n`. For every
`p ∈ (0, 1)`, the wealth share of the richest fraction `p` of dynasties converges to one. -/
theorem theorem_2 [DecidableEq Z] [IsProbabilityMeasure μ] {T : ℕ} (hT : ∀ z, (E.L z).T = T)
    (hz : IsMarkovChain μ ℱ E.P z) (ha₀m : Measurable[ℱ 0] a₀) (ha₀ : ∀ ω, 0 < a₀ ω)
    (ha₀i : Integrable a₀ μ) {zs : Z} (hL : (E.L zs).Lc < (E.L zs).Y)
    (hdiag : ∀ i, 0 < E.P i i) (hR : ∃ i j, (E.L i).R ≠ (E.L j).R) {ϖ : Z → ℝ}
    (hϖ : IsStationaryDist E.P ϖ) :
    Tendsto (fun n : ℕ => log (E.meanWealth μ a₀ z n) / n) atTop
        (𝓝 (log (specRad (E.P * diagonal fun z => (E.L z).R ^ T)))) ∧
      T * ∑ j, ϖ j * log (E.L j).R < log (specRad (E.P * diagonal fun z => (E.L z).R ^ T)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (E.wealth a₀ z n ω) / n) atTop
        (𝓝 (T * ∑ j, ϖ j * log (E.L j).R))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => E.relWealth μ a₀ z n ω) atTop (𝓝 0)) ∧
      (∀ n, ∫ ω, E.relWealth μ a₀ z n ω ∂μ = 1) ∧
      ∀ p, 0 < p → p < 1 →
        Tendsto (fun n => topShare μ (E.relWealth μ a₀ z n) p) atTop (𝓝 1) := by
  have hD : (fun z => (E.L z).R ^ T) = E.G := funext fun z => by
    simp only [G, LifeCycle.G, hT z]
  obtain ⟨i, j, hij⟩ := hR
  rw [hD, ← rate_eq_of_common_T hT ϖ]
  exact hE.theorem_2_general hz ha₀m ha₀ ha₀i hdiag hL ⟨i, j, hE.G_ne_of_R_ne hT hij⟩ hϖ

end Assumptions

end Economy

end BBL
