/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessDynkin
import LeanPool.StochasticAnalysisToolkit.JumpPathCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moments of the number of points, and Dynkin's formula with polynomial growth

Let `λ ≤ C` be the predictable intensity on `[0, τ]` of a marked point process
(`HasPredictableIntensity`), with a finite measure `ν` on the marks.

## Main results

* `HasPredictableIntensity.lintegral_pointCount_pow_ne_top`: the number of points on `[0, τ]` has
  finite moments of every order. The `n`th point has exactly `n` points before it, so the identity
  that defines the intensity bounds the moment of order `p + 1` by the one of order `p`.
* `HasPredictableIntensity.integral_apply_path_of_growth`: Dynkin's formula for a process with
  bounded predictable jumps and drift, and a function of class `C¹` whose derivative has polynomial
  growth. In `integral_apply_path_of_ae_finite` the derivative is bounded.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E V : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-- One plus the number of points on `[0, τ]`. -/
noncomputable def pointCount (T : ℕ → Ω → ℝ≥0∞) (τ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  1 + ∑' n, (if T n ω ≤ ENNReal.ofReal τ then 1 else 0)

theorem one_le_pointCount (T : ℕ → Ω → ℝ≥0∞) (τ : ℝ) (ω : Ω) : 1 ≤ pointCount T τ ω :=
  le_self_add

theorem tsum_ite_eq_sum_range {W : Type*} [AddCommMonoid W] [TopologicalSpace W] {T : ℕ → ℝ≥0∞}
    {a : ℝ≥0∞} {N : ℕ} (hN : ∀ n, T n ≤ a ↔ n < N) (u : ℕ → W) :
    ∑' n, (if T n ≤ a then u n else 0) = ∑ n ∈ Finset.range N, u n := by
  rw [tsum_eq_sum (s := Finset.range N) fun n hn => ite_eq_right fun h =>
    hn (Finset.mem_range.2 ((hN n).1 h))]
  exact Finset.sum_congr rfl fun n hn => ite_eq_left ((hN n).2 (Finset.mem_range.1 hn))

theorem pointCount_eq {T : ℕ → Ω → ℝ≥0∞} {τ : ℝ} {ω : Ω} {N : ℕ}
    (hN : ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N) : pointCount T τ ω = (N + 1 : ℕ) := by
  rw [pointCount, tsum_ite_eq_sum_range hN]
  simp [add_comm]

/-- A power of `N + 1` is at most a sum of lower powers over the points. -/
theorem succ_pow_le_sum (p N : ℕ) :
    (N + 1) ^ (p + 1) ≤ 1 + (p + 1) * 2 ^ p * ∑ n ∈ Finset.range N, (n + 1) ^ p := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : (N + 1 + 1) ^ (p + 1) ≤ (N + 1) ^ (p + 1) + (p + 1) * (N + 1 + 1) ^ p := by
      have h1 : ∀ q : ℕ, (N + 1 + 1) ^ (q + 1) ≤ (N + 1) ^ (q + 1) + (q + 1) * (N + 1 + 1) ^ q := by
        intro q
        induction q with
        | zero => simp
        | succ q iq =>
          have h2 : (N + 1) ^ (q + 1) ≤ (N + 1 + 1) ^ (q + 1) := Nat.pow_le_pow_left (by omega) _
          calc (N + 1 + 1) ^ (q + 1 + 1) = (N + 1 + 1) ^ (q + 1) * (N + 1 + 1) := pow_succ _ _
            _ = (N + 1 + 1) ^ (q + 1) * (N + 1) + (N + 1 + 1) ^ (q + 1) := by ring
            _ ≤ ((N + 1) ^ (q + 1) + (q + 1) * (N + 1 + 1) ^ q) * (N + 1) +
                (N + 1 + 1) ^ (q + 1) := by gcongr
            _ ≤ (N + 1) ^ (q + 1) * (N + 1) + (q + 1) * ((N + 1 + 1) ^ q * (N + 1 + 1)) +
                (N + 1 + 1) ^ (q + 1) := by
              have : (N + 1 + 1) ^ q * (N + 1) ≤ (N + 1 + 1) ^ q * (N + 1 + 1) := by gcongr; omega
              nlinarith
            _ = _ := by ring
      exact h1 p
    have h3 : (N + 1 + 1) ^ p ≤ 2 ^ p * (N + 1) ^ p := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    refine h.trans (add_le_add ih ?_)
    rw [mul_assoc]
    gcongr

namespace HasPredictableIntensity

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E} {ν : Measure E} [IsFiniteMeasure ν] {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}
  (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) {C : ℝ≥0} (hC : ∀ x, lam x ≤ C)

include H

omit [IsProbabilityMeasure P] [IsFiniteMeasure ν] in
theorem measurable_pointCount : Measurable (pointCount T τ) :=
  measurable_const.add <| Measurable.tsum fun n =>
    H.measurable_term (j := fun _ => (1 : ℝ≥0∞))
      (@measurable_const _ _ _ (predictableMark 𝓕) _) n ENNReal.ofReal_ne_top

omit [IsProbabilityMeasure P] [IsFiniteMeasure ν] in
/-- The number of points strictly before the current time is predictable. -/
theorem measurable_countBefore : Measurable[𝓕.predictable] fun p : ℝ≥0∞ × Ω =>
    1 + ∑' n, (if T n p.2 < p.1 then (1 : ℝ≥0∞) else 0) := by
  have h := H.measurable_jump (j := fun _ => (1 : ℝ≥0∞))
    (@measurable_const _ _ _ (predictableMark 𝓕) _)
  let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
  exact measurable_const.add (Measurable.tsum h)

include hC

omit H in
theorem lintegral_intensity_ne_top : ∫⁻ ω, ∫⁻ q, lam ((ENNReal.ofReal q.1, ω), q.2)
    ∂((volume.restrict (Ioc 0 τ)).prod ν) ∂P ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, ∫⁻ _ : ℝ × E, (C : ℝ≥0∞)
    ∂((volume.restrict (Ioc 0 τ)).prod ν) ∂P) ?_
    (lintegral_mono fun ω => lintegral_mono fun q => ENNReal.coe_le_coe.2 (hC _))
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)

theorem ae_count : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N :=
  H.ae_exists_count (lintegral_intensity_ne_top hC)

/-- **The number of points has finite moments of every order.** -/
theorem lintegral_pointCount_pow_ne_top (p : ℕ) : ∫⁻ ω, pointCount T τ ω ^ p ∂P ≠ ⊤ := by
  induction p with
  | zero => simp
  | succ p ih =>
    -- the mean of `∑ (n + 1) ^ p` over the points
    have h1 : ∫⁻ ω, ∑' n, (if T n ω ≤ ENNReal.ofReal τ then ((n + 1 : ℕ) : ℝ≥0∞) ^ p else 0) ∂P
        ≠ ⊤ := by
      have hm : Measurable[predictableMark (E := E) 𝓕] fun x : (ℝ≥0∞ × Ω) × E =>
          (1 + ∑' n, (if T n x.1.2 < x.1.1 then (1 : ℝ≥0∞) else 0)) ^ p := by
        have h := measurable_countBefore H
        let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
        exact (h.comp measurable_fst).pow_const p
      have h := H.lintegral_tsum _ hm
      have e : ∀ ω n, (if T n ω ≤ ENNReal.ofReal τ then ((n + 1 : ℕ) : ℝ≥0∞) ^ p else 0) =
          (if T n ω ≤ ENNReal.ofReal τ then
            (1 + ∑' k, (if T k ω < T n ω then (1 : ℝ≥0∞) else 0)) ^ p else 0) := by
        intro ω n
        split_ifs with hn
        · have hn' : T n ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
          congr 1
          rw [tsum_eq_sum (s := Finset.range n) fun k hk => ite_eq_right fun h =>
            absurd h (not_lt.2 (H.monotone_time ω
              (not_lt.1 fun h' => hk (Finset.mem_range.2 h'))))]
          rw [Finset.sum_congr rfl fun k hk => ite_eq_left (H.time_lt (Finset.mem_range.1 hk) hn')]
          simp [add_comm]
        · rfl
      simp only [e]
      rw [h]
      refine ne_top_of_le_ne_top (b := ∫⁻ ω, ∫⁻ _ : ℝ × E, pointCount T τ ω ^ p * C
        ∂((volume.restrict (Ioc 0 τ)).prod ν) ∂P) ?_ (lintegral_mono fun ω => ?_)
      · simp only [lintegral_const]
        rw [lintegral_mul_const' _ _ (measure_ne_top _ _),
          lintegral_mul_const' _ _ ENNReal.coe_ne_top]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ih ENNReal.coe_ne_top) (measure_ne_top _ _)
      · refine lintegral_mono_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := τ)))] with q hq
        have : (lam ((ENNReal.ofReal q.1, ω), q.2) : ℝ≥0∞) ≤ C :=
          ENNReal.coe_le_coe.2 (hC _)
        refine mul_le_mul' (pow_le_pow_left' (add_le_add_right (tsum_le_tsum fun n => ?_) _)
          _) this
        split_ifs with h1 h2
        · rfl
        · exact absurd (h1.le.trans (ENNReal.ofReal_le_ofReal hq.2)) h2
        · exact zero_le
        · rfl
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, (1 + ((p + 1) * 2 ^ p : ℕ) *
      ∑' n, (if T n ω ≤ ENNReal.ofReal τ then ((n + 1 : ℕ) : ℝ≥0∞) ^ p else 0)) ∂P) ?_
      (lintegral_mono_ae ?_)
    · rw [lintegral_add_left measurable_const,
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      exact ENNReal.add_ne_top.2
        ⟨by simp, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h1⟩
    · filter_upwards [ae_count H hC] with ω ⟨N, hN⟩
      rw [pointCount_eq hN, tsum_ite_eq_sum_range hN]
      exact_mod_cast succ_pow_le_sum p N

theorem integrable_pointCount_pow (p : ℕ) :
    Integrable (fun ω => (pointCount T τ ω).toReal ^ p) P := by
  have h := integrable_toReal_of_lintegral_ne_top
    ((measurable_pointCount H).pow_const p).aemeasurable (lintegral_pointCount_pow_ne_top H hC p)
  simpa only [ENNReal.toReal_pow] using h

section Growth

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  {c : (ℝ≥0∞ × Ω) × E → V} {β : ℝ≥0∞ × Ω → V} {c₀ b₀ : ℝ}

omit [MeasurableSpace E] H [IsProbabilityMeasure P] [IsFiniteMeasure ν] hC in
/-- The state before the points, on a path with `N` points. -/
theorem leftPath_eq {ω : Ω} {N : ℕ} (hN : ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N) (x₀ : V) {s : ℝ}
    (h0 : 0 ≤ s) (hs : s ≤ τ) : leftPath T Z c β x₀ (ENNReal.ofReal s, ω) =
      x₀ + ∑ i ∈ Finset.range N, (if (T i ω).toReal < s then c ((T i ω, ω), Z i ω) else 0) +
      ∫ r in 0..s, β (ENNReal.ofReal r, ω) := by
  have hcut : ∫ r in Ioi 0, (if ENNReal.ofReal r < ENNReal.ofReal s then β (ENNReal.ofReal r, ω)
      else 0) = ∫ r in 0..s, β (ENNReal.ofReal r, ω) := by
    have hD : MeasurableSet {r : ℝ | ENNReal.ofReal r < ENNReal.ofReal s} :=
      measurableSet_lt ENNReal.measurable_ofReal measurable_const
    have e : (fun r => if ENNReal.ofReal r < ENNReal.ofReal s then β (ENNReal.ofReal r, ω) else 0) =
        {r : ℝ | ENNReal.ofReal r < ENNReal.ofReal s}.indicator
          fun r => β (ENNReal.ofReal r, ω) := by
      funext r
      simp [indicator]
    rw [e, integral_indicator hD, Measure.restrict_restrict hD,
      intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo]
    congr 2
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    exact ⟨fun h => ⟨h.2, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.2.le).1 h.1⟩,
      fun h => ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.1.le).2 h.2, h.1⟩⟩
  simp only [leftPath]
  rw [hcut]
  congr 2
  rw [tsum_eq_sum (s := Finset.range N) fun n hn => ite_eq_right fun h =>
    hn (Finset.mem_range.2 ((hN n).1 (h.le.trans (ENNReal.ofReal_le_ofReal hs))))]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn : T n ω ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hN n).2 (Finset.mem_range.1 hn))
  have : T n ω < ENNReal.ofReal s ↔ (T n ω).toReal < s := by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hn]
  simp only [this]

omit [MeasurableSpace E] H [IsProbabilityMeasure P] [IsFiniteMeasure ν] hC in
private theorem norm_path_le (hc₀ : ∀ x, ‖c x‖ ≤ c₀) (hb₀ : ∀ x, ‖β x‖ ≤ b₀) (hc0 : 0 ≤ c₀)
    {ω : Ω} {N : ℕ} (hN : ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N) (x₀ : V) {s : ℝ}
    (h0 : 0 ≤ s) (hs : s ≤ τ) (q : ℕ → Prop) [DecidablePred q] :
    ‖x₀ + ∑ i ∈ Finset.range N, (if q i then c ((T i ω, ω), Z i ω) else 0) +
      ∫ r in 0..s, β (ENNReal.ofReal r, ω)‖ ≤
      (‖x₀‖ + c₀ + b₀ * τ) * (pointCount T τ ω).toReal := by
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans (hb₀ (0, ω))
  have h1 : ‖∑ i ∈ Finset.range N, (if q i then c ((T i ω, ω), Z i ω) else 0)‖ ≤ N * c₀ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ c₀ fun i _ => ?_).trans ?_)
    · split_ifs
      · exact hc₀ _
      · simpa using hc0
    · simp
  have h2 : ‖∫ r in 0..s, β (ENNReal.ofReal r, ω)‖ ≤ b₀ * τ :=
    (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hb₀ _).trans <| by
      rw [sub_zero, abs_of_nonneg h0]
      gcongr
  have h3 : (pointCount T τ ω).toReal = N + 1 := by
    rw [pointCount_eq hN, ENNReal.toReal_natCast, Nat.cast_succ]
  rw [h3]
  have h4 := norm_add₃_le (a := x₀)
    (b := ∑ i ∈ Finset.range N, (if q i then c ((T i ω, ω), Z i ω) else 0))
    (c := ∫ r in 0..s, β (ENNReal.ofReal r, ω))
  have h5 : 0 ≤ (‖x₀‖ + b₀ * τ) * N :=
    mul_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hb0 (h0.trans hs))) (Nat.cast_nonneg _)
  linarith [h4, h1, h2, h5, hc0]

omit [MeasurableSpace E] H [IsProbabilityMeasure P] [IsFiniteMeasure ν] hC in
/-- On a path with finitely many points, the state is at most a constant times their number. -/
theorem norm_leftPath_le (hc₀ : ∀ x, ‖c x‖ ≤ c₀) (hb₀ : ∀ x, ‖β x‖ ≤ b₀) (hc0 : 0 ≤ c₀)
    {ω : Ω} {N : ℕ} (hN : ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N) (x₀ : V) {s : ℝ}
    (h0 : 0 ≤ s) (hs : s ≤ τ) : ‖leftPath T Z c β x₀ (ENNReal.ofReal s, ω)‖ ≤
      (‖x₀‖ + c₀ + b₀ * τ) * (pointCount T τ ω).toReal := by
  rw [leftPath_eq hN x₀ h0 hs]
  exact norm_path_le hc₀ hb₀ hc0 hN x₀ h0 hs _

omit [MeasurableSpace E] H [IsProbabilityMeasure P] [IsFiniteMeasure ν] hC in
/-- On a path with finitely many points, the final state is at most a constant times their
number. -/
theorem norm_pathAt_le (hc₀ : ∀ x, ‖c x‖ ≤ c₀) (hb₀ : ∀ x, ‖β x‖ ≤ b₀) (hc0 : 0 ≤ c₀)
    (hτ : 0 ≤ τ) {ω : Ω} {N : ℕ} (hN : ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N) (x₀ : V) :
    ‖pathAt T Z c β x₀ τ ω‖ ≤ (‖x₀‖ + c₀ + b₀ * τ) * (pointCount T τ ω).toReal := by
  have h := norm_path_le (Z := Z) hc₀ hb₀ hc0 hN x₀ hτ le_rfl fun _ => True
  simp only [ite_true] at h
  rwa [pathAt, tsum_ite_eq_sum_range hN]

variable [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  (hc : Measurable[predictableMark 𝓕] c) (hβ : Measurable[𝓕.predictable] β)
  (hc₀ : ∀ x, ‖c x‖ ≤ c₀) (hb₀ : ∀ x, ‖β x‖ ≤ b₀)

include hc hβ hc₀ hb₀

/-- **Dynkin's formula, polynomial growth.** Let `X` have bounded predictable jumps `c` and bounded
predictable drift `β`, and let `f` be of class `C¹` with `‖f'(x)‖ ≤ L (1 + ‖x‖) ^ p`. If the
intensity and the measure `ν` are bounded, then `f(X_τ)` is integrable and its mean is `f(x₀)` plus
the mean of the drift and jump parts of the generator. -/
theorem integral_apply_path_of_growth (hτ : 0 ≤ τ) (x₀ : V) {f : V → ℝ} {f' : V → V →L[ℝ] ℝ}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hf' : Continuous f') {L : ℝ} {p : ℕ}
    (hL : ∀ x, ‖f' x‖ ≤ L * (1 + ‖x‖) ^ p) :
    Integrable (fun ω => f (pathAt T Z c β x₀ τ ω)) P ∧
    Integrable (fun r : Ω × ℝ => f' (leftPath T Z c β x₀ (ENNReal.ofReal r.2, r.1))
      (β (ENNReal.ofReal r.2, r.1))) (P.prod (volume.restrict (Ioc 0 τ))) ∧
    Integrable (fun r : Ω × (ℝ × E) =>
      (f (leftPath T Z c β x₀ (ENNReal.ofReal r.2.1, r.1) + c ((ENNReal.ofReal r.2.1, r.1), r.2.2))
        - f (leftPath T Z c β x₀ (ENNReal.ofReal r.2.1, r.1))) *
        lam ((ENNReal.ofReal r.2.1, r.1), r.2.2)) (P.prod ((volume.restrict (Ioc 0 τ)).prod ν)) ∧
    ∫ ω, f (pathAt T Z c β x₀ τ ω) ∂P = f x₀ +
      (∫ ω, (∫ s in 0..τ,
        f' (leftPath T Z c β x₀ (ENNReal.ofReal s, ω)) (β (ENNReal.ofReal s, ω))) ∂P) +
      ∫ ω, ∫ q, (f (leftPath T Z c β x₀ (ENNReal.ofReal q.1, ω) +
            c ((ENNReal.ofReal q.1, ω), q.2)) -
          f (leftPath T Z c β x₀ (ENNReal.ofReal q.1, ω))) * lam ((ENNReal.ofReal q.1, ω), q.2)
        ∂((volume.restrict (Ioc 0 τ)).prod ν) ∂P := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans (hb₀ (0, ω₀))
  have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 0)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hM := H.measurable_leftPath hc hβ x₀
  -- one may assume that `c₀` is nonnegative
  wlog hc0 : 0 ≤ c₀ generalizing c₀
  · exact this (c₀ := |c₀|) (fun x => (hc₀ x).trans (le_abs_self _)) (abs_nonneg _)
  set B : ℝ := ‖x₀‖ + c₀ + b₀ * τ with hB
  have hB0 : 0 ≤ B := by positivity
  set A : ℝ := L * (1 + B + c₀) ^ p with hA
  have hA0 : 0 ≤ A := by positivity
  let K : Ω → ℝ := fun ω => (pointCount T τ ω).toReal
  have hK1 : ∀ᵐ ω ∂P, 1 ≤ K ω := by
    filter_upwards [ae_count H hC] with ω ⟨N, hN⟩
    simp only [K, pointCount_eq hN, ENNReal.toReal_natCast]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hder : ∀ x : V, ∀ k : ℝ, 1 ≤ k → ‖x‖ ≤ B * k + c₀ → ‖f' x‖ ≤ A * k ^ p := by
    intro x k hk hx
    refine (hL x).trans ?_
    rw [hA, mul_assoc, ← mul_pow]
    gcongr
    nlinarith
  -- the jumps of `f(X)`
  let g : (ℝ≥0∞ × Ω) × E → ℝ := fun x =>
    f (leftPath T Z c β x₀ x.1 + c x) - f (leftPath T Z c β x₀ x.1)
  have hg : Measurable[predictableMark 𝓕] g := by
    let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
    have a : Measurable fun x : (ℝ≥0∞ × Ω) × E => leftPath T Z c β x₀ x.1 := hM.comp measurable_fst
    exact (hfc.measurable.comp (a.add hc)).sub (hfc.measurable.comp a)
  have hgL : ∀ᵐ ω ∂P, ∀ s ∈ Ioc 0 τ, ∀ z, |g ((ENNReal.ofReal s, ω), z)| ≤ A * c₀ * K ω ^ p := by
    filter_upwards [ae_count H hC, hK1] with ω ⟨N, hN⟩ hk s hs z
    have hx := norm_leftPath_le (Z := Z) hc₀ hb₀ hc0 hN x₀ hs.1.le hs.2
    have h1 := (convex_closedBall (0 : V)
        (B * K ω + c₀)).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := f) (f' := f')
      (C := A * K ω ^ p)
      (fun y _ => (hf y).hasFDerivWithinAt)
      (fun y hy => hder y _ hk (by simpa using hy))
      (x := leftPath T Z c β x₀ (ENNReal.ofReal s, ω))
      (y := leftPath T Z c β x₀ (ENNReal.ofReal s, ω) + c ((ENNReal.ofReal s, ω), z))
      (by simpa using hx.trans (le_add_of_nonneg_right hc0))
      (by simpa using (norm_add_le _ _).trans (add_le_add hx (hc₀ _)))
    rw [add_sub_cancel_left] at h1
    calc _ ≤ _ := h1
      _ ≤ A * K ω ^ p * c₀ := by
        gcongr
        exact hc₀ _
      _ = _ := by ring
  have hKi := integrable_pointCount_pow H hC p
  have hgfin : ∫⁻ ω, ∫⁻ q, ENNReal.ofReal |g ((ENNReal.ofReal q.1, ω), q.2)| *
      lam ((ENNReal.ofReal q.1, ω), q.2) ∂((volume.restrict (Ioc 0 τ)).prod ν) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, ∫⁻ _ : ℝ × E, ENNReal.ofReal (A * c₀ * K ω ^ p) * C
      ∂((volume.restrict (Ioc 0 τ)).prod ν) ∂P) ?_ (lintegral_mono_ae ?_)
    · simp only [lintegral_const]
      rw [lintegral_mul_const' _ _ (measure_ne_top _ _),
        lintegral_mul_const' _ _ ENNReal.coe_ne_top]
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top) (measure_ne_top _ _)
      exact (hKi.const_mul (A * c₀)).lintegral_lt_top.ne
    · filter_upwards [hgL] with ω hω
      refine lintegral_mono_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := τ)))] with q hq
      gcongr
      · exact hω _ hq _
      · exact hC _
  obtain ⟨g1, g2, g3⟩ := H.integral_sum hg hgfin
  -- the drift of `f(X)`
  have mr : Measurable fun r : Ω × ℝ => (ENNReal.ofReal r.2, r.1) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).prodMk measurable_fst
  have mβ : Measurable fun r : Ω × ℝ => β (ENNReal.ofReal r.2, r.1) :=
    (hβ.mono (predictable_le 𝓕) le_rfl).comp mr
  have mM : Measurable fun r : Ω × ℝ => leftPath T Z c β x₀ (ENNReal.ofReal r.2, r.1) :=
    (hM.mono (predictable_le 𝓕) le_rfl).comp mr
  have iD : Integrable (fun r : Ω × ℝ => f' (leftPath T Z c β x₀ (ENNReal.ofReal r.2, r.1))
      (β (ENNReal.ofReal r.2, r.1))) (P.prod (volume.restrict (Ioc 0 τ))) := by
    refine (((hKi.const_mul (A * b₀)).comp_fst (volume.restrict (Ioc 0 τ)))).mono' ?_ ?_
    · exact (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        (hf'.comp_stronglyMeasurable mM.stronglyMeasurable).aestronglyMeasurable
        mβ.aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_count H hC),
        Measure.quasiMeasurePreserving_fst.ae hK1, Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := τ)))]
        with r ⟨N, hN⟩ hk hr
      have hx := norm_leftPath_le (Z := Z) hc₀ hb₀ hc0 hN x₀ hr.1.le hr.2
      calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ A * K r.1 ^ p * b₀ := mul_le_mul
            (hder _ _ hk (hx.trans (le_add_of_nonneg_right hc0))) (hb₀ _) (norm_nonneg _)
            (by positivity)
        _ = _ := by ring
  have iD' : Integrable (fun ω => ∫ s in 0..τ, f' (leftPath T Z c β x₀ (ENNReal.ofReal s, ω))
      (β (ENNReal.ofReal s, ω))) P := by
    simp only [intervalIntegral.integral_of_le hτ]
    exact iD.integral_prod_left
  -- the formula along a path
  have hpath : ∀ᵐ ω ∂P, f (pathAt T Z c β x₀ τ ω) = f x₀ +
      (∫ s in 0..τ, f' (leftPath T Z c β x₀ (ENNReal.ofReal s, ω)) (β (ENNReal.ofReal s, ω))) +
      ∑' n, (if T n ω ≤ ENNReal.ofReal τ then g ((T n ω, ω), Z n ω) else 0) := by
    filter_upwards [ae_count H hC] with ω ⟨N, hN⟩
    have hb : IntervalIntegrable (fun s => β (ENNReal.ofReal s, ω)) volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
      exact (integrable_const b₀).mono' (mβ.comp measurable_prodMk_left).aestronglyMeasurable
        (.of_forall fun s => hb₀ _)
    have hTN : ∀ n < N, T n ω ≤ ENNReal.ofReal τ := fun n hn => (hN n).2 hn
    have hTtop : ∀ n < N, T n ω ≠ ⊤ := fun n hn =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTN n hn)
    have hct : ∀ n < N, ENNReal.ofReal (T n ω).toReal = T n ω := fun n hn =>
      ENNReal.ofReal_toReal (hTtop n hn)
    have htτ : ∀ n < N, (T n ω).toReal ≤ τ := fun n hn =>
      ENNReal.toReal_le_of_le_ofReal hτ (hTN n hn)
    obtain ⟨-, hform⟩ := apply_eq_add_sum_jump_add_integral isOpen_univ (fun y _ => hf y)
      hf'.continuousOn hb hτ x₀ (fun n => (T n ω).toReal) (fun n => c ((T n ω, ω), Z n ω)) N
      (fun n _ => ENNReal.toReal_nonneg) htτ (fun i k hik hk =>
        (ENNReal.toReal_lt_toReal (hTtop i (hik.trans hk)) (hTtop k hk)).2
          (H.time_lt hik (hTtop k hk)))
      (x := fun s => x₀ + ∑ i ∈ Finset.range N,
        (if (T i ω).toReal < s then c ((T i ω, ω), Z i ω) else 0) +
          ∫ r in 0..s, β (ENNReal.ofReal r, ω)) (fun _ _ => rfl)
      (fun _ _ => mem_univ _) fun _ _ => mem_univ _
    rw [pathAt, tsum_ite_eq_sum_range hN, tsum_ite_eq_sum_range hN, hform, add_right_comm]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hτ] at hs
      simp only [leftPath_eq hN x₀ hs.1 hs.2]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn := Finset.mem_range.1 hn
      have := leftPath_eq (c := c) (β := β) (Z := Z) hN x₀ ENNReal.toReal_nonneg (htτ n hn)
      rw [hct n hn] at this
      simp only [g, this]
  have i1 := (integrable_const (μ := P) (f x₀)).add iD'
  refine ⟨(i1.add g1).congr ?_, iD, g2, ?_⟩
  · filter_upwards [hpath] with ω hω
    simp only [Pi.add_apply, hω]
  · have e1 := integral_add i1 g1
    have e2 := integral_add (integrable_const (μ := P) (f x₀)) iD'
    simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at e1 e2
    rw [integral_congr_ae hpath, e1, e2, g3]

/-- All the moments of the state before the points are bounded, uniformly in time. -/
theorem integrable_leftPath_pow (x₀ : V) (p : ℕ) :
    Integrable (fun r : Ω × ℝ => (1 + ‖leftPath T Z c β x₀ (ENNReal.ofReal r.2, r.1)‖) ^ p)
      (P.prod (volume.restrict (Ioc 0 τ))) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans (hb₀ (0, ω₀))
  wlog hc0 : 0 ≤ c₀ generalizing c₀
  · exact this (c₀ := |c₀|) (fun x => (hc₀ x).trans (le_abs_self _)) (abs_nonneg _)
  have mM : Measurable fun r : Ω × ℝ => leftPath T Z c β x₀ (ENNReal.ofReal r.2, r.1) :=
    ((H.measurable_leftPath hc hβ x₀).mono (predictable_le 𝓕) le_rfl).comp
      ((ENNReal.measurable_ofReal.comp measurable_snd).prodMk measurable_fst)
  refine (((integrable_pointCount_pow H hC p).const_mul ((1 + (‖x₀‖ + c₀ + b₀ * τ)) ^ p)).comp_fst
    (volume.restrict (Ioc 0 τ))).mono' ((mM.norm.const_add 1).pow_const p).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_count H hC),
    Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := τ)))]
    with r ⟨N, hN⟩ hr
  have hτ : 0 ≤ τ := hr.1.le.trans hr.2
  have hx := norm_leftPath_le (Z := Z) hc₀ hb₀ hc0 hN x₀ hr.1.le hr.2
  have hk : 1 ≤ (pointCount T τ r.1).toReal := by
    rw [pointCount_eq hN, ENNReal.toReal_natCast]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
  gcongr
  nlinarith

/-- All the moments of the final state are finite. -/
theorem integrable_pathAt_pow (hτ : 0 ≤ τ) (x₀ : V) (p : ℕ) :
    Integrable (fun ω => (1 + ‖pathAt T Z c β x₀ τ ω‖) ^ p) P := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans (hb₀ (0, ω₀))
  wlog hc0 : 0 ≤ c₀ generalizing c₀
  · exact this (c₀ := |c₀|) (fun x => (hc₀ x).trans (le_abs_self _)) (abs_nonneg _)
  refine ((integrable_pointCount_pow H hC p).const_mul ((1 + (‖x₀‖ + c₀ + b₀ * τ)) ^ p)).mono'
    (((H.measurable_pathAt hc hβ hτ x₀).norm.const_add 1).pow_const p).aestronglyMeasurable ?_
  filter_upwards [ae_count H hC] with ω ⟨N, hN⟩
  have hx := norm_pathAt_le (Z := Z) hc₀ hb₀ hc0 hτ hN x₀
  have hk : 1 ≤ (pointCount T τ ω).toReal := by
    rw [pointCount_eq hN, ENNReal.toReal_natCast]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
  gcongr
  nlinarith

end Growth

end HasPredictableIntensity

end ProbabilityTheory.MarkedPointProcess
