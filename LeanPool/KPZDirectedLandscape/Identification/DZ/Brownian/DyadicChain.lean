/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.BrownianMotion.Basic
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.GaussianLyapunov
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Lyapunov bounds along geometrically separated Brownian times

For a pre-Brownian motion `B` and a finite set `S` of positive times with ratio at least `2`
between any two of them, the one-step property `LyapunovStep θ γ ρ` iterates to

`P (θ ≤ B t / √t for all t ∈ S) ≤ ρ ^ |S| (1 + γ)`.

The proof is an induction on the largest time, using the weak Markov property
`IsPreBrownianReal.indepFun_shift`. -/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The indicator weight of a normalized Brownian value. -/
private noncomputable def chainInd (θ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  (Ici θ).indicator 1 (B t ω / √(t : ℝ))

private theorem chainInd_aemeasurable (hB : IsPreBrownianReal B P) (θ : ℝ) (t : ℝ≥0) :
    AEMeasurable (chainInd θ B t) P :=
  (measurable_const.indicator measurableSet_Ici).comp_aemeasurable
    ((hB.aemeasurable t).div_const _)

/-- One induction step of the Lyapunov chain. -/
private theorem chain_step [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P) {θ γ ρ : ℝ}
    (hstep : LyapunovStep θ γ ρ) (S : Finset ℝ≥0) (T : ℝ≥0) (hT : 0 < T)
    (hτT : 2 * S.sup id ≤ T) :
    ∫⁻ ω, (chainInd θ B T ω * ∏ t ∈ S, chainInd θ B t ω) *
        ENNReal.ofReal (1 + γ * exp (B T ω / √(T : ℝ))) ∂P ≤
      ENNReal.ofReal ρ * ∫⁻ ω, (∏ t ∈ S, chainInd θ B t ω) *
        ENNReal.ofReal (1 + γ * exp (B (S.sup id) ω / √((S.sup id : ℝ≥0) : ℝ))) ∂P := by
  obtain ⟨hγ, hρ, hstep⟩ := hstep
  set τ : ℝ≥0 := S.sup id with hτ_def
  have hτle : τ ≤ T := le_trans (le_mul_of_one_le_left zero_le (by norm_num)) hτT
  have hτ0 : (0 : ℝ) ≤ τ := τ.val_nonneg
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsT : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  -- The past and the increment.
  let U : Ω → ℝ≥0∞ × ℝ := fun ω => (∏ t ∈ S, chainInd θ B t ω, B τ ω)
  let W : Ω → ℝ := fun ω => B T ω - B τ ω
  let H : (ℝ≥0∞ × ℝ) × ℝ → ℝ≥0∞ := fun p =>
    p.1.1 * ((Ici θ).indicator 1 ((p.1.2 + p.2) / √(T : ℝ)) *
      ENNReal.ofReal (1 + γ * exp ((p.1.2 + p.2) / √(T : ℝ))))
  have hHm : Measurable H := by
    have hx : Measurable (fun p : (ℝ≥0∞ × ℝ) × ℝ => (p.1.2 + p.2) / √(T : ℝ)) := by fun_prop
    exact measurable_fst.fst.mul (((measurable_const.indicator measurableSet_Ici).comp hx).mul
      (ENNReal.measurable_ofReal.comp ((measurable_const.add
        (measurable_const.mul (measurable_exp.comp hx))))))
  have hUm : AEMeasurable U P :=
    (Finset.aemeasurable_fun_prod S fun t _ => chainInd_aemeasurable hB θ t).prodMk
      (hB.aemeasurable τ)
  have hWm : AEMeasurable W P := (hB.aemeasurable T).sub (hB.aemeasurable τ)
  -- Independence of the past and the increment.
  have hind : IndepFun U W P := by
    let gU : (Iic τ → ℝ) → ℝ≥0∞ × ℝ := fun p =>
      (∏ t ∈ S, (Ici θ).indicator 1
        ((if h : t ≤ τ then p ⟨t, Set.mem_Iic.2 h⟩ else 0) / √(t : ℝ)), p ⟨τ, le_rfl⟩)
    let gW : (ℝ≥0 → ℝ) → ℝ := fun f => f (T - τ)
    have hgU : Measurable gU := by
      refine Measurable.prodMk (Finset.measurable_fun_prod S fun t _ => ?_)
        (measurable_pi_apply _)
      refine (measurable_const.indicator measurableSet_Ici).comp (Measurable.div_const ?_ _)
      by_cases h : t ≤ τ
      · simp only [h, dite_true]
        exact measurable_pi_apply _
      · simp only [h, dite_false]
        exact measurable_const
    have hgW : Measurable gW := measurable_pi_apply _
    have h := (hB.indepFun_shift τ).comp hgW hgU
    have hU : U = gU ∘ fun ω (t : Iic τ) => B t ω := by
      funext ω
      refine Prod.ext (Finset.prod_congr rfl fun t ht => ?_) rfl
      have htτ : t ≤ τ := Finset.le_sup (f := id) ht
      simp only [chainInd, htτ, dite_true]
    have hW : W = gW ∘ fun ω t => B (τ + t) ω - B τ ω := by
      funext ω
      simp only [W, gW, Function.comp_apply, add_tsub_cancel_of_le hτle]
    rw [hU, hW]
    exact h.symm
  -- Law of the increment.
  have hWlaw : P.map W = gaussianReal 0 (nndist T τ) := (hB.hasLaw_sub T τ).map_eq
  -- Rewrite the integrand through `(U, W)`.
  have hLHS : ∫⁻ ω, (chainInd θ B T ω * ∏ t ∈ S, chainInd θ B t ω) *
      ENNReal.ofReal (1 + γ * exp (B T ω / √(T : ℝ))) ∂P = ∫⁻ ω, H (U ω, W ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    simp only [H, U, W, chainInd, add_sub_cancel]
    ring
  rw [hLHS, ← lintegral_map' hHm.aemeasurable (hUm.prodMk hWm),
    (indepFun_iff_map_prod_eq_prod_map_map hUm hWm).1 hind, lintegral_prod _ hHm.aemeasurable,
    hWlaw]
  -- Pointwise one-step bound, valid off a null set when `τ = 0`.
  set r : ℝ := √(τ : ℝ) / √(T : ℝ) with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hrsq : r ^ 2 = (τ : ℝ) / T := by
    rw [hr_def, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have hτT' : 2 * (τ : ℝ) ≤ T := by exact_mod_cast hτT
  have hr34 : r ≤ 3 / 4 := by
    have : r ^ 2 ≤ (3 / 4) ^ 2 := by
      rw [hrsq, div_le_iff₀ (by exact_mod_cast hT)]
      nlinarith
    nlinarith
  set σ2 : ℝ≥0 := ⟨1 - r ^ 2, by nlinarith⟩ with hσ2_def
  have hσ2 : (σ2 : ℝ) = 1 - r ^ 2 := rfl
  have hgauss : gaussianReal 0 (nndist T τ) =
      (gaussianReal 0 σ2).map (fun w => √(T : ℝ) * w) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, hσ2, hrsq, coe_nnDist, NNReal.dist_eq,
      abs_of_nonneg (sub_nonneg.2 (show (τ : ℝ) ≤ T by exact_mod_cast hτle)),
      sq_sqrt (show (0 : ℝ) ≤ T by positivity)]
    field_simp
  have hae : ∀ᵐ u ∂P.map U, 0 < τ ∨ u.2 = 0 := by
    rw [ae_map_iff hUm (p := fun u : ℝ≥0∞ × ℝ => 0 < τ ∨ u.2 = 0)
      ((MeasurableSet.const (0 < τ)).union (measurableSet_eq_fun measurable_snd
        measurable_const))]
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ τ) with h0 | h0
    · filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
      right
      change B τ ω = 0
      rw [← h0]
      exact hω
    · exact ae_of_all _ fun _ => Or.inl h0
  calc ∫⁻ u, ∫⁻ x, H (u, x) ∂(gaussianReal 0 (nndist T τ)) ∂P.map U
      ≤ ∫⁻ u, u.1 * ENNReal.ofReal (ρ * (1 + γ * exp (u.2 / √(τ : ℝ)))) ∂P.map U := by
        refine lintegral_mono_ae (hae.mono fun u hu => ?_)
        rw [hgauss, lintegral_map (f := fun x => H (u, x)) (hHm.comp measurable_prodMk_left)
          (by fun_prop)]
        simp only [H]
        have hx : Measurable (fun w : ℝ => (u.2 + √(T : ℝ) * w) / √(T : ℝ)) := by fun_prop
        have hmw : Measurable (fun w : ℝ => (Ici θ).indicator (1 : ℝ → ℝ≥0∞)
            ((u.2 + √(T : ℝ) * w) / √(T : ℝ)) *
            ENNReal.ofReal (1 + γ * exp ((u.2 + √(T : ℝ) * w) / √(T : ℝ)))) :=
          ((measurable_const.indicator measurableSet_Ici).comp hx).mul
            (ENNReal.measurable_ofReal.comp ((measurable_const.add
              (measurable_const.mul (measurable_exp.comp hx)))))
        rw [lintegral_const_mul _ hmw]
        · gcongr
          have hrv : r * (u.2 / √(τ : ℝ)) = u.2 / √(T : ℝ) := by
            rcases hu with hu | hu
            · have : 0 < √(τ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hu)
              rw [hr_def]
              field_simp
            · rw [hu]
              simp
          have key := hstep r hr0 hr34 σ2 hσ2 (u.2 / √(τ : ℝ))
          rw [hrv] at key
          refine le_trans (le_of_eq (lintegral_congr fun w => ?_)) key
          rw [add_div, mul_div_cancel_left₀ _ hsT.ne']
    _ = ENNReal.ofReal ρ * ∫⁻ ω, (∏ t ∈ S, chainInd θ B t ω) *
          ENNReal.ofReal (1 + γ * exp (B τ ω / √(τ : ℝ))) ∂P := by
        have hm : Measurable (fun u : ℝ≥0∞ × ℝ =>
            u.1 * ENNReal.ofReal (ρ * (1 + γ * exp (u.2 / √(τ : ℝ))))) := by
          exact measurable_fst.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
        rw [lintegral_map' hm.aemeasurable hUm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω => ?_
        simp only [U, ENNReal.ofReal_mul hρ]
        ring

/-- **Lyapunov chain bound**, integrated form. -/
theorem lyapunov_chain_lintegral (hB : IsPreBrownianReal B P) {θ γ ρ : ℝ}
    (hstep : LyapunovStep θ γ ρ) (S : Finset ℝ≥0) (hpos : ∀ t ∈ S, 0 < t)
    (hgap : ∀ s ∈ S, ∀ t ∈ S, s < t → 2 * s ≤ t) :
    ∫⁻ ω, (∏ t ∈ S, (Ici θ).indicator 1 (B t ω / √(t : ℝ))) *
        ENNReal.ofReal (1 + γ * exp (B (S.sup id) ω / √((S.sup id : ℝ≥0) : ℝ))) ∂P ≤
      ENNReal.ofReal (ρ ^ S.card * (1 + γ)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hρ : 0 ≤ ρ := hstep.2.1
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert T S hlt ih =>
    have hTS : T ∉ S := fun h => lt_irrefl _ (hlt T h)
    have hT : 0 < T := hpos T (Finset.mem_insert_self _ _)
    have hsup : (insert T S).sup id = T := by
      rw [Finset.sup_insert]
      exact sup_eq_left.2 (Finset.sup_le fun s hs => (hlt s hs).le)
    have hτT : 2 * S.sup id ≤ T := by
      rcases S.eq_empty_or_nonempty with h | h
      · simp [h]
      · obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_sup S h id
        rw [hseq]
        exact hgap s (Finset.mem_insert_of_mem hs) T (Finset.mem_insert_self _ _) (hlt s hs)
    have ih' := ih (fun t ht => hpos t (Finset.mem_insert_of_mem ht))
      (fun s hs t ht => hgap s (Finset.mem_insert_of_mem hs) t (Finset.mem_insert_of_mem ht))
    simp only [Finset.prod_insert hTS, hsup, Finset.card_insert_of_notMem hTS]
    calc _ ≤ _ := chain_step hB hstep S T hT hτT
      _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal (ρ ^ S.card * (1 + γ)) := by
          gcongr
          exact ih'
      _ = ENNReal.ofReal (ρ ^ (S.card + 1) * (1 + γ)) := by
          rw [← ENNReal.ofReal_mul hρ]
          ring_nf

/-- **Lyapunov chain bound.** Along times with pairwise ratio at least `2`, the probability that
every normalized value `B t / √t` stays above `θ` decays geometrically. -/
theorem lyapunov_chain_measure_le (hB : IsPreBrownianReal B P) {θ γ ρ : ℝ}
    (hstep : LyapunovStep θ γ ρ) (S : Finset ℝ≥0) (hpos : ∀ t ∈ S, 0 < t)
    (hgap : ∀ s ∈ S, ∀ t ∈ S, s < t → 2 * s ≤ t) :
    P {ω | ∀ t ∈ S, θ ≤ B t ω / √(t : ℝ)} ≤ ENNReal.ofReal (ρ ^ S.card * (1 + γ)) := by
  have hγ : 0 ≤ γ := hstep.1
  set f : Ω → ℝ≥0∞ := fun ω => (∏ t ∈ S, (Ici θ).indicator 1 (B t ω / √(t : ℝ))) *
      ENNReal.ofReal (1 + γ * exp (B (S.sup id) ω / √((S.sup id : ℝ≥0) : ℝ))) with hf
  have hfm : AEMeasurable f P :=
    (Finset.aemeasurable_fun_prod S fun t _ => chainInd_aemeasurable hB θ t).mul
      (ENNReal.measurable_ofReal.comp_aemeasurable ((((hB.aemeasurable _).div_const _).exp.const_mul
        _).const_add _))
  calc P {ω | ∀ t ∈ S, θ ≤ B t ω / √(t : ℝ)} ≤ P {ω | 1 ≤ f ω} := by
        refine measure_mono fun ω (hω : ∀ t ∈ S, θ ≤ B t ω / √(t : ℝ)) => ?_
        have h1 : ∏ t ∈ S, (Ici θ).indicator (1 : ℝ → ℝ≥0∞) (B t ω / √(t : ℝ)) = 1 :=
          Finset.prod_eq_one fun t ht => by
            rw [indicator_of_mem (show B t ω / √(t : ℝ) ∈ Ici θ from hω t ht)]
            rfl
        change 1 ≤ (∏ t ∈ S, (Ici θ).indicator (1 : ℝ → ℝ≥0∞) (B t ω / √(t : ℝ))) *
          ENNReal.ofReal (1 + γ * exp (B (S.sup id) ω / √((S.sup id : ℝ≥0) : ℝ)))
        rw [h1, one_mul, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by
          have : 0 ≤ γ * exp (B (S.sup id) ω / √((S.sup id : ℝ≥0) : ℝ)) := by positivity
          linarith)
    _ = 1 * P {ω | 1 ≤ f ω} := (one_mul _).symm
    _ ≤ ∫⁻ ω, f ω ∂P := mul_meas_ge_le_lintegral₀ hfm 1
    _ ≤ _ := lyapunov_chain_lintegral hB hstep S hpos hgap

end KPZIdentification.DZ.Brownian
