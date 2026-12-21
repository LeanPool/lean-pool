/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellNoiseIVP

/-! # At fixed density, true positive-noise responses converge to the zero-noise response -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ComplexConjugate

namespace C201.AppendixB.SmoothCell
open C201.TiltedCell C201.SpikeTransfer

private theorem native_operator_bound {L m b R : ℝ} {n : ℕ} {ρ : ℝ → ℝ} {ε : ℝ} (he : |ε| ≤ 1)
    (hR : ∀ t ∈ Icc 0 L, |ρ t| ≤ R) :
    ∀ t ∈ Icc 0 L,
      ‖coefficient (cellA m b ε n) (ρ t)‖ ≤
        ‖cellA m b 0 n‖ + R * ‖cellJ‖ + ‖noiseOperator n‖ + 1 := by
  intro t ht
  rw [cell_noise_coefficient]
  calc
    _ ≤ ‖coefficient (cellA m b 0 n) (ρ t)‖ + ‖ε • noiseOperator n‖ := norm_add_le _ _
    _ ≤ (‖cellA m b 0 n‖ + R * ‖cellJ‖) + ‖noiseOperator n‖ := by
      apply add_le_add
      · unfold coefficient
        apply (norm_add_le _ _).trans
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg cellJ))
      · rw [norm_smul, Real.norm_eq_abs]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right he (norm_nonneg (noiseOperator n))
    _ ≤ _ := le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 from zero_le_one)

private theorem noisy_transfer_tendsto {L m b R : ℝ} (n : ℕ) (hL : 0 ≤ L) (hR0 : 0 ≤ R)
    {ρ : ℝ → ℝ} (hR : ∀ t ∈ Icc 0 L, |ρ t| ≤ R) {ε : ℕ → ℝ} (he : ∀ k, |ε k| ≤ 1)
    (he0 : Tendsto ε atTop (𝓝 0)) {Q : ℕ → Op} {Q₀ : Op}
    (hQ :
      ∀ k x,
        ∃ U : ℝ → State,
          U 0 = x ∧
            (∀ t ∈ Icc 0 L, HasDerivAt U (coefficient (cellA m b (ε k) n) (ρ t) (U t)) t) ∧
              Q k x = U L)
    (hQ₀ :
      ∀ x,
        ∃ U : ℝ → State,
          U 0 = x ∧
            (∀ t ∈ Icc 0 L, HasDerivAt U (coefficient (cellA m b 0 n) (ρ t) (U t)) t) ∧
              Q₀ x = U L) :
    Tendsto Q atTop (𝓝 Q₀) := by
  let B := fun t ↦ coefficient (cellA m b 0 n) (ρ t)
  let D := noiseOperator n
  let K := ‖cellA m b 0 n‖ + R * ‖cellJ‖ + ‖D‖ + 1
  let H := fun e : ℝ ↦ gronwallBound 0 K (|e| * ‖D‖ * Real.exp (K * L)) L
  have hK : 0 < K := by dsimp [K]; positivity
  have hH : Tendsto (fun k ↦ H (ε k)) atTop (𝓝 0) := by
    have hc : Continuous H := (gronwallBound_continuous_ε 0 K L).comp (by fun_prop)
    simpa only [H, Function.comp_def, abs_zero, zero_mul, gronwallBound_ε0_δ0] using
      (hc.tendsto 0).comp he0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hH
  have hHpos : 0 ≤ H (ε k) := by
    rw [show H (ε k) = gronwallBound 0 K (|ε k| * ‖D‖ * Real.exp (K * L)) L from rfl,
      gronwallBound_of_K_ne_0 hK.ne']
    have hexp : 1 ≤ Real.exp (K * L) := Real.one_le_exp (mul_nonneg hK.le hL)
    positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hHpos
  intro x
  obtain ⟨V, hV0, hV, hVL⟩ := hQ k x
  obtain ⟨U, hU0, hU, hUL⟩ := hQ₀ x
  have hB₀ : ∀ t ∈ Icc 0 L, ‖B t‖ ≤ K := native_operator_bound (ε := 0) (by norm_num) hR
  have hB : ∀ t ∈ Icc 0 L, ‖B t + ε k • D‖ ≤ K := by
    intro t ht
    rw [← cell_noise_coefficient n m b (ε k) (ρ t)]
    exact native_operator_bound (he k) hR t ht
  have hV' : ∀ t ∈ Icc 0 L, HasDerivAt V ((B t + ε k • D) (V t)) t := by
    intro t ht
    change HasDerivAt V ((coefficient (cellA m b 0 n) (ρ t) + ε k • noiseOperator n) (V t)) t
    rw [← cell_noise_coefficient n m b (ε k) (ρ t)]
    exact hV t ht
  have hU' : ∀ t ∈ Icc 0 L, ‖U t‖ ≤ ‖x‖ * Real.exp (K * L) := by
    simpa only [hU0] using native_reference_curve_bound hK.le hB₀ hU
  have hh := native_noise_curve_bound hK.le (by positivity) hB hU hV' hU' L ⟨hL, le_rfl⟩
  change ‖Q k x - Q₀ x‖ ≤ H (ε k) * ‖x‖
  rw [hVL, hUL]
  rw [hV0, hU0, sub_self, norm_zero] at hh
  refine hh.trans_eq ?_
  dsimp [H]
  rw [gronwallBound_of_K_ne_0 hK.ne', gronwallBound_of_K_ne_0 hK.ne']
  ring

private theorem native_weighted_difference {n : ℕ} {L R C : ℝ} {ρ : ℝ → ℝ} {f g : ℝ → ℂ}
    (hL : 0 < L) (hρ : ContinuousOn ρ (Icc 0 L)) (hf : ContinuousOn f (Icc 0 L))
    (hg : ContinuousOn g (Icc 0 L)) (hR : ∀ t ∈ Icc 0 L, |ρ t| ≤ R)
    (hfg : ∀ t ∈ Icc 0 L, ‖f t - g t‖ ≤ C) :
    ‖observable n L ρ f - observable n L ρ g‖ ≤ R * C := by
  have hp : Continuous (fun t ↦ conj (Cell.phase n t)) := by
    apply Complex.continuous_conj.comp
    unfold Cell.phase
    fun_prop
  have hi (q : ℝ → ℂ) (hq : ContinuousOn q (Icc 0 L)) :
    IntervalIntegrable (fun t ↦ ρ t • (q t * conj (Cell.phase n t))) volume 0 L :=
    (hρ.smul (hq.mul hp.continuousOn)).intervalIntegrable_of_Icc hL.le
  have hsplit :
    (∫ t in 0..L, ρ t • (f t * conj (Cell.phase n t))) -
        (∫ t in 0..L, ρ t • (g t * conj (Cell.phase n t))) =
      ∫ t in 0..L, ρ t • ((f t - g t) * conj (Cell.phase n t)) := by
    rw [← intervalIntegral.integral_sub (hi f hf) (hi g hg)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [sub_mul, smul_sub]
  have hb : ‖∫ t in 0..L, ρ t • ((f t - g t) * conj (Cell.phase n t))‖ ≤ R * C * L := by
    have hpw (t : ℝ) (ht : t ∈ Set.uIoc 0 L) :
      ‖ρ t • ((f t - g t) * conj (Cell.phase n t))‖ ≤ R * C := by
      rw [uIoc_of_le hL.le] at ht
      obtain ht' := Ioc_subset_Icc_self ht
      rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_conj, phase_norm, mul_one]
      exact
        mul_le_mul (hR _ ht') (hfg _ ht') (norm_nonneg _) ((abs_nonneg _).trans (hR _ ht'))
    simpa [abs_of_pos hL] using intervalIntegral.norm_integral_le_of_norm_le_const hpw
  unfold observable
  rw [← mul_sub, hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le]
  calc
    _ ≤ L⁻¹ * (R * C * L) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = R * C := by field_simp

/-- Actual fixed-density twisted modes for every nonnegative ε in the sequence;
their weighted responses tend to the given genuine zero-noise solution. -/
theorem noisy_mode_response_tendsto (n : ℕ) {m b L : ℝ} (hm : 0 < m) (hL : 0 < L) {ρ : ℝ → ℝ}
    (hρc : ContinuousOn ρ (Icc 0 L)) (hρ : ∀ t ∈ Icc 0 L, 0 < ρ t) {f₀ p₀ : ℝ → ℂ}
    (h₀ : CellEnergy.Solves m b ρ (fun t ↦ ρ t • Cell.phase n t) L f₀ p₀)
    (hf₀ : f₀ L = Cell.phase n L * f₀ 0) (hp₀ : p₀ L = Cell.phase n L * p₀ 0) {ε : ℕ → ℝ}
    (he : ∀ k, ε k ∈ Icc 0 1) (he0 : Tendsto ε atTop (𝓝 0)) :
    ∃ f p : ℕ → ℝ → ℂ,
      (∀ k,
          CellEnergy.Solves m b (fun t ↦ ρ t + ε k * (n : ℝ) ^ 2)
              (fun t ↦ ρ t • Cell.phase n t) L (f k) (p k) ∧
            f k L = Cell.phase n L * f k 0 ∧ p k L = Cell.phase n L * p k 0) ∧
        Tendsto (fun k ↦ observable n L ρ (f k)) atTop (𝓝 (observable n L ρ f₀)) := by
  obtain ⟨R', hR'⟩ := isCompact_Icc.exists_bound_of_continuousOn hρc
  let R := max R' 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR (t : ℝ) (ht : t ∈ Icc 0 L) : |ρ t| ≤ R := by
    exact (hR' t ht).trans (le_max_left _ _)
  let ν := Cell.phase n L
  have hev (e : ℝ) :=
    exists_native_evaluations hL.le (show L ∈ Icc 0 L from ⟨hL.le, le_rfl⟩) (cellA m b e n) ρ
      hρc
  choose P Q hPQ using hev
  have hQ (e : ℝ) (x : State) :
    ∃ U : ℝ → State,
      U 0 = x ∧
        (∀ t ∈ Icc 0 L, HasDerivAt U (coefficient (cellA m b e n) (ρ t) (U t)) t) ∧
          Q e x = U L := by
    obtain ⟨U, hU0, hU, _, hUL⟩ := hPQ e x
    exact ⟨U, hU0, hU, hUL⟩
  have hQlim :=
    noisy_transfer_tendsto (m := m) (b := b) n hL.le hR0 hR
      (fun k ↦ by simpa only [abs_of_nonneg (he k).1] using (he k).2) he0 (fun k ↦ hQ (ε k))
      (hQ 0)
  have hRef := noisy_mismatch_isUnit n hm hL (ε := 0) le_rfl hρ (hQ 0)
  have hbvp (k : ℕ) :
    ∃ fk pk : ℝ → ℂ,
      CellEnergy.Solves m b (fun t ↦ ρ t + ε k * (n : ℝ) ^ 2) (fun t ↦ ρ t • Cell.phase n t) L
          fk pk ∧
        fk L = ν * fk 0 ∧ pk L = ν * pk 0 := by
    obtain ⟨f, p, hder, hf, hp, _⟩ :=
      TwistedCell.exists_unique_physical_twisted_cell (n : ℤ) ρ (b := b) hm hL (he k).1 hρc hρ
    exact
      ⟨f, p, by simpa only [cell_phase_agrees, Int.cast_natCast] using hder, by
        simpa only [ν, cell_phase_agrees] using hf, by
        simpa only [ν, cell_phase_agrees] using hp⟩
  choose f p hfp using hbvp
  let x := fun k ↦ ((f k 0, p k 0) : Pair)
  let x₀ : Pair := (f₀ 0, p₀ 0)
  have huv (k : ℕ) := hQ (ε k) (liftPair (x k) + phaseSeed)
  choose U hU₀ hUd hUL using huv
  obtain ⟨V, hV₀, hVd, hVL⟩ := hQ 0 (liftPair x₀ + phaseSeed)
  have hrV : EqOn V (fun t ↦ (f₀ t, p₀ t, Cell.phase n t)) (Icc 0 L) :=
    physical_matches_native_noise n hρc (by simpa only [zero_mul, add_zero] using h₀) hV₀ hVd
  have hrU (k : ℕ) := physical_matches_native_noise n hρc (hfp k).1 (hU₀ k) (hUd k)
  have htw (k : ℕ) : pair (Q (ε k) (liftPair (x k) + phaseSeed)) = ν • x k := by
    rw [hUL k, hrU k ⟨hL.le, le_rfl⟩]
    exact Prod.ext (hfp k).2.1 (hfp k).2.2
  have href : pair (Q 0 (liftPair x₀ + phaseSeed)) = ν • x₀ := by
    rw [hVL, hrV ⟨hL.le, le_rfl⟩]
    exact Prod.ext hf₀ hp₀
  obtain ⟨hxlim, hxread⟩ := native_boundary_pairs_tendsto hQlim hRef htw
  let xstar := (Ring.inverse (mismatch ν (Q 0))) (-(pair (Q 0 phaseSeed)))
  have hxstar : xstar = x₀ := by
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hRef).1
    change pair (Q 0 (liftPair xstar)) - ν • xstar = pair (Q 0 (liftPair x₀)) - ν • x₀
    have h' (z : Pair) (hz : pair (Q 0 (liftPair z + phaseSeed)) = ν • z) :
      pair (Q 0 (liftPair z)) - ν • z = -pair (Q 0 phaseSeed) := by
      simp only [map_add] at hz
      rw [← hz]
      abel
    exact (h' xstar hxread).trans (h' x₀ href).symm
  have hinit : Tendsto (fun k ↦ ‖U k 0 - V 0‖) atTop (𝓝 0) := by
    rw [show
        (fun k ↦ ‖U k 0 - V 0‖) =
          (fun z : Pair ↦ ‖(liftPair z + phaseSeed) - (liftPair x₀ + phaseSeed)‖) ∘ x
        from funext (fun k ↦ by simp only [Function.comp_def, hU₀, hV₀])]
    have hc :
      Continuous (fun z : Pair ↦ ‖(liftPair z + phaseSeed) - (liftPair x₀ + phaseSeed)‖) := by
      fun_prop
    have hx : Tendsto x atTop (𝓝 x₀) := by rwa [← hxstar]
    simpa only [sub_self, norm_zero] using (hc.tendsto _).comp hx
  let B := fun t ↦ coefficient (cellA m b 0 n) (ρ t)
  let D := noiseOperator n
  let K := ‖cellA m b 0 n‖ + R * ‖cellJ‖ + ‖D‖ + 1
  let C := ‖V 0‖ * Real.exp (K * L)
  let E := fun k ↦ gronwallBound ‖U k 0 - V 0‖ K (|ε k| * ‖D‖ * C) L
  have hK : 0 < K := by dsimp [K]; positivity
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have hc : Continuous (fun y : ℝ × ℝ ↦ gronwallBound y.1 K (|y.2| * ‖D‖ * C) L) := by
      simp only [gronwallBound_of_K_ne_0 hK.ne']
      fun_prop
    simpa only [E, Function.comp_def, abs_zero, zero_mul, gronwallBound_ε0_δ0] using
      (hc.tendsto (0, 0)).comp (hinit.prodMk_nhds he0)
  have hBc : ∀ t ∈ Icc 0 L, ‖B t‖ ≤ K := native_operator_bound (ε := 0) (by norm_num) hR
  have hVbound := native_reference_curve_bound hK.le hBc hVd
  have hdist (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 L) : ‖U k t - V t‖ ≤ E k := by
    have hBk (s : ℝ) (hs : s ∈ Icc 0 L) : ‖B s + ε k • D‖ ≤ K := by
      rw [← cell_noise_coefficient n m b (ε k) (ρ s)]
      exact
        native_operator_bound
          (show |ε k| ≤ 1 by simpa [(abs_of_nonneg (he k).1)] using (he k).2) hR s hs
    have hUk (s : ℝ) (hs : s ∈ Icc 0 L) : HasDerivAt (U k) ((B s + ε k • D) (U k s)) s := by
      change
        HasDerivAt (U k) ((coefficient (cellA m b 0 n) (ρ s) + ε k • noiseOperator n) (U k s))
          s
      rw [← cell_noise_coefficient n m b (ε k) (ρ s)]
      exact hUd k s hs
    have hC : 0 ≤ C := by dsimp [C]; positivity
    exact native_noise_curve_bound hK.le hC hBk hVd hUk hVbound t ht
  have hfc (k : ℕ) : ContinuousOn (f k) (Icc 0 L) := fun t ht ↦
    ((hfp k).1.1 t ht).continuousWithinAt
  have hVc : ContinuousOn f₀ (Icc 0 L) := fun t ht ↦ (h₀.1 t ht).continuousWithinAt
  have hobs : Tendsto (fun k ↦ observable n L ρ (f k)) atTop (𝓝 (observable n L ρ f₀)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hb : Tendsto (fun k ↦ R * E k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := R)).mul hE0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hb
    apply native_weighted_difference hL hρc (hfc k) hVc hR
    intro t ht
    have h := (norm_fst_le (U k t - V t)).trans (hdist k t ht)
    simpa only [hrU k ht, hrV ht, Prod.fst_sub] using h
  exact ⟨f, p, hfp, hobs⟩

end C201.AppendixB.SmoothCell
