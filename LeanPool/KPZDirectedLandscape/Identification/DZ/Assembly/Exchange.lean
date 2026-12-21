/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.ExchangeBound
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Endpoints
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.ExchangeRates
import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.TestFunctions
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dauvergne–Zhang Proposition 3.8 from Proposition 3.9 and Lemma 3.10

The Lindeberg exchange (DZ, proof of Proposition 3.8): for a bounded Lipschitz test function
`φ` and a measurable `A`, `u ↦ E[1_A(R) φ(M_u)]` takes the same value at `u = 0` and `u = 1`.
The two end pieces `[0, θ]` and `[1 - θ, 1]` are controlled by Lemma 3.10 alone; the middle
`[θ, 1 - θ]` is cut into `n` steps, each exchanged with the coupling of Proposition 3.9 at cost
`o(1/n)`. Test functions of this form determine laws on `X × ℝ^k` (`TestFunctions.lean`), which
gives (22).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport PathLaws.DL.Draft

/-- The middle of the exchange: `n` steps of Proposition 3.9 over `[θ, 1 - θ]`. -/
theorem abs_interpMean_middle_le {k : ℕ} {a : Fin k → ℝ}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} {μ : FieldLaw} {y : Fin k → ℝ}
    {A : Set (Fin k → C(ℝ, ℝ))} (hA : MeasurableSet A) {φ : (Fin k → ℝ) → ℝ}
    (hφm : Measurable φ) (hφ1 : ∀ m, |φ m| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hφL : ∀ m m', |φ m - φ m'| ≤ L * dist m m') {Ct c : ℝ} (hc : 0 < c)
    (hT : ∀ γ : Measure ((Fin k → C(ℝ, ℝ)) × Field × Field), IsProbabilityMeasure γ →
      γ.map Prod.fst = horizonLaw a → γ.map (fun ω => ω.2.1) = (dovFieldLaw P : Measure Field) →
      γ.map (fun ω => ω.2.2) = (μ : Measure Field) →
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∀ (i : Fin k) (M : ℝ), 0 < M →
        γ.real {ω | M * (1 - Real.log (t - s)) ^ 2 * (t - s) ^ ((1 : ℝ) / 3) <
          |interpVec y s ω i - interpVec y t ω i|} ≤ Ct * Real.exp (-(c * M)))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 4) {δ C : ℝ}
    (hC : ∀ s t : ℝ, θ ≤ s → s < t → t ≤ 1 - θ →
      ∃ γ : Measure ((Fin k → C(ℝ, ℝ)) × Field × Field), IsProbabilityMeasure γ ∧
        γ.map Prod.fst = horizonLaw a ∧
        γ.map (fun ω => ω.2.1) = (dovFieldLaw P : Measure Field) ∧
        γ.map (fun ω => ω.2.2) = (μ : Measure Field) ∧
        γ.map (fun ω => (ω.1, interpVec y s ω)) =
          (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y s ω)) ∧
        γ.map (fun ω => (ω.1, interpVec y t ω)) =
          (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y t ω)) ∧
        γ.real {ω | interpVec y s ω ≠ interpVec y t ω} ≤ C * (t - s) ^ ((2 : ℝ) / 3 + δ))
    {n : ℕ} (hn : 1 ≤ n) :
    |interpMean a P μ A φ y θ - interpMean a P μ A φ y (1 - θ)| ≤
      (1 - 2 * θ) * exchangeRate L c C k Ct δ ((1 - 2 * θ) / n) := by
  set h : ℝ := (1 - 2 * θ) / n with hhdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < h := div_pos (by linarith) hn0
  have hnh : (n : ℝ) * h = 1 - 2 * θ := by rw [hhdef]; field_simp
  have hh1 : h < 1 := by
    have : h ≤ 1 - 2 * θ := div_le_self (by linarith) (by exact_mod_cast hn)
    linarith
  have hM : 0 < (2 / c) * -Real.log h :=
    mul_pos (div_pos two_pos hc) (neg_pos.mpr (Real.log_neg hh hh1))
  set f := interpMean a P μ A φ y
  set t : ℕ → ℝ := fun i => θ + i * h with htdef
  have hstep : ∀ i ∈ Finset.range n, |f (t i) - f (t (i + 1))| ≤
      h * exchangeRate L c C k Ct δ h := by
    intro i hi
    have hi' : ((i : ℝ) + 1) ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    have hts : t (i + 1) - t i = h := by simp only [htdef]; push_cast; ring
    have hs : θ ≤ t i := by simp only [htdef]; nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have hlt : t i < t (i + 1) := by linarith
    have ht : t (i + 1) ≤ 1 - θ := by
      simp only [htdef]; push_cast; nlinarith
    obtain ⟨γ, hγ, h1, h2, h3, hγs, hγt, hγb⟩ := hC (t i) (t (i + 1)) hs hlt ht
    have key := abs_interpMean_sub_le hA hφm hφ1 hL hφL hT γ h1 h2 h3 (by linarith) hlt
      (by linarith) hγs hγt hM
    rw [hts] at key hγb
    rw [← exchange_cost_eq hc k Ct hh]
    refine key.trans (add_le_add_left ?_ _)
    have hτ : 0 ≤ L * ((2 / c) * -Real.log h * (1 - Real.log h) ^ 2 * h ^ ((1 : ℝ) / 3)) :=
      mul_nonneg hL (mul_nonneg (mul_nonneg hM.le (sq_nonneg _)) (Real.rpow_nonneg hh.le _))
    exact mul_le_mul_of_nonneg_left hγb hτ
  have htel : f θ - f (1 - θ) = ∑ i ∈ Finset.range n, (f (t i) - f (t (i + 1))) := by
    rw [Finset.sum_range_sub' (fun i => f (t i)) n]
    have h0 : t 0 = θ := by simp [htdef]
    have hN : t n = 1 - θ := by simp only [htdef]; linarith
    rw [h0, hN]
  rw [htel]
  calc _ ≤ ∑ i ∈ Finset.range n, |f (t i) - f (t (i + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, h * exchangeRate L c C k Ct δ h := Finset.sum_le_sum hstep
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnh]

/-- **DZ Proposition 3.8 from Proposition 3.9 and Lemma 3.10.** -/
theorem stationaryAgree_of_exchangeCoupling {μ : FieldLaw}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} (hEx : ExchangeCoupling μ P)
    (hTail : InterpTail μ P) : StationaryAgree μ P := by
  intro k a ha y
  change ((horizonLaw a).prod (μ : Measure Field)).map (stationaryMap y) =
    ((horizonLaw a).prod (dovFieldLaw P : Measure Field)).map (stationaryMap y)
  refine measure_prod_eq_of_isLipTest _ _ fun A hA φ hφ => ?_
  obtain ⟨hφ1, L, hL, hφL⟩ := hφ
  have hφm : Measurable φ := (continuous_of_isLipTest ⟨hφ1, L, hL, hφL⟩).measurable
  have hg : Measurable fun p : (Fin k → C(ℝ, ℝ)) × (Fin k → ℝ) => A.indicator 1 p.1 * φ p.2 :=
    ((measurable_one.indicator hA).comp measurable_fst).mul (hφm.comp measurable_snd)
  have hΨ : ∀ u, Measurable fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, interpVec y u ω) :=
    fun u => measurable_fst.prodMk (measurable_interpVec y u)
  have e0 : ∫ p, A.indicator 1 p.1 * φ p.2 ∂(((horizonLaw a).prod (μ : Measure Field)).map
      (stationaryMap y)) = interpMean a P μ A φ y 0 := by
    rw [interpMean, ← tripleLaw_map_interpVec_zero,
      integral_map (hΨ 0).aemeasurable hg.aestronglyMeasurable]
  have e1 : ∫ p, A.indicator 1 p.1 * φ p.2 ∂(((horizonLaw a).prod
      (dovFieldLaw P : Measure Field)).map (stationaryMap y)) = interpMean a P μ A φ y 1 := by
    rw [interpMean, ← tripleLaw_map_interpVec_one,
      integral_map (hΨ 1).aemeasurable hg.aestronglyMeasurable]
  rw [e0, e1]
  obtain ⟨Ct, c, hc, hT⟩ := hTail k a ha y
  set f := interpMean a P μ A φ y
  set B : ℝ → ℝ := fun M => 2 * (k * (Ct * Real.exp (-(c * M))))
  have hend : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → ∀ M, 0 < M →
      |f s - f t| ≤ L * (M * (1 - Real.log (t - s)) ^ 2 * (t - s) ^ ((1 : ℝ) / 3)) + B M := by
    intro s t hs hst ht M hM
    refine (abs_interpMean_sub_le hA hφm hφ1 hL hφL hT (tripleLaw a P μ) tripleLaw_map_fst
      tripleLaw_map_snd_fst tripleLaw_map_snd_snd hs hst ht rfl rfl hM).trans
      (add_le_add_left (mul_le_of_le_one_right ?_ measureReal_le_one) _)
    exact mul_nonneg hL (mul_nonneg (mul_nonneg hM.le (sq_nonneg _))
      (Real.rpow_nonneg (by linarith) _))
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  have hε5 : 0 < ε / 5 := by positivity
  have hB : Tendsto B atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul Ct).const_mul (k : ℝ) |>.const_mul 2
    simp only [mul_zero] at this
    exact this.congr fun M => by simp [B, Function.comp]
  obtain ⟨M, hMB, hM⟩ := ((hB.eventually (gt_mem_nhds hε5)).and (eventually_gt_atTop 0)).exists
  have hθlim : Tendsto (fun θ : ℝ => L * (M * (1 - Real.log θ) ^ 2 * θ ^ ((1 : ℝ) / 3)))
      (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_one_sub_log_sq_mul_rpow_nhdsGT_zero
      (by norm_num : (0 : ℝ) < 1 / 3)).const_mul M).const_mul L
    simp only [mul_zero] at this
    exact this.congr fun θ => by ring
  obtain ⟨θ, hθε, hθ0, hθ1⟩ := ((hθlim.eventually (gt_mem_nhds hε5)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨δ, hδ, C, hC⟩ := hEx k a ha y θ hθ0 hθ1
  have hseq : Tendsto (fun n : ℕ => (1 - 2 * θ) / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      eventually_atTop.mpr ⟨1, fun n hn => div_pos (by linarith)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)⟩⟩
  have hrate := ((tendsto_exchangeRate L c C k Ct hδ).comp hseq).const_mul (1 - 2 * θ)
  rw [mul_zero] at hrate
  obtain ⟨n, hnε, hn⟩ := ((hrate.eventually (gt_mem_nhds hε5)).and (eventually_ge_atTop 1)).exists
  have hmid := abs_interpMean_middle_le hA hφm hφ1 hL hφL hc hT hθ0 hθ1 hC hn
  have hleft := hend 0 θ le_rfl hθ0 (by linarith) M hM
  have hright := hend (1 - θ) 1 (by linarith) (by linarith) le_rfl M hM
  rw [sub_zero] at hleft
  rw [sub_sub_cancel] at hright
  have := abs_sub_le (f 0) (f θ) (f 1)
  have := abs_sub_le (f θ) (f (1 - θ)) (f 1)
  simp only [Function.comp] at hnε
  linarith

end KPZIdentification.DZ

end
