/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualForwardTrialMinmax
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualExponentialDepthCount
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPackingRankBudget
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPackingLossBudget
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalPlaneTraceHaar
import Mathlib.Tactic.Linarith

/-! # Eq14 Actual Near Full Exponential Profile -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- The actual original finite profile has near-full packing at one
uniformly positive exponential depth per target fraction. This is the
literal Eq. (49) regime, for every sufficiently large real R, not a
constant spectral threshold or separate auxiliary eigenvalue law. -/
theorem eq14_actual_near_full_exponential_profile {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F) (iF : (interior F).Nonempty)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hAb : ∀ x ∈ A, ‖x‖ ≤ L)
    (g : ℝ → ℝ → ℝ) (hg : ∀ R : ℝ, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R))
    {x : ℝ} (hx : 0 < x) (hxν : x < volume.real A * volume.real F / (2 * Real.pi)^d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, t < c → x < g R t := by
  have hxν' : x < volume.real A * volume.real (eq10CycleBand F) := by
    rwa [eq10CycleBand_volume, ← mul_div_assoc]
  obtain ⟨h, qi, qm, qo, b, p, E, J, hh, hqi, him, hmo, hqo, hb, hp, hPad, hD, hGrid⟩ :=
    eq14_actual_packing_rank_budget A F hA hF ca cf iF hx hxν'
  obtain ⟨c, hc, hLoss⟩ := eq14_actual_packing_loss_budget (d:=d) hb hh him hmo J.card
  refine ⟨c, hc, ?_⟩
  filter_upwards [hGrid, hLoss] with R hGridR hLossR
  obtain ⟨hR, K, hK, hCard⟩ := hGridR
  dsimp only at hLossR
  obtain ⟨_, hSmall, hε, hIn, hOut, hStrong, hRel⟩ := hLossR
  have hRp := zero_lt_one.trans_le hR
  let H := R • A
  let W := R * h
  let δ := Real.exp (-c * R)
  have hWr : 0 < W := mul_pos hRp hh
  have hQ : 0 < qi := (by norm_num : (0 : ℝ) < 1 / 2).trans hqi
  have hFit : qm * W < 2 * (qi * W) := by
    have hm : qm < 2 * qi := by linarith only [hqi, hmo, hqo]
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hm hWr
  have hH : MeasurableSet H := (hA.smul R).measurableSet
  let _ : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite F
    hF
  let _ : IsFiniteMeasure (volume.restrict H) :=
    isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
  have hBound : ∀ x ∈ H, ‖x‖ ≤ L * R := by
    rintro _ ⟨y, hy, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hRp.le, mul_comm L R]
    exact mul_le_mul_of_nonneg_left (hAb y hy) hRp.le
  obtain ⟨I, u, ell, Hhalf, he, hHalf, hgR⟩ := hg R hR
  have hδ₁ : δ < 1 := hSmall.trans_lt (by norm_num)
  obtain ⟨B, hB, hBD⟩ := eq14_actual_forward_trial_minmax (δ:=δ)
    hb hR hWr hQ him hmo hFit E F H hF.measurableSet hH J K
    (hD R hRp).1 (hD R hRp).2 hp hK hPad (by norm_num) hε hIn hOut hStrong
    (Real.exp_nonneg _) hδ₁ hRel u ell he
  intro t ht
  rw [hgR]
  have hpR := eq14_actual_exponential_defects_to_profile hd hF.measurableSet hH
    hM hL hR hP hBound u ell he Hhalf B hHalf hSmall hBD ht
  rw [hB] at hpR
  exact hCard.trans_le hpR

/-- The original common finite profile cannot lose any of its density at
the right endpoint. A positive continuity depth below each packing depth
suffices, then antitonicity transfers the bound to zero. -/
theorem eq14_actual_initial_height_lower {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F) (iF : (interior F).Nonempty)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hAb : ∀ x ∈ A, ‖x‖ ≤ L)
    (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (hg : ∀ R : ℝ, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R))
    (ha : Antitone h) (h₀ : 0 ≤ h 0)
    (hp : ∀ t : ℝ, 0 < t → ContinuousAt h t → Tendsto (fun R : ℝ => g R t) atTop (𝓝 (h t))) :
    volume.real A * volume.real F / (2 * Real.pi)^d ≤ h 0 := by
  let ν := volume.real A * volume.real F / (2 * Real.pi)^d
  by_contra! hbad
  change h 0 < ν at hbad
  let x := (h 0 + ν) / 2
  have hx : 0 < x := by dsimp [x]; linarith only [h₀, hbad]
  have hxn : x < ν := by dsimp [x]; linarith only [hbad]
  obtain ⟨c, hc, hMany⟩ := eq14_actual_near_full_exponential_profile hd
    A F hA hF ca cf iF hM hL hP hAb g hg hx hxn
  have hMeasure : (volume : Measure ℝ) (Ioo 0 c) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hc).ne'
  let : NeBot (ae ((volume : Measure ℝ).restrict (Ioo 0 c))) := ae_restrict_neBot.2 hMeasure
  have hE : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) c)), v ∈ Ioo 0 c ∧ ContinuousAt h v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ha.countable_not_continuousAt.ae_notMem (volume.restrict (Ioo (0 : ℝ) c))] with v hv hc'
    change ¬ ¬ ContinuousAt h v at hc'
    exact ⟨hv, not_not.mp hc'⟩
  obtain ⟨t, ht, htc⟩ := hE.exists
  have hXt : x ≤ h t := ge_of_tendsto (hp t ht.1 htc) (hMany.mono fun _ hR => (hR t ht.2).le)
  have hX := hXt.trans (ha ht.1.le)
  dsimp only [x] at hX
  linarith only [hX, hbad]

end C181Broader
