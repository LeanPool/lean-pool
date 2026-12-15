/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxEntryMeanPath
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxEntryMeanCorner
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CostBounds
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeTailAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg

/-!
# The mean of the entry and exit terms

Source: Part V, Section 7.2.

`entryExit_mean : EntryExitMean`. The entry and exit terms are the corner gauge difference
`ψ_{A-top}(q_z) - ψ_{A-bot}(p_z)` plus at most six terms (`entryExit_sub_cornerDiff_le`): corrected
costs of the side
roads and gauge differences at common vertices. The local variable `U` of `costBounds`, for the six
copies
(the two `A`-sides, the two `B`-sides and the two endpoint roads) in the windows of nominal levels
`[ℓ_∥ - S/2 - 1, ℓ_∥ + S/2 + 1]`, bounds these terms almost surely and has mean `O(β)`. The corner
gauge difference is
integrable (the gauge tail bound for the same six copies) and has mean zero, the two corner gauges
having the same law
(`integral_cornerGauge_eq`, `worldTranslate_measurePreserving`, `worldLaw_map_restrict`,
`markedGauge_translate`). Measurability of the terms comes from `measurable_entryTerm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

namespace AccountingAux

open EntryMean

theorem entryExit_mean : EntryExitMean := by
  classical
  intro P _ F _ hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δc, hδc, hcb⟩ := costBounds P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δt, hδt, hgt⟩ := GaugeTailAux.gaugeTail_main P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δc δt, lt_min hδc hδt, fun s => ?_⟩
  refine ⟨0, fun r₀ _ ap hap => ?_⟩
  obtain ⟨hm, hH, hK, hobs, hSeven, hSr⟩ := hap
  have hKS : 3 * ap.K + 1 ≤ ap.S / 2 := by omega
  obtain ⟨R, hR, hcb'⟩ := hcb 6 (2 * ((ap.S / 2 : ℕ) : ℝ) + 2) (((ap.S / 2 : ℕ) : ℝ) + 1)
  obtain ⟨C, hC, hcb''⟩ := hcb' s
  obtain ⟨R', hR', hgt'⟩ := hgt 6 (2 * ((ap.S / 2 : ℕ) : ℝ) + 2) (((ap.S / 2 : ℕ) : ℝ) + 1)
  obtain ⟨C', hC', hgt''⟩ := hgt' s
  refine ⟨6 * C, by positivity, fun g hgs hnear => ?_⟩
  obtain ⟨Ncb, hNcb⟩ := hcb'' g hgs (hnear.mono (min_le_left _ _))
  obtain ⟨Ngt, hNgt⟩ := hgt'' g hgs (hnear.mono (min_le_right _ _))
  obtain ⟨Nsp, hNsp⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q, hq⟩ := GridCornerPotentialMeanAux.exists_lattice_period g
  refine ⟨q, max (max Ncb Ngt) Nsp, fun n hqn hNn π z ℓ ℓ' hℓ hℓ' => ?_⟩
  have hNcb' : Ncb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNn
  have hNgt' : Ngt ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNn
  have hNsp' : Nsp ≤ n := le_trans (le_max_right _ _) hNn
  obtain ⟨a, b, ha, hb⟩ := hq n hqn
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  let _ := π.U.sampleMeasurable
  have _ : ∀ j, IsProbabilityMeasure (π.U.law j) := π.U.probability
  have hprob : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) := by
    unfold worldLaw
    infer_instance
  -- the half-width and the six copies
  obtain ⟨hz, hhz⟩ : ∃ hz : ℤ, hz = ((ap.S / 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hKz : 3 * (ap.K : ℤ) + 1 ≤ hz := by omega
  have hℓz : |ℓ.2 - transverse ℓ.1 z| ≤ hz := by
    have h1 : |((ℓ.2 - transverse ℓ.1 z : ℤ) : ℝ)| ≤ 3 * (ap.K : ℝ) + 1 := by
      push_cast
      exact hℓ
    have h2 : |ℓ.2 - transverse ℓ.1 z| ≤ 3 * (ap.K : ℤ) + 1 := by
      have : ((|ℓ.2 - transverse ℓ.1 z| : ℤ) : ℝ) ≤ ((3 * (ap.K : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast at h1 ⊢
        exact_mod_cast h1
      exact_mod_cast this
    omega
  have hℓz' : |ℓ'.2 - transverse ℓ'.1 z| ≤ hz := by
    have h1 : |((ℓ'.2 - transverse ℓ'.1 z : ℤ) : ℝ)| ≤ 3 * (ap.K : ℝ) + 1 := by
      push_cast
      exact hℓ'
    have h2 : |ℓ'.2 - transverse ℓ'.1 z| ≤ 3 * (ap.K : ℤ) + 1 := by
      have : ((|ℓ'.2 - transverse ℓ'.1 z| : ℤ) : ℝ) ≤ ((3 * (ap.K : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast at h1 ⊢
        exact_mod_cast h1
      exact_mod_cast this
    omega
  let Lset : Finset (Bool × ℤ) :=
    {(false, z.2 - hz), (false, z.2 + hz), (true, z.1 - hz), (true, z.1 + hz), ℓ, ℓ'}
  let T : Finset (RoadCopy (Bool × ℤ)) := Lset.image (gridRoad g n 0)
  have hTcard : T.card ≤ 6 := Finset.card_image_le.trans Finset.card_le_six
  have hmemT : ∀ ℓ'' ∈ Lset, gridRoad g n 0 ℓ'' ∈ T := fun ℓ'' hl => Finset.mem_image_of_mem _ hl
  have htrans : ∀ ℓ'' ∈ Lset, |((ℓ''.2 : ℤ) : ℝ) - ((transverse ℓ''.1 z : ℤ) : ℝ)| ≤ (hz : ℝ) + 1
    := by
    intro ℓ'' hl
    have hzR : ((hz : ℤ) : ℝ) ≤ ((hz : ℤ) : ℝ) + 1 := by linarith
    have hint : |ℓ''.2 - transverse ℓ''.1 z| ≤ hz := by
      simp only [Lset, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [transverse, Bool.cond_false]; rw [abs_le]; omega
      · simp only [transverse, Bool.cond_false]; rw [abs_le]; omega
      · simp only [transverse, Bool.cond_true]; rw [abs_le]; omega
      · simp only [transverse, Bool.cond_true]; rw [abs_le]; omega
      · exact hℓz
      · exact hℓz'
    have : |((ℓ''.2 - transverse ℓ''.1 z : ℤ) : ℝ)| ≤ (hz : ℝ) := by
      have : ((|ℓ''.2 - transverse ℓ''.1 z| : ℤ) : ℝ) ≤ (hz : ℝ) := by exact_mod_cast hint
      push_cast at this ⊢
      exact this
    push_cast at this
    linarith
  have hwin : ∀ c ∈ T, winHi z hz c - winLo z hz c ≤ 2 * ((ap.S / 2 : ℕ) : ℝ) + 2 ∧
      ∀ t ∈ Icc (winLo z hz c) (winHi z hz c),
        ‖abCoord g (copyNominal g n c t - centerPt g z)‖ ≤ ((ap.S / 2 : ℕ) : ℝ) + 1 := by
    intro c hc
    obtain ⟨ℓ'', hl, rfl⟩ := Finset.mem_image.1 hc
    have hcast : ((hz : ℤ) : ℝ) = ((ap.S / 2 : ℕ) : ℝ) := by rw [hhz]; push_cast; rfl
    refine ⟨?_, fun t ht => ?_⟩
    · unfold winHi winLo
      rw [hcast]
      linarith
    · have := nominal_norm_le ha hb z hz ℓ'' (htrans ℓ'' hl) t ht
      rwa [hcast] at this
  obtain ⟨U, hUm, -, hUint, hUae⟩ :=
    hNcb n hNcb' π T (centerPt g z) (winLo z hz) (winHi z hz) hTcard hwin
  obtain ⟨V, hVm, -, hVint, hVae⟩ :=
    hNgt n hNgt' π T (centerPt g z) (winLo z hz) (winHi z hz) hTcard hwin
  have hUfin : ∫⁻ x, U x ∂(worldLaw P π.U (Bool × ℤ)) ≠ ⊤ :=
    (hUint.trans_lt ENNReal.ofReal_lt_top).ne
  have hVfin : ∫⁻ x, V x ∂(worldLaw P π.U (Bool × ℤ)) ≠ ⊤ :=
    (hVint.trans_lt ENNReal.ofReal_lt_top).ne
  have hUae_fin : ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), U w ≠ ⊤ :=
    (ae_lt_top hUm hUfin).mono fun _ h => h.ne
  have hVae_fin : ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), V w ≠ ⊤ :=
    (ae_lt_top hVm hVfin).mono fun _ h => h.ne
  -- the crossings
  have hspec : ∀ i j : ℤ, ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), GridSpec π i j w := fun i j =>
    ae_gridSpec π ha hb (fun cA cB o h1 h2 h3 h4 => hNsp n hNsp' π cA cB o h1 h2 h3 h4) i j
  -- the pathwise bound
  have hmain : ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
      |entryTerm π ap.S z ℓ w + exitTerm π ap.S z ℓ' w - cornerDiff π ap.S z w| ≤ 6 * (U w).toReal
        := by
    filter_upwards [hUae, hUae_fin, hspec (z.1 - hz) (z.2 - hz), hspec (z.1 + hz) (z.2 + hz),
      hspec ℓ.2 (z.2 - hz), hspec (z.1 - hz) ℓ.2, hspec ℓ'.2 (z.2 + hz), hspec (z.1 + hz) ℓ'.2] with
      w hU hUf hp hq he₁ he₂ he₃ he₄
    have hCB : CostBd π T z hz w (U w).toReal :=
      ⟨fun c hc u u' h1 h2 h3 h4 =>
        (ENNReal.ofReal_le_iff_le_toReal hUf).1 (hU.1 c hc u u' h1 h2 h3 h4),
       fun c hc c' hc' u u' h1 h2 h3 h4 hpt =>
        (ENNReal.ofReal_le_iff_le_toReal hUf).1 (hU.2 c hc c' hc' u u' h1 h2 h3 h4 hpt)⟩
    exact entryExit_sub_cornerDiff_le π ap.S z ℓ ℓ' w T _ hz hhz hℓz hℓz' hCB
      (fun ℓ'' hl => hmemT ℓ'' hl) hp hq he₁ he₂ he₃ he₄
  -- integrability of the corner gauges
  have hcg : ∀ i j : ℤ, gridRoad g n 0 (false, j) ∈ T → |i - z.1| ≤ hz →
      Integrable (cornerGauge π i j) (worldLaw P π.U (Bool × ℤ)) := by
    intro i j hjT hi
    refine Integrable.mono' (g := fun w => (V w).toReal)
      (integrable_toReal_of_lintegral_ne_top hVm.aemeasurable hVfin)
      (measurable_cornerGauge π i j).aestronglyMeasurable ?_
    filter_upwards [hVae, hVae_fin, hspec i j] with w hV hVf hsp
    obtain ⟨a', b', hc, hv, hA, hB⟩ := hsp
    rw [Real.norm_eq_abs, cornerGauge_of_some π w hc]
    have hwn := occ_mem_window' g z hz (gridRoad g n 0 (false, j)) hA
      (by simp only [gridRoad_isB, longitudinal, Bool.cond_false]; exact hi)
    exact (ENNReal.ofReal_le_iff_le_toReal hVf).1 (hV.1 _ hjT a' hwn.1 hwn.2)
  have hcp : Integrable (cornerGauge π (z.1 - hz) (z.2 - hz)) (worldLaw P π.U (Bool × ℤ)) :=
    hcg _ _ (hmemT _ (by simp [Lset])) (by rw [abs_le]; omega)
  have hcq : Integrable (cornerGauge π (z.1 + hz) (z.2 + hz)) (worldLaw P π.U (Bool × ℤ)) :=
    hcg _ _ (hmemT _ (by simp [Lset])) (by rw [abs_le]; omega)
  have hDint : Integrable (cornerDiff π ap.S z) (worldLaw P π.U (Bool × ℤ)) := by
    unfold cornerDiff
    rw [← hhz]
    exact hcq.sub hcp
  have hDmean : ∫ w, cornerDiff π ap.S z w ∂(worldLaw P π.U (Bool × ℤ)) = 0 := by
    unfold cornerDiff
    rw [← hhz, integral_sub hcq hcp, integral_cornerGauge_eq F hPF p hp hMoment hAtom hμ π ha hb
      (z.1 + hz) (z.2 + hz) (z.1 - hz) (z.2 - hz)]
    ring
  -- the integral bound
  have hEmeas : Measurable (fun w => entryTerm π ap.S z ℓ w + exitTerm π ap.S z ℓ' w) :=
    (measurable_entryTerm π ap.S z ℓ).add (measurable_exitTerm π ap.S z ℓ')
  have hDmeas : Measurable (cornerDiff π ap.S z) := by
    unfold cornerDiff
    exact (measurable_cornerGauge π _ _).sub (measurable_cornerGauge π _ _)
  have hUb : Integrable (fun w => 6 * (U w).toReal) (worldLaw P π.U (Bool × ℤ)) :=
    (integrable_toReal_of_lintegral_ne_top hUm.aemeasurable hUfin).const_mul 6
  have hdiff : Integrable (fun w => entryTerm π ap.S z ℓ w + exitTerm π ap.S z ℓ' w - cornerDiff π
    ap.S z w)
      (worldLaw P π.U (Bool × ℤ)) :=
    Integrable.mono' hUb (hEmeas.sub hDmeas).aestronglyMeasurable (by
      filter_upwards [hmain] with w hw
      simpa only [Real.norm_eq_abs] using hw)
  have hEint : Integrable (fun w => entryTerm π ap.S z ℓ w + exitTerm π ap.S z ℓ' w)
      (worldLaw P π.U (Bool × ℤ)) := by
    refine (hdiff.add hDint).congr (Filter.Eventually.of_forall fun w => ?_)
    simp
  refine ⟨hEint, ?_⟩
  have hβ : 0 ≤ π.value := by
    have := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
    unfold RoadPair.value
    have := le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB)
    linarith
  have hUmean : ∫ w, (U w).toReal ∂(worldLaw P π.U (Bool × ℤ)) ≤ C * π.value := by
    rw [integral_toReal hUm.aemeasurable (hUae_fin.mono fun _ h => h.lt_top)]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUint
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc ∫ w, (entryTerm π ap.S z ℓ w + exitTerm π ap.S z ℓ' w) ∂(worldLaw P π.U (Bool × ℤ))
      = ∫ w, (entryTerm π ap.S z ℓ w + exitTerm π ap.S z ℓ' w - cornerDiff π ap.S z w)
          ∂(worldLaw P π.U (Bool × ℤ)) +
        ∫ w, cornerDiff π ap.S z w ∂(worldLaw P π.U (Bool × ℤ)) := by
        rw [← integral_add hdiff hDint]
        simp
    _ ≤ ∫ w, 6 * (U w).toReal ∂(worldLaw P π.U (Bool × ℤ)) + 0 := by
        rw [hDmean, add_zero, add_zero]
        exact integral_mono_ae hdiff hUb (hmain.mono fun w hw => (le_abs_self _).trans hw)
    _ = 6 * ∫ w, (U w).toReal ∂(worldLaw P π.U (Bool × ℤ)) := by
        rw [integral_const_mul]
        ring
    _ ≤ 6 * C * π.value := by nlinarith [hUmean]

end AccountingAux

end AhlbergHoffman.Strict.Improvement
