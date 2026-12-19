/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovInfinity
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessQuasiInvariance

/-!
# Girsanov's theorem for the Poisson process at time infinity

Let `P = mppLaw (poissonMPPKernel ν z₀) μ₀` be the Poisson process with finite mark intensity
`ν ≠ 0` and a first point at a finite time, and `Pᵠ` its Girsanov transform, the process with
compensator `φ(t, z) dt ν(dz)`, for a deterministic factor `ε ≤ φ ≤ C` with `0 < ε`, `C < ∞`.
On every `𝓕_t`, `Pᵠ = L_t · P` (`MarkedPointProcessGirsanovFiltration`). This file treats
`𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t` when `φ = 1` on `[a, ∞] × E` for a finite time `a`.

**Non-explosion.** A marked point process whose next point comes at least one unit of time later
with probability at least `δ > 0`, uniformly in the history, does not explode: by the Laplace bound
`E[e^{-Tₙ}] ≤ (1 - (1 - e^{-1}) δ)ⁿ`, the event `{Tₙ ≤ t for all n}` is null. This applies to `P`
(`δ = e^{-ν(E)}`) and to `Pᵠ` (`δ = e^{-C ν(E)}`), so the non-explosion hypothesis of the results
on `𝓕_t` and on `𝓕_∞` holds for both.

**The density is frozen after `a`.** The survival ratio of the next point after `Tₙ` is
`e^{-∫_{(Tₙ, t) × E} φ} / e^{-(t - Tₙ) ν(E)}` (`poissonSurvivalRatio`); for `t ≥ a` it no longer
depends on `t`, and it is `1` when `Tₙ ≥ a`. Following the strata `{Tₙ ≤ t < Tₙ₊₁}`, the
Girsanov density `L_t = mppGirsanovDensityAt` equals `L_a` almost surely for `t ≥ a`, and `L_a` is
positive and finite. Hence `Pᵠ = L_a · P` on every `𝓕_t`, `t ≥ a`, and by a π-system argument
on `𝓕_∞`, and `P ≪ Pᵠ` there too.

This is the equivalent half of Kakutani's dichotomy for the Poisson process, in continuous time,
under the hypothesis that the factor is `1` after a finite time, with the change of marks of
`MarkedPointProcessQuasiInvariance`.

## Main results

* `lintegral_expNeg_le`, `lintegral_expNeg_seqTime_le`, `ae_exists_lt_seqTime_mppLaw`:
  **non-explosion** of a marked point process whose waiting times exceed `1` with probability at
  least `δ > 0`.
* `ae_exists_lt_seqTime_mppLaw_poissonMPPKernel`,
  `ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel`: the Poisson process and its
  Girsanov transforms by a bounded factor do not explode.
* `measure_Ioi_prod_eq_hazardSurvival`: `G((t, ∞] × E) = e^{-L_G([0, t) × E)}` for atomless
  hazards.
* `poissonSurvivalRatio`, `mppGirsanovSurvivalRatio_poissonMPPKernel`,
  `markedGirsanovDensity_poissonMPPKernel`, `poissonSurvivalRatio_eq_of_le`: the survival ratio,
  frozen after `a`.
* `mppGirsanovDensityAt_poissonMPPKernel_eq_of_le`,
  `ae_mppGirsanovDensityAt_poissonMPPKernel_eq_of_le`: `L_t = L_a` for `t ≥ a`;
  `mppGirsanovDensityAt_poissonMPPKernel_ne_zero_and_ne_top`: `0 < L_a < ∞`.
* `exists_trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_eq_withDensity`: `Pᵠ = L_a · P` on
  `𝓕_∞`.
* `trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent`: **`Pᵠ` and `P` are equivalent
  on `𝓕_∞`**; `exists_martingale_mppGirsanovDensityAt_poissonMPPKernel_uniformIntegrable`: the
  density martingale is uniformly integrable.
* `trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_equivalent`: **equivalence on `𝓕_∞` for a
  predictable change of marks** of the Poisson process with a deterministic factor equal to `1`
  after a finite time: the changed process and `P` are equivalent on `𝓕_∞`.

Not done here: a sufficient condition when `φ - 1` is not eventually zero (an integrability
condition on `(√φ - 1)²` over `[0, ∞) × E`, which would need the exponential formula for the
Poisson process on the canonical space), the singular half of Kakutani's dichotomy, and random
predictable factors.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (§5).
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer (1979), doi:10.1007/BFb0064907.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Non-explosion -/

section NonExplosion

variable {E : Type*} [MeasurableSpace E]

/-- `(1 - x) + e x ≤ 1 - (1 - e) δ` for `δ ≤ x ≤ 1` and `e ≤ 1`. -/
theorem one_sub_add_mul_le_one_sub {x e δ : ℝ≥0∞} (hx : x ≤ 1) (he : e ≤ 1) (hδx : δ ≤ x) :
    (1 - x) + e * x ≤ 1 - (1 - e) * δ := by
  have hfin : (1 - e) * δ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hδx.trans hx))
  refine ENNReal.le_sub_of_add_le_right hfin ?_
  calc 1 - x + e * x + (1 - e) * δ ≤ 1 - x + e * x + (1 - e) * x := by gcongr
    _ = 1 - x + x := by rw [add_assoc, ← add_mul, add_tsub_cancel_of_le he, one_mul]
    _ = 1 := tsub_add_cancel_of_le hx

/-- **One step of the Laplace bound.** If a probability law `Q` on `[0, ∞] × E` is carried by
`{T > s} ∪ {T = ∞}` and gives mass at least `δ` to `{T ≥ s + 1}` (when `s < ∞`), then
`∫ e^{-T} dQ ≤ (1 - (1 - e^{-1}) δ) e^{-s}`. -/
theorem lintegral_expNeg_le {Q : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure Q] {s δ : ℝ≥0∞}
    (hQ : ∀ᵐ q ∂Q, s < q.1 ∨ q.1 = ⊤) (hδ : s < ⊤ → δ ≤ Q (Ici (s + 1) ×ˢ univ)) :
    ∫⁻ q, (ENNReal.expNeg q.1 : ℝ≥0∞) ∂Q ≤
      (1 - (1 - (ENNReal.expNeg 1 : ℝ≥0∞)) * δ) * ENNReal.expNeg s := by
  rcases eq_or_ne s ⊤ with rfl | hs
  · refine le_trans (le_of_eq ((lintegral_eq_zero_iff' (by fun_prop)).2 ?_)) bot_le
    filter_upwards [hQ] with q hq
    rcases hq with h | h
    · exact absurd h (not_lt.2 le_top)
    · simp [h]
  set A : Set (ℝ≥0∞ × E) := Ici (s + 1) ×ˢ univ with hA
  have hAm : MeasurableSet A := measurableSet_Ici.prod MeasurableSet.univ
  set e : ℝ≥0∞ := (ENNReal.expNeg 1 : ℝ≥0∞) with he
  have hbound : ∀ᵐ q ∂Q, (ENNReal.expNeg q.1 : ℝ≥0∞) ≤
      (ENNReal.expNeg s : ℝ≥0∞) * (Aᶜ.indicator 1 q + e * A.indicator 1 q) := by
    filter_upwards [hQ] with q hq
    have hsq : s ≤ q.1 := hq.elim le_of_lt fun h => h ▸ le_top
    by_cases hqA : q ∈ A
    · rw [indicator_of_notMem (fun h : q ∈ Aᶜ => h hqA), indicator_of_mem hqA, Pi.one_apply,
        zero_add, mul_one, he, ← ENNReal.coe_mul, ← ENNReal.expNeg_add]
      exact ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg hqA.1)
    · rw [indicator_of_mem hqA, indicator_of_notMem hqA, Pi.one_apply, mul_zero, add_zero,
        mul_one]
      exact ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg hsq)
  calc ∫⁻ q, (ENNReal.expNeg q.1 : ℝ≥0∞) ∂Q
      ≤ ∫⁻ q, (ENNReal.expNeg s : ℝ≥0∞) * (Aᶜ.indicator 1 q + e * A.indicator 1 q) ∂Q :=
        lintegral_mono_ae hbound
    _ = (ENNReal.expNeg s : ℝ≥0∞) * ((1 - Q A) + e * Q A) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left
          (measurable_one.indicator hAm.compl), lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_indicator_one hAm.compl, lintegral_indicator_one hAm, prob_compl_eq_one_sub hAm]
    _ ≤ (ENNReal.expNeg s : ℝ≥0∞) * (1 - (1 - e) * δ) := by
        gcongr
        exact one_sub_add_mul_le_one_sub prob_le_one
          (ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one 1)) (hδ (lt_top_iff_ne_top.2 hs))
    _ = (1 - (1 - e) * δ) * ENNReal.expNeg s := mul_comm _ _

variable {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} [∀ n, IsMarkovKernel (G n)]
  {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]

/-- **Laplace bound for the jump times.** If every `Gₙ(h)` is carried by
`{T > Tₙ(h)} ∪ {T = ∞}` and gives mass at least `δ` to `{T ≥ Tₙ(h) + 1}` when `Tₙ(h) < ∞`, then
`E[e^{-Tₙ}] ≤ (1 - (1 - e^{-1}) δ)ⁿ` under `mppLaw G μ₀`. -/
theorem lintegral_expNeg_seqTime_le
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {δ : ℝ≥0∞}
    (hGδ : ∀ n x, (x (Fin.last n)).1 < ⊤ → δ ≤ G n x (Ici ((x (Fin.last n)).1 + 1) ×ˢ univ))
    (n : ℕ) :
    ∫⁻ ω, (ENNReal.expNeg (seqTime n ω) : ℝ≥0∞) ∂(mppLaw G μ₀) ≤
      (1 - (1 - (ENNReal.expNeg 1 : ℝ≥0∞)) * δ) ^ n := by
  set c : ℝ≥0∞ := 1 - (1 - (ENNReal.expNeg 1 : ℝ≥0∞)) * δ with hc
  induction n with
  | zero =>
    calc ∫⁻ ω, (ENNReal.expNeg (seqTime 0 ω) : ℝ≥0∞) ∂(mppLaw G μ₀)
        ≤ ∫⁻ _, 1 ∂(mppLaw G μ₀) :=
          lintegral_mono fun ω => ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
      _ = c ^ 0 := by rw [lintegral_const, measure_univ, mul_one, pow_zero]
  | succ n ih =>
    have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
    have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark n
    have hf : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
        (ENNReal.expNeg x.2.1 : ℝ≥0∞) := by fun_prop
    have hg : Measurable fun y : Fin (n + 1) → ℝ≥0∞ × E =>
        (ENNReal.expNeg (y (Fin.last n)).1 : ℝ≥0∞) := by fun_prop
    calc ∫⁻ ω, (ENNReal.expNeg (seqTime (n + 1) ω) : ℝ≥0∞) ∂(mppLaw G μ₀)
        = ∫⁻ x, (ENNReal.expNeg x.2.1 : ℝ≥0∞) ∂((mppLaw G μ₀).map
            fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) := by
          rw [lintegral_map hf (hY.prodMk hW)]
          rfl
      _ = ∫⁻ y, ∫⁻ q, (ENNReal.expNeg q.1 : ℝ≥0∞) ∂(G n y)
            ∂((mppLaw G μ₀).map (mppHist seqTime seqMark n)) := by
          rw [map_mppHist_mppNext_mppLaw, Measure.lintegral_compProd hf]
      _ ≤ ∫⁻ y, c * (ENNReal.expNeg (y (Fin.last n)).1 : ℝ≥0∞)
            ∂((mppLaw G μ₀).map (mppHist seqTime seqMark n)) :=
          lintegral_mono fun y => lintegral_expNeg_le (hG n y) (hGδ n y)
      _ = c * ∫⁻ ω, (ENNReal.expNeg (seqTime n ω) : ℝ≥0∞) ∂(mppLaw G μ₀) := by
          rw [lintegral_const_mul _ hg, lintegral_map hg hY]
          rfl
      _ ≤ c * c ^ n := by gcongr
      _ = c ^ (n + 1) := (pow_succ' c n).symm

/-- **Non-explosion of a marked point process** whose waiting times are not too short: if every
`Gₙ(h)` is carried by `{T > Tₙ(h)} ∪ {T = ∞}` and gives mass at least `δ > 0` to
`{T ≥ Tₙ(h) + 1}` when `Tₙ(h) < ∞`, then for every finite `t`, almost surely `t < Tₙ` for some
`n`. -/
theorem ae_exists_lt_seqTime_mppLaw
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    (hGδ : ∀ n x, (x (Fin.last n)).1 < ⊤ → δ ≤ G n x (Ici ((x (Fin.last n)).1 + 1) ×ˢ univ))
    {t : ℝ≥0∞} (ht : t ≠ ⊤) : ∀ᵐ ω ∂(mppLaw G μ₀), ∃ n, t < seqTime n ω := by
  set c : ℝ≥0∞ := 1 - (1 - (ENNReal.expNeg 1 : ℝ≥0∞)) * δ with hc
  have hc1 : c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (mul_ne_zero (tsub_pos_of_lt (ENNReal.expNeg_lt_one one_ne_zero)).ne' hδ)
  set S : Set (ℕ → ℝ≥0∞ × E) := {ω | ∀ n, seqTime n ω ≤ t} with hSdef
  have hS : MeasurableSet S := by
    rw [hSdef, ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le (measurable_seqTime n) measurable_const
  have hle : ∀ n, (ENNReal.expNeg t : ℝ≥0∞) * mppLaw G μ₀ S ≤ c ^ n := fun n => by
    calc (ENNReal.expNeg t : ℝ≥0∞) * mppLaw G μ₀ S
        = ∫⁻ ω, S.indicator (fun _ => (ENNReal.expNeg t : ℝ≥0∞)) ω ∂(mppLaw G μ₀) := by
          rw [lintegral_indicator_const hS]
      _ ≤ ∫⁻ ω, (ENNReal.expNeg (seqTime n ω) : ℝ≥0∞) ∂(mppLaw G μ₀) := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ S
          · rw [indicator_of_mem hω]
            exact ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg (hω n))
          · rw [indicator_of_notMem hω]
            exact bot_le
      _ ≤ c ^ n := lintegral_expNeg_seqTime_le hG hGδ n
  have h0 : (ENNReal.expNeg t : ℝ≥0∞) * mppLaw G μ₀ S ≤ 0 :=
    ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc1) hle
  have hPS : mppLaw G μ₀ S = 0 :=
    (mul_eq_zero.1 (le_antisymm h0 bot_le)).resolve_left (by simpa using ht)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hPS
  exact fun n => not_lt.1 fun h => hω ⟨n, h⟩

end NonExplosion

/-! ### Survival functions -/

section Survival

variable {E : Type*} [MeasurableSpace E] {G : Measure (ℝ≥0∞ × E)}

/-- **The survival function on `(t, ∞]`**: if the hazard measure of `G` has no atoms, then for
`t < ∞`, `G((t, ∞] × E) = e^{-L_G([0, t) × E)}`. -/
theorem measure_Ioi_prod_eq_hazardSurvival [IsProbabilityMeasure G]
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) {t : ℝ≥0∞} (ht : t < ⊤) :
    G (Ioi t ×ˢ univ) = hazardSurvival (markedHazard G) t := by
  have h0 := measure_singleton_prod_eq_zero_of_markedHazard hL ht
  have hIci : G (Ioi t ×ˢ univ) = G (Ici t ×ˢ univ) := by
    refine le_antisymm (measure_mono (prod_mono Ioi_subset_Ici_self subset_rfl)) ?_
    calc G (Ici t ×ˢ univ) = G (Ioi t ×ˢ univ ∪ {t} ×ˢ univ) := by
          rw [← union_prod, Ioi_union_left]
      _ ≤ G (Ioi t ×ˢ univ) + G ({t} ×ˢ univ) := measure_union_le _ _
      _ = G (Ioi t ×ˢ univ) := by rw [h0, add_zero]
  rw [hIci, markedSurvival_eq_expNeg hL]
  rfl

end Survival

/-! ### The Poisson process and its Girsanov transforms do not explode -/

section PoissonNonExplosion

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}
  {μ₀ : Measure (ℝ≥0∞ × E)}

/-- The Poisson waiting time is at least `1` with probability `e^{-ν(E)}`. -/
theorem poissonMPPKernel_Ici_add_one [IsFiniteMeasure ν] (z₀ : E) (n : ℕ)
    (x : Fin (n + 1) → ℝ≥0∞ × E) (hx : (x (Fin.last n)).1 < ⊤) :
    poissonMPPKernel ν z₀ n x (Ici ((x (Fin.last n)).1 + 1) ×ˢ univ) =
      ENNReal.expNeg (ν univ) := by
  rw [poissonMPPKernel_apply, poissonNextKernel_Ici_prod, ENNReal.add_sub_cancel_left hx.ne,
    one_mul]

/-- For a factor `ε ≤ φ ≤ C`, the waiting time of the Girsanov–Poisson process is at least `1`
with probability at least `e^{-C ν(E)}`. -/
theorem le_girsanovKernel_poissonMPPKernel_Ici_add_one [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) (n : ℕ)
    [IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    (x : Fin (n + 1) → ℝ≥0∞ × E) (hx : (x (Fin.last n)).1 < ⊤) :
    (ENNReal.expNeg (C * ν univ) : ℝ≥0∞) ≤
      girsanovKernel (poissonMPPKernel ν z₀ n) (fun p => φ p.2) x
        (Ici ((x (Fin.last n)).1 + 1) ×ˢ univ) := by
  have hH := markedHazard_girsanovKernel_poissonMPPKernel (ν := ν) z₀ hφ hε hC hφε hφC n x
  rw [markedSurvival_eq_expNeg (fun t => by
    rw [hH]; exact withDensity_absolutelyContinuous _ _ (poissonHazard_singleton_prod _ t)), hH]
  refine ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
  rw [withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)]
  calc ∫⁻ q in Iio ((x (Fin.last n)).1 + 1) ×ˢ univ, φ q ∂poissonHazard ν (x (Fin.last n)).1
      ≤ ∫⁻ _ in Iio ((x (Fin.last n)).1 + 1) ×ˢ univ, C ∂poissonHazard ν (x (Fin.last n)).1 :=
        lintegral_mono fun q => hφC q
    _ = C * ν univ := by
        rw [setLIntegral_const, poissonHazard_Iio_prod, ENNReal.add_sub_cancel_left hx.ne,
          one_mul]

/-- **The Poisson process with finite mark intensity does not explode**: for every finite `t`,
almost surely `t < Tₙ` for some `n`. -/
theorem ae_exists_lt_seqTime_mppLaw_poissonMPPKernel [IsFiniteMeasure ν] (z₀ : E)
    [IsProbabilityMeasure μ₀] {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ∃ n, t < seqTime n ω :=
  ae_exists_lt_seqTime_mppLaw (δ := ENNReal.expNeg (ν univ))
    (fun n x => by rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_lt_or_eq_top z₀ _)
    (by simp)
    (fun n x hx => (poissonMPPKernel_Ici_add_one z₀ n x hx).ge) ht

/-- Each kernel of the Girsanov–Poisson process is carried by `{T > Tₙ} ∪ {T = ∞}`. -/
theorem ae_girsanovKernel_poissonMPPKernel_lt_or_eq_top [IsFiniteMeasure ν] (z₀ : E)
    (hφ : Measurable φ) (n : ℕ) (x : Fin (n + 1) → ℝ≥0∞ × E) :
    ∀ᵐ q ∂(girsanovKernel (poissonMPPKernel ν z₀ n) (fun p => φ p.2) x),
      (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤ :=
  (girsanovKernel_apply_absolutelyContinuous _ (hφ.comp measurable_snd) x).ae_le (by
    rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_lt_or_eq_top z₀ _)

/-- **The Girsanov–Poisson process does not explode** for a factor `ε ≤ φ ≤ C` with `0 < ε`,
`C < ∞`: for every finite `t`, almost surely `t < Tₙ` for some `n`. -/
theorem ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    [IsProbabilityMeasure μ₀] {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀),
      ∃ n, t < seqTime n ω :=
  ae_exists_lt_seqTime_mppLaw (δ := ENNReal.expNeg (C * ν univ))
    (fun n x => ae_girsanovKernel_poissonMPPKernel_lt_or_eq_top z₀ hφ n x)
    (by simp [ENNReal.mul_ne_top hC (measure_ne_top ν univ)])
    (fun n x hx => le_girsanovKernel_poissonMPPKernel_Ici_add_one z₀ hφ hε hC hφε hφC n x hx) ht

end PoissonNonExplosion

/-! ### The survival ratio of the Girsanov–Poisson process -/

section SurvivalRatio

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}

variable (ν φ) in
/-- The ratio `Sᵠ(t) / S(t)` of the survival functions of the next point of the Girsanov–Poisson
process and of the Poisson process, after a point at time `s`:
`e^{-∫_{(s, t) × E} φ ds ν(dz)} / e^{-(t - s) ν(E)}`. -/
noncomputable def poissonSurvivalRatio (s t : ℝ≥0∞) : ℝ≥0∞ :=
  hazardSurvival ((poissonHazard ν s).withDensity φ) t / hazardSurvival (poissonHazard ν s) t

/-- The survival ratio `Sʸₙ / Sₙ` of `mppGirsanovDensityAt` for the Poisson kernels is
`poissonSurvivalRatio`. -/
theorem mppGirsanovSurvivalRatio_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)] (n : ℕ)
    {t : ℝ≥0∞} (ht : t < ⊤) (x : Fin (n + 1) → ℝ≥0∞ × E) :
    mppGirsanovSurvivalRatio (poissonMPPKernel ν z₀) (fun _ p => φ p.2) n t x =
      poissonSurvivalRatio ν φ (x (Fin.last n)).1 t := by
  have hH := markedHazard_girsanovKernel_poissonMPPKernel (ν := ν) z₀ hφ hε hC hφε hφC n x
  have hH0 : markedHazard (poissonMPPKernel ν z₀ n x) = poissonHazard ν (x (Fin.last n)).1 := by
    rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
  unfold mppGirsanovSurvivalRatio
  rw [measure_Ioi_prod_eq_hazardSurvival (fun t => by
      rw [hH]; exact withDensity_absolutelyContinuous _ _ (poissonHazard_singleton_prod _ t)) ht,
    measure_Ioi_prod_eq_hazardSurvival (fun t => by
      rw [hH0]; exact poissonHazard_singleton_prod _ t) ht, hH, hH0]
  rfl

/-- Jacod's one-point density for the Poisson kernel at a finite time `q.1` is
`φ(q) · poissonSurvivalRatio`. -/
theorem markedGirsanovDensity_poissonMPPKernel [IsFiniteMeasure ν] (z₀ : E) (n : ℕ)
    (x : Fin (n + 1) → ℝ≥0∞ × E) {q : ℝ≥0∞ × E} (hq : q.1 < ⊤) :
    markedGirsanovDensity (poissonMPPKernel ν z₀ n x) φ q =
      φ q * poissonSurvivalRatio ν φ (x (Fin.last n)).1 q.1 := by
  simp only [markedGirsanovDensity, hq, ite_true, poissonMPPKernel_apply,
    markedHazard_poissonNextKernel, poissonSurvivalRatio, mul_div_assoc]

/-- Before the last point, the survival ratio is `1`. -/
theorem poissonSurvivalRatio_eq_one_of_le [SFinite ν] {s t : ℝ≥0∞} (hts : t ≤ s) :
    poissonSurvivalRatio ν φ s t = 1 := by
  have h0 : poissonHazard ν s (Iio t ×ˢ univ) = 0 := by
    rw [poissonHazard_Iio_prod, tsub_eq_zero_of_le hts, zero_mul]
  have h1 : (poissonHazard ν s).withDensity φ (Iio t ×ˢ univ) = 0 :=
    withDensity_absolutelyContinuous _ _ h0
  simp [poissonSurvivalRatio, hazardSurvival, h0, h1]

/-- **The survival ratio is frozen after `a`** if `φ = 1` on `[a, ∞] × E`: for `a ≤ t < ∞`,
`poissonSurvivalRatio ν φ s t = poissonSurvivalRatio ν φ s a`. -/
theorem poissonSurvivalRatio_eq_of_le [IsFiniteMeasure ν] {a : ℝ≥0∞}
    (hφa : ∀ q : ℝ≥0∞ × E, a ≤ q.1 → φ q = 1) (s : ℝ≥0∞) {t : ℝ≥0∞} (hat : a ≤ t)
    (ht : t < ⊤) : poissonSurvivalRatio ν φ s t = poissonSurvivalRatio ν φ s a := by
  set H := poissonHazard ν s with hHdef
  have hU : Iio t ×ˢ (univ : Set E) = Iio a ×ˢ univ ∪ Ico a t ×ˢ univ := by
    rw [← union_prod, Iio_union_Ico_eq_Iio hat]
  have hD : Disjoint (Iio a ×ˢ (univ : Set E)) (Ico a t ×ˢ univ) :=
    disjoint_prod.2 (Or.inl (disjoint_left.2 fun _ h1 h2 => not_lt.2 h2.1 h1))
  have hm : MeasurableSet (Ico a t ×ˢ (univ : Set E)) := measurableSet_Ico.prod MeasurableSet.univ
  have hB : H.withDensity φ (Ico a t ×ˢ univ) = H (Ico a t ×ˢ univ) := by
    rw [withDensity_apply _ hm, setLIntegral_congr_fun hm (g := fun _ => 1)
      fun q hq => hφa q hq.1.1, setLIntegral_const, one_mul]
  have hBfin : H (Ico a t ×ˢ univ) ≠ ⊤ :=
    ne_top_of_le_ne_top (poissonHazard_Iio_prod_lt_top s ht).ne
      (measure_mono (hU ▸ subset_union_right))
  have hB0 : (ENNReal.expNeg (H (Ico a t ×ˢ univ)) : ℝ≥0∞) ≠ 0 := by simpa using hBfin
  unfold poissonSurvivalRatio hazardSurvival
  rw [hU, measure_union hD hm, measure_union hD hm, hB, ENNReal.expNeg_add, ENNReal.expNeg_add,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.mul_div_mul_right _ _ hB0 ENNReal.coe_ne_top]

/-- For a bounded factor, the survival ratio at a finite time is positive and finite. -/
theorem poissonSurvivalRatio_ne_zero [IsFiniteMeasure ν] (hC : C ≠ ⊤) (hφC : ∀ q, φ q ≤ C)
    (s : ℝ≥0∞) {t : ℝ≥0∞} (ht : t < ⊤) : poissonSurvivalRatio ν φ s t ≠ 0 := by
  refine (ENNReal.div_pos_iff.2 ⟨?_, hazardSurvival_ne_top _ _⟩).ne'
  rw [Ne, hazardSurvival_eq_zero_iff]
  exact (withDensity_poissonHazard_Iio_prod_lt_top hC hφC s ht).ne

/-- At a finite time, the survival ratio is finite. -/
theorem poissonSurvivalRatio_ne_top [IsFiniteMeasure ν] (s : ℝ≥0∞) {t : ℝ≥0∞} (ht : t < ⊤) :
    poissonSurvivalRatio ν φ s t ≠ ⊤ := by
  refine ENNReal.div_ne_top (hazardSurvival_ne_top _ _) ?_
  rw [Ne, hazardSurvival_eq_zero_iff]
  exact (poissonHazard_Iio_prod_lt_top s ht).ne

end SurvivalRatio

/-! ### The density martingale is frozen after the support of `φ - 1` -/

section Frozen

variable {E : Type*} [MeasurableSpace E]

/-- The recursion of `mppGirsanovDensity` along a path. -/
theorem mppGirsanovDensity_mppHist_succ (G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E))
    (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) (k : ℕ) (ω : ℕ → ℝ≥0∞ × E) :
    mppGirsanovDensity G y (k + 1) (mppHist seqTime seqMark (k + 1) ω) =
      mppGirsanovDensity G y k (mppHist seqTime seqMark k ω) *
        markedGirsanovDensity (G k (mppHist seqTime seqMark k ω))
          (fun q => y k (mppHist seqTime seqMark k ω, q)) (ω (k + 1)) := by
  rw [mppHist_succ]
  simp only [mppGirsanovDensity, Fin.init_snoc, Fin.snoc_last]
  rfl

variable {ν : Measure E} {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}

/-- **The Girsanov density is frozen after `a`.** Let `φ` be a factor with `ε ≤ φ ≤ C`,
`0 < ε`, `C < ∞`, and `φ = 1` on `[a, ∞] × E`. On a path with finite, strictly increasing times
which does not explode before `t`, the Girsanov density `L_t` of the Girsanov–Poisson process with
respect to the Poisson process equals `L_a` for every finite `t ≥ a`. -/
theorem mppGirsanovDensityAt_poissonMPPKernel_eq_of_le [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    {a t : ℝ≥0∞} (hφa : ∀ q : ℝ≥0∞ × E, a ≤ q.1 → φ q = 1) (hat : a ≤ t) (ht : t < ⊤)
    {ω : ℕ → ℝ≥0∞ × E} (hmono : StrictMono fun n => seqTime n ω)
    (hfin : ∀ n, seqTime n ω < ⊤) (hω : ∃ n, t < seqTime n ω) :
    mppGirsanovDensityAt (poissonMPPKernel ν z₀) (fun _ p => φ p.2) t ω =
      mppGirsanovDensityAt (poissonMPPKernel ν z₀) (fun _ p => φ p.2) a ω := by
  have ha : a < ⊤ := hat.trans_lt ht
  have hinc : ω ∈ mppIncreasing seqTime := fun n => Or.inl (hmono (Nat.lt_succ_self n))
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((mem_iUnion_mppStratum_iff hinc t).2 hω)
  obtain ⟨m, hm⟩ := mem_iUnion.1
    ((mem_iUnion_mppStratum_iff hinc a).2 (hω.imp fun k hk => hat.trans_lt hk))
  rw [mppGirsanovDensityAt_of_mem hn, mppGirsanovDensityAt_of_mem hm,
    mppGirsanovSurvivalRatio_poissonMPPKernel z₀ hφ hε hC hφε hφC n ht,
    mppGirsanovSurvivalRatio_poissonMPPKernel z₀ hφ hε hC hφε hφC m ha]
  change _ * poissonSurvivalRatio ν φ (seqTime n ω) t =
    _ * poissonSurvivalRatio ν φ (seqTime m ω) a
  have hma : a < seqTime (m + 1) ω := hm.2.2
  have hmn : m ≤ n := by
    rcases hm.2.1 with h0 | h
    · exact h0 ▸ Nat.zero_le n
    · exact Nat.lt_succ_iff.1 (hmono.lt_iff_lt.1 (h.trans_lt (hat.trans_lt hn.2.2)))
  have hstep : ∀ k, m ≤ k → seqTime (k + 1) ω < ⊤ →
      markedGirsanovDensity (poissonMPPKernel ν z₀ k (mppHist seqTime seqMark k ω))
        (fun q => φ (mppHist seqTime seqMark k ω, q).2) (ω (k + 1)) =
        poissonSurvivalRatio ν φ (seqTime k ω) a := by
    intro k hk hkfin
    have hak : a ≤ seqTime (k + 1) ω :=
      hma.le.trans (hmono.monotone (Nat.succ_le_succ hk))
    change markedGirsanovDensity _ φ _ = _
    rw [markedGirsanovDensity_poissonMPPKernel z₀ k _ hkfin, hφa _ hak, one_mul]
    exact poissonSurvivalRatio_eq_of_le hφa _ hak hkfin
  have key : ∀ j, mppGirsanovDensity (poissonMPPKernel ν z₀) (fun _ p => φ p.2) (m + j + 1)
      (mppHist seqTime seqMark (m + j + 1) ω) =
      mppGirsanovDensity (poissonMPPKernel ν z₀) (fun _ p => φ p.2) m
        (mppHist seqTime seqMark m ω) * poissonSurvivalRatio ν φ (seqTime m ω) a := by
    intro j
    induction j with
    | zero =>
      rw [mppGirsanovDensity_mppHist_succ]
      congr 1
      exact hstep m le_rfl (hfin _)
    | succ j ih =>
      rw [show m + (j + 1) + 1 = m + j + 1 + 1 by ring, mppGirsanovDensity_mppHist_succ, ih,
        hstep (m + j + 1) (by omega) (hfin _), poissonSurvivalRatio_eq_one_of_le
          (hma.le.trans (hmono.monotone (by omega : m + 1 ≤ m + j + 1))), mul_one]
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · rw [poissonSurvivalRatio_eq_of_le hφa _ hat ht]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [key j, poissonSurvivalRatio_eq_of_le hφa _ hat ht, poissonSurvivalRatio_eq_one_of_le
      (hma.le.trans (hmono.monotone (by omega : m + 1 ≤ m + j + 1))), mul_one]

/-- On a path with finite, strictly increasing times which does not explode before `a`, the
Girsanov density `L_a` of the Girsanov–Poisson process is positive and finite. -/
theorem mppGirsanovDensityAt_poissonMPPKernel_ne_zero_and_ne_top [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    {a : ℝ≥0∞} (ha : a < ⊤) {ω : ℕ → ℝ≥0∞ × E} (hmono : StrictMono fun n => seqTime n ω)
    (hfin : ∀ n, seqTime n ω < ⊤) (hω : ∃ n, a < seqTime n ω) :
    mppGirsanovDensityAt (poissonMPPKernel ν z₀) (fun _ p => φ p.2) a ω ≠ 0 ∧
      mppGirsanovDensityAt (poissonMPPKernel ν z₀) (fun _ p => φ p.2) a ω ≠ ⊤ := by
  have hinc : ω ∈ mppIncreasing seqTime := fun n => Or.inl (hmono (Nat.lt_succ_self n))
  obtain ⟨m, hm⟩ := mem_iUnion.1 ((mem_iUnion_mppStratum_iff hinc a).2 hω)
  rw [mppGirsanovDensityAt_of_mem hm,
    mppGirsanovSurvivalRatio_poissonMPPKernel z₀ hφ hε hC hφε hφC m ha,
    mppGirsanovDensity_poissonMPPKernel z₀ hφ hC hφC m (mppHist seqTime seqMark m ω)
      (fun i j hij => hmono.monotone (Fin.le_iff_val_le_val.1 hij)) (hfin m)]
  exact ⟨mul_ne_zero (poissonGirsanovDensity_ne_zero hε hφε m _)
      (poissonSurvivalRatio_ne_zero hC hφC _ ha),
    ENNReal.mul_ne_top (poissonGirsanovDensity_ne_top hC hφC m _)
      (poissonSurvivalRatio_ne_top _ ha)⟩

end Frozen

/-! ### Absolute continuity at time infinity -/

section Infinity

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}
  {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]

/-- **The Girsanov density is almost surely frozen after `a`**: if `φ = 1` on `[a, ∞] × E`,
then `L_t = L_a` almost surely under the Poisson process, for every finite `t ≥ a`. -/
theorem ae_mppGirsanovDensityAt_poissonMPPKernel_eq_of_le [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) {a t : ℝ≥0∞} (hφa : ∀ q : ℝ≥0∞ × E, a ≤ q.1 → φ q = 1)
    (hat : a ≤ t) (ht : t < ⊤) :
    mppGirsanovDensityAt (poissonMPPKernel ν z₀) (fun _ p => φ p.2) t
      =ᵐ[mppLaw (poissonMPPKernel ν z₀) μ₀]
        mppGirsanovDensityAt (poissonMPPKernel ν z₀) (fun _ p => φ p.2) a := by
  filter_upwards [ae_mppLaw_poissonMPPKernel hν z₀ hμ₀,
    ae_exists_lt_seqTime_mppLaw_poissonMPPKernel (μ₀ := μ₀) z₀ ht.ne] with ω h1 h2
  exact mppGirsanovDensityAt_poissonMPPKernel_eq_of_le z₀ hφ hε hC hφε hφC hφa hat ht h1.1 h1.2 h2

/-- **The density on `𝓕_∞`** (Jacod 1975, §5). Let `P` be the Poisson process with finite mark
intensity `ν ≠ 0` and a first point at a finite time, and `Pᵠ` its Girsanov transform, the
process with compensator `φ(t, z) dt ν(dz)`, for a deterministic factor `ε ≤ φ ≤ C` (`0 < ε`,
`C < ∞`) with `φ = 1` on `[a, ∞] × E`. Then `Pᵠ = L · P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`, where `L` is an
`𝓕_a`-measurable version of the Girsanov density `L_a`. -/
theorem exists_trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_eq_withDensity
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (a : ℝ≥0) (hφa : ∀ q : ℝ≥0∞ × E, (a : ℝ≥0∞) ≤ q.1 → φ q = 1) :
    ∃ L : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
      Measurable[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark a] L ∧
      L =ᵐ[mppLaw (poissonMPPKernel ν z₀) μ₀]
        mppGirsanovDensityAt (poissonMPPKernel ν z₀) (fun _ p => φ p.2) a ∧
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) =
        ((mppLaw (poissonMPPKernel ν z₀) μ₀).withDensity L).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Pφ := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀
    with hPφ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  have hy : ∀ n, Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => φ x.2 :=
    fun _ => hφ.comp measurable_snd
  have hG : ∀ n x, ∀ᵐ q ∂(poissonMPPKernel ν z₀ n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤ :=
    fun n x => by rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_lt_or_eq_top z₀ _
  obtain ⟨L, hLm, hLeq⟩ := exists_measurable_mppFiltration_eq_mppGirsanovDensityAt
    (G := poissonMPPKernel ν z₀) (y := fun _ p => φ p.2) hy (a : ℝ≥0∞)
  have hLae : L =ᵐ[P] mppGirsanovDensityAt (poissonMPPKernel ν z₀) (fun _ p => φ p.2) a := by
    filter_upwards [ae_mppLaw_lt_or_eq_top (μ₀ := μ₀) hG] with ω hω using hLeq ω hω
  have hset : ∀ (t : ℝ≥0) (s : Set (ℕ → ℝ≥0∞ × E)), MeasurableSet[𝒢 t] s →
      Pφ s = ∫⁻ ω in s, L ω ∂P := by
    intro t s hs
    have hs' : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark
        ((max t a : ℝ≥0) : ℝ≥0∞)] s := 𝒢.mono (le_max_left t a) s hs
    rw [hPφ, mppLaw_girsanovKernel_eq_setLIntegral hy hG
      (ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel z₀ hφ hε hC hφε hφC
        ENNReal.coe_ne_top) hs']
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_mppGirsanovDensityAt_poissonMPPKernel_eq_of_le hν z₀ hφ hε hC hφε hφC hμ₀
      hφa (ENNReal.coe_le_coe.2 (le_max_right t a)) ENNReal.coe_lt_top, hLae] with ω h1 h2
    rw [h1, h2]
  have hfin : ∫⁻ ω, L ω ∂P ≠ ⊤ := by
    have h := hset 0 univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    rw [← h]
    exact measure_ne_top _ _
  have : IsFiniteMeasure (P.withDensity L) := isFiniteMeasure_withDensity hfin
  have hle : ⨆ t, (𝒢 t : MeasurableSpace (ℕ → ℝ≥0∞ × E)) ≤ _ := iSup_le 𝒢.le
  have hpi : IsPiSystem {s | ∃ t, MeasurableSet[𝒢 t] s} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _ (fun t => (𝒢 t).isPiSystem_measurableSet)
      fun _ _ h => 𝒢.mono h
  have hmem : ∀ t s, MeasurableSet[𝒢 t] s → MeasurableSet[⨆ t, 𝒢 t] s := fun t s hs =>
    le_iSup (fun t => (𝒢 t : MeasurableSpace (ℕ → ℝ≥0∞ × E))) t s hs
  refine ⟨L, hLm, hLae, ?_⟩
  refine ext_of_generate_finite (m0 := ⨆ t, 𝒢 t) _ (MeasurableSpace.measurableSpace_iSup_eq _)
    hpi (fun s ⟨t, hs⟩ => ?_) ?_
  · rw [trim_measurableSet_eq _ (hmem t s hs), trim_measurableSet_eq _ (hmem t s hs),
      withDensity_apply _ (𝒢.le t s hs)]
    exact hset t s hs
  · rw [trim_measurableSet_eq _ MeasurableSet.univ, trim_measurableSet_eq _ MeasurableSet.univ,
      withDensity_apply _ MeasurableSet.univ]
    exact hset 0 univ MeasurableSet.univ

/-- **Girsanov's theorem for the Poisson process, equivalence on `𝓕_∞`** (Jacod 1975, §5). Under the
hypotheses of `exists_trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_eq_withDensity`
(`ε ≤ φ ≤ C` and `φ = 1` after a finite time `a`), the Girsanov–Poisson law `Pᵠ` and the Poisson
law `P` are equivalent on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (a : ℝ≥0) (hφa : ∀ q : ℝ≥0∞ × E, (a : ℝ≥0∞) ≤ q.1 → φ q = 1) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  obtain ⟨L, hLm, hLae, heq⟩ :=
    exists_trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_eq_withDensity hν z₀ hφ hε hC hφε
      hφC hμ₀ a hφa
  have hle := iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le
  have hL : Measurable L :=
    hLm.mono ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le a) le_rfl
  have hpos : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), L ω ≠ 0 := by
    filter_upwards [hLae, ae_mppLaw_poissonMPPKernel hν z₀ hμ₀,
      ae_exists_lt_seqTime_mppLaw_poissonMPPKernel (μ₀ := μ₀) z₀ (ENNReal.coe_ne_top (r := a))]
      with ω h1 h2 h3
    rw [h1]
    exact (mppGirsanovDensityAt_poissonMPPKernel_ne_zero_and_ne_top z₀ hφ hε hC hφε hφC
      ENNReal.coe_lt_top h2.1 h2.2 h3).1
  rw [heq]
  refine ⟨Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_,
    Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  · rw [trim_measurableSet_eq _ hs] at h0 ⊢
    exact withDensity_absolutelyContinuous _ _ h0
  · rw [trim_measurableSet_eq _ hs, withDensity_apply _ (hle s hs)] at h0
    rw [trim_measurableSet_eq _ hs]
    have h1 : ∀ᵐ ω ∂((mppLaw (poissonMPPKernel ν z₀) μ₀).restrict s), L ω = 0 :=
      (lintegral_eq_zero_iff hL).1 h0
    have h2 : ∀ᵐ ω ∂((mppLaw (poissonMPPKernel ν z₀) μ₀).restrict s), False := by
      filter_upwards [h1, ae_restrict_of_ae hpos] with ω h h' using h' h
    have h3 := ae_iff.1 h2
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h3
    exact h3

/-- **The density martingale is uniformly integrable.** Under the hypotheses of
`trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent`, there is a version `L'` of the
Girsanov density `L_t` which is a real `𝓕_t`-martingale under the Poisson process and is
uniformly integrable. -/
theorem exists_martingale_mppGirsanovDensityAt_poissonMPPKernel_uniformIntegrable
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (a : ℝ≥0) (hφa : ∀ q : ℝ≥0∞ × E, (a : ℝ≥0∞) ≤ q.1 → φ q = 1) :
    ∃ L : ℝ≥0 → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
      (∀ t, L t =ᵐ[mppLaw (poissonMPPKernel ν z₀) μ₀]
        mppGirsanovDensityAt (poissonMPPKernel ν z₀) (fun _ p => φ p.2) t) ∧
      Martingale (fun t ω => (L t ω).toReal)
        (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark)
        (mppLaw (poissonMPPKernel ν z₀) μ₀) ∧
      UniformIntegrable (fun t ω => (L t ω).toReal) 1 (mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  obtain ⟨L, hL, hmart, hiff⟩ := exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff
    (G := poissonMPPKernel ν z₀) (y := fun _ p => φ p.2) (μ₀ := μ₀)
    (fun _ => hφ.comp measurable_snd)
    (fun n x => by rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_lt_or_eq_top z₀ _)
    (fun _ => ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel z₀ hφ hε hC hφε hφC
      ENNReal.coe_ne_top)
  exact ⟨L, hL, hmart, hiff.2 (trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent hν z₀
    hφ hε hC hφε hφC hμ₀ a hφa).1⟩

/-- **Equivalence on `𝓕_∞` for a change of marks of the Poisson process** (Jacod 1975). Let `P` be
the Poisson process with finite mark intensity `ν ≠ 0` and a first point at a finite time, and `gₙ`
a measurable predictable change of marks with a left inverse `g*ₙ`, keeping the mark `z₀` at
`t = ∞`, which pushes the Poisson hazard `1{Tₙ < t} dt ν(dz)` to
`φ(t, z) 1{Tₙ < t} dt ν(dz)` (`map_markChangePath_mppLaw_poissonMPPKernel`), for a deterministic
factor `ε ≤ φ ≤ C` (`0 < ε`, `C < ∞`) with `φ = 1` on `[a, ∞] × E`. Then the law of the changed
process and `P` are equivalent on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_equivalent
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E} (hg : ∀ n, Measurable (g n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgφ : ∀ n y', (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity φ)
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (a : ℝ≥0)
    (hφa : ∀ q : ℝ≥0∞ × E, (a : ℝ≥0∞) ≤ q.1 → φ q = 1) :
    ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
    (y := fun p => φ p.2) (hφ.comp measurable_snd)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC hφε hφC (x (Fin.last n)).1
  rw [map_markChangePath_mppLaw_poissonMPPKernel ν z₀ (φ := fun _ p => φ p.2)
    (fun _ => hφ.comp measurable_snd) hg hleft hgφ hgtop]
  exact trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent hν z₀ hφ hε hC hφε hφC hμ₀ a
    hφa

end Infinity

end ProbabilityTheory.MarkedPointProcess
