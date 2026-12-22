/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensity
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEntropyVariational
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessUniqueness

/-!
# Existence of point processes with a given predictable intensity

This file constructs marked point processes whose intensity depends on the whole past.
For a nonempty standard Borel mark space and an s-finite reference measure, the adapter
`hasPredictableIntensity_of_mppCompensator` applies the existing Jacod compensation identity
on a finite horizon to turn an almost-sure compensator density into a predictable intensity
for the natural filtration.

## Main results

* `exists_hasPredictableIntensity`: for measurable factors `ε ≤ yₙ ≤ C` of the first `n` points
  and of `(t, z)`, there is a marked point process with intensity `yₙ(past, t, z)` between the
  points `n` and `n + 1`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- Lebesgue measure on `(0, τ]`, seen in `[0, ∞]`. -/
theorem map_ofReal_restrict_Ioc {τ : ℝ} (hτ : 0 ≤ τ) :
    (volume.restrict (Ioc 0 τ)).map ENNReal.ofReal =
      ennvolume.restrict (Ioc 0 (ENNReal.ofReal τ)) := by
  rw [ennvolume, Measure.restrict_map ENNReal.measurable_ofReal measurableSet_Ioc,
    Measure.restrict_restrict (ENNReal.measurable_ofReal measurableSet_Ioc)]
  congr 2
  ext s
  simp only [mem_Ioc, mem_inter_iff, mem_preimage, mem_Ici, ENNReal.ofReal_pos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, ENNReal.ofReal_le_ofReal h2⟩, h1.le⟩
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨h1, (ENNReal.ofReal_le_ofReal_iff hτ).1 h2⟩

/-- An integral over `(0, τ] × E`, seen in `[0, ∞] × E`. -/
theorem lintegral_ofReal_prod [SFinite ν] {τ : ℝ} (hτ : 0 ≤ τ) {g : ℝ≥0∞ × E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ q, g (ENNReal.ofReal q.1, q.2) ∂((volume.restrict (Ioc 0 τ)).prod ν) =
      ∫⁻ q in Ioc 0 (ENNReal.ofReal τ) ×ˢ univ, g q ∂(ennvolume.prod ν) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← map_ofReal_restrict_Ioc hτ,
    lintegral_prod _ hg.aemeasurable,
    lintegral_map hg.lintegral_prod_right' ENNReal.measurable_ofReal]
  exact lintegral_prod _ (hg.comp
    ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_snd)).aemeasurable

section Compensator

variable [StandardBorelSpace E] [Nonempty E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

/-- With marks in a nonempty standard Borel space and an s-finite reference measure `ν`,
an almost-sure density `λ(t, z) dt ν(dz)` for the Jacod compensator on `(0, τ]` gives
the predictably measurable `λ` as the intensity of `(Tₙ, Zₙ)_{n ≥ 1}` for its natural
filtration. The proof specializes
`lintegral_mppCounting_eq_lintegral_mppCompensator_of_predictable` to the horizon. -/
theorem hasPredictableIntensity_of_mppCompensator [SFinite ν] (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) {τ : ℝ}
    (hτ : 0 ≤ τ) {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0}
    (hlam : Measurable[predictableMark (mppFiltration hT hZ)] lam)
    (hcomp : ∀ᵐ ω ∂P, ∀ g : ℝ≥0∞ × E → ℝ≥0∞, Measurable g →
      ∫⁻ q in Iic (ENNReal.ofReal τ) ×ˢ univ, g q ∂(mppCompensator T Z P ω) =
        ∫⁻ q in Ioc 0 (ENNReal.ofReal τ) ×ˢ univ, g q * lam ((q.1, ω), q.2)
          ∂(ennvolume.prod ν)) :
    HasPredictableIntensity P (mppFiltration hT hZ) (fun n => T (n + 1)) (fun n => Z (n + 1)) ν
      lam τ := by
  have hI : MeasurableSet (Iic (ENNReal.ofReal τ) ×ˢ (univ : Set E)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  refine ⟨fun n ω => ?_, fun n ω => hinc ω (n + 1), fun n t => ?_, fun n t A ht hA => ?_, hlam,
    fun G hG => ?_⟩
  · rcases hinc ω n with h | h
    · exact bot_le.trans_lt h
    · simp [h]
  · rcases eq_or_ne t ⊤ with rfl | ht
    · simp
    · convert measurableSet_mppHist_mem hT hZ hinc (n + 1) t MeasurableSet.univ using 1
      ext ω
      simp only [mem_ofPred_eq, mem_univ, and_true]
      exact ⟨fun h => ⟨h, ne_top_of_le_ne_top ht h⟩, fun h => h.1⟩
  · have hm : MeasurableSet {y : Fin (n + 2) → ℝ≥0∞ × E | (y (Fin.last (n + 1))).2 ∈ A} :=
      ((measurable_pi_apply _).snd) hA
    convert measurableSet_mppHist_mem hT hZ hinc (n + 1) t hm using 1
    ext ω
    simp only [mem_ofPred_eq, mppHist, Fin.val_last]
    exact ⟨fun h => ⟨h.1, ne_top_of_le_ne_top ht h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · -- cut the integrand off after `τ`
    have hcut : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
        fun x : (ℝ≥0∞ × Ω) × E => if x.1.1 ≤ ENNReal.ofReal τ then G x else 0 := by
      let mp : MeasurableSpace (ℝ≥0∞ × Ω) := (mppFiltration hT hZ).predictable
      exact Measurable.ite (measurableSet_le
        ((measurable_fst_predictable (mppFiltration hT hZ)).comp measurable_fst)
        measurable_const) hG measurable_const
    have hsec : ∀ {H : (ℝ≥0∞ × Ω) × E → ℝ≥0∞}, Measurable[predictableMark (mppFiltration hT hZ)] H →
        ∀ ω, Measurable fun q : ℝ≥0∞ × E => H ((q.1, ω), q.2) := fun hH ω =>
      (hH.mono (predictableMark_le _) le_rfl).comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have key := lintegral_mppCounting_eq_lintegral_mppCompensator_of_predictable (P := P) hT hZ
      (.of_forall hinc) hcut
    calc _ = ∫⁻ ω, ∫⁻ q, (if q.1 ≤ ENNReal.ofReal τ then G ((q.1, ω), q.2) else 0)
          ∂(mppCounting T Z ω) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [lintegral_mppCounting ω (hsec hcut ω)]
          refine tsum_congr fun n => ?_
          simp only [mppNext, indicator_apply, mem_prod, mem_Iio, mem_univ, and_true]
          by_cases h : T (n + 1) ω ≤ ENNReal.ofReal τ
          · simp [h, h.trans_lt ENNReal.ofReal_lt_top]
          · simp [h]
      _ = _ := key
      _ = _ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hcomp] with ω hω
          have h1 : ∀ q : ℝ≥0∞ × E, (if q.1 ≤ ENNReal.ofReal τ then G ((q.1, ω), q.2) else 0) =
              (Iic (ENNReal.ofReal τ) ×ˢ univ).indicator (fun q => G ((q.1, ω), q.2)) q :=
            fun q => by simp [indicator_apply]
          simp only [h1]
          rw [lintegral_indicator hI, hω _ (hsec hG ω)]
          exact (lintegral_ofReal_prod hτ
            ((hsec hG ω).mul ((hsec (hlam.coe_nnreal_ennreal) ω)))).symm

end Compensator

section Existence

variable [StandardBorelSpace E] [Nonempty E]

/-- The points of a sequence, sent to `∞` after the first failure of monotonicity, with first
point `0`. -/
noncomputable def cutTime (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) : ℝ≥0∞ :=
  open Classical in
  if ∀ k < n, seqTime k ω < seqTime (k + 1) ω ∨ seqTime (k + 1) ω = ⊤ then
    (if n = 0 then 0 else seqTime n ω) else ⊤

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_cutTime (n : ℕ) : Measurable (cutTime (E := E) n) := by
  classical
  refine Measurable.ite ?_ (Measurable.ite (.const _) measurable_const (measurable_seqTime n))
    measurable_const
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (measurableSet_lt (measurable_seqTime k) (measurable_seqTime (k + 1))).union
      (measurableSet_eq_fun (measurable_seqTime (k + 1)) measurable_const)

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem cutTime_increasing (ω : ℕ → ℝ≥0∞ × E) (n : ℕ) :
    cutTime n ω < cutTime (n + 1) ω ∨ cutTime (n + 1) ω = ⊤ := by
  classical
  by_cases h : ∀ k < n + 1, seqTime k ω < seqTime (k + 1) ω ∨ seqTime (k + 1) ω = ⊤
  · have h' : ∀ k < n, seqTime k ω < seqTime (k + 1) ω ∨ seqTime (k + 1) ω = ⊤ :=
      fun k hk => h k (hk.trans n.lt_succ_self)
    have e1 : cutTime (n + 1) ω = seqTime (n + 1) ω := by
      rw [cutTime, ite_eq_left h, ite_eq_right n.succ_ne_zero]
    have e2 : cutTime n ω ≤ seqTime n ω := by
      rw [cutTime, ite_eq_left h']
      split_ifs
      · exact bot_le
      · exact le_rfl
    rw [e1]
    exact (h n n.lt_succ_self).imp_left e2.trans_lt
  · right
    rw [cutTime, ite_eq_right h]

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem cutTime_eq {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) (h0 : seqTime 0 ω = 0)
    (n : ℕ) : cutTime n ω = seqTime n ω := by
  rw [cutTime, ite_eq_left fun k _ => hω k]
  split_ifs with h
  · rw [h, h0]
  · rfl

/-- **Existence of the model.** Let `ν` be finite and let `yₙ` be measurable functions of the
points `0, …, n` and of `(t, z)`, with `0 < ε ≤ yₙ ≤ C`. There is a marked point process started at
`T₀ = 0` whose points `n ≥ 1` have, on every `[0, τ]`, a predictable intensity `λ ∈ [ε, C]` equal
to `yₙ(past, t, z)` for `Tₙ < t ≤ Tₙ₊₁`. -/
theorem exists_hasPredictableIntensity (ν : Measure E) [IsFiniteMeasure ν]
    {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0} (hy : ∀ n, Measurable (y n))
    {ε C : ℝ≥0} (hε : 0 < ε) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) :
    ∃ (P : Measure (ℕ → ℝ≥0∞ × E)) (𝓕 : Filtration ℝ≥0∞ inferInstance)
      (T : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞) (Z : ℕ → (ℕ → ℝ≥0∞ × E) → E)
      (lam : (ℝ≥0∞ × (ℕ → ℝ≥0∞ × E)) × E → ℝ≥0), IsProbabilityMeasure P ∧
      (∀ τ, 0 ≤ τ →
        HasPredictableIntensity P 𝓕 (fun n => T (n + 1)) (fun n => Z (n + 1)) ν lam τ) ∧
      (∀ ω, T 0 ω = 0) ∧ (∀ x, ε ≤ lam x ∧ lam x ≤ C) ∧
      ∀ n ω t z, T n ω < t → t ≤ T (n + 1) ω →
        lam ((t, ω), z) = y n (mppHist T Z n ω, (t, z)) := by
  classical
  have z₀ : E := Classical.arbitrary E
  let Y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞ := fun n p => y n p
  have hY : ∀ n, Measurable (Y n) := fun n => (hy n).coe_nnreal_ennreal
  have hYε : ∀ n p, (ε : ℝ≥0∞) ≤ Y n p := fun n p => ENNReal.coe_le_coe.2 (hyε n p)
  have hYC : ∀ n p, Y n p ≤ (C : ℝ≥0∞) := fun n p => ENNReal.coe_le_coe.2 (hyC n p)
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε.ne'
  let G := fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (Y n)
  have hGm : ∀ n, IsMarkovKernel (G n) :=
    isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds z₀ hY hε.ne' hYε hYC
  let μ₀ : Measure (ℝ≥0∞ × E) := Measure.dirac (0, z₀)
  let P := mppLaw G μ₀
  have hTm := measurable_cutTime (E := E)
  have hZm := measurable_seqMark (E := E)
  have hinc := cutTime_increasing (E := E)
  -- almost surely the points are increasing, start at `0` and do not accumulate
  have a1 : ∀ᵐ ω ∂P, ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (poissonMPPKernel ν z₀ n) (hY n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)
  have a2 : ∀ᵐ ω ∂P, seqTime 0 ω = 0 := by
    have h : ∀ᵐ q ∂(P.map fun ω => ω 0), q.1 = 0 := by
      rw [map_apply_zero_mppLaw]
      exact (ae_dirac_iff (p := fun q : ℝ≥0∞ × E => q.1 = 0)
        (measurable_fst (measurableSet_singleton 0))).2 rfl
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
  have acut : ∀ᵐ ω ∂P, ∀ n, cutTime n ω = seqTime n ω := by
    filter_upwards [a1, a2] with ω h1 h2 using cutTime_eq h1 h2
  -- the intensity
  let Λ : (ℝ≥0∞ × (ℕ → ℝ≥0∞ × E)) × E → ℝ≥0∞ := fun x => ε + ∑' n,
    (Ioc (cutTime n x.1.2) (cutTime (n + 1) x.1.2) ×ˢ univ).indicator
      (fun q => Y n (mppHist cutTime seqMark n x.1.2, q) - ε) (x.1.1, x.2)
  let lam : (ℝ≥0∞ × (ℕ → ℝ≥0∞ × E)) × E → ℝ≥0 := fun x => max ε (min C (Λ x).toNNReal)
  have hlam : Measurable[predictableMark (mppFiltration hTm hZm)] lam := by
    let mp : MeasurableSpace (ℝ≥0∞ × (ℕ → ℝ≥0∞ × E)) := (mppFiltration hTm hZm).predictable
    have hΛ : Measurable Λ := measurable_const.add (Measurable.tsum fun n =>
      measurable_predictable_indicator_mppHist hTm hZm hinc n ((hY n).sub_const _))
    exact measurable_const.max (measurable_const.min hΛ.ennreal_toNNReal)
  have hval : ∀ n ω t z, cutTime n ω < t → t ≤ cutTime (n + 1) ω →
      lam ((t, ω), z) = y n (mppHist cutTime seqMark n ω, (t, z)) := by
    intro n ω t z h1 h2
    have hm := monotone_of_mem_mppIncreasing (T := cutTime) (ω := ω) fun k => hinc ω k
    have hΛ : Λ ((t, ω), z) = y n (mppHist cutTime seqMark n ω, (t, z)) := by
      simp only [Λ]
      have hk : ∀ k, k ≠ n → (t, z) ∉
          Ioc (cutTime k ω) (cutTime (k + 1) ω) ×ˢ (univ : Set E) := fun k hk h =>
        hk (eq_of_mem_Ioc_of_mem_Ioc hm (mem_Ioc.2 ⟨h1, h2⟩) (mem_prod.1 h).1)
      rw [tsum_eq_single n fun k hkn => indicator_of_notMem (hk k hkn) _,
        indicator_of_mem (mk_mem_prod (mem_Ioc.2 ⟨h1, h2⟩) (mem_univ _))]
      exact add_tsub_cancel_of_le (hYε n _)
    simp only [lam, hΛ, ENNReal.toNNReal_coe]
    rw [min_eq_right (hyC n _), max_eq_right (hyε n _)]
  refine ⟨P, mppFiltration hTm hZm, cutTime, seqMark, lam, inferInstance, fun τ hτ => ?_,
    fun ω => by simp [cutTime], fun x => ⟨le_max_left _ _,
      max_le ((hyε 0 (fun _ => (0, z₀), (0, z₀))).trans (hyC 0 _)) (min_le_left _ _)⟩, hval⟩
  refine hasPredictableIntensity_of_mppCompensator hTm hZm hinc hτ hlam ?_
  -- the conditional laws of the next points
  have hcd : ∀ n, condDistrib (mppNext cutTime seqMark n) (mppHist cutTime seqMark n) P
      =ᵐ[P.map (mppHist cutTime seqMark n)] G n := fun n => by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (measurable_mppHist hTm hZm n)
      (measurable_mppNext hTm hZm n) ?_
    have e1 : mppHist cutTime seqMark n =ᵐ[P] mppHist seqTime seqMark n := by
      filter_upwards [acut] with ω h
      funext i
      simp only [mppHist, h]
    have e2 : (fun ω => (mppHist cutTime seqMark n ω, mppNext cutTime seqMark n ω)) =ᵐ[P]
        fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) := by
      filter_upwards [e1, acut] with ω h1 h
      simp only [h1, mppNext, h]
    rw [Measure.map_congr e1, Measure.map_congr e2]
    exact map_mppHist_mppNext_mppLaw n
  have a3 : ∀ᵐ ω ∂P, ∃ n, ENNReal.ofReal τ < seqTime n ω :=
    ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred z₀ hY hε0
      ENNReal.coe_ne_top hYε hYC ENNReal.ofReal_lt_top
  filter_upwards [ae_mppCompensator_eq_mppKernelCompensator hTm hZm hcd, a3, acut] with ω h1 h3 h4
  intro g hg
  have hm := monotone_of_mem_mppIncreasing (T := cutTime) (ω := ω) fun k => hinc ω k
  obtain ⟨N, hN⟩ := h3
  rw [← h4] at hN
  have h0 : cutTime 0 ω = 0 := by simp [cutTime]
  have hI : MeasurableSet (Iic (ENNReal.ofReal τ) ×ˢ (univ : Set E)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  -- the strata cover `(0, τ]`
  have hU : Ioc 0 (ENNReal.ofReal τ) ×ˢ (univ : Set E) = ⋃ n,
      (Ioc (cutTime n ω) (cutTime (n + 1) ω) ∩ Iic (ENNReal.ofReal τ)) ×ˢ univ := by
    ext q
    simp only [mem_prod, mem_univ, and_true, mem_iUnion, mem_inter_iff, mem_Iic]
    constructor
    · rintro ⟨h, h'⟩
      have hex : ∃ n, q.1 ≤ cutTime n ω := ⟨N, h'.trans hN.le⟩
      have hs := Nat.find_spec hex
      obtain ⟨m, hm'⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h5 => by
        rw [h5, h0] at hs
        exact absurd h (not_lt.2 hs)
      rw [hm'] at hs
      exact ⟨m, ⟨not_le.1 (Nat.find_min hex (hm' ▸ m.lt_succ_self)), hs⟩, h'⟩
    · rintro ⟨n, ⟨h, -⟩, h'⟩
      exact ⟨bot_le.trans_lt h, h'⟩
  have hms : ∀ n, MeasurableSet
      ((Ioc (cutTime n ω) (cutTime (n + 1) ω) ∩ Iic (ENNReal.ofReal τ)) ×ˢ (univ : Set E)) :=
    fun n => (measurableSet_Ioc.inter measurableSet_Iic).prod MeasurableSet.univ
  rw [h1, mppKernelCompensator, Measure.restrict_sum _ hI, lintegral_sum_measure, hU,
    lintegral_iUnion hms fun i k hik => disjoint_left.2 fun q h h' =>
      hik (eq_of_mem_Ioc_of_mem_Ioc hm h'.1.1 h.1.1)]
  refine tsum_congr fun n => ?_
  -- one stratum
  have hz : markedHazard (G n (mppHist cutTime seqMark n ω)) =
      (poissonHazard ν (cutTime n ω)).withDensity
        fun q => Y n (mppHist cutTime seqMark n ω, q) := by
    have h := markedHazard_girsanovKernel_apply (poissonMPPKernel ν z₀ n) (hY n) (z₀ := z₀)
      (x := mppHist cutTime seqMark n ω)
      (girsanovAdmissible_poissonNextKernel z₀ hε0 ENNReal.coe_ne_top (fun q => hYε n _)
        (fun q => hYC n _) _) (fun t ht => by
          rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
          exact withDensity_poissonHazard_Iio_prod_lt_top ENNReal.coe_ne_top (fun q => hYC n _)
            _ ht)
    rwa [poissonMPPKernel_apply, markedHazard_poissonNextKernel] at h
  have hYn : Measurable fun q => Y n (mppHist cutTime seqMark n ω, q) :=
    (hY n).comp measurable_prodMk_left
  rw [hz, Measure.restrict_restrict hI, prod_inter_prod, univ_inter, inter_comm (Iic _),
    restrict_withDensity (hms n), lintegral_withDensity_eq_lintegral_mul _ hYn hg, poissonHazard,
    Measure.restrict_restrict (hms n), prod_inter_prod, univ_inter,
    inter_eq_left.2 (inter_subset_left.trans Ioc_subset_Ioi_self)]
  refine setLIntegral_congr_fun (hms n) fun q hq => ?_
  simp only [Pi.mul_apply]
  rw [hval n ω q.1 q.2 hq.1.1.1 hq.1.1.2, mul_comm]

end Existence

end ProbabilityTheory.MarkedPointProcess
