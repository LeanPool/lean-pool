/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityBridge
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityLaw
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovConverse

/-!
# Intensities are determined by the law on `𝓕_τ`

General facts on lean-pool's predictable intensities: the intensity of a marked point process on
`[0, τ]` depends only on its law on `𝓕_τ`.

## Main results

* **The compensator identity on `[0, τ]` only sees `𝓕_τ`.** For a predictable `H`, both sides of
  the identity of `HasPredictableIntensity` on `[0, τ]` are `𝓕_τ`-measurable functions of `ω`:
  `HasPredictableIntensity.measurable_tsum_horizon` (the points) and
  `measurable_lintegral_predictableMark`
  (the intensity side; through `measurable_min_predictable`, the time stopped at `t` maps
  `𝓑 ⊗ 𝓕_t` into the predictable σ-algebra, the form of Mathlib's
  `IsStronglyPredictable.isStronglyProgressive` used here, with marks).
* **Transfer**: `HasPredictableIntensity.of_trim_eq`. An intensity of `P` on `[0, τ]` is an
  intensity of every `P'` equal to `P` on `𝓕_τ`. Hence `HasPredictableIntensity.ae_eq_of_trim_eq`:
  two laws equal on `𝓕_τ` have intensities equal `P ⊗ dt ⊗ ν`-almost everywhere on
  `(0, τ] × E` (with the uniqueness `HasPredictableIntensity.ae_eq` of
  `MarkedPointProcessIntensityBridge`).
* **The two natural filtrations of the canonical space**:
  `trim_mppFiltration_cutTime_eq_of_trim_eq`. Two laws whose points increase and start at `0`
  almost surely, equal on `𝓕_t` of the coordinates `seqTime`, are equal on `𝓕_t` of the points
  `cutTime` (the filtration of `MarkedPointProcessIntensityLaw`).
* **The intensity of a law given by its hazards**: `ae_mppPredIntensity_eq_of_trim_eq`. If the
  hazard of each kernel `Gₙ(x)` is `yₙ(x, ·) dt ν(dz)` after the last time of `x`, with `yₙ(x, ·)`
  finite almost everywhere, `mppLaw G μ₀` has the intensity `mppPredIntensity y` in the natural
  filtration of `cutTime` (`hasPredictableIntensity_mppLaw_of_markedHazard_eq`, in
  `MarkedPointProcessIntensityLaw`). With the two items above, two such laws equal on `𝓕_τ` have
  the same intensity almost everywhere.
* **The hazard factor of an absolutely continuous kernel**: `ae_hazardRnDeriv_ne_top`,
  lean-pool's `hazardRnDeriv κ' κ` is finite almost everywhere for the hazard of `κ(x)` when
  `κ'(x) ≪ κ(x)`.

## Conventions

* Time is `[0, ∞]` and the horizon `τ` is real, as in lean-pool's `HasPredictableIntensity`; `𝓕_τ`
  means `𝓕 (ENNReal.ofReal τ)`.
* The equality of laws on `𝓕_τ` is the equality of their traces (`Measure.trim`).
* On lean-pool's canonical space, the coordinates `seqTime` need not increase on every path; the
  points `cutTime` do, and agree with `seqTime` on the increasing paths started at `0`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Theorem 2.1, uniqueness of the predictable projection).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-! ### The compensator identity on `[0, τ]` is `𝓕_τ`-measurable -/

section Measurability

variable {𝓕 : Filtration ℝ≥0∞ mΩ}

/-- **Stopping the time at `t` is predictable**: `(s, ω) ↦ (min s t, ω)` maps `[0, ∞] × Ω`, with
`𝓑 ⊗ 𝓕_t`, measurably into the predictable σ-algebra. -/
theorem measurable_min_predictable (𝓕 : Filtration ℝ≥0∞ mΩ) (t : ℝ≥0∞) :
    Measurable[@Prod.instMeasurableSpace _ _ _ (𝓕 t), 𝓕.predictable]
      fun p : ℝ≥0∞ × Ω => (min p.1 t, p.2) := by
  let m : MeasurableSpace (ℝ≥0∞ × Ω) := @Prod.instMeasurableSpace _ _ _ (𝓕 t)
  have hmin : Measurable fun s : ℝ≥0∞ => min s t := measurable_id.min measurable_const
  refine @measurable_generateFrom _ _ m _ _ ?_
  rintro - (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · have e : (fun p : ℝ≥0∞ × Ω => (min p.1 t, p.2)) ⁻¹' ({⊥} ×ˢ A) =
        {s : ℝ≥0∞ | min s t = ⊥} ×ˢ A := by
      ext
      simp
    rw [e]
    exact @MeasurableSet.prod _ _ _ (𝓕 t) _ _ (measurableSet_eq_fun hmin measurable_const)
      (𝓕.mono bot_le _ hA)
  · have e : (fun p : ℝ≥0∞ × Ω => (min p.1 t, p.2)) ⁻¹' (Ioi i ×ˢ A) =
        {s : ℝ≥0∞ | i < min s t} ×ˢ A := by
      ext
      simp
    rw [e]
    rcases lt_or_ge i t with h | h
    · exact @MeasurableSet.prod _ _ _ (𝓕 t) _ _ (measurableSet_lt measurable_const hmin)
        (𝓕.mono h.le _ hA)
    · have e' : {s : ℝ≥0∞ | i < min s t} = ∅ :=
        eq_empty_of_forall_notMem fun s hs => (min_le_right s t).not_gt (h.trans_lt hs)
      rw [e', empty_prod]
      exact @MeasurableSet.empty _ m

variable {ν : Measure E} [SFinite ν]

/-- **The intensity side is known at the horizon**: for a predictable `g`,
`ω ↦ ∫∫_{(0, τ] × E} g(s, ω, z) ds ν(dz)` is `𝓕_τ`-measurable. -/
theorem measurable_lintegral_predictableMark {g : (ℝ≥0∞ × Ω) × E → ℝ≥0∞}
    (hg : Measurable[predictableMark 𝓕] g) (τ : ℝ) :
    Measurable[𝓕 (ENNReal.ofReal τ)] fun ω =>
      ∫⁻ q, g ((ENNReal.ofReal q.1, ω), q.2) ∂((volume.restrict (Ioc 0 τ)).prod ν) := by
  set t := ENNReal.ofReal τ
  let m : MeasurableSpace (Ω × (ℝ × E)) := @Prod.instMeasurableSpace _ _ (𝓕 t) _
  have h1 : Measurable[m, @Prod.instMeasurableSpace _ _ _ (𝓕 t)]
      fun r : Ω × (ℝ × E) => (ENNReal.ofReal r.2.1, r.1) :=
    Measurable.prodMk (m := m) (ENNReal.measurable_ofReal.comp measurable_snd.fst) measurable_fst
  have h2 : Measurable[m, predictableMark 𝓕]
      fun r : Ω × (ℝ × E) => ((min (ENNReal.ofReal r.2.1) t, r.1), r.2.2) :=
    Measurable.prodMk (m := m) ((measurable_min_predictable 𝓕 t).comp h1) measurable_snd.snd
  have h3 := @Measurable.lintegral_prod_right' Ω (ℝ × E) (𝓕 t) _
    ((volume.restrict (Ioc 0 τ)).prod ν) _ _ (hg.comp h2)
  convert h3 using 1
  refine funext fun ω => lintegral_congr_ae ?_
  have hS : ∀ᵐ q ∂((volume.restrict (Ioc 0 τ)).prod ν), q.1 ∈ Ioc 0 τ := by
    rw [ae_iff]
    have e : {q : ℝ × E | ¬q.1 ∈ Ioc 0 τ} = (Ioc 0 τ)ᶜ ×ˢ univ := by
      ext
      simp
    rw [e, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self,
      measure_empty, zero_mul]
  filter_upwards [hS] with q hq
  rw [Function.comp_apply, min_eq_left (show ENNReal.ofReal q.1 ≤ t from
    ENNReal.ofReal_le_ofReal hq.2)]

variable {P : Measure Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0}
  {τ : ℝ}

omit [SFinite ν] in
/-- **The point side is known at the horizon**: for a predictable `g`,
`ω ↦ ∑ₙ 1{Tₙ ≤ τ} g(Tₙ, ω, Zₙ)` is `𝓕_τ`-measurable. -/
theorem HasPredictableIntensity.measurable_tsum_horizon
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) {g : (ℝ≥0∞ × Ω) × E → ℝ≥0∞}
    (hg : Measurable[predictableMark 𝓕] g) :
    Measurable[𝓕 (ENNReal.ofReal τ)] fun ω =>
      ∑' n, if T n ω ≤ ENNReal.ofReal τ then g ((T n ω, ω), Z n ω) else 0 := by
  refine @Measurable.tsum Ω ℝ≥0∞ ℕ (𝓕 (ENNReal.ofReal τ)) _ _ _ _ _ _ _ _ _ _ _ _ fun n => ?_
  have h := measurable_indicator_of_comapOn_id (H.measurableSet_le n (ENNReal.ofReal τ))
    (hg.comp (H.measurable_point n ENNReal.ofReal_ne_top))
  convert h using 1
  funext ω
  simp [indicator]

/-- **An intensity on `[0, τ]` depends only on the law on `𝓕_τ`**: if `P' = P` on `𝓕_τ`, every
intensity of `P` on `[0, τ]` is an intensity of `P'`. -/
theorem HasPredictableIntensity.of_trim_eq (H : HasPredictableIntensity P 𝓕 T Z ν lam τ)
    {P' : Measure Ω}
    (h : P'.trim (𝓕.le (ENNReal.ofReal τ)) = P.trim (𝓕.le (ENNReal.ofReal τ))) :
    HasPredictableIntensity P' 𝓕 T Z ν lam τ where
  pos := H.pos
  increasing := H.increasing
  measurableSet_le := H.measurableSet_le
  measurableSet_mark := H.measurableSet_mark
  measurable_intensity := H.measurable_intensity
  lintegral_tsum G hG := by
    have h1 := H.measurable_tsum_horizon hG
    have h2 : Measurable[𝓕 (ENNReal.ofReal τ)] fun ω => ∫⁻ q, G ((ENNReal.ofReal q.1, ω), q.2) *
        lam ((ENNReal.ofReal q.1, ω), q.2) ∂((volume.restrict (Ioc 0 τ)).prod ν) :=
      measurable_lintegral_predictableMark (hG.mul H.measurable_intensity.coe_nnreal_ennreal) τ
    rw [← lintegral_trim (𝓕.le _) h1, h, lintegral_trim (𝓕.le _) h1, H.lintegral_tsum G hG,
      ← lintegral_trim (𝓕.le _) h2, ← h, lintegral_trim (𝓕.le _) h2]

/-- **Uniqueness of the intensity for laws equal on `𝓕_τ`**:
if `P = P'` on `𝓕_τ`, an intensity of `P` and an intensity of `P'` on `[0, τ]` agree
`P ⊗ dt ⊗ ν`-almost everywhere on `(0, τ] × E`. -/
theorem HasPredictableIntensity.ae_eq_of_trim_eq [IsFiniteMeasure P] [SigmaFinite ν]
    {P' : Measure Ω} {lam' : (ℝ≥0∞ × Ω) × E → ℝ≥0} (H : HasPredictableIntensity P 𝓕 T Z ν lam τ)
    (H' : HasPredictableIntensity P' 𝓕 T Z ν lam' τ)
    (h : P'.trim (𝓕.le (ENNReal.ofReal τ)) = P.trim (𝓕.le (ENNReal.ofReal τ))) :
    ∀ᵐ r ∂(P.prod ((volume.restrict (Ioc 0 τ)).prod ν)),
      lam ((ENNReal.ofReal r.2.1, r.1), r.2.2) = lam' ((ENNReal.ofReal r.2.1, r.1), r.2.2) :=
  H.ae_eq (H'.of_trim_eq h.symm)

end Measurability

/-! ### Laws on the canonical space -/

section Canonical

/-- **The two natural filtrations of the canonical space agree for increasing laws**: if the
coordinates of `P` and `P'` increase and start at `0` almost surely, and `P = P'` on `𝓕_t` of the
coordinates `seqTime`, then `P = P'` on `𝓕_t` of the points `cutTime`. -/
theorem trim_mppFiltration_cutTime_eq_of_trim_eq {P P' : Measure (ℕ → ℝ≥0∞ × E)}
    (hP : ∀ᵐ ω ∂P, ω ∈ mppIncreasing seqTime ∧ seqTime 0 ω = 0)
    (hP' : ∀ᵐ ω ∂P', ω ∈ mppIncreasing seqTime ∧ seqTime 0 ω = 0) {t : ℝ≥0∞}
    (h : P.trim ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) =
      P'.trim ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t)) :
    P.trim ((mppFiltration (measurable_cutTime (E := E)) measurable_seqMark).le t) =
      P'.trim ((mppFiltration (measurable_cutTime (E := E)) measurable_seqMark).le t) := by
  have hI : MeasurableSet (Iic t ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
  set Φ : (ℕ → ℝ≥0∞ × E) → (Fin 1 → ℝ≥0∞ × E) × Measure (ℝ≥0∞ × E) := fun ω =>
    (mppHist seqTime seqMark 0 ω, (mppCounting seqTime seqMark ω).restrict (Iic t ×ˢ univ))
  set Ψ : (ℕ → ℝ≥0∞ × E) → (Fin 1 → ℝ≥0∞ × E) × Measure (ℝ≥0∞ × E) := fun ω =>
    (mppHist cutTime seqMark 0 ω, (mppCounting cutTime seqMark ω).restrict (Iic t ×ˢ univ))
  have hΦ : Measurable Φ := (measurable_mppHist measurable_seqTime measurable_seqMark 0).prodMk
    ((Measure.measurable_restrict hI).comp
      (measurable_mppCounting measurable_seqTime measurable_seqMark))
  have hΨ : Measurable Ψ := (measurable_mppHist measurable_cutTime measurable_seqMark 0).prodMk
    ((Measure.measurable_restrict hI).comp
      (measurable_mppCounting measurable_cutTime measurable_seqMark))
  have hΦt : Measurable[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] Φ :=
    Measurable.prodMk ((comap_measurable _).mono le_sup_left le_rfl)
      ((comap_measurable _).mono le_sup_right le_rfl)
  have heq : ∀ ω, ω ∈ mppIncreasing seqTime ∧ seqTime 0 ω = 0 → Ψ ω = Φ ω := by
    rintro ω ⟨h1, h2⟩
    have hc := cutTime_eq h1 h2
    have e : mppHist cutTime seqMark 0 ω = mppHist seqTime seqMark 0 ω := by
      funext i
      simp only [mppHist, hc]
    simp only [Ψ, Φ, e, mppCounting, mppNext, hc]
  have hmap : P.map Φ = P'.map Φ := by
    ext B hB
    have hm := (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t
    rw [Measure.map_apply hΦ hB, Measure.map_apply hΦ hB, ← trim_measurableSet_eq hm (hΦt hB), h,
      trim_measurableSet_eq hm (hΦt hB)]
  have hle : mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t ≤
      MeasurableSpace.comap Ψ inferInstance :=
    sup_le (comap_measurable Ψ).fst.comap_le (comap_measurable Ψ).snd.comap_le
  refine @Measure.ext _ (mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t) _ _
    fun A hA => ?_
  rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA]
  obtain ⟨B, hB, rfl⟩ := hle A hA
  rw [← Measure.map_apply hΨ hB, ← Measure.map_apply hΨ hB, Measure.map_congr (hP.mono heq),
    Measure.map_congr (hP'.mono heq), hmap]

/-- **The hazard factor of an absolutely continuous kernel is finite**: if `κ'(x) ≪ κ(x)`, then
lean-pool's `hazardRnDeriv κ' κ (x, ·) = dL_{κ'(x)} / dL_{κ(x)}` is finite almost everywhere for
the hazard measure `L_{κ(x)}`. -/
theorem ae_hazardRnDeriv_ne_top {H : Type*} [MeasurableSpace H]
    [MeasurableSpace.CountableOrCountablyGenerated H (ℝ≥0∞ × E)] (κ' κ : Kernel H (ℝ≥0∞ × E))
    [IsFiniteKernel κ'] [IsFiniteKernel κ] {x : H} (h : κ' x ≪ κ x) :
    ∀ᵐ q ∂(markedHazard (κ x)), hazardRnDeriv κ' κ (x, q) ≠ ⊤ := by
  refine (show markedHazard (κ x) ≪ κ x from withDensity_absolutelyContinuous _ _).ae_le ?_
  have hρ : Measurable (κ'.rnDeriv κ x) := Kernel.measurable_rnDeriv_right κ' κ x
  have hκ' : κ' x = (κ x).withDensity (κ'.rnDeriv κ x) := by
    rw [← Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv κ' κ)]
    exact (Kernel.withDensity_rnDeriv_eq h).symm
  have h1 : ∀ᵐ q ∂(κ x).withDensity (κ'.rnDeriv κ x), κ' x (Ici q.1 ×ˢ univ) ≠ 0 := by
    rw [← hκ']
    exact ae_markedSurvival_ne_zero _
  rw [ae_withDensity_iff hρ] at h1
  filter_upwards [h1, Kernel.rnDeriv_ne_top κ' κ] with q h1 h2
  simp only [hazardRnDeriv]
  by_cases h0 : κ'.rnDeriv κ x q = 0
  · simp [h0]
  · exact ENNReal.div_ne_top (ENNReal.mul_ne_top h2 (measure_ne_top _ _)) (h1 h0)

variable [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]

/-- **Uniqueness of the hazard factor**, for laws given by their hazards:
if `mppLaw G μ₀ = mppLaw G' μ₀` on `𝓕_τ`, with hazards `y dt ν(dz)` and `y' dt ν(dz)` as in
`hasPredictableIntensity_mppLaw_of_markedHazard_eq`, then `mppPredIntensity y = mppPredIntensity y'`
almost everywhere for `mppLaw G μ₀ ⊗ dt ⊗ ν` on `(0, τ] × E`. -/
theorem ae_mppPredIntensity_eq_of_trim_eq
    {G G' : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (G' n)] {y y' : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}
    (hy : ∀ n, Measurable (y n)) (hy' : ∀ n, Measurable (y' n))
    (hG : ∀ n x, markedHazard (G n x) =
      (poissonHazard ν (x (Fin.last n)).1).withDensity fun q => y n (x, q))
    (hG' : ∀ n x, markedHazard (G' n x) =
      (poissonHazard ν (x (Fin.last n)).1).withDensity fun q => y' n (x, q))
    (hfin : ∀ n x, ∀ᵐ q ∂(poissonHazard ν (x (Fin.last n)).1), y n (x, q) ≠ ⊤)
    (hfin' : ∀ n x, ∀ᵐ q ∂(poissonHazard ν (x (Fin.last n)).1), y' n (x, q) ≠ ⊤)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = 0)
    (hinc : ∀ᵐ ω ∂(mppLaw G μ₀), ω ∈ mppIncreasing seqTime)
    (hinc' : ∀ᵐ ω ∂(mppLaw G' μ₀), ω ∈ mppIncreasing seqTime) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : (mppLaw G μ₀).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le (ENNReal.ofReal τ)) =
      (mppLaw G' μ₀).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le (ENNReal.ofReal τ))) :
    ∀ᵐ r ∂((mppLaw G μ₀).prod ((volume.restrict (Ioc 0 τ)).prod ν)),
      mppPredIntensity y ((ENNReal.ofReal r.2.1, r.1), r.2.2) =
        mppPredIntensity y' ((ENNReal.ofReal r.2.1, r.1), r.2.2) := by
  have H := hasPredictableIntensity_mppLaw_of_markedHazard_eq hy hG hfin hμ₀ hinc hτ
  have H' := hasPredictableIntensity_mppLaw_of_markedHazard_eq hy' hG' hfin' hμ₀ hinc' hτ
  refine H.ae_eq_of_trim_eq H' (trim_mppFiltration_cutTime_eq_of_trim_eq ?_ ?_ h).symm
  · filter_upwards [hinc, ae_seqTime_zero_eq_zero_mppLaw hμ₀] with ω h1 h2 using ⟨h1, h2⟩
  · filter_upwards [hinc', ae_seqTime_zero_eq_zero_mppLaw hμ₀] with ω h1 h2 using ⟨h1, h2⟩

end Canonical

end ProbabilityTheory.MarkedPointProcess
