/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMarkChangeLaw

/-!
# Quasi-invariance of the Poisson process under a predictable change of marks

Let `P = mppLaw (poissonMPPKernel ν z₀) μ₀` be the Poisson process with finite mark intensity
`ν`, and `gₙ` a measurable predictable change of marks with a left inverse `g*ₙ`. If
on each stratum the image of the Poisson hazard `1{Tₙ < t} dt ν(dz)` under the mark map
`γₙ(t, z) = (t, gₙ(Yₙ, t, z))` is `φ†ₙ(Y'ₙ, t, z) 1{Tₙ < t} dt ν(dz)`, for a measurable
predictable factor `φ† ≥ 0` written with the *new* history `Y'ₙ`, then under `P` the changed
process `(Tₙ, Z'ₙ)ₙ` is the Girsanov transform `P^{φ†}` of the Poisson process. For a
deterministic `φ†` with `ε ≤ φ† ≤ C`, its law on `σ(Y'ₙ)` has density
`poissonGirsanovDensity ν φ† n` with respect to `P`, and the inverse density gives the
quasi-invariance identity `E[f(Y'ₙ) / Lₙ(Y'ₙ)] = E[f(Yₙ)]`.

For a factor `ε ≤ φ ≤ C` the density on `σ(Yₙ)` is bounded by `Cⁿ e^{(1 - ε) ν(E) (Tₙ - T₀)}`
and bounded below by `εⁿ e^{-(C - 1) ν(E) (Tₙ - T₀)}`; for `φ ≡ 2` no bound is uniform in `n`:
`Lₙ ≥ 2ⁿ e^{-ν(E)}` with positive probability.

## Main results

* `girsanovAdmissible_poissonNextKernel_of_eq_map`: a factor which is the density of the image
  of the Poisson hazard under a map keeping the time satisfies the hypotheses of Girsanov's
  theorem.
* `map_markChangePath_mppLaw_poissonMPPKernel`: **quasi-invariance, law form**: the changed
  Poisson process has law `mppLaw (girsanovKernel (poissonMPPKernel ν z₀) φ†) μ₀`, the law with
  compensator `φ†(t, z) dt ν(dz)`.
* `map_mppHist_map_markChangePath_mppLaw_poissonMPPKernel`: for a deterministic factor
  `ε ≤ φ† ≤ C`, the law of the new history `Y'ₙ` under `P` is
  `poissonGirsanovDensity ν φ† n · P(Yₙ ∈ ·)`.
* `lintegral_inv_poissonGirsanovDensity_markChangePath`: **quasi-invariance, integral form**:
  `E[f(Y'ₙ) Lₙ(Y'ₙ)⁻¹] = E[f(Yₙ)]` for measurable `f ≥ 0`.
* `poissonGirsanovDensity_le`, `le_poissonGirsanovDensity`: two-sided bounds on the density.
* `measure_le_poissonGirsanovDensity_two_ne_zero`, `not_forall_ae_poissonGirsanovDensity_two_le`:
  for `φ ≡ 2`, `{2ⁿ e^{-ν(E)} ≤ Lₙ}` has positive probability, so no constant bounds `Lₙ`
  almost surely for every `n`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E]

/-! ### Admissibility -/

section Admissible

variable {ν : Measure E}

/-- If the image of `1{s < t} dt ν(dz)` under a map keeping the time coordinate is
`y(t, z) 1{s < t} dt ν(dz)`, both measures give the same mass to every time set `A × E`. -/
theorem withDensity_poissonHazard_prod_univ_of_eq_map [SFinite ν] {s : ℝ≥0∞}
    {y : ℝ≥0∞ × E → ℝ≥0∞} {f : ℝ≥0∞ × E → ℝ≥0∞ × E} (hf : Measurable f)
    (hft : ∀ q, (f q).1 = q.1) (h : (poissonHazard ν s).map f = (poissonHazard ν s).withDensity y)
    {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    (poissonHazard ν s).withDensity y (A ×ˢ univ) = poissonHazard ν s (A ×ˢ univ) := by
  rw [← h, Measure.map_apply hf (hA.prod MeasurableSet.univ)]
  congr 1
  ext q
  simp [hft]

/-- A factor `y` which is the density of the image of the Poisson hazard under a map keeping the
time coordinate satisfies the hypotheses of Girsanov's theorem; no bound on `y` is needed. -/
theorem girsanovAdmissible_poissonNextKernel_of_eq_map [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) {s : ℝ≥0∞} {y : ℝ≥0∞ × E → ℝ≥0∞}
    {f : ℝ≥0∞ × E → ℝ≥0∞ × E} (hf : Measurable f) (hft : ∀ q, (f q).1 = q.1)
    (h : (poissonHazard ν s).map f = (poissonHazard ν s).withDensity y) :
    GirsanovAdmissible (poissonNextKernel ν z₀ s) y z₀ := by
  have hA := fun {A : Set ℝ≥0∞} (hA : MeasurableSet A) =>
    withDensity_poissonHazard_prod_univ_of_eq_map hf hft h hA
  refine ⟨fun t => ?_, fun t ht _ => ⟨t + 1, ENNReal.lt_add_right ht.ne one_ne_zero, ?_⟩,
    fun h0 => ?_, ae_poissonNextKernel_mark z₀ s⟩
  · rw [markedHazard_poissonNextKernel]
    exact poissonHazard_singleton_prod s t
  · rw [markedHazard_poissonNextKernel, hA measurableSet_Iio]
    exact poissonHazard_Iio_prod_lt_top s (ENNReal.add_lt_top.2 ⟨ht, ENNReal.one_lt_top⟩)
  · rw [← Ici_top, poissonNextKernel_Ici_prod, ENNReal.coe_eq_zero,
      ENNReal.expNeg_eq_zero_iff] at h0
    rw [markedHazard_poissonNextKernel, hA measurableSet_Iio, poissonHazard_Iio_prod, h0]

end Admissible

/-! ### Quasi-invariance: law of the changed Poisson process -/

section QuasiInvariance

variable {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

variable {ν : Measure E} {μ₀ : Measure (ℝ≥0∞ × E)}

variable (ν) in
/-- **Quasi-invariance of the Poisson process, law form** (Jacod 1975). Let `P` be the Poisson
process with finite mark intensity `ν`, and `gₙ` a measurable predictable change of marks with a
left inverse `g*ₙ`, keeping the mark `z₀` at `t = ∞`. Let `φ†ₙ ≥ 0` be a measurable
factor of the *new* history such that, for every new history `y'` with old history
`y = markChangeHistInv g* n y'`, the image of `1{Tₙ < t} dt ν(dz)` under the mark map
`(t, z) ↦ (t, gₙ(y, t, z))` is `φ†ₙ(y', t, z) 1{Tₙ < t} dt ν(dz)`. Then under `P` the changed
process `(Tₙ, Z'ₙ)ₙ` has the law `P^{φ†}` with compensator `φ†(t, z) dt ν(dz)` (Jacod's
Girsanov kernels of the Poisson kernels). -/
theorem map_markChangePath_mppLaw_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E)
    {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hφ : ∀ n, Measurable (φ n))
    (hg : ∀ n, Measurable (g n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgφ : ∀ n y', (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity fun q => φ n (y', q))
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) [IsProbabilityMeasure μ₀] :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hφ n)
      fun y' => girsanovAdmissible_poissonNextKernel_of_eq_map z₀
        (measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)) (fun _ => rfl) (hgφ n y')
    (mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g) =
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (φ n)) μ₀ := by
  have hfm : ∀ n y, Measurable fun q : ℝ≥0∞ × E => (q.1, g n (y, q)) := fun n y =>
    measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)
  have hadm : ∀ n y', GirsanovAdmissible (poissonMPPKernel ν z₀ n y') (fun q => φ n (y', q)) z₀ :=
    fun n y' => girsanovAdmissible_poissonNextKernel_of_eq_map z₀ (hfm n _) (fun _ => rfl)
      (hgφ n y')
  have _ : ∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (φ n)) := fun n =>
    isMarkovKernel_girsanovKernel _ (hφ n) (hadm n)
  refine map_markChangePath_mppLaw hg fun n y => ?_
  set y' := markChangeHist g n y with hy'
  have hinv : markChangeHistInv ginv n y' = y := markChangeHistInv_markChangeHist hleft n y
  have hs : (y' (Fin.last n)).1 = (y (Fin.last n)).1 := markChangeHist_last_fst n y
  have h := hgφ n y'
  rw [hinv, hs] at h
  set K := girsanovKernel (poissonMPPKernel ν z₀ n) (φ n) y' with hK
  have hfin : ∀ t < ⊤, (markedHazard (poissonMPPKernel ν z₀ n y')).withDensity
      (fun q => φ n (y', q)) (Iio t ×ˢ univ) < ⊤ := fun t ht => by
    rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel,
      withDensity_poissonHazard_prod_univ_of_eq_map (hfm n _) (fun _ => rfl) (hgφ n y')
        measurableSet_Iio]
    exact poissonHazard_Iio_prod_lt_top _ ht
  have hL : markedHazard K = markedHazard ((poissonMPPKernel ν z₀ n y).map
      fun q => (q.1, g n (y, q))) := by
    rw [markedHazard_map (hfm n y) (fun _ => rfl), hK,
      markedHazard_girsanovKernel_apply _ (hφ n) (hadm n y') hfin, poissonMPPKernel_apply,
      poissonMPPKernel_apply, markedHazard_poissonNextKernel, markedHazard_poissonNextKernel, hs, h]
  have hmeas : MeasurableSet {q : ℝ≥0∞ × E | q.1 = ⊤ → q.2 = z₀} :=
    (measurableSet_eq_fun measurable_fst measurable_const).imp
      (measurable_snd (measurableSet_singleton z₀))
  have hKz : ∀ᵐ q ∂K, q.1 = ⊤ → q.2 = z₀ :=
    (girsanovKernel_apply_absolutelyContinuous _ (hφ n) y').ae_le (hadm n y').mark_top
  refine eq_of_restrict_eq_of_ae_top z₀ (by simp) (restrict_eq_of_markedHazard_eq (by simp) hL)
    hKz ?_
  rw [ae_map_iff (hfm n y).aemeasurable hmeas]
  filter_upwards [ae_poissonNextKernel_mark (ν := ν) z₀ (y (Fin.last n)).1] with q hq hq1
  have hq' : q = (⊤, z₀) := Prod.ext hq1 (hq hq1)
  rw [hq']
  exact hgtop n y

variable (ν) in
/-- **Quasi-invariance of the Poisson process on `σ(Y'ₙ)`** (Jacod 1975). Under the hypotheses of
`map_markChangePath_mppLaw_poissonMPPKernel`, with a deterministic factor `φ†` with
`ε ≤ φ† ≤ C`, `0 < ε`, `C < ∞`, `ν(E) > 0` and a first point at a finite time, the law of the
new history `Y'ₙ` under the Poisson process `P` has density `poissonGirsanovDensity ν φ† n`,
`∏_{k = 1}^{n} φ†(Tₖ, Zₖ) · exp(-∫_{(T₀, Tₙ] × E} (φ† - 1) ds ν(dz))`, with respect to the law
of `Yₙ` under `P`. -/
theorem map_mppHist_map_markChangePath_mppLaw_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E) {φ : ℝ≥0∞ × E → ℝ≥0∞}
    (hφ : Measurable φ) {ε C : ℝ≥0∞} (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q)
    (hφC : ∀ q, φ q ≤ C) (hg : ∀ n, Measurable (g n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgφ : ∀ n y', (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity φ)
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) [IsProbabilityMeasure μ₀]
    (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (n : ℕ) :
    ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).map
        (mppHist seqTime seqMark n) =
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (mppHist seqTime seqMark n)).withDensity
        (poissonGirsanovDensity ν φ n) := by
  rw [map_markChangePath_mppLaw_poissonMPPKernel ν z₀ (φ := fun _ p => φ p.2)
    (fun _ => hφ.comp measurable_snd) hg hleft hgφ hgtop]
  exact map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel hν z₀ hφ hε hC hφε hφC hμ₀ n

/-- The density `poissonGirsanovDensity` is measurable. -/
theorem measurable_poissonGirsanovDensity [SFinite ν] {φ : ℝ≥0∞ × E → ℝ≥0∞} (hφ : Measurable φ)
    (n : ℕ) : Measurable (poissonGirsanovDensity ν φ n) := by
  have hS : MeasurableSet {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) |
      x.2 ∈ Ioc (x.1 0).1 (x.1 (Fin.last n)).1 ×ˢ (univ : Set E)} := by
    simp only [mem_prod, mem_Ioc, mem_univ, and_true]
    have h0 : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => (x.1 0).1 :=
      ((measurable_pi_apply 0).comp measurable_fst).fst
    have hl : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => (x.1 (Fin.last n)).1 :=
      ((measurable_pi_apply (Fin.last n)).comp measurable_fst).fst
    exact (measurableSet_lt h0 measurable_snd.fst).inter (measurableSet_le measurable_snd.fst hl)
  have hf : StronglyMeasurable (Function.uncurry fun (w : Fin (n + 1) → ℝ≥0∞ × E)
      (p : ℝ≥0∞ × E) => (Ioc (w 0).1 (w (Fin.last n)).1 ×ˢ (univ : Set E)).indicator
        (fun p => (φ p).toReal - 1) p) := by
    have : (Function.uncurry fun (w : Fin (n + 1) → ℝ≥0∞ × E) (p : ℝ≥0∞ × E) =>
        (Ioc (w 0).1 (w (Fin.last n)).1 ×ˢ (univ : Set E)).indicator
          (fun p => (φ p).toReal - 1) p) =
        {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) |
          x.2 ∈ Ioc (x.1 0).1 (x.1 (Fin.last n)).1 ×ˢ (univ : Set E)}.indicator
          (fun x => (φ x.2).toReal - 1) := by
      funext x
      simp only [Function.uncurry, indicator_apply, mem_ofPred_eq]
    rw [this]
    exact ((hφ.comp measurable_snd).ennreal_toReal.sub
      measurable_const).stronglyMeasurable.indicator hS
  have hint : Measurable fun w : Fin (n + 1) → ℝ≥0∞ × E =>
      ∫ p in Ioc (w 0).1 (w (Fin.last n)).1 ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) := by
    have h := hf.integral_prod_right' (ν := ennvolume.prod ν)
    simp_rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    exact h.measurable
  unfold poissonGirsanovDensity
  exact (Finset.measurable_prod _ fun k _ => hφ.comp (measurable_pi_apply _)).mul
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hint.neg))

/-- For a factor `ε ≤ φ ≤ C` with `0 < ε` and `C < ∞`, the density `poissonGirsanovDensity` is
positive and finite everywhere. -/
theorem poissonGirsanovDensity_ne_zero {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hφε : ∀ q, ε ≤ φ q) (n : ℕ) (w : Fin (n + 1) → ℝ≥0∞ × E) :
    poissonGirsanovDensity ν φ n w ≠ 0 := by
  unfold poissonGirsanovDensity
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => ?_) ?_
  · exact (lt_of_lt_of_le (pos_iff_ne_zero.2 hε) (hφε _)).ne'
  · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- For a factor `φ ≤ C < ∞`, the density `poissonGirsanovDensity` is finite everywhere. -/
theorem poissonGirsanovDensity_ne_top {φ : ℝ≥0∞ × E → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hφC : ∀ q, φ q ≤ C) (n : ℕ) (w : Fin (n + 1) → ℝ≥0∞ × E) :
    poissonGirsanovDensity ν φ n w ≠ ⊤ := by
  unfold poissonGirsanovDensity
  exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun k _ => ne_top_of_le_ne_top hC (hφC _))
    ENNReal.ofReal_ne_top

variable (ν) in
/-- **Quasi-invariance of the Poisson process, integral form** (at the times `Tₙ`): under
the hypotheses of `map_mppHist_map_markChangePath_mppLaw_poissonMPPKernel`, with
`Lₙ = poissonGirsanovDensity ν φ† n` and `Λ†ₙ = Lₙ⁻¹`, `E[f(Y'ₙ) Λ†ₙ(Y'ₙ)] = E[f(Yₙ)]` for every
measurable `f ≥ 0`. -/
theorem lintegral_inv_poissonGirsanovDensity_markChangePath [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E) {φ : ℝ≥0∞ × E → ℝ≥0∞}
    (hφ : Measurable φ) {ε C : ℝ≥0∞} (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q)
    (hφC : ∀ q, φ q ≤ C) (hg : ∀ n, Measurable (g n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgφ : ∀ n y', (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity φ)
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) [IsProbabilityMeasure μ₀]
    (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (n : ℕ) {f : (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f (mppHist seqTime seqMark n (markChangePath g ω)) *
        (poissonGirsanovDensity ν φ n (mppHist seqTime seqMark n (markChangePath g ω)))⁻¹
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ∫⁻ ω, f (mppHist seqTime seqMark n ω) ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
  have hΦ := measurable_markChangePath hg
  have hL := measurable_poissonGirsanovDensity (ν := ν) hφ n
  have hfL : Measurable fun w => f w * (poissonGirsanovDensity ν φ n w)⁻¹ := hf.mul hL.inv
  have h1 := lintegral_map hfL (hY.comp hΦ) (μ := mppLaw (poissonMPPKernel ν z₀) μ₀)
  simp only [Function.comp_apply] at h1
  rw [← h1, ← Measure.map_map hY hΦ,
    map_mppHist_map_markChangePath_mppLaw_poissonMPPKernel ν hν z₀ hφ hε hC hφε hφC hg hleft hgφ
      hgtop hμ₀ n, lintegral_withDensity_eq_lintegral_mul _ hL hfL, ← lintegral_map hf hY]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm (f _), ← mul_assoc, ENNReal.mul_inv_cancel
    (poissonGirsanovDensity_ne_zero hε hφε n _) (poissonGirsanovDensity_ne_top hC hφC n _),
    one_mul]

end QuasiInvariance

/-! ### Bounds on the density -/

section Bounds

variable {ν : Measure E} {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}

/-- `(dt ⊗ ν)((a, b] × E) = (b - a) ν(E)`. -/
theorem ennvolume_prod_Ioc_prod_univ [SFinite ν] (a b : ℝ≥0∞) :
    (ennvolume.prod ν) (Ioc a b ×ˢ univ) = (b - a) * ν univ := by
  rw [Measure.prod_prod, ← measure_congr (Ioo_ae_eq_Ioc (μ := ennvolume)), ennvolume_Ioo]

/-- For `ε ≤ φ ≤ C`, the exponent of the density is bounded:
`ε (b - a) ν(E) ≤ ∫_{(a, b] × E} φ ds ν(dz) ≤ C (b - a) ν(E)`, written for `φ - 1`. -/
theorem setIntegral_toReal_sub_one_mem_Icc [IsFiniteMeasure ν] (hφ : Measurable φ) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b < ⊤) :
    (ε.toReal - 1) * ((b - a) * ν univ).toReal ≤
        ∫ p in Ioc a b ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) ∧
      ∫ p in Ioc a b ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) ≤
        (C.toReal - 1) * ((b - a) * ν univ).toReal := by
  have hS : MeasurableSet (Ioc a b ×ˢ (univ : Set E)) := measurableSet_Ioc.prod MeasurableSet.univ
  have hI := integrableOn_toReal_sub_one (ν := ν) hφ hC hφC a hb
  have hfin : (ennvolume.prod ν) (Ioc a b ×ˢ univ) ≠ ⊤ := by
    rw [ennvolume_prod_Ioc_prod_univ]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top hb.ne tsub_le_self) (measure_ne_top _ _)
  have hconst : ∀ r : ℝ, ∫ _ in Ioc a b ×ˢ univ, r ∂(ennvolume.prod ν) =
      r * ((b - a) * ν univ).toReal := fun r => by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, ennvolume_prod_Ioc_prod_univ, mul_comm]
  have hφC' : ∀ p, (φ p).toReal ≤ C.toReal := fun p => ENNReal.toReal_mono hC (hφC p)
  have hεφ : ∀ p, ε.toReal ≤ (φ p).toReal := fun p =>
    ENNReal.toReal_mono (ne_top_of_le_ne_top hC (hφC p)) (hφε p)
  constructor
  · rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const hfin) hI hS fun p _ => by linarith [hεφ p]
  · rw [← hconst]
    exact setIntegral_mono_on hI (integrableOn_const hfin) hS fun p _ => by linarith [hφC' p]

/-- **Upper bound on the density** (at the times `Tₙ`): for
`ε ≤ φ ≤ C`, `Lₙ ≤ Cⁿ e^{(1 - ε) ν(E) (Tₙ - T₀)}` on histories with `Tₙ < ∞`. For
`c ≤ φ ≤ 1/c` this is `Lₙ ≤ c⁻ⁿ e^{(1 - c) ν(E) (Tₙ - T₀)}`, which depends on `n` and `Tₙ`. -/
theorem poissonGirsanovDensity_le [IsFiniteMeasure ν] (hφ : Measurable φ) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) (n : ℕ) (w : Fin (n + 1) → ℝ≥0∞ × E)
    (hw : (w (Fin.last n)).1 < ⊤) :
    poissonGirsanovDensity ν φ n w ≤ C ^ n * ENNReal.ofReal
      (Real.exp ((1 - ε.toReal) * (((w (Fin.last n)).1 - (w 0).1) * ν univ).toReal)) := by
  unfold poissonGirsanovDensity
  refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  · calc ∏ k : Fin n, φ (w k.succ) ≤ ∏ _k : Fin n, C := Finset.prod_le_prod fun k _ => hφC _
      _ = C ^ n := by simp
  · have h := (setIntegral_toReal_sub_one_mem_Icc hφ hC hφε hφC (ν := ν) (w 0).1 hw).1
    linarith

/-- **Lower bound on the density**: for `ε ≤ φ ≤ C`, `εⁿ e^{-(C - 1) ν(E) (Tₙ - T₀)} ≤ Lₙ` on
histories with `Tₙ < ∞`. -/
theorem le_poissonGirsanovDensity [IsFiniteMeasure ν] (hφ : Measurable φ) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) (n : ℕ) (w : Fin (n + 1) → ℝ≥0∞ × E)
    (hw : (w (Fin.last n)).1 < ⊤) :
    ε ^ n * ENNReal.ofReal
      (Real.exp (-((C.toReal - 1) * (((w (Fin.last n)).1 - (w 0).1) * ν univ).toReal))) ≤
      poissonGirsanovDensity ν φ n w := by
  unfold poissonGirsanovDensity
  refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  · calc ε ^ n = ∏ _k : Fin n, ε := by simp
      _ ≤ ∏ k : Fin n, φ (w k.succ) := Finset.prod_le_prod fun k _ => hφε _
  · have h := (setIntegral_toReal_sub_one_mem_Icc hφ hC hφε hφC (ν := ν) (w 0).1 hw).2
    linarith

end Bounds

/-! ### No bound uniform in `n` -/

section NoUniformBound

variable {ν : Measure E} {μ₀ : Measure (ℝ≥0∞ × E)}

/-- Under the Poisson process with `ν(E) > 0` and a first point at a finite time, for every
`n` and every `0 < δ < ∞`, the event `{Tₙ < ∞, Tₙ < T₀ + δ}` has positive probability. -/
theorem mppLaw_poissonMPPKernel_seqTime_lt_add_ne_zero [IsFiniteMeasure ν] (hν : ν univ ≠ 0)
    (z₀ : E) [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (n : ℕ) :
    ∀ δ : ℝ≥0∞, δ ≠ 0 → δ ≠ ⊤ → mppLaw (poissonMPPKernel ν z₀) μ₀
      {ω | seqTime n ω < ⊤ ∧ seqTime n ω < seqTime 0 ω + δ} ≠ 0 := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  have hT := measurable_seqTime (E := E)
  induction n with
  | zero =>
    intro δ hδ _
    have h0 : ∀ᵐ ω ∂P, seqTime 0 ω < ⊤ := by
      refine ae_of_ae_map (f := fun ω : ℕ → ℝ≥0∞ × E => ω 0)
        (p := fun q : ℝ≥0∞ × E => q.1 < ⊤) (measurable_pi_apply 0).aemeasurable ?_
      rw [hP, map_apply_zero_mppLaw]
      exact hμ₀
    have hae : ∀ᵐ ω ∂P, seqTime 0 ω < ⊤ ∧ seqTime 0 ω < seqTime 0 ω + δ := by
      filter_upwards [h0] with ω h
      exact ⟨h, ENNReal.lt_add_right h.ne hδ⟩
    have hm : MeasurableSet {ω | seqTime 0 ω < ⊤ ∧ seqTime 0 ω < seqTime 0 ω + δ} :=
      (measurableSet_lt (hT 0) measurable_const).inter
        (measurableSet_lt (hT 0) ((hT 0).add measurable_const))
    rw [(ae_iff_measure_eq hm.nullMeasurableSet).1 hae, measure_univ]
    exact one_ne_zero
  | succ n ih =>
    intro δ hδ hδt
    set δ' := δ / 2 with hδ'
    have hδ'0 : δ' ≠ 0 := (ENNReal.half_pos hδ).ne'
    have hδ't : δ' ≠ ⊤ := ENNReal.div_ne_top hδt two_ne_zero
    have hY := measurable_mppHist hT (measurable_seqMark (E := E)) n
    have hW := measurable_mppNext hT (measurable_seqMark (E := E)) n
    have h0 : Measurable fun y : Fin (n + 1) → ℝ≥0∞ × E => (y 0).1 := (measurable_pi_apply 0).fst
    have hl : Measurable fun y : Fin (n + 1) → ℝ≥0∞ × E => (y (Fin.last n)).1 :=
      (measurable_pi_apply (Fin.last n)).fst
    set A : Set (Fin (n + 1) → ℝ≥0∞ × E) :=
      {y | (y (Fin.last n)).1 < ⊤ ∧ (y (Fin.last n)).1 < (y 0).1 + δ'} with hA
    have hAm : MeasurableSet A :=
      (measurableSet_lt hl measurable_const).inter (measurableSet_lt hl (h0.add measurable_const))
    set B : Set ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) :=
      {x | x.1 ∈ A ∧ x.2.1 < (x.1 (Fin.last n)).1 + δ'} with hB
    have hBm : MeasurableSet B :=
      (measurable_fst hAm).inter (measurableSet_lt measurable_snd.fst
        ((hl.comp measurable_fst).add measurable_const))
    set c : ℝ≥0∞ := 1 - ENNReal.expNeg (δ' * ν univ) with hc
    have hc0 : c ≠ 0 :=
      (tsub_pos_of_lt (ENNReal.expNeg_lt_one (mul_ne_zero hδ'0 hν))).ne'
    have hpt : ∀ y, A.indicator (fun _ => c) y ≤ poissonMPPKernel ν z₀ n y (Prod.mk y ⁻¹' B) := by
      intro y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        set s := (y (Fin.last n)).1 with hs
        have hsub : Iio (s + δ') ×ˢ (univ : Set E) ⊆ Prod.mk y ⁻¹' B := fun q hq =>
          ⟨hy, hq.1⟩
        refine le_trans (le_of_eq ?_) (measure_mono hsub)
        have hcompl : Iio (s + δ') ×ˢ (univ : Set E) = (Ici (s + δ') ×ˢ univ)ᶜ := by
          ext q
          simp
        rw [hcompl, prob_compl_eq_one_sub (measurableSet_Ici.prod MeasurableSet.univ),
          poissonMPPKernel_apply, poissonNextKernel_Ici_prod,
          ENNReal.add_sub_cancel_left hy.1.ne]
      · rw [indicator_of_notMem hy]
        exact bot_le
    have hsub : (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) ⁻¹' B ⊆
        {ω | seqTime (n + 1) ω < ⊤ ∧ seqTime (n + 1) ω < seqTime 0 ω + δ} := by
      rintro ω ⟨⟨h1, h2⟩, h3⟩
      change seqTime n ω < ⊤ at h1
      change seqTime n ω < seqTime 0 ω + δ' at h2
      change seqTime (n + 1) ω < seqTime n ω + δ' at h3
      have h4 : seqTime (n + 1) ω < seqTime 0 ω + δ := by
        calc seqTime (n + 1) ω < seqTime n ω + δ' := h3
          _ ≤ seqTime 0 ω + δ' + δ' := add_le_add_left h2.le _
          _ = seqTime 0 ω + δ := by rw [add_assoc, hδ', ENNReal.add_halves]
      exact ⟨h3.trans (ENNReal.add_lt_top.2 ⟨h1, lt_top_iff_ne_top.2 hδ't⟩), h4⟩
    have hYA : mppHist seqTime seqMark n ⁻¹' A =
        {ω | seqTime n ω < ⊤ ∧ seqTime n ω < seqTime 0 ω + δ'} := rfl
    intro hzero
    refine mul_ne_zero hc0 (ih δ' hδ'0 hδ't) ?_
    refine le_antisymm (le_trans ?_ ((measure_mono hsub).trans hzero.le)) bot_le
    rw [← Measure.map_apply (hY.prodMk hW) hBm, map_mppHist_mppNext_mppLaw,
      Measure.compProd_apply hBm, ← hYA, ← Measure.map_apply hY hAm,
      ← lintegral_indicator_const hAm]
    exact lintegral_mono hpt

/-- **No uniform bound on the density for a factor bounded above and below** (at the times
`Tₙ`). For the factor
`φ ≡ 2` (so `c ≤ φ ≤ 1/c` with `c = 1/2`), `ν(E) > 0` and a first point at a finite time, the
density `Lₙ` on `σ(Yₙ)` is at least `2ⁿ e^{-ν(E)}` with positive probability. -/
theorem measure_le_poissonGirsanovDensity_two_ne_zero [IsFiniteMeasure ν] (hν : ν univ ≠ 0)
    (z₀ : E) [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (n : ℕ) :
    ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (mppHist seqTime seqMark n))
      {w | 2 ^ n * ENNReal.ofReal (Real.exp (-(ν univ).toReal)) ≤
        poissonGirsanovDensity ν (fun _ => 2) n w} ≠ 0 := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
  have hL := measurable_poissonGirsanovDensity (ν := ν) (φ := fun _ => (2 : ℝ≥0∞))
    measurable_const n
  rw [Measure.map_apply hY (measurableSet_le measurable_const hL)]
  refine fun h0 => mppLaw_poissonMPPKernel_seqTime_lt_add_ne_zero hν z₀ hμ₀ n 1 one_ne_zero
    ENNReal.one_ne_top (measure_mono_null (fun ω hω => ?_) h0)
  obtain ⟨h1, h2⟩ := hω
  have hle := le_poissonGirsanovDensity (ν := ν) (φ := fun _ => (2 : ℝ≥0∞)) (ε := 2) (C := 2)
    measurable_const ENNReal.ofNat_ne_top (fun _ => le_rfl) (fun _ => le_rfl) n
    (mppHist seqTime seqMark n ω) h1
  refine le_trans ?_ hle
  gcongr
  have h21 : (2 : ℝ≥0∞).toReal - 1 = 1 := by norm_num
  rw [h21, one_mul]
  refine ENNReal.toReal_mono (measure_ne_top ν univ) ?_
  calc (seqTime n ω - seqTime 0 ω) * ν univ ≤ 1 * ν univ := by
        gcongr
        exact tsub_le_iff_left.2 h2.le
    _ = ν univ := one_mul _

/-- **No bound uniform in `n`** (at the times `Tₙ`): for
`φ ≡ 2`, `ν(E) > 0` and a first point at a finite time, no constant `C < ∞` bounds the
density `Lₙ` on `σ(Yₙ)` almost surely for every `n`. -/
theorem not_forall_ae_poissonGirsanovDensity_two_le [IsFiniteMeasure ν] (hν : ν univ ≠ 0)
    (z₀ : E) [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ n, ¬ ∀ᵐ w ∂((mppLaw (poissonMPPKernel ν z₀) μ₀).map (mppHist seqTime seqMark n)),
      poissonGirsanovDensity ν (fun _ => 2) n w ≤ C := by
  set e := ENNReal.ofReal (Real.exp (-(ν univ).toReal)) with he
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hC he0)
  have hCn : C < 2 ^ n * e := by
    have h2n : (n : ℝ≥0∞) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact (ENNReal.div_lt_iff (Or.inl he0) (Or.inl ENNReal.ofReal_ne_top)).1 (hn.trans_le h2n)
  refine ⟨n, fun hae => measure_le_poissonGirsanovDensity_two_ne_zero hν z₀ hμ₀ n ?_⟩
  rw [ae_iff] at hae
  refine measure_mono_null (fun w hw => ?_) hae
  exact not_le.2 (hCn.trans_le hw)

end NoUniformBound

end ProbabilityTheory.MarkedPointProcess
