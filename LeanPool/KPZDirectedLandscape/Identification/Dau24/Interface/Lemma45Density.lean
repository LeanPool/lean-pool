/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.Lemma45

/-! # [DZ, Lemma 4.5] for dominated laws of `Y` (Lemma 4.5′)

Dauvergne–Zhang, arXiv:2412.13032, Lemma 4.5 is used in the proof of Lemma 4.4 (dz 1376–1387)
for a process `Y` whose law is only *dominated* by (a mixture of) drifted Brownian laws, not equal
to one. The literal hand-off "replace `M₂` by a Brownian motion conditioned on an event" is not
available (see `ledger/DAU24-PLAN.md` §1.5). This file gives the law-level corollary that the
consumer needs (Lemma 4.5′), proved from the landed multiplicative form `dz_lemma_4_5`.

* `dz_lemma_4_5_mixture`: if `X ~ brownianLaw v aX`, `Y ~ ν` independent, and
  `ν S ≤ K ∫ brownianLaw v σ (S) ρ(dσ)` for every Borel `S` (the U7m mixture form, ruling R-U7),
  then `P[X < Y + ε on [0, 1]] ≤ ε^δ + K (ε^100 + ρ{|σ| > D})`.
* `dz_lemma_4_5_mixture_window`: the same, assuming the domination only for the restriction of
  `Y` to `[0, 1]`, which is all that U7m controls.
* `dz_lemma_4_5_density`: the bounded-density special case `ν ≤ K • brownianLaw v aY`, with
  bound `ε^δ + K ε^100`.

Proof. Let `g(y) = P[X < y + ε on [0, 1]]` and `Bad = {g ≥ ε^δ}`. For every drift `|σ| ≤ D`,
`brownianLaw v σ (Bad) ≤ ε^100`: otherwise `dz_lemma_4_5` with `E = {Y ∈ Bad}` gives
`∫_Bad g < ε^δ P[Bad] ≤ ∫_Bad g`. Hence `ν(Bad) ≤ K (ε^100 + ρ{|σ| > D})`, and
`P[X < Y + ε] = ∫ g dν ≤ ε^δ + ν(Bad)`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZIdentification.Dau24.Interface

open KPZDirectedLandscape.Brownian KPZIdentification.DZ.Brownian

/-- The non-crossing event `{(x, y) | x < y + ε on [0, 1]}` is open, hence Borel. -/
theorem measurableSet_lemma45_noncross (ε : ℝ) :
    MeasurableSet {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ x ∈ Icc (0 : ℝ) 1, p.1 x < p.2 x + ε} := by
  have hU : IsOpen {f : C(ℝ, ℝ) | MapsTo f (Icc (0 : ℝ) 1) (Iio ε)} :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio
  have hc : Continuous fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => p.1 - p.2 :=
    continuous_fst.sub continuous_snd
  have h := (hU.preimage hc).measurableSet
  convert h using 1
  ext p
  simp only [mem_preimage, MapsTo, mem_Iio]
  exact forall₂_congr fun x _ => sub_lt_iff_lt_add'.symm

/-- The section probability `g(y) = P[X < y + ε on [0, 1]]` for `X ~ μ`. -/
private noncomputable def lemma45Section (μ : Measure C(ℝ, ℝ)) (ε : ℝ) (y : C(ℝ, ℝ)) : ℝ≥0∞ :=
  μ ((fun x => (x, y)) ⁻¹'
    {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ x ∈ Icc (0 : ℝ) 1, p.1 x < p.2 x + ε})

private theorem measurable_lemma45Section (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    (ε : ℝ) : Measurable (lemma45Section μ ε) :=
  measurable_measure_prodMk_right (measurableSet_lemma45_noncross ε)

/-- The bad set of `y` with large non-crossing probability is small under every Brownian law
with drift in `[-D, D]`; this is `dz_lemma_4_5` applied to `E = {Y ∈ Bad}`. -/
private theorem lemma45_bad_small {v : ℝ≥0} {δ : ℝ}
    (hδ : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Ω → C(ℝ, ℝ)) (aX aY D ε : ℝ) (E : Set Ω),
      1 < D → 0 < ε → ε < 1 → D < ε ^ (-(1 / 4 : ℝ)) → |aX| ≤ D → |aY| ≤ D →
      HasLaw X (brownianLaw v aX : Measure C(ℝ, ℝ)) P →
      HasLaw Y (brownianLaw v aY : Measure C(ℝ, ℝ)) P →
      IndepFun X Y P →
      MeasurableSet[MeasurableSpace.comap Y inferInstance] E →
      ε ^ 100 < P.real E →
      P.real ({ω | ∀ x ∈ Icc (0 : ℝ) 1, X ω x < Y ω x + ε} ∩ E) < ε ^ δ * P.real E)
    {aX aY D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (hε1 : ε < 1) (hDε : D < ε ^ (-(1 / 4 : ℝ)))
    (haX : |aX| ≤ D) (haY : |aY| ≤ D) :
    (brownianLaw v aY : Measure C(ℝ, ℝ))
        {y | ENNReal.ofReal (ε ^ δ) ≤ lemma45Section (brownianLaw v aX) ε y} ≤
      ENNReal.ofReal (ε ^ 100) := by
  set μX : Measure C(ℝ, ℝ) := (brownianLaw v aX : Measure C(ℝ, ℝ))
  set μY : Measure C(ℝ, ℝ) := (brownianLaw v aY : Measure C(ℝ, ℝ))
  set A := {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ x ∈ Icc (0 : ℝ) 1, p.1 x < p.2 x + ε}
  set Bad := {y | ENNReal.ofReal (ε ^ δ) ≤ lemma45Section μX ε y}
  have hA : MeasurableSet A := measurableSet_lemma45_noncross ε
  have hBad : MeasurableSet Bad :=
    measurableSet_le measurable_const (measurable_lemma45Section μX ε)
  by_contra hcon
  have hlt : ENNReal.ofReal (ε ^ 100) < μY Bad := lt_of_not_ge hcon
  have hX : HasLaw (Prod.fst : C(ℝ, ℝ) × C(ℝ, ℝ) → C(ℝ, ℝ)) μX (μX.prod μY) :=
    (measurePreserving_fst).hasLaw
  have hY : HasLaw (Prod.snd : C(ℝ, ℝ) × C(ℝ, ℝ) → C(ℝ, ℝ)) μY (μX.prod μY) :=
    (measurePreserving_snd).hasLaw
  have hind : IndepFun (Prod.fst : C(ℝ, ℝ) × C(ℝ, ℝ) → C(ℝ, ℝ)) Prod.snd (μX.prod μY) :=
    indepFun_prod measurable_id measurable_id
  have hE : MeasurableSet[MeasurableSpace.comap Prod.snd inferInstance]
      (Prod.snd ⁻¹' Bad : Set (C(ℝ, ℝ) × C(ℝ, ℝ))) := ⟨Bad, hBad, rfl⟩
  have hPE : (μX.prod μY) (Prod.snd ⁻¹' Bad) = μY Bad := by
    rw [← Measure.map_apply measurable_snd hBad, Measure.map_snd_prod, measure_univ, one_smul]
  have hbig : ε ^ 100 < (μX.prod μY).real (Prod.snd ⁻¹' Bad) := by
    rw [measureReal_def, hPE]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).1 hlt
  have hkey := hδ (μX.prod μY) Prod.fst Prod.snd aX aY D ε _ hD hε hε1 hDε haX haY hX hY hind
    hE hbig
  -- The lower bound `ε^δ μY(Bad) ≤ P[A ∩ {Y ∈ Bad}]` from the definition of `Bad`.
  have hlow : ENNReal.ofReal (ε ^ δ) * μY Bad ≤ (μX.prod μY) (A ∩ Prod.snd ⁻¹' Bad) := by
    rw [Measure.prod_apply_symm (hA.inter (measurable_snd hBad)),
      ← lintegral_indicator_const hBad]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Bad
    · rw [indicator_of_mem hy]
      have hsec : (fun x => (x, y)) ⁻¹' (A ∩ Prod.snd ⁻¹' Bad) =
          (fun x => (x, y)) ⁻¹' A := by
        ext x
        simp [hy]
      rw [hsec]
      exact hy
    · rw [indicator_of_notMem hy]
      exact bot_le
  have hlowR : ε ^ δ * (μX.prod μY).real (Prod.snd ⁻¹' Bad) ≤
      (μX.prod μY).real (A ∩ Prod.snd ⁻¹' Bad) := by
    rw [measureReal_def, measureReal_def, hPE]
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  exact absurd hkey (not_lt.2 hlowR)

/-- Constant extension of a path on `[0, 1]` to the line. -/
private noncomputable def unitExtend (X : C(Icc (0 : ℝ) 1, ℝ)) : C(ℝ, ℝ) :=
  X.comp ⟨projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩

private theorem measurable_unitExtend : Measurable unitExtend :=
  (ContinuousMap.continuous_precomp _).measurable

/-- The section probability depends only on the restriction of `y` to `[0, 1]`. -/
private theorem lemma45Section_unitExtend (μ : Measure C(ℝ, ℝ)) (ε : ℝ) (y : C(ℝ, ℝ)) :
    lemma45Section μ ε (unitExtend (y.restrict (Icc (0 : ℝ) 1))) = lemma45Section μ ε y := by
  unfold lemma45Section
  congr 1
  ext x
  refine forall₂_congr fun t ht => ?_
  have h : unitExtend (y.restrict (Icc (0 : ℝ) 1)) t = y t := by
    change y (projIcc (0 : ℝ) 1 zero_le_one t) = y t
    rw [projIcc_of_mem zero_le_one ht]
  change x t < unitExtend (y.restrict (Icc (0 : ℝ) 1)) t + ε ↔ x t < y t + ε
  rw [h]

private theorem lemma45_bad_window (μ : Measure C(ℝ, ℝ)) (ε : ℝ) (r : ℝ≥0∞) :
    ContinuousMap.restrict (Icc (0 : ℝ) 1) ⁻¹' (unitExtend ⁻¹' {y | r ≤ lemma45Section μ ε y}) =
      {y | r ≤ lemma45Section μ ε y} := by
  ext y
  change r ≤ lemma45Section μ ε (unitExtend (y.restrict (Icc (0 : ℝ) 1))) ↔ _
  rw [lemma45Section_unitExtend]
  rfl

/-- **[DZ, Lemma 4.5′], mixture form on the window (ruling R-U7).** As `dz_lemma_4_5_mixture`,
but only the law of `Y` restricted to `[0, 1]` needs to be dominated: this is what U7m provides. -/
theorem dz_lemma_4_5_mixture_window {v : ℝ≥0} (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Ω → C(ℝ, ℝ)) (ν : Measure C(ℝ, ℝ)) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (K : ℝ≥0) (aX D ε : ℝ),
      1 < D → 0 < ε → ε < 1 → D < ε ^ (-(1 / 4 : ℝ)) → |aX| ≤ D →
      HasLaw X (brownianLaw v aX : Measure C(ℝ, ℝ)) P → HasLaw Y ν P →
      (∀ S : Set C(Icc (0 : ℝ) 1, ℝ), MeasurableSet S →
        ν (ContinuousMap.restrict (Icc (0 : ℝ) 1) ⁻¹' S) ≤
          K * ∫⁻ σ, (brownianLaw v σ : Measure C(ℝ, ℝ))
            (ContinuousMap.restrict (Icc (0 : ℝ) 1) ⁻¹' S) ∂ρ) →
      IndepFun X Y P →
      P.real {ω | ∀ x ∈ Icc (0 : ℝ) 1, X ω x < Y ω x + ε} ≤
        ε ^ δ + K * (ε ^ 100 + ρ.real {σ | D < |σ|}) := by
  obtain ⟨δ, hδpos, hδ⟩ := dz_lemma_4_5 hv
  refine ⟨δ, hδpos, ?_⟩
  intro Ω _ P _ X Y ν ρ _ K aX D ε hD hε hε1 hDε haX hX hY hdom hind
  set μX : Measure C(ℝ, ℝ) := (brownianLaw v aX : Measure C(ℝ, ℝ))
  set A := {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ x ∈ Icc (0 : ℝ) 1, p.1 x < p.2 x + ε}
  set Bad := {y | ENNReal.ofReal (ε ^ δ) ≤ lemma45Section μX ε y}
  set T := {σ : ℝ | D < |σ|}
  have hA : MeasurableSet A := measurableSet_lemma45_noncross ε
  have hBad : MeasurableSet Bad :=
    measurableSet_le measurable_const (measurable_lemma45Section μX ε)
  have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  -- Step 1: the mixture gives `ν(Bad) ≤ K (ε^100 + ρ(T))`.
  have hmix : ∫⁻ σ, (brownianLaw v σ : Measure C(ℝ, ℝ)) Bad ∂ρ ≤
      ENNReal.ofReal (ε ^ 100) + ρ T := by
    calc ∫⁻ σ, (brownianLaw v σ : Measure C(ℝ, ℝ)) Bad ∂ρ
        ≤ ∫⁻ σ, (ENNReal.ofReal (ε ^ 100) + T.indicator 1 σ) ∂ρ := by
          refine lintegral_mono fun σ => ?_
          by_cases hσ : σ ∈ T
          · rw [indicator_of_mem hσ]
            exact (prob_le_one).trans (le_add_self)
          · have hσD : |σ| ≤ D := not_lt.1 hσ
            exact (lemma45_bad_small hδ hD hε hε1 hDε haX hσD).trans le_self_add
      _ = ENNReal.ofReal (ε ^ 100) + ρ T := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_one hT]
  have hνBad : ν Bad ≤ K * (ENNReal.ofReal (ε ^ 100) + ρ T) :=
    ((lemma45_bad_window μX ε (ENNReal.ofReal (ε ^ δ))).symm ▸
      hdom (unitExtend ⁻¹' Bad) (measurable_unitExtend hBad)).trans (mul_le_mul_right hmix _)
  -- Step 2: `P[A] = ∫ g dν ≤ ε^δ + ν(Bad)`.
  have hνprob : ν univ = 1 := by
    rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ]
  have : IsProbabilityMeasure ν := ⟨hνprob⟩
  have hmap : P.map (fun ω => (X ω, Y ω)) = μX.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind,
      hX.map_eq, hY.map_eq]
  have hPA : P {ω | ∀ x ∈ Icc (0 : ℝ) 1, X ω x < Y ω x + ε} = (μX.prod ν) A := by
    rw [← hmap, Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable) hA]
    rfl
  have hint : (μX.prod ν) A ≤ ENNReal.ofReal (ε ^ δ) + ν Bad := by
    rw [Measure.prod_apply_symm hA]
    calc ∫⁻ y, μX ((fun x => (x, y)) ⁻¹' A) ∂ν
        ≤ ∫⁻ y, (ENNReal.ofReal (ε ^ δ) + Bad.indicator 1 y) ∂ν := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Bad
          · rw [indicator_of_mem hy]
            exact (prob_le_one).trans le_add_self
          · exact (le_of_lt (lt_of_not_ge hy)).trans le_self_add
      _ = ENNReal.ofReal (ε ^ δ) + ν Bad := by
          rw [lintegral_add_left measurable_const, lintegral_const, hνprob, mul_one,
            lintegral_indicator_one hBad]
  -- Step 3: convert to reals.
  have hfin : ENNReal.ofReal (ε ^ δ) + (K : ℝ≥0∞) * (ENNReal.ofReal (ε ^ 100) + ρ T) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩)⟩
  have htot := ENNReal.toReal_mono hfin ((hPA ▸ hint).trans (add_le_add_right hνBad _))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩)),
    ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.coe_toReal] at htot
  exact htot

/-- **[DZ, Lemma 4.5′], mixture form (ruling R-U7).** There is `δ > 0` such that for `D > 1`,
`0 < ε < 1`, `D < ε^{-1/4}`, `X ~ brownianLaw v aX` with `|aX| ≤ D`, and `Y` independent of `X`
whose law `ν` satisfies `ν(S) ≤ K ∫ brownianLaw v σ (S) ρ(dσ)` for every Borel `S` (a
probability `ρ` of drifts),
`P[X < Y + ε on [0, 1]] ≤ ε^δ + K (ε^100 + ρ{σ | D < |σ|})`. -/
theorem dz_lemma_4_5_mixture {v : ℝ≥0} (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Ω → C(ℝ, ℝ)) (ν : Measure C(ℝ, ℝ)) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (K : ℝ≥0) (aX D ε : ℝ),
      1 < D → 0 < ε → ε < 1 → D < ε ^ (-(1 / 4 : ℝ)) → |aX| ≤ D →
      HasLaw X (brownianLaw v aX : Measure C(ℝ, ℝ)) P → HasLaw Y ν P →
      (∀ S : Set C(ℝ, ℝ), MeasurableSet S →
        ν S ≤ K * ∫⁻ σ, (brownianLaw v σ : Measure C(ℝ, ℝ)) S ∂ρ) →
      IndepFun X Y P →
      P.real {ω | ∀ x ∈ Icc (0 : ℝ) 1, X ω x < Y ω x + ε} ≤
        ε ^ δ + K * (ε ^ 100 + ρ.real {σ | D < |σ|}) := by
  obtain ⟨δ, hδpos, hδ⟩ := dz_lemma_4_5_mixture_window hv
  refine ⟨δ, hδpos, ?_⟩
  intro Ω _ P _ X Y ν ρ _ K aX D ε hD hε hε1 hDε haX hX hY hdom hind
  exact hδ P X Y ν ρ K aX D ε hD hε hε1 hDε haX hX hY
    (fun S hS => hdom _ ((ContinuousMap.continuous_restrict _).measurable hS)) hind

/-- **[DZ, Lemma 4.5′], bounded-density form.** There is `δ > 0` such that for `D > 1`,
`0 < ε < 1`, `D < ε^{-1/4}`, `X ~ brownianLaw v aX` and `Y ~ ν` independent with
`ν ≤ K • brownianLaw v aY` and `|aX|, |aY| ≤ D`, `P[X < Y + ε on [0, 1]] ≤ ε^δ + K ε^100`. -/
theorem dz_lemma_4_5_density {v : ℝ≥0} (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Ω → C(ℝ, ℝ)) (ν : Measure C(ℝ, ℝ)) (K : ℝ≥0) (aX aY D ε : ℝ),
      1 < D → 0 < ε → ε < 1 → D < ε ^ (-(1 / 4 : ℝ)) → |aX| ≤ D → |aY| ≤ D →
      HasLaw X (brownianLaw v aX : Measure C(ℝ, ℝ)) P → HasLaw Y ν P →
      ν ≤ (K : ℝ≥0∞) • (brownianLaw v aY : Measure C(ℝ, ℝ)) →
      IndepFun X Y P →
      P.real {ω | ∀ x ∈ Icc (0 : ℝ) 1, X ω x < Y ω x + ε} ≤ ε ^ δ + K * ε ^ 100 := by
  obtain ⟨δ, hδpos, hδ⟩ := dz_lemma_4_5_mixture hv
  refine ⟨δ, hδpos, ?_⟩
  intro Ω _ P _ X Y ν K aX aY D ε hD hε hε1 hDε haX haY hX hY hdom hind
  have hdom' : ∀ S : Set C(ℝ, ℝ), MeasurableSet S →
      ν S ≤ K * ∫⁻ σ, (brownianLaw v σ : Measure C(ℝ, ℝ)) S ∂(Measure.dirac aY) := by
    intro S _
    rw [lintegral_dirac]
    have h := hdom S
    rwa [smul_apply, smul_eq_mul] at h
  have h := hδ P X Y ν (Measure.dirac aY) K aX D ε hD hε hε1 hDε haX hX hY hdom' hind
  have hzero : (Measure.dirac aY).real {σ : ℝ | D < |σ|} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_lt measurable_const
      continuous_abs.measurable),
      indicator_of_notMem (show aY ∉ {σ : ℝ | D < |σ|} from not_lt.2 haY), ENNReal.toReal_zero]
  rwa [hzero, add_zero] at h

end KPZIdentification.Dau24.Interface

end
