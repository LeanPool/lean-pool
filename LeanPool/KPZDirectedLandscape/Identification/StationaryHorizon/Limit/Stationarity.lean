/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Statements
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.PastBurke
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet
import all LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Statements
import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.TupleLimit
import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.SheetScaling
import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.ErrorsSmall
import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetExistsUniqueAndCoupling
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport

/-! # Invariance of DZ's tuple under the Airy sheet and the directed landscape (SH14, SH15)

* `airySheet_tuple_invariance` (SH14): if `R` has the law of DZ's tuple with slopes `a` and `S` is
  an independent Airy sheet, then `(R_i ◇ S - (R_i ◇ S)(0))_i` has the law of `R`. The abstract
  limit theorem is applied on the product of the law of `R` with DOV's coupling (Theorem 1.3).
* `dzStationarityStatement_holds` (SH15): the invariance clause of Dauvergne–Zhang Theorem 2.9.
  The slab `L_{s,t}` is an Airy sheet rescaled by the duration `t - s`, and DZ's tuple is
  covariant under the same scaling. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZIdentification.StationaryHorizon

open PathLaws PathLaws.DL PathLaws.DL.Draft

/-- SH14 for a sheet coupled to preliminary sheets on an auxiliary space `Ω'`. -/
private theorem invariance_of_coupling {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a)
    {Ω' : Type} [MeasurableSpace Ω'] (π : Measure Ω') [IsProbabilityMeasure π]
    {S : Ω' → C(ℝ × ℝ, ℝ)} (hS : Measurable S)
    {V : (n : ℕ) → Fin (n + 1) → Ω' → C(ℝ, ℝ)} (hV : ∀ n i, Measurable (V n i))
    (hBM : ∀ n i, IsTwoSidedBrownianReal (V n i) π) (hind : ∀ n, iIndepFun (V n) π)
    (hsmall : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      π {w | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => V n i w) p - S w p|} ≤
        ENNReal.ofReal ε) :
    AEMeasurable (fun (q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) i => supConvCentered (q.1 i) q.2)
        ((horizonLaw 2 a).prod (π.map S)) ∧
      ((horizonLaw 2 a).prod (π.map S)).map (fun q i => supConvCentered (q.1 i) q.2) =
        horizonLaw 2 a := by
  have hH := isProbabilityMeasure_horizonLaw a
  set H := horizonLaw 2 a
  have hsnd : MeasurePreserving (Prod.snd : (Fin k → C(ℝ, ℝ)) × Ω' → Ω') (H.prod π) π :=
    measurePreserving_snd
  have hfst : MeasurePreserving (Prod.fst : (Fin k → C(ℝ, ℝ)) × Ω' → _) (H.prod π) H :=
    measurePreserving_fst
  have hVn (n : ℕ) : Measurable fun w i => V n i w := measurable_pi_iff.2 (hV n)
  have hind' (n : ℕ) : iIndepFun (fun i (ω : (Fin k → C(ℝ, ℝ)) × Ω') => V n i ω.2)
      (H.prod π) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hV n i).aemeasurable).1 (hind n)
    refine (iIndepFun_iff_map_fun_eq_pi_map
      fun i => ((hV n i).comp measurable_snd).aemeasurable).2 ?_
    have e1 := Measure.map_map (μ := H.prod π) (hVn n) measurable_snd
    have e2 (i : Fin (n + 1)) := Measure.map_map (μ := H.prod π) (hV n i) measurable_snd
    simp only [hsnd.map_eq] at e1 e2
    refine (e1.symm.trans h1).trans ?_
    congr 1
    funext i
    exact e2 i
  have hsmall' : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      (H.prod π) {ω | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => V n i ω.2) p - S ω.2 p|} ≤
        ENNReal.ofReal ε := by
    intro K hK δ hδ ε hε
    filter_upwards [hsmall K hK δ hδ ε hε] with n hn
    refine le_trans (le_of_eq ?_) hn
    have he : {ω : (Fin k → C(ℝ, ℝ)) × Ω' |
        ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => V n i ω.2) p - S ω.2 p|} =
        univ ×ˢ {w | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => V n i w) p - S w p|} := by
      ext ω
      simp only [mem_prod, mem_univ, true_and, mem_ofPred_eq]
    rw [he, Measure.prod_prod, measure_univ, one_mul]
  have hBM' (n : ℕ) (i : Fin (n + 1)) := (hBM n i).comp_measurePreserving hsnd
  have hRW (n : ℕ) : IndepFun (fun (ω : (Fin k → C(ℝ, ℝ)) × Ω') i => V n i ω.2)
      (fun ω => ω.1) (H.prod π) :=
    (indepFun_prod (X := fun R : Fin k → C(ℝ, ℝ) => R) measurable_id (hVn n)).symm
  have hgood := ae_tuple_goodPair (R := Prod.fst) (S := fun ω => S ω.2)
    (W := fun n i ω => V n i ω.2) ha hfst.measurable.aemeasurable hfst.map_eq hBM' hind' hsmall'
  have hlaw := (supConvCentered_tuple_law (R := Prod.fst) (S := fun ω => S ω.2)
    (W := fun n i ω => V n i ω.2) ha hfst.measurable.aemeasurable
    (hS.comp measurable_snd).aemeasurable hfst.map_eq hBM' hind' hRW hsmall').2
  -- Forget the rows of the coupling.
  have hmp := (MeasurePreserving.id H).prod (hS.measurePreserving π)
  have hpair (i : Fin k) : Measurable fun q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) =>
      (q.1 i, q.2) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have hgood' (i : Fin k) : ∀ᵐ q ∂(H.prod (π.map S)), (q.1 i, q.2) ∈ GoodPair := by
    rw [← hmp.map_eq]
    exact (ae_map_iff hmp.measurable.aemeasurable (hpair i measurableSet_goodPair)).2
      (hgood.mono fun ω h => h i)
  have hm : AEMeasurable (fun (q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) i =>
      supConvCentered (q.1 i) q.2) (H.prod (π.map S)) := by
    refine aemeasurable_pi_iff.2 fun i => ?_
    have h := aemeasurable_supConvCentered (hpair i).aemeasurable (hgood' i)
    simpa only using h
  refine ⟨hm, ?_⟩
  have h2 := AEMeasurable.map_map_of_aemeasurable (hmp.map_eq.symm ▸ hm)
    hmp.measurable.aemeasurable
  rw [hmp.map_eq] at h2
  exact h2.trans hlaw

/-- **Node SH14** (invariance under the Airy sheet). -/
theorem airySheet_tuple_invariance {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ) :
    AEMeasurable (fun (q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) i => supConvCentered (q.1 i) q.2)
        ((horizonLaw 2 a).prod σ.toMeasure) ∧
      ((horizonLaw 2 a).prod σ.toMeasure).map (fun q i => supConvCentered (q.1 i) q.2) =
        horizonLaw 2 a := by
  obtain ⟨σ₀, -, huniq, π, hπ, hrows, -, herr⟩ := airySheet_exists_unique_and_coupling
  have hσπ : σ.toMeasure = π.toMeasure.map Prod.fst := by
    rw [huniq σ hσ, ← hπ, ProbabilityMeasure.toMeasure_map]
  rw [hσπ]
  exact invariance_of_coupling ha π.toMeasure measurable_fst
    (V := fun n i w => w.2 n i)
    (fun n i => (measurable_pi_apply i).comp ((measurable_pi_apply n).comp measurable_snd))
    (fun n => (hrows n).1) (fun n => (hrows n).2)
    (fun K hK δ hδ ε hε => errors_small herr hK hδ hε)

/-- Invariance under the sheet of duration `d`. -/
private theorem scaledSheet_tuple_invariance {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ) {d : ℝ} (hd : 0 < d) :
    AEMeasurable (fun (q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) i => supConvCentered (q.1 i) q.2)
        ((horizonLaw 2 a).prod (σ.toMeasure.map (continuumLandscapeScaleSheet d hd))) ∧
      ((horizonLaw 2 a).prod (σ.toMeasure.map (continuumLandscapeScaleSheet d hd))).map
        (fun q i => supConvCentered (q.1 i) q.2) = horizonLaw 2 a := by
  have hκ : 0 < d ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hd _
  have hρ : 0 < d ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hd _
  have hκρ : (d ^ ((1 : ℝ) / 3)) ^ 2 * d ^ (-(2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
    norm_num
  set κ := d ^ ((1 : ℝ) / 3) with hκ_def
  set ρ := d ^ (-(2 : ℝ) / 3) with hρ_def
  have hH (b : Fin k → ℝ) := isProbabilityMeasure_horizonLaw b
  set b : Fin k → ℝ := fun i => κ⁻¹ * ρ⁻¹ * a i
  have hb : StrictMono b := fun i j hij =>
    mul_lt_mul_of_pos_left (ha hij) (mul_pos (inv_pos.2 hκ) (inv_pos.2 hρ))
  have hresc (l c : ℝ) : Measurable fun (R : Fin k → C(ℝ, ℝ)) i =>
      rescaleBrownianPath l c (R i) :=
    measurable_pi_iff.2 fun i => (measurable_rescale l c).comp (measurable_pi_apply i)
  have hin : MeasurePreserving (fun (R : Fin k → C(ℝ, ℝ)) i => rescaleBrownianPath ρ⁻¹ κ⁻¹ (R i))
      (horizonLaw 2 a) (horizonLaw 2 b) :=
    ⟨hresc _ _, horizonLaw_rescale two_pos (inv_pos.2 hρ) (inv_pos.2 hκ)
      (by rw [inv_pow, ← mul_inv, hκρ, inv_one]) ha⟩
  have hout : MeasurePreserving (fun (R : Fin k → C(ℝ, ℝ)) i => rescaleBrownianPath ρ κ (R i))
      (horizonLaw 2 b) (horizonLaw 2 a) := by
    refine ⟨hresc _ _, (horizonLaw_rescale two_pos hρ hκ hκρ hb).trans ?_⟩
    congr 1
    funext i
    simp only [b]
    field_simp
  obtain ⟨hm, hlaw⟩ := airySheet_tuple_invariance hb σ hσ
  have hin' := hin.prod (MeasurePreserving.id σ.toMeasure)
  -- The composition with the rescaled sheet, read on `R` and the unit sheet.
  have hfun : (fun (q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) i =>
        supConvCentered (q.1 i) (continuumLandscapeScaleSheet d hd q.2)) =
      (fun (R : Fin k → C(ℝ, ℝ)) i => rescaleBrownianPath ρ κ (R i)) ∘
        (fun (q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) i => supConvCentered (q.1 i) q.2) ∘
          Prod.map (fun (R : Fin k → C(ℝ, ℝ)) i => rescaleBrownianPath ρ⁻¹ κ⁻¹ (R i)) id := by
    funext q i
    exact supConvCentered_scaleSheet hd (q.1 i) q.2
  have hm1 := hm.comp_quasiMeasurePreserving hin'.quasiMeasurePreserving
  have hlaw1 := AEMeasurable.map_map_of_aemeasurable (hin'.map_eq.symm ▸ hm)
    hin'.measurable.aemeasurable
  rw [hin'.map_eq, hlaw] at hlaw1
  have hlaw2 := AEMeasurable.map_map_of_aemeasurable (hresc ρ κ).aemeasurable hm1
  have hm2 := (hresc ρ κ).comp_aemeasurable hm1
  -- Transfer to the law of the rescaled sheet.
  let e : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) ≃ᵐ (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) :=
    (MeasurableEquiv.refl _).prodCongr (scaleSheetEquiv hd)
  have he : (horizonLaw 2 a).prod (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)) =
      ((horizonLaw 2 a).prod σ.toMeasure).map e := by
    have h := Measure.map_prod_map (horizonLaw 2 a) σ.toMeasure measurable_id
      (measurable_scaleSheet hd)
    rw [Measure.map_id] at h
    exact h
  rw [he]
  have hm3 : AEMeasurable (fun (q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) i =>
      supConvCentered (q.1 i) q.2) (((horizonLaw 2 a).prod σ.toMeasure).map e) := by
    rw [aemeasurable_map_equiv_iff]
    change AEMeasurable (fun (q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) i =>
        supConvCentered (q.1 i) (continuumLandscapeScaleSheet d hd q.2)) _
    rw [hfun]
    exact hm2
  refine ⟨hm3, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hm3 e.measurable.aemeasurable]
  change Measure.map (fun (q : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) i =>
        supConvCentered (q.1 i) (continuumLandscapeScaleSheet d hd q.2)) _ = _
  rw [hfun, ← hlaw2, ← hlaw1, hout.map_eq]

/-- **Node SH15** (Dauvergne–Zhang Theorem 2.9, invariance clause). -/
theorem dzStationarityStatement_holds : DZStationarityStatement := by
  unfold DZStationarityStatement
  rintro P ⟨σ, hσ, hP⟩ k a ha s t hst
  obtain ⟨hm, hlaw⟩ := scaledSheet_tuple_invariance ha σ hσ (sub_pos.2 hst)
  have hslab := hP.1 s t hst
  rw [← hslab] at hm hlaw
  have hslabm : Measurable (continuumLandscapeSlab s t hst) := by
    refine ContinuousMap.measurable_iff_eval.2 fun p => ?_
    exact ContinuousMap.measurable_eval (continuumMetricPoint p.1 p.2 s t hst)
  have hdz : AEMeasurable (dzHorizon (k := k)) (dzInputLaw a) := aemeasurable_dzHorizon two_pos ha
  have hprod : AEMeasurable (fun q : (Fin k → C(ℝ, ℝ)) × C(DirectedLandscapeDomain, ℝ) =>
      (dzHorizon q.1, continuumLandscapeSlab s t hst q.2))
      ((dzInputLaw a).prod P.toMeasure) :=
    (hdz.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hslabm.comp measurable_snd).aemeasurable
  have hmap : ((dzInputLaw a).prod P.toMeasure).map
      (fun q => (dzHorizon q.1, continuumLandscapeSlab s t hst q.2)) =
      (horizonLaw 2 a).prod (P.toMeasure.map (continuumLandscapeSlab s t hst)) := by
    have hind := indepFun_prod₀ (μ := dzInputLaw a) (ν := P.toMeasure) hdz hslabm.aemeasurable
    have h1 := hdz.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := dzInputLaw a) (ν := P.toMeasure))
    refine ((indepFun_iff_map_prod_eq_prod_map_map h1
      (hslabm.comp measurable_snd).aemeasurable).1 hind).trans ?_
    congr 1
    · have h := AEMeasurable.map_map_of_aemeasurable (μ := (dzInputLaw a).prod P.toMeasure)
        (f := Prod.fst) (g := dzHorizon (k := k))
        (by rw [measurePreserving_fst.map_eq]; exact hdz) measurable_fst.aemeasurable
      rw [measurePreserving_fst.map_eq] at h
      exact h.symm
    · have h := Measure.map_map (μ := (dzInputLaw a).prod P.toMeasure) hslabm measurable_snd
      rw [measurePreserving_snd.map_eq] at h
      exact h.symm
  have hfin := AEMeasurable.map_map_of_aemeasurable (hmap.symm ▸ hm) hprod
  rw [hmap, hlaw] at hfin
  exact hfin.symm

end KPZIdentification.StationaryHorizon
