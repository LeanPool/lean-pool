/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Sharp.Step3

import LeanPool.SolaUnique.Paper.Prelim.Coercive.LowerBound
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup

/-! # Sharp: Step4 -/

public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

namespace PLaplace.Paper.lem_sharp

private theorem decomposition_mass {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {μ μd : SignedMeasure ↥(P.carrier Ω)} {μp μm : FiniteMeasure ↥(P.carrier Ω)}
    (hd : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm) :
    μ.totalVariation univ =
      μd.totalVariation univ + (μp : Measure ↥(P.carrier Ω)) univ +
        (μm : Measure ↥(P.carrier Ω)) univ := by
  let J := μd.toJordanDecomposition
  obtain ⟨heq, hdiff, hsing, ⟨E, hEm, hEp, hE⟩, F, hFm, hFp, hF⟩ := hd
  have hdE : J.negPart E = 0 := by
    have hg := hdiff E hEm hEp
    change (J.posPart + J.negPart) E = 0 at hg
    rw [add_apply, add_eq_zero] at hg
    exact hg.2
  have hdF : J.posPart F = 0 := by
    have hg := hdiff F hFm hFp
    change (J.posPart + J.negPart) F = 0 at hg
    rw [add_apply, add_eq_zero] at hg
    exact hg.1
  have hpn : J.posPart ⟂ₘ (μm : Measure ↥(P.carrier Ω)) := ⟨F, hFm, hdF, hF⟩
  have hmp : (μp : Measure ↥(P.carrier Ω)) ⟂ₘ J.negPart := (show J.negPart ⟂ₘ _ from
    ⟨E, hEm, hdE, hE⟩).symm
  let K : JordanDecomposition ↥(P.carrier Ω) :=
    ⟨J.posPart + (μp : Measure _), J.negPart + (μm : Measure _),
      (J.mutuallySingular.add_right hpn).add_left (hmp.add_right hsing)⟩
  have hK : K.toSignedMeasure = μ := by
    rw [heq]
    change (J.posPart + (μp : Measure _)).toSignedMeasure -
      (J.negPart + (μm : Measure _)).toSignedMeasure =
        μd + (μp : Measure _).toSignedMeasure - (μm : Measure _).toSignedMeasure
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      ← SignedMeasure.toSignedMeasure_toJordanDecomposition μd]
    change _ = J.posPart.toSignedMeasure - J.negPart.toSignedMeasure + _ - _
    abel
  rw [← hK, SignedMeasure.totalVariation, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  simp only [K, add_apply]
  change _ = (J.posPart + J.negPart) univ + _ + _
  simp only [add_apply]
  ac_rfl

private theorem volume_band (N : ℝ) : volume (Ioo N (2 * N)) = ENNReal.ofReal N := by
  rw [Real.volume_Ioo]
  congr 1
  ring

private theorem select_height {N : ℝ} (hN : 0 < N) {Θ : ℝ → ℝ}
    (hΘ : IntegrableOn Θ (Ioo N (2 * N)) volume) {Z : Set ℝ} (hZ : volume Z = 0) :
    ∃ k ∈ Ioo N (2 * N) \ Z, Θ k ≤ N⁻¹ * (∫ t in N..2 * N, Θ t) + N⁻¹ := by
  let v : Measure ℝ := volume.restrict (Ioo N (2 * N))
  have hv : v ≠ 0 := by
    intro he
    have he' : v univ = ENNReal.ofReal N := (Measure.restrict_apply_univ _).trans (volume_band N)
    rw [he, Measure.coe_zero, Pi.zero_apply] at he'
    exact (ENNReal.ofReal_pos.2 hN).ne' he'.symm
  have hbad : v (Z ∪ (Ioo N (2 * N))ᶜ) = 0 := by
    apply measure_union_null
    · exact le_antisymm ((Measure.le_iff'.1 (Measure.restrict_le_self (s := Ioo N (2 * N))
        (μ := volume)) Z).trans_eq hZ) bot_le
    · rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  obtain ⟨k, hk, hb⟩ := exists_notMem_null_le_average hv hΘ hbad
  have hAvg : (⨍ t, Θ t ∂v) = N⁻¹ * ∫ t in N..2 * N, Θ t := by
    rw [average_eq, measureReal_def, Measure.restrict_apply_univ, volume_band N,
      ENNReal.toReal_ofReal hN.le, smul_eq_mul, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo]
  rw [hAvg] at hb
  exact ⟨k, ⟨not_not.mp (fun h => hk (Or.inr h)), fun h => hk (Or.inl h)⟩,
    hb.trans (le_add_of_nonneg_right (inv_nonneg.mpr hN.le))⟩

private theorem band_on_subtype {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (A : Set (Fin n → ℝ)) :
    ∫ x in (Subtype.val : Ω → Fin n → ℝ) ⁻¹' A, g x ∂lem_slicing.domainVolume Ω =
      ∫ x in A, g x ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hm : MeasurePreserving (Subtype.val : Ω → Fin n → ℝ) (lem_slicing.domainVolume Ω)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe Ω.isOpen.measurableSet volume⟩
  exact hm.setIntegral_preimage_emb (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet) g A

private theorem variation_at_height_le {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (μd : SignedMeasure ↥(P.carrier Ω)) (u ut f : (Fin n → ℝ) → ℝ)
    (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (S : Bool → Bool → ℝ → SignedMeasure Ω) (Θ : Bool → Bool → ℝ → ℝ) (k : ℝ)
    (hΘ : ∀ i s, 0 ≤ Θ i s k)
    (hS : ∀ i s, (S i s k).totalVariation univ ≤ ENNReal.ofReal (Θ i s k)) :
    (measureAtHeight μd u ut f S k).totalVariation univ ≤
      μd.totalVariation univ +
        ENNReal.ofReal (Θ true true k + Θ false true k + (Θ true false k + Θ false false k)) +
        ENNReal.ofReal (∫ x in {x | k ≤ |u x|}, |f x| ∂(volume.restrict (Ω : Set (Fin n → ℝ))))
            := by
  classical
  let d := lem_slicing.domainVolume Ω
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let C := {x | k ≤ |u x|}
  let fC := fun x : Ω => if k ≤ |u x| then f x else 0
  let δ := μd.restrict (toMeasurable μd.totalVariation {x | |ut (x : Fin n → ℝ)| < k})
  let Q := (S true true k - S false true k) - (S true false k - S false false k)
  let R := d.withDensityᵥ fC
  have hC : NullMeasurableSet C m :=
    (continuous_abs.measurable.comp_aemeasurable hu).nullMeasurable measurableSet_Ici
  have hpres : MeasurePreserving (Subtype.val : Ω → Fin n → ℝ) d m :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe Ω.isOpen.measurableSet volume⟩
  have hemb := MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  have hF : Integrable fC d :=
    (hpres.integrable_comp_emb hemb).2 ((integrable_indicator_iff₀ hC).2 hf.integrableOn)
  have inclM : Measurable (carrierInclusion P Ω) :=
    (continuous_subtype_val.subtype_mk _).measurable
  have hmap (z : SignedMeasure Ω) : (z.map (carrierInclusion P Ω)).variation univ ≤ z.variation
      univ := by
    refine ((Measure.le_iff'.1 (VectorMeasure.variation_map_le (μ := z))) _).trans ?_
    rw [Measure.map_apply inclM MeasurableSet.univ, preimage_univ]
  have hδ : δ.variation univ ≤ μd.totalVariation univ := by
    rw [VectorMeasure.variation_restrict (measurableSet_toMeasurable _ _),
      ← SignedMeasure.totalVariation_eq_variation, Measure.restrict_apply_univ]
    exact measure_mono (subset_univ _)
  have hsub (a b : SignedMeasure Ω) :
      (a - b).variation univ ≤ a.variation univ + b.variation univ :=
    (Measure.le_iff'.1 (VectorMeasure.variation_sub_le (μ := a) (ν := b)) _)
  have hSt (i s) : (S i s k).variation univ ≤ ENNReal.ofReal (Θ i s k) := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact hS i s
  have hQ : Q.variation univ ≤
      ENNReal.ofReal (Θ true true k + Θ false true k + (Θ true false k + Θ false false k)) := by
    rw [ENNReal.ofReal_add (add_nonneg (hΘ true true) (hΘ false true))
        (add_nonneg (hΘ true false) (hΘ false false)),
      ENNReal.ofReal_add (hΘ true true) (hΘ false true),
      ENNReal.ofReal_add (hΘ true false) (hΘ false false)]
    exact (hsub _ _).trans (add_le_add
      ((hsub _ _).trans (add_le_add (hSt true true) (hSt false true)))
      ((hsub _ _).trans (add_le_add (hSt true false) (hSt false false))))
  have hR : R.variation univ = ENNReal.ofReal (∫ x in C, |f x| ∂m) := by
    rw [Measure.variation_withDensityᵥ hF, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ,
      ← ofReal_integral_norm_eq_lintegral_eNorm hF]
    rw [← integral_indicator₀ hC, ← hpres.integral_comp hemb]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ‖fC x‖ = C.indicator (fun y => |f y|) x
      by_cases hx : k ≤ |u x| <;> simp [fC, C, hx, Real.norm_eq_abs]
  rw [SignedMeasure.totalVariation_eq_variation]
  change ((δ + Q.map (carrierInclusion P Ω)) - R.map (carrierInclusion P Ω)).variation univ ≤ _
  refine (Measure.le_iff'.1 (VectorMeasure.variation_sub_le) _).trans ?_
  exact add_le_add
    ((Measure.le_iff'.1 (VectorMeasure.variation_add_le) _).trans
      (add_le_add hδ ((hmap Q).trans hQ))) ((hmap R).trans hR.le)

private theorem split_abs_band {X : Type*} [MeasurableSpace X] {m : Measure X}
    {u f : X → ℝ} (hu : AEMeasurable u m) {N : ℝ} (hN : 0 ≤ N)
    (hf : IntegrableOn f {x | N < |u x| ∧ |u x| < 2 * N} m) :
    (∫ x in {x | N < u x ∧ u x < 2 * N}, f x ∂m) +
        (∫ x in {x | N < -u x ∧ -u x < 2 * N}, f x ∂m) =
      ∫ x in {x | N < |u x| ∧ |u x| < 2 * N}, f x ∂m := by
  let A := {x | N < u x ∧ u x < 2 * N}
  let B := {x | N < -u x ∧ -u x < 2 * N}
  have hB : NullMeasurableSet B m :=
    (continuous_neg.measurable.comp_aemeasurable hu).nullMeasurable measurableSet_Ioo
  have hd : Disjoint A B := Set.disjoint_left.2 fun x (hx : x ∈ A) (hy : x ∈ B) => by
    linarith [hx.1, hy.1]
  have hU : A ∪ B = {x | N < |u x| ∧ |u x| < 2 * N} := by
    ext x
    simp only [A, B, Set.mem_union, mem_ofPred_eq]
    rcases le_total 0 (u x) with h | h
    · have hnot : ¬ N < -u x := by linarith
      simp only [abs_of_nonneg h, hnot, false_and, or_false]
    · have hnot : ¬ N < u x := by linarith
      simp only [abs_of_nonpos h, hnot, false_and, false_or]
  rw [← hU] at hf ⊢
  exact (setIntegral_union₀ hd.aedisjoint hB (hf.mono_set subset_union_left)
    (hf.mono_set subset_union_right)).symm

private theorem gradient_band_bound {n : ℕ} {m : Measure (Fin n → ℝ)}
    {A : Set (Fin n → ℝ)} {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    {Du : (Fin n → ℝ) → (Fin n → ℝ)} (hDu : AEStronglyMeasurable Du m)
    (hD : (∫⁻ x in A, ENNReal.ofReal (len (Du x) ^ p) ∂m) ≤ ENNReal.ofReal C)
    (Gℒ : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1))) m) :
    ∫ x in A, |dot (WithLp.ofLp (Gℒ x)) (Du x)| ∂m ≤ ‖Gℒ‖ * C ^ (1 / p) := by
  let p' := p / (p - 1)
  have hc : Real.HolderConjugate p' p := (Real.HolderConjugate.conjExponent hp).symm
  have : ENNReal.HolderConjugate (ENNReal.ofReal p') (ENNReal.ofReal p) := hc.ennrealOfReal
  let : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.2 hc.lt.le⟩
  let U := fun x => (WithLp.toLp 2 (Du x) : EuclideanSpace ℝ (Fin n))
  have hm : AEStronglyMeasurable U (m.restrict A) :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable (hDu.mono_measure Measure.restrict_le_self)
  have hpow : (fun x => ‖U x‖ₑ ^ p) = fun x => ENNReal.ofReal (len (Du x) ^ p) := by
    funext x
    rw [← ofReal_norm, norm_ofLp_eq_len, WithLp.ofLp_toLp,
      ENNReal.ofReal_rpow_of_nonneg (len_nonneg _) (zero_lt_one.trans hp).le]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hu : MemLp U (ENNReal.ofReal p) (m.restrict A) := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0' ENNReal.ofReal_ne_top hm).2
    simpa only [ENNReal.toReal_ofReal hp0.le, hpow] using hD.trans_lt ENNReal.ofReal_lt_top
  have hGl := (Lp.memLp Gℒ).mono_measure (Measure.restrict_le_self (s := A))
  have hProd := hGl.norm.integrable_mul hu.norm
  have hPairInt : Integrable (fun x => |dot (WithLp.ofLp (Gℒ x)) (Du x)|) (m.restrict A) := by
    have H := integrable_dot
      ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hGl)
      ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hu)
    exact H.abs
  have hI : ∫ x in A, |dot (WithLp.ofLp (Gℒ x)) (Du x)| ∂m ≤
      ∫ x in A, ‖Gℒ x‖ * ‖U x‖ ∂m := by
    refine integral_mono_ae hPairInt hProd (ae_of_all _ fun x => ?_)
    simpa only [norm_ofLp_eq_len, WithLp.ofLp_toLp, U] using abs_dot_le (WithLp.ofLp (Gℒ x)) (Du x)
  have hHolder := integral_mul_norm_le_Lp_mul_Lq hc hGl hu
  have hGLN : (∫ x in A, ‖Gℒ x‖ ^ p' ∂m) ^ (1 / p') ≤ ‖Gℒ‖ := by
    rw [one_div, ← ENNReal.toReal_ofReal hc.pos.le, ← lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.2 hc.pos).ne' ENNReal.ofReal_ne_top hGl.aestronglyMeasurable,
      ← toReal_eLpNorm, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top Gℒ) (eLpNorm_mono_measure _
        Measure.restrict_le_self)
  have hUN : (∫ x in A, ‖U x‖ ^ p ∂m) ^ (1 / p) ≤ C ^ (1 / p) := by
    apply Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
      (one_div_nonneg.mpr hp0.le)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
      ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_aestronglyMeasurable hm.norm)]
    have he : (fun x => ENNReal.ofReal (‖U x‖ ^ p)) = fun x => ENNReal.ofReal (len (Du x) ^ p) := by
      funext x
      rw [norm_ofLp_eq_len, WithLp.ofLp_toLp]
    rw [he, ← ENNReal.toReal_ofReal hC]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  exact (hI.trans hHolder).trans (mul_le_mul hGLN hUN
    (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)
        (norm_nonneg Gℒ))

private theorem abs_energy_band {X : Type*} [MeasurableSpace X] {m : Measure X}
    (e : X → ℝ) (A : Set X) (hi : IntegrableOn e A m) {N C : ℝ}
    (hN : 0 < N) (hC : 0 ≤ C)
    (hb : ENNReal.ofReal N⁻¹ * (∫⁻ x in A, ENNReal.ofReal (-e x) ∂m) ≤ ENNReal.ofReal C) :
    N⁻¹ * (∫ x in A, |e x| ∂m) ≤ N⁻¹ * (∫ x in A, e x ∂m) + 2 * C := by
  have hneg : IntegrableOn (fun x => max (-e x) 0) A m := by
    refine hi.abs.mono'
      ((continuous_id.neg.max continuous_const).comp_aestronglyMeasurable
          hi.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  have hrw : (∫ x in A, max (-e x) 0 ∂m) = (∫⁻ x in A, ENNReal.ofReal (-e x) ∂m).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => max (-e x) 0)
      (ae_of_all _ fun _ => le_max_right _ _) hneg.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rcases le_total 0 (-e x) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h]
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le),
    ENNReal.toReal_ofReal hC, ← hrw] at hn
  have he : (∫ x in A, |e x| ∂m) =
      (∫ x in A, e x ∂m) + 2 * ∫ x in A, max (-e x) 0 ∂m := by
    rw [← integral_const_mul, ← integral_add hi (hneg.const_mul _)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rcases le_total 0 (e x) with h | h
    · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h), mul_zero, add_zero]
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
      ring
  rw [he, mul_add, mul_left_comm N⁻¹ 2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (by norm_num))

private theorem tendsto_band_error {C p : ℝ} (hp : 1 < p) (hC : 0 ≤ C) :
    Tendsto (fun N : ℝ => (C * N) ^ (1 / p) / N) atTop (𝓝 0) := by
  have h1 : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one (zero_lt_one.trans hp)]
    exact hp
  have hlim := (tendsto_rpow_neg_atTop h1).const_mul (C ^ (1 / p))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have he : N ^ (-(1 - 1 / p)) = N ^ (1 / p) / N := by
    rw [show -(1 - 1 / p) = 1 / p - 1 by ring, Real.rpow_sub hN, Real.rpow_one]
  rw [he, Real.mul_rpow hC hN.le, mul_div_assoc]

private theorem scalar_tail_integral {X : Type*} [MeasurableSpace X] {m : Measure X}
    {u f : X → ℝ} (hu : AEMeasurable u m) (hf : Integrable f m) :
    Tendsto (fun k : ℝ => ∫ x in {x | k ≤ |u x|}, |f x| ∂m) atTop (𝓝 0) := by
  have hA (k : ℝ) : NullMeasurableSet {x | k ≤ |u x|} m :=
    (continuous_abs.measurable.comp_aemeasurable hu).nullMeasurable measurableSet_Ici
  have hi (k : ℝ) : ∫ x in {x | k ≤ |u x|}, |f x| ∂m =
      ∫ x, {x | k ≤ |u x|}.indicator (fun x => |f x|) x ∂m :=
    (integral_indicator₀ (hA k)).symm
  simp_rw [hi]
  have hl : Tendsto (fun k : ℝ => ∫ x, {x | k ≤ |u x|}.indicator (fun x => |f x|) x ∂m)
      atTop (𝓝 (∫ x : X, (0 : ℝ) ∂m)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |f x|)
      (Eventually.of_forall fun k => ((integrable_indicator_iff₀ (hA k)).2
        hf.abs.integrableOn).aestronglyMeasurable)
      (Eventually.of_forall fun k => ae_of_all _ fun x => ?_) hf.abs (ae_of_all _ fun x => ?_)
    · exact (norm_indicator_le_norm_self (fun x => |f x|) x).trans_eq (by simp [Real.norm_eq_abs])
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |u x|] with k hk
      exact (indicator_of_notMem (s := {x | k ≤ |u x|}) (not_le_of_gt hk) _).symm
  simpa only [integral_zero] using hl

/-- `lem:sharp#step4`. The band averages of the sum of the four slice mass
bounds obey the tail estimate. Choose a height in each band outside both exceptional sets and
within `1/N` of its band average from above. Its measure and corrected load are the selected data,
and the upper limit of their total variations is bounded by the variation of the original datum. -/
theorem step4 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcoercive : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      ν / 2 * len z ^ p - C₀ ≤ dot (B x z) z)
    (μ : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hsol : match P, μ, L with
      | .dirichlet, μ, L => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ L g u
      | .neumann, μ, L => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ L u)
    (_hMean : P = .neumann → ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0)
    (Du : (Fin n → ℝ) → (Fin n → ℝ)) (hDu : MemSobolev Ω 1 le_rfl u Du)
    (ut : (Fin n → ℝ) → ℝ) (μd : SignedMeasure ↥(P.carrier Ω))
    (μp μm : FiniteMeasure ↥(P.carrier Ω)) (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm)
    (f : Lp ℝ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (Gℒ : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (Z : Set ℝ) (hZ : volume Z = 0)
    (hZ' : {k : ℝ | 0 < k ∧ (0 < μd.totalVariation {x | |ut (x : Fin n → ℝ)| = k} ∨
      0 < (volume.restrict (Ω : Set (Fin n → ℝ))) {x | |u x| = k})}.Countable)
    (Θ : Bool → Bool → ℝ → ℝ) (S : Bool → Bool → ℝ → SignedMeasure Ω)
    (hΘ : ∀ i s, LocallyIntegrableOn (Θ i s) (Ioi 0) volume)
    (hΘ₀ : ∀ i s k, 0 < k → 0 ≤ Θ i s k)
    (hS : ∀ i s k, k ∈ Ioi (0 : ℝ) \ Z → (S i s k).totalVariation univ ≤ ENNReal.ofReal (Θ i s k))
    (hInt : ∀ (i : Bool) t, 0 < t →
      IntegrableOn (fun x => dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x))
        {x | |u x| < t} (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hMass : ∀ (i s : Bool) a b, 0 < a → a < b → (∫ k in a..b, Θ i s k) =
      ∫ x in (fun x : Ω => (if s then 1 else -1) * u x) ⁻¹' Ioo a b,
        |dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x)| ∂lem_slicing.domainVolume Ω)
    (hPos : Tendsto (fun N : ℝ => N⁻¹ * ∫ x in {x | N < u x ∧ u x < 2 * N},
      dot (B x (Du x)) (Du x) ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
      (𝓝 ((μp : Measure ↥(P.carrier Ω)).real univ)))
    (hNeg : Tendsto (fun N : ℝ => N⁻¹ * ∫ x in {x | N < -u x ∧ -u x < 2 * N},
      dot (B x (Du x)) (Du x) ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
      (𝓝 ((μm : Measure ↥(P.carrier Ω)).real univ)))
    (Lk : ℝ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let Z' := {k : ℝ | 0 < k ∧
      (0 < μd.totalVariation {x | |ut (x : Fin n → ℝ)| = k} ∨ 0 < m {x | |u x| = k})}
    let θ := fun k => Θ true true k + Θ false true k + (Θ true false k + Θ false false k)
    let e := fun x => dot (B x (Du x)) (Du x)
    let z := fun x => dot (WithLp.ofLp (Gℒ x)) (Du x)
    let A := fun N => {x | N < |u x| ∧ |u x| < 2 * N}
    let rhs := fun C N =>
      N⁻¹ * ((∫ x in {x | N < u x ∧ u x < 2 * N}, e x ∂m) +
        (∫ x in {x | N < -u x ∧ -u x < 2 * N}, e x ∂m)) +
        2 * C₀ * (volume (Ω : Set (Fin n → ℝ))).toReal / N + ‖Gℒ‖ * (C * N) ^ (1 / p) / N
    (∀ k ∈ Ioi (0 : ℝ) \ (Z ∪ Z'),
      (measureAtHeight μd u ut (⇑f) S k).totalVariation univ ≤ μd.totalVariation univ +
        ENNReal.ofReal (θ k) + ENNReal.ofReal (∫ x in {x | k ≤ |u x|}, |f x| ∂m)) ∧
    ∃ Cu : ℝ, 0 ≤ Cu ∧
      (∀ N : ℝ, 1 ≤ N →
        N⁻¹ * (∫ k in N..2 * N, θ k) =
          N⁻¹ * ((∫ x in A N, |e x| ∂m) + ∫ x in A N, |z x| ∂m) ∧
        N⁻¹ * (∫ k in N..2 * N, θ k) ≤ rhs Cu N) ∧
      Tendsto (rhs Cu) atTop (𝓝 ((μp : Measure ↥(P.carrier Ω)).real univ +
        (μm : Measure ↥(P.carrier Ω)).real univ)) ∧
      ∃ (k : ℕ → ℝ) (α : ℕ → SignedMeasure ↥(P.carrier Ω))
        (Lₙ : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
        (∀ j : ℕ, let N := (j : ℝ) + 1
          k j ∈ Ioo N (2 * N) \ (Z ∪ Z') ∧
          θ (k j) ≤ N⁻¹ * (∫ t in N..2 * N, θ t) + N⁻¹ ∧
          α j = measureAtHeight μd u ut (⇑f) S (k j) ∧ Lₙ j = Lk (k j)) ∧
        (atTop.limsup (fun j => (α j).totalVariation univ) ≤ μd.totalVariation univ +
          (μp : Measure ↥(P.carrier Ω)) univ + (μm : Measure ↥(P.carrier Ω)) univ) ∧
        μd.totalVariation univ + (μp : Measure ↥(P.carrier Ω)) univ +
          (μm : Measure ↥(P.carrier Ω)) univ = μ.totalVariation univ := by
  classical
  intro m Z' θ e z A rhs
  have hm : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have huw := hDu.1.aestronglyMeasurable.aemeasurable
  have hD := hDu.2.1.aestronglyMeasurable
  have hp1 := one_lt_two.trans hp
  have hf : Integrable f m := (Lp.memLp f).integrable
    (ENNReal.one_le_ofReal.2 (Real.HolderConjugate.conjExponent hp1).symm.lt.le)
  have hVariation (k : ℝ) (hk : k ∈ Ioi (0 : ℝ) \ (Z ∪ Z')) :
      (measureAtHeight μd u ut (⇑f) S k).totalVariation univ ≤ μd.totalVariation univ +
        ENNReal.ofReal (θ k) + ENNReal.ofReal (∫ x in {x | k ≤ |u x|}, |f x| ∂m) :=
    variation_at_height_le μd u ut f huw hf S Θ k
      (fun i s => hΘ₀ i s k hk.1) (fun i s => hS i s k ⟨hk.1, fun h => hk.2 (Or.inl h)⟩)
  obtain ⟨C, hC⟩ := (lem_tail P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hsol).1
  let Cu := max C 0
  have hCu : 0 ≤ Cu := le_max_right _ _
  have hb (N : ℝ) (hN : 0 < N) (i s : Bool) : IntegrableOn (Θ i s) (Ioo N (2 * N)) volume :=
    ((hΘ i s).integrableOn_compact_subset (show Icc N (2 * N) ⊆ Ioi 0 from
      fun _ hx => hN.trans_le hx.1) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hθ (N : ℝ) (hN : 0 < N) : IntegrableOn θ (Ioo N (2 * N)) volume :=
    ((hb N hN true true).add (hb N hN false true)).add
      ((hb N hN true false).add (hb N hN false false))
  have hband (N : ℝ) (hN : 1 ≤ N) :
      N⁻¹ * (∫ k in N..2 * N, θ k) =
        N⁻¹ * ((∫ x in A N, |e x| ∂m) + ∫ x in A N, |z x| ∂m) ∧
      N⁻¹ * (∫ k in N..2 * N, θ k) ≤ rhs Cu N := by
    have hN0 : 0 < N := zero_lt_one.trans_le hN
    have hN2 : N < 2 * N := by linarith
    have hiE : IntegrableOn e (A N) m := (hInt true _ (by positivity)).mono_set fun _ hx => hx.2
    have hiG : IntegrableOn z (A N) m := (hInt false _ (by positivity)).mono_set fun _ hx => hx.2
    have hTo (a b : Bool) : (∫ k in N..2 * N, Θ a b k) =
        ∫ k in Ioo N (2 * N), Θ a b k := by
      rw [intervalIntegral.integral_of_le hN2.le, integral_Ioc_eq_integral_Ioo]
    have hMean : (∫ k in N..2 * N, θ k) =
        (∫ x in A N, |e x| ∂m) + ∫ x in A N, |z x| ∂m := by
      rw [intervalIntegral.integral_of_le hN2.le, integral_Ioc_eq_integral_Ioo]
      change (∫ k in Ioo N (2 * N), (Θ true true k + Θ false true k +
        (Θ true false k + Θ false false k))) = _
      have hsum := integral_add ((hb N hN0 true true).add (hb N hN0 false true))
        ((hb N hN0 true false).add (hb N hN0 false false))
      simp only [Pi.add_apply] at hsum
      rw [hsum, integral_add (hb N hN0 true true) (hb N hN0 false true),
        integral_add (hb N hN0 true false) (hb N hN0 false false)]
      have ht (i s : Bool) : (∫ k in Ioo N (2 * N), Θ i s k) =
          ∫ x in {x | N < (if s then 1 else -1) * u x ∧ (if s then 1 else -1) * u x < 2 * N},
            |dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x)| ∂m :=
        (hTo i s).symm.trans ((hMass i s _ _ hN0 hN2).trans
          (band_on_subtype Ω (fun x => |dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x)|)
            {x | N < (if s then 1 else -1) * u x ∧ (if s then 1 else -1) * u x < 2 * N}))
      rw [ht true true, ht false true, ht true false, ht false false]
      simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
      have hEt := split_abs_band huw hN0.le hiE.abs
      have hGt := split_abs_band huw hN0.le hiG.abs
      dsimp only [e, z, A, m] at hEt hGt ⊢
      linarith only [hEt, hGt]
    refine ⟨congrArg (fun y => N⁻¹ * y) hMean, ?_⟩
    have hDband : (∫⁻ x in A N, ENNReal.ofReal (len (Du x) ^ p) ∂m) ≤ ENNReal.ofReal (Cu * N) :=
      ((hC Du hDu).1 N hN).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le))
    have hg := gradient_band_bound hp1 (mul_nonneg hCu hN0.le) hD hDband Gℒ
    have hEn := (lem_tail P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hsol).2.1
      Du hDu C₀ hcoercive N hN0
    have hE := abs_energy_band e (A N) hiE hN0
      (div_nonneg (mul_nonneg hC₀ ENNReal.toReal_nonneg) hN0.le) hEn
    have hsp := split_abs_band huw hN0.le hiE
    rw [hMean, mul_add]
    change (∫ x in A N, |z x| ∂m) ≤ ‖Gℒ‖ * (Cu * N) ^ (1 / p) at hg
    have H := add_le_add hE (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hN0.le))
    refine H.trans_eq ?_
    dsimp only [rhs]
    rw [hsp]
    ring
  have hRhs : Tendsto (rhs Cu) atTop (𝓝 ((μp : Measure ↥(P.carrier Ω)).real univ +
      (μm : Measure ↥(P.carrier Ω)).real univ)) := by
    have h0 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul
      (2 * C₀ * (volume (Ω : Set (Fin n → ℝ))).toReal)
    have h1 := (tendsto_band_error hp1 hCu).const_mul ‖Gℒ‖
    have h := ((hPos.add hNeg).add h0).add h1
    simp only [mul_zero, add_zero] at h
    refine h.congr fun N => ?_
    dsimp [rhs, e]
    ring
  have hZnull : volume (Z ∪ Z') = 0 := measure_union_null hZ (hZ'.measure_zero _)
  have he (j : ℕ) := select_height (Nat.cast_add_one_pos j)
    (hθ ((j : ℝ) + 1) (Nat.cast_add_one_pos j)) hZnull
  choose k hk hmean using he
  let α := fun j => measureAtHeight μd u ut (⇑f) S (k j)
  refine ⟨hVariation, Cu, hCu, hband, hRhs, k, α, fun j => Lk (k j),
    fun j => ⟨hk j, hmean j, rfl, rfl⟩, ?_, (decomposition_mass hdec).symm⟩
  let N := fun j : ℕ => (j : ℝ) + 1
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun b => ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop b)).mono fun _ h => h.trans (le_add_of_nonneg_right zero_le_one)
  have hkT : Tendsto k atTop atTop := tendsto_atTop.2 fun a =>
    (hN.eventually (eventually_ge_atTop a)).mono fun j hj => hj.trans (hk j).1.1.le
  let U := fun j => μd.totalVariation univ + ENNReal.ofReal (rhs Cu (N j) + (N j)⁻¹) +
    ENNReal.ofReal (∫ x in {x | k j ≤ |u x|}, |f x| ∂m)
  have hTV (j : ℕ) : (α j).totalVariation univ ≤ U j := by
    have hkj : 0 < k j := (Nat.cast_add_one_pos j).trans (hk j).1.1
    refine (hVariation (k j) ⟨hkj, (hk j).2⟩).trans ?_
    have hNm : 1 ≤ N j := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hrow := (hmean j).trans (add_le_add ((hband (N j) hNm).2) le_rfl)
    exact add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hrow)) le_rfl
  have hU : Tendsto U atTop (𝓝 (μd.totalVariation univ +
      (μp : Measure ↥(P.carrier Ω)) univ + (μm : Measure ↥(P.carrier Ω)) univ)) := by
    have hmid := ENNReal.tendsto_ofReal
      ((hRhs.comp hN).add (tendsto_inv_atTop_zero.comp hN))
    have hlast := ENNReal.tendsto_ofReal ((scalar_tail_integral huw hf).comp hkT)
    have hConst : Tendsto (fun _ : ℕ => μd.totalVariation univ) atTop
        (𝓝 (μd.totalVariation univ)) := tendsto_const_nhds
    have hall := (hConst.add hmid).add hlast
    simp only [measureReal_def, add_zero] at hall
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top (μp : Measure ↥(P.carrier Ω)) univ),
      ENNReal.ofReal_toReal (measure_ne_top (μm : Measure ↥(P.carrier Ω)) univ),
      ENNReal.ofReal_zero, add_zero, ← add_assoc] at hall
    exact hall
  exact (limsup_le_limsup (Eventually.of_forall hTV)).trans_eq hU.limsup_eq

end PLaplace.Paper.lem_sharp

end
