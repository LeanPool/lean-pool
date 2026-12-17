/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202CommonModel
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Cubic Dyadic Haar -/

@[expose] public section

open Filter Finset MeasureTheory Set TopologicalSpace
open scoped Topology PadicInt ENNReal
noncomputable section

namespace U1.N5

instance : (dyadicHaarProbability : Measure ℤ_[2]).IsAddHaarMeasure :=
  by
  change (Measure.addHaarMeasure dyadicUniv).IsAddHaarMeasure
  infer_instance

private theorem dyadicResidue_dist_le {s : ℕ} {a b : ℤ_[2]}
    (h : PadicInt.toZModPow s a = PadicInt.toZModPow s b) : dist a b ≤ (2 : ℝ) ^ (-(s : ℤ)) :=
  by
  have hmem : a - b ∈ RingHom.ker (PadicInt.toZModPow s) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow] at hmem
  simpa only [dist_eq_norm, Nat.cast_ofNat] using
    (PadicInt.norm_le_pow_iff_mem_span_pow (a - b) s).mpr hmem

private theorem dyadicResidue_eq_of_dist_le {s : ℕ} {a b : ℤ_[2]}
    (h : dist a b ≤ (2 : ℝ) ^ (-(s : ℤ))) : PadicInt.toZModPow s a = PadicInt.toZModPow s b :=
  by
  have hmem :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (a - b) s).mp
      (by simpa only [dist_eq_norm, Nat.cast_ofNat] using h)
  rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem

private theorem isOpen_dyadicResidue (s : ℕ) (d : ZMod (2 ^ s)) :
    IsOpen (PadicInt.toZModPow s ⁻¹' { d } : Set ℤ_[2]) :=
  by
  apply Metric.isOpen_iff.mpr
  intro a ha
  refine ⟨(2 : ℝ) ^ (-(s : ℤ)), by positivity, ?_⟩
  intro b hb
  exact (dyadicResidue_eq_of_dist_le (Metric.mem_ball.mp hb).le).trans ha

/-- Functions of a fixed number of residue digits are continuous. -/
theorem continuous_dyadicResidue (s : ℕ) (g : ZMod (2 ^ s) → ℝ) :
    Continuous (fun a : ℤ_[2] => g (PadicInt.toZModPow s a)) :=
  by
  refine Metric.continuous_iff.mpr fun a ε hε => ⟨(2 : ℝ) ^ (-(s : ℤ)), by positivity, ?_⟩
  intro b hb
  rw [dyadicResidue_eq_of_dist_le hb.le, dist_self]
  exact hε

/-- Every fiber of the original finite ring quotient has Haar mass 1/2ˢ. -/
theorem dyadicHaar_residue (s : ℕ) (d : ZMod (2 ^ s)) :
    (dyadicHaarProbability : Measure ℤ_[2]) (PadicInt.toZModPow s ⁻¹' { d }) =
      ((2 ^ s : ℕ) : ℝ≥0∞)⁻¹ :=
  by
  classical
  let μ : Measure ℤ_[2] := dyadicHaarProbability
  let f : ℤ_[2] →+* ZMod (2 ^ s) := PadicInt.toZModPow s
  have hsame (a : ZMod (2 ^ s)) : μ (f ⁻¹' { a }) = μ (f ⁻¹' {0}) :=
    by
    let b : ℤ_[2] := (a.val : ℕ)
    have hb : f b = a := (map_natCast f a.val).trans (ZMod.natCast_zmod_val _)
    have hpre : (fun x => -b + x) ⁻¹' (f ⁻¹' {0}) = f ⁻¹' { a } :=
      by
      ext x
      simp [hb, neg_add_eq_sub, sub_eq_zero]
    rw [← hpre]
    exact measure_preimage_add μ (-b) _
  have hsum :=
    sum_measure_preimage_singleton (μ := μ) (f := f) univ
      (fun a _ => (isOpen_dyadicResidue s a).measurableSet)
  rw [coe_univ, Set.preimage_univ, measure_univ] at hsum
  simp only [hsame, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsum
  change μ (f ⁻¹' { d }) = _
  rw [hsame]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (by simp)).mp
  have hreal := congrArg ENNReal.toReal hsum
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hreal
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div, eq_div_iff (by positivity)]
  linarith

/-- A continuous function on the compact two-adic integers is uniformly approximated by its
values on the least nonnegative representatives of one finite residue partition. -/
theorem dyadic_residue_approx {g : ℤ_[2] → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, ∀ a : ℤ_[2], |g a - g (((PadicInt.toZModPow s a).val : ℕ) : ℤ_[2])| ≤ ε :=
  by
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg) ε hε
  have ht : Tendsto (fun s : ℕ => ((2 : ℝ)⁻¹) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨s, hs⟩ := (eventually_atTop.mp (ht.eventually_lt_const hδ))
  refine ⟨s, fun a => ?_⟩
  let b : ℤ_[2] := ((PadicInt.toZModPow s a).val : ℕ)
  have hab : PadicInt.toZModPow s a = PadicInt.toZModPow s b :=
    by
    change _ = PadicInt.toZModPow s (Nat.cast _)
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdist : dist a b < δ :=
    (dyadicResidue_dist_le hab).trans_lt (by simpa [zpow_neg, inv_pow] using hs s le_rfl)
  exact (by simpa only [Real.dist_eq] using h hdist : |g a - g b| < ε).le

/--
The integral of a function determined by s digits is its arithmetic mean over the partition.
-/
theorem dyadicHaar_integral_residue (s : ℕ) (g : ZMod (2 ^ s) → ℝ) :
    ∫ a : ℤ_[2], g (PadicInt.toZModPow s a) ∂(dyadicHaarProbability : Measure ℤ_[2]) =
      (∑ d, g d) / ((2 ^ s : ℕ) : ℝ) :=
  by
  let : MeasurableSpace (ZMod (2 ^ s)) := ⊤
  let μ : Measure ℤ_[2] := dyadicHaarProbability
  let f : ℤ_[2] → ZMod (2 ^ s) := PadicInt.toZModPow s
  have hf : Measurable f := by
    intro S _
    rw [← Set.biUnion_preimage_singleton]
    exact
      S.toFinite.measurableSet_biUnion (fun d _ => (isOpen_dyadicResidue s d).measurableSet)
  have hmap :
    μ.map f =
      Measure.sum (fun d : ZMod (2 ^ s) => (((2 ^ s : ℕ) : ℝ≥0∞)⁻¹) • Measure.dirac d) :=
    by
    apply Measure.ext_of_singleton
    intro d
    rw [Measure.map_apply hf (measurableSet_singleton _), dyadicHaar_residue,
      Measure.sum_apply _ (measurableSet_singleton _)]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_apply, Set.mem_singleton_iff, mul_ite, mul_zero, tsum_ite_eq,
      Pi.one_apply, mul_one]
  rw [← integral_map hf.aemeasurable (measurable_of_finite g).aestronglyMeasurable, hmap,
    integral_sum_dirac (fun _ => by simp), tsum_fintype]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, ← mul_sum,
    div_eq_inv_mul]

/-- Continuity and full support of the original Haar measure identify the support of its
pushforward with the entire compact image. -/
theorem dyadicHaar_map_support {f : ℤ_[2] → ℝ} (hf : Continuous f) :
    ((dyadicHaarProbability.map f : ProbabilityMeasure ℝ) : Measure ℝ).support =
      Set.range f :=
  by
  let μ : Measure ℤ_[2] := dyadicHaarProbability
  change (μ.map f).support = Set.range f
  rw [Measure.support_eq_forall_isOpen]
  ext x
  constructor
  · intro hx
    by_contra h
    have hclosed := (isCompact_range hf).isClosed
    have hempty : f ⁻¹' (Set.range f)ᶜ = ∅ := by
      ext a
      simp
    have hpos := hx _ h hclosed.isOpen_compl
    rw [Measure.map_apply hf.measurable hclosed.isOpen_compl.measurableSet, hempty,
      measure_empty] at hpos
    exact (lt_irrefl _ hpos)
  · rintro ⟨a, rfl⟩ U ha hU
    rw [Measure.map_apply hf.measurable hU.measurableSet]
    exact (hU.preimage hf).measure_pos μ ⟨a, ha⟩

/-- A singleton germ has zero normalized Haar mass. -/
theorem dyadicHaar_singleton (a : ℤ_[2]) :
    (dyadicHaarProbability : Measure ℤ_[2]) { a } = 0 :=
  by
  let μ : Measure ℤ_[2] := dyadicHaarProbability
  have ht : Tendsto (fun s : ℕ => (((2 : ℝ≥0∞)⁻¹) ^ s)) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro s
  have hsub : { a } ⊆ (PadicInt.toZModPow s ⁻¹' {PadicInt.toZModPow s a} : Set ℤ_[2]) := by
    simp
  calc
    μ { a } ≤ μ (PadicInt.toZModPow s ⁻¹' {PadicInt.toZModPow s a}) := measure_mono hsub
    _ = _ := by rw [dyadicHaar_residue, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.inv_pow]

end U1.N5
