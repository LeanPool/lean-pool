/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import LeanPool.KPZDirectedLandscape.FieldProbability.Chain.FiniteBound
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The countable-pair bound follows from the uniform finite estimate by monotone convergence. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

private theorem fieldPairSup_le_of_preserves_nndist {S T Ω : Type*}
    [MetricSpace S] [MetricSpace T] (f : S → T) (hf : Function.Injective f)
    (hd : ∀ x y, nndist (f x) (f y) = nndist x y)
    (U : T → Ω → ℝ) (p b : ℝ) (ω : Ω) :
    fieldPairSup (fun x => U (f x)) p b ω ≤ fieldPairSup U p b ω := by
  refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
  have hne : f x ≠ f y := fun h => hxy (hf h)
  refine le_iSup_of_le (f x) (le_iSup_of_le (f y) (le_iSup_of_le hne ?_))
  simp only [fieldPairMoment, hd, le_refl]

private theorem fieldPairSup_finset_mono {S Ω : Type*} [MetricSpace S]
    (U : S → Ω → ℝ) (p b : ℝ) :
    Monotone (fun s : Finset S => fieldPairSup (fun x : s => U x) p b) := by
  intro s t hst ω
  let f (x : s) : t := ⟨x, hst x.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : t => (z : S)) h)
  exact fieldPairSup_le_of_preserves_nndist f hf (fun _ _ => rfl) (fun x : t => U x) p b ω

private theorem fieldPairSup_eq_iSup_finset {S Ω : Type*} [MetricSpace S]
    (U : S → Ω → ℝ) (p b : ℝ) (s : ℕ → Finset S) (hs : Monotone s)
    (hcover : ∀ x : S, ∃ n, x ∈ s n) (ω : Ω) :
    fieldPairSup U p b ω = ⨆ n, fieldPairSup (fun x : s n => U x) p b ω := by
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
    obtain ⟨i, hi⟩ := hcover x
    obtain ⟨j, hj⟩ := hcover y
    let x' : s (max i j) := ⟨x, hs (le_max_left _ _) hi⟩
    let y' : s (max i j) := ⟨y, hs (le_max_right _ _) hj⟩
    have hne : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
    refine le_iSup_of_le (max i j) ?_
    exact le_iSup_of_le x' (le_iSup_of_le y' (le_iSup_of_le hne le_rfl))
  · exact iSup_le fun n =>
      fieldPairSup_le_of_preserves_nndist (fun x : s n => (x : S)) Subtype.val_injective
        (fun _ _ => rfl) U p b ω

private theorem lintegral_fieldPairSup_le_of_finset {S Ω : Type*}
    [MetricSpace S] [Countable S] [MeasurableSpace Ω] (μ : Measure Ω)
    (U : S → Ω → ℝ) (hU : ∀ x, Measurable (U x)) {p : ℝ} (hp : 0 ≤ p) (b : ℝ) (B : ℝ≥0∞)
    (hB : ∀ s : Finset S, ∫⁻ ω, fieldPairSup (fun x : s => U x) p b ω ∂μ ≤ B) :
    ∫⁻ ω, fieldPairSup U p b ω ∂μ ≤ B := by
  obtain ⟨s, hs, hcover⟩ := exists_fieldFinsetExhaustion S
  let F (n : ℕ) := fieldPairSup (fun x : s n => U x) p b
  have hm (n : ℕ) : Measurable (F n) := measurable_fieldPairSup (fun x : s n => hU x) hp b
  have hmono : Monotone F := (fieldPairSup_finset_mono U p b).comp hs
  calc
    _ = ∫⁻ ω, ⨆ n, F n ω ∂μ := lintegral_congr (fieldPairSup_eq_iSup_finset U p b s hs hcover)
    _ = ⨆ n, ∫⁻ ω, F n ω ∂μ := lintegral_iSup hm hmono
    _ ≤ _ := iSup_le fun n => hB (s n)

private theorem lintegral_fieldPairSup_finset_subtype_le {K Ω : Type*}
    [MetricSpace K] [BoundedSpace K] [MeasurableSpace Ω]
    (C₀ Δ : ℝ≥0) (hΔ : 0 < Δ) (Q q b : ℝ) (p : ℝ≥0)
    (hq : Q < q) (hq₀ : 0 ≤ q) (hp : 0 < p) (hb : 0 ≤ b) (hba : b < q - Q)
    (hdiam : Metric.diam (univ : Set K) = (Δ : ℝ))
    (hcover : ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ Metric.diam (univ : Set K) →
      ∃ v : Finset K, (v.card : ℝ) ≤ (C₀ : ℝ) * (r : ℝ) ^ (-Q) ∧
        ∀ x : K, ∃ y ∈ v, dist x y ≤ r)
    (μ : Measure Ω) (D : Set K) (U : D → Ω → ℝ) (A : ℝ≥0)
    (hU : ∀ x, Measurable (U x))
    (hA : ∀ x y, ∫⁻ ω, (↑(nndist (U x ω) (U y ω) ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(A * nndist x y ^ q) : ℝ≥0∞)) (s : Finset D) :
    ∫⁻ ω, fieldPairSup (fun x : s => U x) (p : ℝ) b ω ∂μ ≤
      (↑(A * fieldFinitePairBound C₀ Δ Q q b p) : ℝ≥0∞) := by
  let e : D ↪ K := ⟨Subtype.val, Subtype.val_injective⟩
  let t : Finset K := s.map e
  have ht (x : t) : (x : K) ∈ D := by
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp x.property
    exact hy ▸ y.property
  let g (x : t) : D := ⟨x, ht x⟩
  let f (x : s) : t := ⟨e x, Finset.mem_map.mpr ⟨x, x.property, rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (e.injective (congrArg (fun z : t => (z
    : K)) h))
  have hmono := fieldPairSup_le_of_preserves_nndist f hf (fun _ _ => rfl) (fun x => U (g x)) p b
  have hAt (x y : t) :
      ∫⁻ ω, (↑(nndist (U (g x) ω) (U (g y) ω) ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
        (↑(A * nndist x y ^ q) : ℝ≥0∞) :=
    hA (g x) (g y)
  exact (lintegral_mono hmono).trans
    (lintegral_fieldFinitePair_moment_le C₀ Δ hΔ Q q b p hq hq₀ hp hb hba
      hdiam hcover μ t (fun x => U (g x)) A (fun x => hU (g x)) hAt)

private theorem fieldPairSup_eq_zero_of_diam_zero {K Ω : Type*} [MetricSpace K] [BoundedSpace K]
    (hdiam : Metric.diam (univ : Set K) = 0) (D : Set K) (U : D → Ω → ℝ)
    (p b : ℝ) (ω : Ω) : fieldPairSup U p b ω = 0 := by
  refine le_antisymm (iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_) zero_le
  have hd : dist x y ≤ 0 := by
    rw [← hdiam]
    exact Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance) (mem_univ (x : K))
      (mem_univ (y : K))
  exact (hxy (dist_le_zero.mp hd)).elim

/-- The Hölder pair bound on a countable subset for measurable real coordinates. -/
theorem exists_countable_fieldPair_moment_le (C₀ Q : ℝ) (p : ℝ≥0) (q : ℝ) (β : ℝ≥0)
    (hC₀ : 0 < C₀) (hQ : 0 < Q) (hp : 0 < p) (hq : Q < q)
    (hβ : (β : ℝ) ∈ Ioo 0 ((q - Q) / (p : ℝ))) :
    ∃ B : ℝ → ℝ≥0, ∀ (K : Type*) [MetricSpace K] [BoundedSpace K],
      (∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ Metric.diam (univ : Set K) →
        ∃ s : Finset K, (s.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-Q) ∧
          ∀ x : K, ∃ y ∈ s, dist x y ≤ r) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (D : Set K),
        D.Countable → ∀ (U : D → Ω → ℝ) (A : ℝ≥0),
        (∀ x, Measurable (U x)) →
        (∀ x y : D, ∫⁻ ω, ENNReal.ofReal (dist (U x ω) (U y ω) ^ (p : ℝ)) ∂μ ≤
          ENNReal.ofReal ((A : ℝ) * dist x y ^ q)) →
        ∫⁻ ω, (⨆ (x : D) (y : D) (_ : x ≠ y), ENNReal.ofReal
          (dist (U x ω) (U y ω) ^ (p : ℝ) / dist x y ^ ((β : ℝ) * (p : ℝ)))) ∂μ ≤
          (A : ℝ≥0∞) * (B (Metric.diam (univ : Set K)) : ℝ≥0∞) := by
  let b := (β : ℝ) * (p : ℝ)
  let B (δ : ℝ) := fieldFinitePairBound C₀.toNNReal δ.toNNReal Q q b p
  refine ⟨B, ?_⟩
  intro K _ _ hcover Ω _ μ D hD U A hU hA
  let δ := Metric.diam (univ : Set K)
  have hc : (C₀.toNNReal : ℝ) = C₀ := Real.coe_toNNReal _ hC₀.le
  have hδ : 0 ≤ δ := Metric.diam_nonneg
  have hδcoe : (δ.toNNReal : ℝ) = δ := Real.coe_toNNReal _ hδ
  have hB : ∫⁻ ω, fieldPairSup U (p : ℝ) b ω ∂μ ≤ (↑(A * B δ) : ℝ≥0∞) := by
    rcases hδ.eq_or_lt with hz | hpos
    · simp only [fieldPairSup_eq_zero_of_diam_zero hz.symm, lintegral_zero]
      exact zero_le
    · have hδpos : 0 < δ.toNNReal := NNReal.coe_pos.mp (by rw [hδcoe]; exact hpos)
      have hpR : 0 < (p : ℝ) := NNReal.coe_pos.mpr hp
      have hb : 0 ≤ b := mul_nonneg hβ.1.le hpR.le
      have hba : b < q - Q := (lt_div_iff₀ hpR).mp hβ.2
      have hAn (x y : D) :
          ∫⁻ ω, (↑(nndist (U x ω) (U y ω) ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
            (↑(A * nndist x y ^ q) : ℝ≥0∞) := by
        simpa only [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_rpow, dist_nndist]
          using hA x y
      let _ : Countable D := hD.to_subtype
      exact lintegral_fieldPairSup_le_of_finset μ U hU hpR.le b _ fun s =>
        lintegral_fieldPairSup_finset_subtype_le C₀.toNNReal δ.toNNReal hδpos Q q b p
          hq (hQ.trans hq).le hp hb hba hδcoe.symm (by simpa only [hc] using hcover)
          μ D U A hU hAn s
  simpa only [fieldPairSup, fieldPairMoment_eq_ofReal, ENNReal.coe_mul, b] using hB

end KPZDirectedLandscape.FieldProbability
