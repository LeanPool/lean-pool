/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.PhysicalFeatureBounds

/-! A countable pointwise feature exhaustion without a separate separability
API for the ambient measure's L². Every basis coefficient vanishing on a
countable dense set of observations vanishes everywhere by continuity. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate InnerProductSpace
namespace C182Rank
open U22V

theorem exists_active_feature_sequence {E ι Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [TopologicalSpace Y] [TopologicalSpace.SeparableSpace Y]
    (b : HilbertBasis ι ℂ E) (e : Y → E)
    (hc : ∀ j, Continuous (frameCoefficient b e j)) :
    ∃ J : ℕ → Finset ι, Monotone J ∧
      ∀ a c : Y, Tendsto (fun l => projectedObservation b e (J l) a c) atTop
        (𝓝 ⟪e a, e c⟫_ℂ) := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Y
  let φ := frameCoefficient b e
  let U := ⋃ y : D, Function.support (fun j => φ j (y : Y))
  have hsum (y : Y) : Summable (fun j => ‖φ j y‖^2) :=
    summable_of_sum_le (fun j => sq_nonneg _) (fun s => frameCoefficient_bessel b e s y)
  have hC : U.Countable := by
    let _ := hDc.to_subtype
    refine Set.countable_iUnion fun y => ?_
    have hs : Function.support (fun j => ‖φ j (y : Y)‖^2) =
        Function.support (fun j => φ j (y : Y)) := by
      ext j
      simp
    rw [← hs]
    exact (hsum (y : Y)).countable_support
  have hz (j : ι) (hj : j ∉ U) : φ j = 0 := by
    refine Continuous.ext_on hDd (hc j) continuous_const ?_
    intro y hy
    by_contra hy'
    exact hj (Set.mem_iUnion.mpr ⟨⟨y,hy⟩, hy'⟩)
  let _ := hC.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat U
  let L (l : ℕ) := (Finset.range l).preimage f hf.injOn
  let emb : U ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let J (l : ℕ) := (L l).map emb
  have hL : Tendsto L atTop atTop :=
    (tendsto_finset_preimage_atTop_atTop hf).comp tendsto_finset_range
  refine ⟨J, fun _ _ hn => Finset.map_subset_map.mpr (Finset.monotone_preimage hf
      (Finset.range_mono hn)), ?_⟩
  intro a c
  let g (j : ι) := conj (φ j a) * φ j c
  have hsg : HasSum g ⟪e a, e c⟫_ℂ := by
    simpa only [g, φ, frameCoefficient, inner_conj_symm] using
      b.hasSum_inner_mul_inner (e a) (e c)
  have hsup : Function.support g ⊆ U := by
    intro j hj
    by_contra hnot
    apply hj
    simp [g, hz j hnot]
  have hsU : HasSum (fun j : U => g j) ⟪e a, e c⟫_ℂ :=
    (hasSum_subtype_iff_of_support_subset hsup).2 hsg
  have hs : Tendsto (fun s : Finset U => ∑ j ∈ s, g j) atTop (𝓝 ⟪e a, e c⟫_ℂ) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hsU
  change Tendsto (fun l => ∑ j ∈ (L l).map emb, g j) atTop (𝓝 ⟪e a, e c⟫_ℂ)
  simp only [Finset.sum_map]
  exact hs.comp hL

theorem literal_spinObservation_det_sequential {d : ℕ} {ι : Type*} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (R θ : ℝ)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (probeMeasure S Ω))) :
    ∃ J : ℕ → Finset ι, Monotone J ∧ ∀ (n : ℕ) (v : Fin n → ApertureSite d),
      Tendsto (fun l => sampleDet
        (projectedObservation b (literalSpinObservationFeature S Ω hΩ R θ) (J l)) v)
        atTop (𝓝 (sampleDet (observationGram (probeMeasure S Ω) (spinApertureAmplitude R θ))
            v)) := by
  let e := literalSpinObservationFeature S Ω hΩ R θ
  obtain ⟨J, hmon, hJ⟩ := exists_active_feature_sequence b e
    (literal_spinCoefficient_continuous S Ω hΩ R θ b)
  refine ⟨J, hmon, ?_⟩
  intro n v
  have h : Tendsto (fun l => (Matrix.of fun i j => projectedObservation b e (J l) (v i) (v j)))
      atTop (𝓝 (Matrix.of fun i j => ⟪e (v i), e (v j)⟫_ℂ)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hJ (v i) (v j)
  simpa only [sampleDet, e, literal_spinObservation_inner, Function.comp_def, id_eq] using
    continuous_id.matrix_det.continuousAt.tendsto.comp h

end C182Rank
