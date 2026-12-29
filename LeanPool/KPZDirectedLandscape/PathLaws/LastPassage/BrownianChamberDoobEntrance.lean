/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianChamberEntranceLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobSemigroup

/-! # Gaussian entrance law on the Brownian chamber -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace PathLaws

/-- The Gaussian coalescing entrance measure on the ascending chamber, with
    density from `gaussian_chamber_entrance_l1`. -/
noncomputable def brownianChamberEntranceMeasure (n : ℕ) (t : ℝ≥0) :
    Measure (BrownianChamber n) :=
  Measure.comap Subtype.val ((volume : Measure (Fin n → ℝ)).withDensity (fun y =>
    ENNReal.ofReal ((∏ j : Fin n, gaussianPDFReal 0 t (y j)) *
      (Matrix.vandermonde y).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ)))))))

/-- The entrance measure pushes forward to the restricted Gaussian density of
    `gaussian_chamber_entrance_l1`. -/
theorem brownianChamberEntranceMeasure_map (n : ℕ) (t : ℝ≥0) :
    (brownianChamberEntranceMeasure n t).map Subtype.val =
      ((volume : Measure (Fin n → ℝ)).withDensity (fun y =>
        ENNReal.ofReal ((∏ j : Fin n, gaussianPDFReal 0 t (y j)) *
          (Matrix.vandermonde y).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))))).restrict
              {y | StrictMono y} := by
  -- Mapping the subtype comap restricts the ambient density to the chamber.
  exact map_comap_subtypeVal (measurableSet_brownian_chamber n) _

/-- The Gaussian entrance measure has unit mass, by
    `gaussian_chamber_entrance_l1`. -/
theorem brownianChamberEntranceMeasure_isProbabilityMeasure (n : ℕ) (t : ℝ≥0)
    (ht : 0 < t) : IsProbabilityMeasure (brownianChamberEntranceMeasure n t) := by
  -- The ambient pushforward has the same total mass as the subtype measure.
  constructor
  have hm := congrArg (fun μ : Measure (Fin n → ℝ) => μ Set.univ)
    (brownianChamberEntranceMeasure_map n t)
  rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, withDensity_apply _
      (measurableSet_brownian_chamber n)] at hm
  rw [hm, ← ofReal_integral_eq_lintegral_ofReal (gaussian_chamber_entrance_l1 ht).1 ?_,
    (gaussian_chamber_entrance_l1 ht).2.1, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem (measurableSet_brownian_chamber n)] with y hy
  exact gaussian_chamber_entrance_nonneg ht y hy


/-- Bounded measurable tests pass to the Gaussian entrance density, using the
    domination in `exists_spaced_gaussian_chamber_majorant` and the limit in
    `tendsto_gaussian_chamber_entrance`. -/
theorem tendsto_spaced_gaussian_chamber_integral {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ y, ‖f y‖ ≤ C) :
    IntegrableOn (fun y : Fin n → ℝ => f y * ((∏ j : Fin n, gaussianPDFReal 0 t (y j)) *
      (Matrix.vandermonde y).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ)))))) {y | StrictMono y} ∧
    (∀ ε : ℝ, 0 < ε → IntegrableOn (fun y : Fin n → ℝ => f y *
      ((Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
        (Matrix.vandermonde y).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det)) {y | StrictMono y}) ∧
    Filter.Tendsto (fun ε : ℝ => ∫ y in {y : Fin n → ℝ | StrictMono y},
      f y * ((Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
        (Matrix.vandermonde y).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ y in {y : Fin n → ℝ | StrictMono y},
        f y * ((∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))))) := by
  let D := fun (ε : ℝ) (y : Fin n → ℝ) =>
    (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det *
      (Matrix.vandermonde y).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det
  let L := fun y : Fin n → ℝ =>
    (∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))
  let μ := volume.restrict {y : Fin n → ℝ | StrictMono y}
  refine ⟨(gaussian_chamber_entrance_l1 (n := n) ht).1.bdd_mul hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound), ?_, ?_⟩
  · intro ε hε
    exact (integral_spaced_gaussian_chamber_eq_one (n := n) ht hε).1.bdd_mul
      hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  change Filter.Tendsto (fun ε : ℝ => ∫ y, f y * D ε y ∂μ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ y, f y * L y ∂μ))
  obtain ⟨M, hM, _hMpos, hMbound⟩ := exists_spaced_gaussian_chamber_majorant (n := n) ht
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    exact ⟨hε, hε1.le⟩
  -- Dominate each weighted density by the integrable Gaussian envelope.
  apply tendsto_integral_filter_of_dominated_convergence (fun y => C * M y)
  · filter_upwards [hsmall] with ε hε
    exact hf.aestronglyMeasurable.mul
      (integral_spaced_gaussian_chamber_eq_one (n := n) ht hε.1).1.aestronglyMeasurable
  · filter_upwards [hsmall] with ε hε
    exact Filter.Eventually.of_forall (fun y => by
      rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul (hbound y) (hMbound ε hε.1 hε.2 y)
        (abs_nonneg _) hC))
  · exact (hM.const_mul C).integrableOn
  · -- The determinant limit remains valid after multiplication by a fixed test value.
    exact Filter.Eventually.of_forall (fun y =>
      (tendsto_gaussian_chamber_entrance y t ht).const_mul (f y))


private theorem chamber_integral_density {n : ℕ} (ν : Measure (BrownianChamber n))
    [IsFiniteMeasure ν] (ρ : (Fin n → ℝ) → ℝ)
    (hρ : IntegrableOn ρ {y | StrictMono y})
    (hρpos : ∀ y, StrictMono y → 0 ≤ ρ y)
    (hmap : ν.map Subtype.val =
      ((volume : Measure (Fin n → ℝ)).withDensity (fun y => ENNReal.ofReal (ρ y))).restrict
        {y | StrictMono y})
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ y, ‖f y‖ ≤ C) :
    Integrable (fun x => f x.val) ν ∧
    IntegrableOn (fun y => f y * ρ y) {y | StrictMono y} ∧
    (∫ x, f x.val ∂ν) = ∫ y in {y | StrictMono y}, f y * ρ y := by
  -- Bounded tests and the integrable density give the two integrability claims.
  refine ⟨Integrable.of_bound (hf.comp measurable_subtypeVal).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => hbound x.val)),
    hρ.bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound), ?_⟩
  -- Transfer the test to the ambient space and expand the restricted density.
  rw [← integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable, hmap,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      hρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f
      (measurableSet_brownian_chamber n)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_brownian_chamber n)] with y hy
  simp only [ENNReal.toReal_ofReal (hρpos y hy), smul_eq_mul, mul_comm]


/-- Bounded measurable chamber tests converge for the equally spaced Doob starts,
    by `tendsto_spaced_gaussian_chamber_integral` and
    `brownianChamberDoobKernel_map`. -/
theorem tendsto_brownianChamberDoobKernel_spaced_integral {n : ℕ} {t : ℝ≥0}
    (ht : 0 < t) (f : BrownianChamber n → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ y, ‖f y‖ ≤ C) :
    Integrable f (brownianChamberEntranceMeasure n t) ∧
    (∀ ε : {ε : ℝ // 0 < ε}, Integrable f (brownianChamberDoobKernel t
      ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)) ∧
    Filter.Tendsto (fun ε : {ε : ℝ // 0 < ε} => ∫ y, f y ∂brownianChamberDoobKernel t
      ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (∫ y, f y ∂brownianChamberEntranceMeasure n t)) := by
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure n t) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure n t ht
  let : IsMarkovKernel (brownianChamberDoobKernel (n := n) t) :=
    brownianChamberDoobKernel_isMarkov t
  -- Extend the subtype test by zero outside the measurable chamber.
  let F : (Fin n → ℝ) → ℝ := Function.extend Subtype.val f (fun _ => 0)
  have hF : Measurable F :=
    (MeasurableEmbedding.subtypeVal (measurableSet_brownian_chamber n)).measurable_extend
      hf measurable_const
  have hFeq (x : BrownianChamber n) : F x.val = f x :=
    Subtype.val_injective.extend_apply f (fun _ => 0) x
  have hFbound (y : Fin n → ℝ) : ‖F y‖ ≤ C := by
    by_cases hy : StrictMono y
    · rw [hFeq ⟨y, hy⟩]
      exact hbound ⟨y, hy⟩
    · dsimp only [F]
      rw [Function.extend_apply' f (fun _ => 0) y (by
        rintro ⟨x, hx⟩
        exact hy (hx ▸ x.property))]
      simpa only [norm_zero] using hC
  -- Transfer bounded tests through the subtype map and each exact density.
  have hentr := chamber_integral_density (brownianChamberEntranceMeasure n t) _
    (gaussian_chamber_entrance_l1 ht).1 (gaussian_chamber_entrance_nonneg ht)
    (brownianChamberEntranceMeasure_map n t) F hF C hFbound
  have hstart (ε : {ε : ℝ // 0 < ε}) := chamber_integral_density
    (brownianChamberDoobKernel t ⟨fun i : Fin n => ε.val * (i : ℝ),
      strictMono_spaced_start ε.property⟩) _
    (integral_spaced_gaussian_chamber_eq_one (n := n) ht ε.property).1
    (fun y hy => spaced_gaussian_chamber_density_nonneg ht ε.property y hy)
    (brownianChamberDoobKernel_map t ht _) F hF C hFbound
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hFeq] using hentr.1
  · intro ε
    simpa only [hFeq] using (hstart ε).1
  · -- Apply the ambient bounded-test convergence along positive spacings.
    have hlim := (tendsto_spaced_gaussian_chamber_integral ht F hF C hC hFbound).2.2.comp
      (Filter.tendsto_comap : Filter.Tendsto (Subtype.val : {ε : ℝ // 0 < ε} → ℝ)
        (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)))
    simp only [Function.comp_def] at hlim
    have heq (ε : {ε : ℝ // 0 < ε}) :
        (∫ y, f y ∂brownianChamberDoobKernel t
          ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩) =
        ∫ y, F y.val ∂brownianChamberDoobKernel t
          ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => (hFeq y).symm)
    have heq0 : (∫ y, f y ∂brownianChamberEntranceMeasure n t) =
        ∫ y, F y.val ∂brownianChamberEntranceMeasure n t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => (hFeq y).symm)
    simp_rw [heq, (hstart _).2.2, heq0, hentr.2.2]
    exact hlim


/-- The Gaussian entrance probabilities compose with the Vandermonde Doob
    kernel, by `brownianChamberDoobKernel_semigroup` and
    `tendsto_brownianChamberDoobKernel_spaced_integral` (DOV, Section `SS:brownian`). -/
theorem brownianChamberEntranceMeasure_comp {n : ℕ} (s q : ℝ≥0) (hs : 0 < s) :
    (brownianChamberDoobKernel q) ∘ₘ (brownianChamberEntranceMeasure n s) =
      brownianChamberEntranceMeasure n (s + q) := by
  let : IsMarkovKernel (brownianChamberDoobKernel (n := n) q) :=
    brownianChamberDoobKernel_isMarkov q
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure n s) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure n s hs
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure n (s + q)) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure n (s +
        q) (add_pos_of_pos_of_nonneg hs q.val_nonneg)
  let : Filter.NeBot (Filter.comap (Subtype.val : {ε : ℝ // 0 < ε} → ℝ)
      (nhdsWithin 0 (Set.Ioi 0))) :=
    Filter.comap_coe_neBot_of_le_principal (s := Set.Ioi (0 : ℝ))
      (l := nhdsWithin 0 (Set.Ioi 0)) inf_le_right
  -- Compare the two probability measures on every measurable chamber set.
  ext A hA
  let f : BrownianChamber n → ℝ := fun y => (brownianChamberDoobKernel q y A).toReal
  let g : BrownianChamber n → ℝ := A.indicator 1
  have hf : Measurable f := (Kernel.measurable_coe (brownianChamberDoobKernel q) hA).ennreal_toReal
  have hg : Measurable g := measurable_const.indicator hA
  have hfbound (y : BrownianChamber n) : ‖f y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : brownianChamberDoobKernel q y A ≤ 1 := by
      calc
        brownianChamberDoobKernel q y A ≤ brownianChamberDoobKernel q y Set.univ :=
          measure_mono (Set.subset_univ A)
        _ = 1 := measure_univ
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hle
  have hgbound (y : BrownianChamber n) : ‖g y‖ ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [g, hy]
  have hf_lim := (tendsto_brownianChamberDoobKernel_spaced_integral hs f hf 1
    (by norm_num) hfbound).2.2
  have hg_lim := (tendsto_brownianChamberDoobKernel_spaced_integral
    (add_pos_of_pos_of_nonneg hs q.val_nonneg) g hg 1 (by norm_num) hgbound).2.2
  -- The positive-start semigroup makes the approximating integrals equal.
  have heq (ε : {ε : ℝ // 0 < ε}) :
      (∫ y, f y ∂brownianChamberDoobKernel s
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩) =
      ∫ y, g y ∂brownianChamberDoobKernel (s + q)
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩ := by
    rw [integral_indicator_one hA, measureReal_def, brownianChamberDoobKernel_semigroup,
      Kernel.comp_apply, Measure.bind_apply hA (Kernel.aemeasurable _)]
    exact integral_toReal (Kernel.measurable_coe (brownianChamberDoobKernel q) hA).aemeasurable
      (Filter.Eventually.of_forall (fun y => lt_top_iff_ne_top.mpr (measure_ne_top _ _)))
  have hlim := tendsto_nhds_unique (hf_lim.congr' (Filter.Eventually.of_forall heq)) hg_lim
  -- Convert the two limiting real integrals back to finite set probabilities.
  rw [integral_indicator_one hA, measureReal_def] at hlim
  have hreal : (∫ y, f y ∂brownianChamberEntranceMeasure n s) =
      (((brownianChamberDoobKernel q) ∘ₘ (brownianChamberEntranceMeasure n s)) A).toReal := by
    rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
    exact integral_toReal (Kernel.measurable_coe (brownianChamberDoobKernel q) hA).aemeasurable
      (Filter.Eventually.of_forall (fun y => lt_top_iff_ne_top.mpr (measure_ne_top _ _)))
  rw [hreal] at hlim
  apply (ENNReal.toReal_eq_toReal_iff' ?_ (measure_ne_top _ _)).mp hlim
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono (fun y => by
    calc
      brownianChamberDoobKernel q y A ≤ brownianChamberDoobKernel q y Set.univ :=
        measure_mono (Set.subset_univ A)
      _ = 1 := measure_univ)) (by simp))

end PathLaws
