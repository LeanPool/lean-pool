/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.S1
public import LeanPool.SolaUnique.Paper.Pure.Separation.Neighborhoods.Spec
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import LeanPool.SolaUnique.Frozen.Definitions
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Patch: Whole Weak -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Function

namespace PLaplace.Paper

private theorem integral_density {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f φ : X → ℝ} (hf : Integrable f μ) (hφ : Measurable φ)
    (hC : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂<•(μ.withDensityᵥ f)) = ∫ x, φ x * f x ∂μ := by
  obtain ⟨C, hC⟩ := hC
  let μp := μ.withDensity (fun x => ENNReal.ofReal (f x))
  let μn := μ.withDensity (fun x => ENNReal.ofReal (-f x))
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hf.2
  have : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hp : μp.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  have hn : μn.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf]
  rw [VectorMeasure.integral_sub_vectorMeasure hp hn, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  dsimp only [μp, μn]
  rw [
    integral_withDensity_eq_integral_toReal_smul₀ hf.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀
      (f := fun x => ENNReal.ofReal (-f x)) hf.1.aemeasurable.neg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  have hi (g : X → ℝ) (hg : Integrable g μ) :
      Integrable (fun x => (ENNReal.ofReal (g x)).toReal * φ x) μ := by
    have hg' := hg.1.aemeasurable.ennreal_ofReal
    have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)) :=
      isFiniteMeasure_withDensity_ofReal hg.2
    have hfin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≠ ⊤ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
      exact measure_ne_top _ _
    exact (integrable_toReal_of_lintegral_ne_top hg' hfin).mul_bdd
      hφ.aestronglyMeasurable (Eventually.of_forall hC)
  rw [← integral_sub (hi f hf) (hi (fun x => -f x) hf.neg)]
  congr 1
  ext x
  by_cases h : 0 ≤ f x
  · simp [ENNReal.toReal_ofReal', max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_comm]
  · have h' := le_of_lt (lt_of_not_ge h)
    simp [ENNReal.toReal_ofReal', max_eq_right h', max_eq_left (neg_nonneg.mpr h'), mul_comm]

/-- `lem:patch#whole-weak`: before folding, the adapted
densities converge weakly against every continuous function on the whole closure. The same
summation of (S3) applies in the Dirichlet case, with the limit pushed from `Ω` to its closure. -/
theorem lem_patch.whole_weak {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < n) (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    (I : ℕ) (f : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep (f ι)) :
    ∀ ι (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(((volume.restrict (Ω : Set (Fin n → ℝ))).comap
        (Subtype.val : ↥(closure (Ω : Set (Fin n → ℝ))) → (Fin n → ℝ))).withDensityᵥ
          (fun x => f ι j (x : Fin n → ℝ)))) atTop
        (𝓝 (∫ᵛ x, φ x ∂<•((separatedCombination P Ω lam).map
          (Set.inclusion (carrier_subset_closure P Ω))))) := by
  classical
  intro ι φ
  let X := Fin n → ℝ
  let W := (Ω : Set X)
  let Z := closure W
  let N := separationNbhd P Ω K hsep.compact hsep.disjoint
  let D : Fin 4 → Set X := fun i => W ∩ Subtype.val '' N i
  let μ := (volume : Measure X).restrict W
  let e : ↥(P.carrier Ω) → Z := Set.inclusion (carrier_subset_closure P Ω)
  let ψ : X → ℝ := fun x => if hx : x ∈ Z then φ ⟨x, hx⟩ else 0
  have hZ : IsCompact Z := hΩb.isCompact_closure
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hZ.measure_lt_top⟩
  have hcarrier : MeasurableSet (P.carrier Ω : Set X) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hN := separationNbhd_spec P Ω K hsep.compact hsep.disjoint
  have hDm : ∀ i, MeasurableSet (D i) := fun i =>
    Ω.isOpen.measurableSet.inter
      ((MeasurableEmbedding.subtypeVal hcarrier).measurableSet_image'
        ((hN.2.1 i).measurableSet))
  have hDd : Pairwise (Disjoint on D) := by
    intro i l hil
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := hx.2
    obtain ⟨z, hz, hz'⟩ := hx'.2
    have heq : z = y := Subtype.ext hz'
    exact Set.disjoint_left.mp (hN.2.2 hil) hy (heq ▸ hz)
  have he : MeasurableEmbedding e := by
    have hh := MeasurableEmbedding.subtypeVal hcarrier
    refine ⟨Set.inclusion_injective _, measurable_inclusion _, ?_⟩
    intro s hs
    have heq : e '' s = (Subtype.val : Z → X) ⁻¹' (Subtype.val '' s) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, hz'⟩
        exact ⟨z, hz, Subtype.ext hz'⟩
    rw [heq]
    exact measurable_subtypeVal (hh.measurableSet_image' hs)
  have hΨ : Measurable ψ := by
    have h := (MeasurableEmbedding.subtypeVal hZ.isClosed.measurableSet).measurable_extend
      φ.continuous.measurable (measurable_const (a := (0 : ℝ)))
    convert h using 1
    ext x
    by_cases hx : x ∈ Z
    · simpa only [ψ, dite_eq_left hx] using
        (Subtype.val_injective.extend_apply φ (fun _ => 0) (⟨x, hx⟩ : Z)).symm
    · rw [Function.extend_apply' _ _]
      · simp [ψ, hx]
      · rintro ⟨y, rfl⟩
        exact hx y.property
  obtain ⟨C, hC⟩ := (isCompact_range φ.continuous).isBounded.exists_norm_le
  have hφC : ∀ x, ‖φ x‖ ≤ C := fun x => hC _ (mem_range_self x)
  have hψC : ∀ x, ‖ψ x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ Z
    · simpa only [ψ, dite_eq_left hx] using (hφC ⟨x, hx⟩).trans (le_max_left C 0)
    · simp [ψ, hx]
  have hμ : μ.restrict Z = μ :=
    Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem Ω.isOpen.measurableSet).mono
      fun _ hx => subset_closure hx)
  have hfin : ∀ j, Integrable (f ι j) μ :=
    fun j => MemLp.integrable le_top ((hf ι).memLp j)
  have hleft (j : ℕ) :
      (∫ᵛ x : Z, φ x ∂<•((μ.comap (Subtype.val : Z → X)).withDensityᵥ
        (fun x => f ι j (x : X)))) = ∫ x, ψ x * f ι j x ∂μ := by
    have hmap := (MeasurableEmbedding.subtypeVal hZ.isClosed.measurableSet).map_comap μ
    rw [Subtype.range_coe, hμ] at hmap
    have hj : Integrable (fun x : Z => f ι j (x : X)) (μ.comap Subtype.val) :=
      (MeasurableEmbedding.subtypeVal hZ.isClosed.measurableSet).integrable_map_iff.mp
        (by rw [hmap]; exact hfin j)
    rw [integral_density hj φ.continuous.measurable ⟨C, hφC⟩]
    calc
      _ = ∫ x, ψ x * f ι j x ∂(μ.comap (Subtype.val : Z → X)).map Subtype.val := by
        rw [(MeasurableEmbedding.subtypeVal hZ.isClosed.measurableSet).integral_map]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by simp [ψ, x.property]
      _ = _ := by rw [hmap]
  have hright :
      (∫ᵛ x : Z, φ x ∂<•((separatedCombination P Ω lam).map e)) =
        ∑ i, separationSign i * ∫ y, φ (e y) ∂(lam i : Measure ↥(P.carrier Ω)) := by
    rw [he.integral_map_vectorMeasure, separatedCombination,
      VectorMeasure.integral_finsetSum_vectorMeasure]
    · simp only [VectorMeasure.integral_smul_vectorMeasure,
        VectorMeasure.integral_toSignedMeasure, smul_eq_mul]
    · intro i _
      apply VectorMeasure.Integrable.smul_vectorMeasure
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
      exact Integrable.of_bound (φ.continuous.measurable.comp he.measurable).aestronglyMeasurable
        C (Eventually.of_forall fun x => hφC (e x))
  have hδ₀ : 0 < separationGap P Ω K hsep.compact hsep.disjoint / 3 :=
    ENNReal.div_pos hN.1.ne' (by norm_num)
  obtain ⟨d, hd0, hd⟩ := exists_between hδ₀
  have hdtop : d < ⊤ := hd.trans_le le_top
  obtain ⟨J, hJ⟩ := (hf ι).support d.toReal (ENNReal.toReal_pos hd0.ne' hdtop.ne)
  have hsum : ∀ᶠ j in atTop,
      (∫ x, ψ x * f ι j x ∂μ) =
      ∑ i, separationSign i * ∫ x in D i, ψ x * (separationSign i * f ι j x) := by
    filter_upwards [eventually_ge_atTop J] with j hj
    have hint : Integrable (fun x => ψ x * f ι j x) μ := by
      simpa only [mul_comm] using (hfin j).mul_bdd hΨ.aestronglyMeasurable
        (Eventually.of_forall hψC)
    have hmem : ∀ᵐ x ∂μ, x ∈ W := ae_restrict_mem Ω.isOpen.measurableSet
    have hz : ∀ᵐ x ∂μ, x ∉ ⋃ i, D i → ψ x * f ι j x = 0 := by
      filter_upwards [hmem, hJ j hj] with x hx hzero hnot
      have hc : x ∈ (P.carrier Ω : Set X) := by
        cases P
        · exact hx
        · exact subset_closure hx
      have hfzero := hzero fun i => by
        rw [ENNReal.ofReal_toReal hdtop.ne]
        refine le_of_not_gt fun hlt => hnot (mem_iUnion.mpr ⟨i, hx, ?_⟩)
        exact ⟨⟨x, hc⟩, hlt.trans hd, rfl⟩
      simp [hfzero]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz,
      integral_iUnion_fintype hDm hDd (fun i => hint.integrableOn)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    rw [Measure.restrict_restrict (hDm i), inter_eq_left.mpr (fun x hx => by
      change x ∈ W ∩ Subtype.val '' N i at hx
      exact hx.1)]
    congr 1
    ext x
    by_cases h : i = 0 ∨ i = 2 <;> simp [separationSign, h]
  rw [funext hleft, hright]
  refine (tendsto_finsetSum _ (fun i _ =>
    tendsto_const_nhds.mul ((hf ι).convergence i φ))).congr' ?_
  filter_upwards [hsum] with j hj using hj.symm


/-- An energy equation with zero load gives a continuous energy pairing for its datum. -/
theorem carrier_density_energy {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ζ : SignedMeasure ↥(P.carrier Ω)) (U : SobolevSpace Ω p)
    (hU : SatisfiesEnergyEquation P Ω hΩb hΩL p b ζ 0 U) :
    IsEnergyMeasure P Ω hΩb p ζ := by
  obtain ⟨L, hL, _⟩ := hU
  let ns : NormedSpace ℝ ↥(P.testSubmodule Ω p) := SubmoduleClass.toNormedSpace (P.testSubmodule
      Ω p)
  obtain ⟨C, _, hC⟩ := @ContinuousLinearMap.bound _ _ _ _ _ _ _ _ ns _ _ _ L
  refine ⟨C, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hi, hEq⟩ := hL φ hφ
  refine ⟨w, hw, hi, ?_⟩
  rw [← hEq, ← Real.norm_eq_abs]
  exact hC w

/-- Each compact carrier is contained in its separation neighborhood. -/
theorem intersect_source_neighborhood {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Disjoint on K)) (l : Fin 4) :
    K l ⊆ separationNbhd P Ω K hK hdisj l := by
  intro x hx
  have hp := (separationNbhd_spec P Ω K hK hdisj).1
  change (⨅ y ∈ K l, ENNReal.ofReal (len ((x : Fin n → ℝ) - (y : Fin n → ℝ)))) <
    separationGap P Ω K hK hdisj / 3
  calc
    _ ≤ ENNReal.ofReal (len ((x : Fin n → ℝ) - (x : Fin n → ℝ))) := iInf₂_le x hx
    _ = 0 := by rw [sub_self, ← norm_toLp_eq_len, WithLp.toLp_zero, norm_zero, ENNReal.ofReal_zero]
    _ < _ := ENNReal.div_pos hp.ne' (by norm_num)
end PLaplace.Paper

end
