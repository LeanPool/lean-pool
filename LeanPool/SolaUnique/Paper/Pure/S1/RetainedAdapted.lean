/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.S1
import LeanPool.SolaUnique.Paper.Pure.Separation.Neighborhoods.Spec
import Mathlib.Topology.Order.Bornology

/-!
# The retained densities are adapted (`S1#retained-adapted`)

In the paper: "The retained densities of Lemma `lem:separation` (sp2) are adapted to
the measure `λ̂` constructed there."

The separated measure `λ̂` is given by its pieces `λ̂ⁱ` on the compact sets `Kⁱ`
(`IsSeparatedMeasure`, the target of `lem_separation`), and `b = A + E` is the centered field with
recession rate of the subsection, which `IsAdaptedSequence` carries. The retained
densities `f̂_j` are given by the properties that (sp2) of `lem_separation` asserts of them alone,
written as there: `f̂_j ∈ L^∞(Ω)` with compact support in `Ω`, `∫_Ω f̂_j dx = 0` in the Neumann
problem (from (a)), the sign and support conditions (b), and the convergence (c) on the
`𝒩ⁱ = separationNbhd`. The comparison with the original densities `f_j` in (a) and the strict
convergence `f̂_j dx → λ̂` in (c) are not needed and are left out. The conclusion is that `f̂` is
adapted to `λ̂`: (S1), (S2), (S3) (`IsAdaptedSequence`).
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace PLaplace.Paper

open Classical in
/-- `S1#retained-adapted`: densities `f̂_j` with the properties of the
retained densities of `lem_separation` (sp2) are adapted to the separated measure `λ̂`. -/
theorem S1.retained_adapted {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lamHat : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lamHat)
    (fHat : ℕ → (Fin n → ℝ) → ℝ)
    (hmem : ∀ j, MemLp (fHat j) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hsupp : ∀ j, ∃ C : Set (Fin n → ℝ), IsCompact C ∧ C ⊆ Ω ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ C → fHat j x = 0)
    -- (a), the mean
    (hmean : P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), fHat j x = 0)
    -- (b)
    (hsign : ∀ i j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      x ∈ Subtype.val '' separationNbhd P Ω K hsep.compact hsep.disjoint i →
        0 ≤ separationSign i * fHat j x)
    (hvanish : ∀ δ : ℝ, 0 < δ → ∃ jδ : ℕ, ∀ j, jδ ≤ j →
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        (∀ i, ENNReal.ofReal δ ≤ ⨅ y ∈ K i, ENNReal.ofReal (len (x - (y : Fin n → ℝ)))) →
          fHat j x = 0)
    -- (c)
    (hconv : ∀ (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) (i : Fin 4),
      Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)) ∩
          Subtype.val '' separationNbhd P Ω K hsep.compact hsep.disjoint i,
          (if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then φ ⟨x, hx⟩ else 0) *
            (separationSign i * fHat j x))
        atTop
        (𝓝 (∫ y, φ ⟨y, carrier_subset_closure P Ω y.2⟩
          ∂(lamHat i : Measure ↥(P.carrier Ω))))) :
    IsAdaptedSequence p hp hpn P Ω hΩb b hb K lamHat hsep fHat := by
  classical
  refine ⟨hmem, hsupp, ?_, hmean, hsign, hvanish, fun i φ => hconv φ i⟩
  let μ : Measure (Fin n → ℝ) := volume.restrict (Ω : Set (Fin n → ℝ))
  let N := separationNbhd P Ω K hsep.compact hsep.disjoint
  let S : Fin 4 → Set (Fin n → ℝ) := fun i =>
    (Ω : Set (Fin n → ℝ)) ∩ Subtype.val '' N i
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have hcarrier : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact hΩm
    · exact isClosed_closure.measurableSet
  have hΩcarrier : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P
    · exact subset_rfl
    · exact subset_closure
  have hN := separationNbhd_spec P Ω K hsep.compact hsep.disjoint
  have hS : ∀ i, MeasurableSet (S i) := fun i =>
    hΩm.inter ((MeasurableEmbedding.subtype_coe hcarrier).measurableSet_image.mpr
      (hN.2.1 i).measurableSet)
  have hdisjoint : Pairwise (Function.onFun Disjoint S) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    rintro x ⟨_, y, hy, rfl⟩ ⟨_, z, hz, heq⟩
    exact Set.disjoint_left.mp (hN.2.2 hik) hy ((Subtype.ext heq : z = y) ▸ hz)
  have hrestrict (i : Fin 4) : μ.restrict (S i) = volume.restrict (S i) :=
    Measure.restrict_restrict_of_subset Set.inter_subset_left
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hint (j : ℕ) : Integrable (fHat j) μ :=
    (hmem j).integrable le_top
  -- With the test function 1, each signed integral is a local L¹ norm.
  have hlocal (i : Fin 4) :
      Tendsto (fun j => ∫ x in S i, ‖fHat j x‖ ∂μ) atTop
        (𝓝 (∫ _ : ↥(P.carrier Ω), (1 : ℝ) ∂(lamHat i : Measure ↥(P.carrier Ω)))) := by
    refine (hconv 1 i).congr fun j => ?_
    rw [hrestrict i]
    change (∫ x in S i, (if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then
      (1 : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) ⟨x, hx⟩ else 0) *
        (separationSign i * fHat j x)) = ∫ x in S i, ‖fHat j x‖
    apply integral_congr_ae
    rw [← hrestrict i]
    filter_upwards [ae_restrict_mem (hS i), ae_restrict_of_ae (hsign i j)] with x hx hsignx
    rw [dite_eq_left (subset_closure hx.1), ContinuousMap.one_apply, one_mul]
    calc
      separationSign i * fHat j x = ‖separationSign i * fHat j x‖ :=
        (Real.norm_of_nonneg (hsignx hx.2)).symm
      _ = ‖fHat j x‖ := by
        by_cases hi : i = 0 ∨ i = 2
        · simp only [separationSign, ite_eq_left hi, one_mul]
        · simp only [separationSign, ite_eq_right hi, neg_one_mul, norm_neg]
  -- The support is eventually contained in the union of the neighborhoods.
  have hgap : 0 < separationGap P Ω K hsep.compact hsep.disjoint / 3 :=
    ENNReal.div_pos hN.1.ne' ENNReal.ofNat_ne_top
  obtain ⟨ε, hεpos, hεlt⟩ := exists_between hgap
  have hεfinite : ε ≠ ⊤ := hεlt.ne_top
  obtain ⟨J, hJ⟩ := hvanish ε.toReal (ENNReal.toReal_pos hεpos.ne' hεfinite)
  have htail : ∀ᶠ j in atTop,
      (∑ i, ∫ x in S i, ‖fHat j x‖ ∂μ) = ∫ x, ‖fHat j x‖ ∂μ := by
    filter_upwards [eventually_ge_atTop J] with j hj
    rw [← integral_iUnion_fintype hS hdisjoint (fun i => (hint j).norm.integrableOn),
      ← integral_indicator (MeasurableSet.iUnion hS)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩm, hJ j hj] with x hx hzero
    by_cases hU : x ∈ ⋃ i, S i
    · exact Set.indicator_of_mem hU _
    · rw [Set.indicator_of_notMem hU]
      have hfar (i : Fin 4) :
          ENNReal.ofReal ε.toReal ≤ ⨅ y ∈ K i, ENNReal.ofReal (len (x - (y : Fin n → ℝ))) := by
        rw [ENNReal.ofReal_toReal hεfinite]
        apply le_of_not_gt
        intro hnear
        have hmemN : (⟨x, hΩcarrier hx⟩ : ↥(P.carrier Ω)) ∈ N i := hnear.trans hεlt
        exact hU (Set.mem_iUnion.mpr ⟨i, hx, ⟨_, hmemN, rfl⟩⟩)
      rw [hzero hfar, norm_zero]
  have htotal :
      Tendsto (fun j => ∫ x, ‖fHat j x‖ ∂μ) atTop
        (𝓝 (∑ i, ∫ _ : ↥(P.carrier Ω), (1 : ℝ) ∂(lamHat i : Measure ↥(P.carrier Ω)))) :=
    (tendsto_finsetSum Finset.univ fun i _ => hlocal i).congr' htail
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ htotal).bddAbove
  change (⨆ j, eLpNorm (fHat j) 1 μ) < ⊤
  refine lt_of_le_of_lt (b := ENNReal.ofReal M) (iSup_le fun j => ?_) ENNReal.ofReal_lt_top
  rw [eLpNorm_one_eq_lintegral_eNorm (hint j).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hint j)]
  exact ENNReal.ofReal_le_ofReal (hM (Set.mem_range_self j))

end PLaplace.Paper

end
