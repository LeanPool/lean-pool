/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Intro.EnergySol.WellPosedness
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Paper.Pure.LemJh
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
import LeanPool.SolaUnique.Library.Common.Sobolev.DualLoads
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Pureprop: Step1 -/

public section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "mΩ" => volume.restrict (Ω : Set (Fin n → ℝ))

private theorem restrict_carrier (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (P : Problem) :
    volume.restrict (P.carrier Ω) = mΩ := by
  cases P with
  | dirichlet => rfl
  | neumann =>
    change volume.restrict (closure (Ω : Set (Fin n → ℝ))) = mΩ
    apply Measure.restrict_congr_set
    have hfr : volume (frontier (Ω : Set (Fin n → ℝ))) = 0 := by
      cases n with
      | zero => rw [X8_frontier_zero, measure_empty]
      | succ k =>
        obtain ⟨m, Ψ, A, hcov, hchart⟩ := exists_boundary_charts Ω hΩb hΩL
        have hnull (j : Fin m) :=
          X8_geom_frontier (hchart j).2.1 (by rw [(hchart j).1]; exact (hchart j).2.2.2.1)
        refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hnull)
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
        exact mem_iUnion.2 ⟨j, hj, hx⟩
    have hae : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), x ∉ frontier (Ω : Set (Fin n → ℝ)) :=
      ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using hfr)
    filter_upwards [hae] with x hx
    exact ⟨fun h => by
      by_contra hn
      exact hx ⟨h, by rwa [Ω.isOpen.interior_eq]⟩, fun h => subset_closure h⟩

private theorem carrier_measurable (P : Problem) : MeasurableSet (P.carrier Ω) := by
  cases P
  · exact Ω.isOpen.measurableSet
  · exact isClosed_closure.measurableSet

omit [Fact (1 ≤ p)] in
private theorem exists_sobolev_smooth_value
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ w : SobolevSpace Ω p, w.value =ᵐ[mΩ] φ := by
  obtain ⟨χ, hχ, hc, _, _, U, _, hU, _, hχone⟩ :=
    exists_smooth_cutoff_eq_one isOpen_univ hΩb.isCompact_closure (subset_univ _)
  obtain ⟨w, hw, _⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := p)
    (hχ.mul hφ) (hc.mul_right (f' := φ))
  refine ⟨w, hw.trans ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  change χ x * φ x = φ x
  rw [hχone x (hU (subset_closure hx)), one_mul]

private theorem bounded_density_isEnergyMeasure
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (P : Problem)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f ⊤ mΩ) :
    IsEnergyMeasure P Ω hΩb p
      ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f (x : Fin n → ℝ))) := by
  let m := volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))
  let fM : ↥(P.carrier Ω) → ℝ := f ∘ Subtype.val
  let σ : SignedMeasure ↥(P.carrier Ω) := m.withDensityᵥ fM
  have hm := carrier_measurable (Ω := Ω) P
  have he := MeasurableEmbedding.subtype_coe hm
  have hmmap : m.map Subtype.val = mΩ :=
    (map_comap_subtype_coe hm _).trans (restrict_carrier hΩb hΩL P)
  have : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hfi : Integrable fM m := by
    apply he.integrable_map_iff.mp
    rw [hmmap]
    exact hf.integrable le_top
  have hvar : σ.variation = m.withDensity (fun x => ‖fM x‖ₑ) :=
    Measure.variation_withDensityᵥ hfi
  obtain ⟨K, hK, hKbound⟩ := exists_integral_abs_le_Lp_norm hΩb.measure_lt_top.ne p
  let B := lpNorm f ⊤ mΩ
  refine ⟨B * K, fun φ hφ => ?_⟩
  have hφs : ContDiff ℝ ∞ φ := by
    cases P
    · exact hφ.1
    · exact hφ
  obtain ⟨w, hw⟩ := exists_sobolev_smooth_value (p := p) hΩb hφs
  have hφcont : Continuous (fun x : ↥(P.carrier Ω) => φ (x : Fin n → ℝ)) :=
    hφs.continuous.comp continuous_subtype_val
  have hcarrier : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) :=
    carrier_subset_closure P Ω
  obtain ⟨M, hM⟩ :=
    (hΩb.isCompact_closure.image hφs.continuous.norm).bddAbove
  have : IsFiniteMeasure σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation σ]
    infer_instance
  have hφi : σ.Integrable (fun x => φ (x : Fin n → ℝ)) :=
    Integrable.of_bound hφcont.aestronglyMeasurable M
      (ae_of_all _ fun x => hM ⟨(x : Fin n → ℝ), hcarrier x.2, rfl⟩)
  refine ⟨w, hw, hφi, ?_⟩
  have hB : 0 ≤ B := lpNorm_nonneg
  have hwint : Integrable (fun x => ‖φ x‖) mΩ :=
    ((Lp.memLp w.value).integrable (ENNReal.one_le_ofReal.2 Fact.out)).norm.congr (hw.fun_comp norm)
  have hmul : Integrable (fun x => ‖f x‖ * ‖φ x‖) mΩ :=
    hwint.mul_of_top_right hf.norm
  have hlin : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  calc
    |∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ| ≤ ∫ x, ‖φ (x : Fin n → ℝ)‖ ∂σ.variation := by
      rw [← Real.norm_eq_abs]
      refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlin
        (integral_nonneg fun _ => norm_nonneg _)
    _ = ∫ x, ‖f x‖ * ‖φ x‖ ∂mΩ := by
      rw [hvar]
      calc
        _ = ∫ x, ‖fM x‖ * ‖φ (x : Fin n → ℝ)‖ ∂m :=
          integral_withDensity_eq_integral_toReal_smul₀ hfi.aestronglyMeasurable.aemeasurable.eNorm
            (ae_of_all _ fun _ => ENNReal.coe_lt_top) _
        _ = _ := by
          rw [← hmmap, he.integral_map]
          rfl
    _ ≤ ∫ x, B * ‖φ x‖ ∂mΩ := by
      refine integral_mono_ae hmul (hwint.const_mul B) ?_
      filter_upwards [ae_le_lpNorm_exponent_top hf] with x hx
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = B * ∫ x, |w.value x| ∂mΩ := by
      rw [integral_const_mul]
      congr 1
      exact integral_congr_ae (by filter_upwards [hw] with x hx; rw [← hx, Real.norm_eq_abs])
    _ ≤ B * (K * ‖w‖) := mul_le_mul_of_nonneg_left
      ((hKbound w.value).trans (mul_le_mul_of_nonneg_left (sobolev_norm_value_le _) hK)) hB
    _ = B * K * ‖w‖ := (mul_assoc _ _ _).symm

/-- `pureprop#step1`: bounded densities give energy measures, and energy
solutions for the smooth discretizations form strict approximations with the prescribed data. -/
theorem pureprop.step1 (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (hbal : P = .neumann → lam Set.univ = 0)
    (g : PrescribedTrace P Ω hΩb hΩL p) :
    let datum : ((Fin n → ℝ) → ℝ) → SignedMeasure ↥(P.carrier Ω) := fun f =>
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f (x : Fin n → ℝ))
    let μ (h : ℝ) (hh : 0 < h) :=
      datum ((smoothMeasureDiscretization Ω hΩb h hh).1 P lam)
    let Prescribed : SobolevSpace Ω p → Prop :=
      match P, g with
      | .dirichlet, g => fun U => Submodule.Quotient.mk U = g
      | .neumann, _ => fun U => ∫ x in (Ω : Set (Fin n → ℝ)), U.value x = 0
    (∀ f, MemLp f ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      IsEnergyMeasure P Ω hΩb p (datum f)) ∧
    (∀ (h : ℝ) (hh : 0 < h), ∃ U : SobolevSpace Ω p,
      SatisfiesEnergyEquation P Ω hΩb hΩL p b (μ h hh) 0 U ∧ Prescribed U) ∧
    ∀ (h : ℕ → ℝ) (hh : ∀ i, 0 < h i), Tendsto h atTop (𝓝 0) →
      let μs : ℕ → SignedMeasure ↥(P.carrier Ω) := fun i => μ (h i) (hh i)
      ∀ U : ℕ → SobolevSpace Ω p,
        (∀ i, SatisfiesEnergyEquation P Ω hΩb hΩL p b (μs i) 0 (U i) ∧ Prescribed (U i)) →
        match P, lam, g, μs with
        | .dirichlet, lam, g, μs =>
          IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam 0 g μs 0 (fun _ => g) U
        | .neumann, lam, _, μs =>
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam 0 μs 0 U := by
  intro datum μ Prescribed
  let m := volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))
  have hJh := lem_Jh Ω hΩb hΩc hΩL P lam
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hdata (h : ℝ) (hh : 0 < h) :
      IsEnergyMeasure P Ω hΩb p (μ h hh) ∧ μ h hh Set.univ = lam Set.univ := by
    let J := (smoothMeasureDiscretization Ω hΩb h hh).1 P lam
    obtain ⟨hd, hc, _⟩ := (hJh.1 h hh).1
    obtain ⟨C, hC⟩ := hd.continuous.bounded_above_of_compact_support hc
    have hJmem : MemLp J ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      MemLp.of_bound hd.continuous.aestronglyMeasurable C (ae_of_all _ hC)
    refine ⟨bounded_density_isEnergyMeasure hΩb hΩL P J hJmem, ?_⟩
    have hm := carrier_measurable (Ω := Ω) P
    have hmmap : m.map Subtype.val = volume.restrict (Ω : Set (Fin n → ℝ)) :=
      (map_comap_subtype_coe hm _).trans (restrict_carrier hΩb hΩL P)
    have hi : Integrable (J ∘ Subtype.val) m := by
      apply (MeasurableEmbedding.subtype_coe hm).integrable_map_iff.mp
      rw [hmmap]
      exact hJmem.integrable le_top
    calc
      _ = ∫ x, J (x : Fin n → ℝ) ∂m := by
        change m.withDensityᵥ (J ∘ Subtype.val) Set.univ = _
        rw [withDensityᵥ_apply hi MeasurableSet.univ, Measure.restrict_univ]
        rfl
      _ = ∫ x, J x ∂volume.restrict (Ω : Set (Fin n → ℝ)) := by
        rw [← hmmap, (MeasurableEmbedding.subtype_coe hm).integral_map]
      _ = _ := (hJh.1 h hh).2.2.1
  obtain ⟨ν, Λ, hν, hνΛ, hbstruct, _⟩ := hb
  have hgrow : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
    filter_upwards [hbstruct.2.2.2.2] with x hx z z₁ z₂
    exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hbstruct.2.2.2.1)), (hx z z₁ z₂).2⟩
  have hwell := energy_sol.well_posedness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ b hbstruct.1 hgrow
  refine ⟨bounded_density_isEnergyMeasure hΩb hΩL P, ?_, ?_⟩
  · intro h hh
    cases P with
    | dirichlet => exact (hwell.1 (μ h hh) (hdata h hh).1 0 g).exists
    | neumann =>
      have hbalanced : IsNeumannBalanced Ω hΩb p (μ h hh) 0 := by
        simp only [IsNeumannBalanced, zero_apply, add_zero, (hdata h hh).2, hbal rfl]
      obtain ⟨U, hU⟩ := ((hwell.2 (μ h hh) (hdata h hh).1 0).2 hbalanced).1.exists
      exact ⟨U, hU.2, hU.1⟩
  · intro h hh hlim μs U hU
    have hstrict : IsStrictlyConvergent P Ω hΩb μs lam := (hJh.2 h hh hlim).2.2
    have henergy (i : ℕ) : IsEnergyMeasure P Ω hΩb p (μs i) := (hdata (h i) (hh i)).1
    cases P with
    | dirichlet => exact ⟨henergy, hU, hstrict, tendsto_const_nhds, tendsto_const_nhds⟩
    | neumann =>
      have hbalanced (i : ℕ) : IsNeumannBalanced Ω hΩb p (μs i) 0 := by
        change IsNeumannBalanced Ω hΩb p (μ (h i) (hh i)) 0
        simp only [IsNeumannBalanced, zero_apply, add_zero, (hdata (h i) (hh i)).2, hbal rfl]
      exact ⟨henergy, fun i => (hU i).1, hstrict, tendsto_const_nhds, hbalanced, fun i => (hU i).2⟩

end PLaplace.Paper

end
