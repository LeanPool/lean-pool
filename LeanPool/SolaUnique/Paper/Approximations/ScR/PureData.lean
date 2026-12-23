/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsStrictlyConvergent
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import LeanPool.SolaUnique.Library.Common.Sobolev.DualLoads

/-! # Sc R: Pure Data -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported ContDiff

namespace PLaplace.Paper

private theorem signed_integrable_of_bound {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    σ.Integrable g := by
  have : IsFiniteMeasure σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

private theorem integral_density {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    (μ.withDensityᵥ f).Integrable g ∧
    ∫ᵛ x, g x ∂<•(μ.withDensityᵥ f) = ∫ x, f x * g x ∂μ := by
  have hp := isFiniteMeasure_withDensity_ofReal hf.2
  have hm := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hp' := signed_integrable_of_bound (μ.withDensity (fun x => ENNReal.ofReal (f
      x))).toSignedMeasure hg hC
  have hm' := signed_integrable_of_bound (μ.withDensity (fun x => ENNReal.ofReal (-f
      x))).toSignedMeasure hg hC
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf]
  refine ⟨hp'.sub_vectorMeasure hm', ?_⟩
  rw [VectorMeasure.integral_sub_vectorMeasure hp' hm', VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure,
    integral_withDensity_eq_integral_toReal_smul₀
        hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀
      (f := fun x => ENNReal.ofReal (-f x)) hf.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpI := hf.pos_part.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hC)
  have hmI : Integrable (fun x => max (-f x) 0 * g x) μ :=
    hf.neg_part.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hC)
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  rw [← integral_sub hpI hmI]
  congr 1
  funext x
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

private theorem carrier_bounded_measurable {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    IsCompact (closure (Ω : Set (Fin n → ℝ))) ∧ MeasurableSet (P.carrier Ω) ∧
      P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
  refine ⟨hΩb.isCompact_closure, ?_⟩
  cases P
  · exact ⟨Ω.isOpen.measurableSet, subset_closure⟩
  · exact ⟨isClosed_closure.measurableSet, le_rfl⟩

private theorem energy_add_density {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (σ : SignedMeasure ↥(P.carrier Ω)) (hσ : IsEnergyMeasure P Ω hΩb p σ)
    (f : (Fin n → ℝ) → ℝ) (hf : Problem.dirichlet.IsSmoothTest Ω f) :
    IsEnergyMeasure P Ω hΩb p
      (σ + (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨c, hc⟩ := hσ
  obtain ⟨K, hK₀, hK⟩ := exists_integral_abs_le_Lp_norm hΩb.measure_lt_top.ne p
  obtain ⟨B, hB⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2.1
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨hcompact, hC, hsub⟩ := carrier_bounded_measurable P Ω hΩb
  let μ := volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))
  have hfI : Integrable (fun x : ↥(P.carrier Ω) => f x) μ :=
    (integrableOn_iff_comap_subtypeVal hC).1
      (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).integrableOn
  refine ⟨c + B * K, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hσI, hσb⟩ := hc φ hφ
  have hφc : Continuous φ := by
    cases P
    · exact hφ.1.continuous
    · exact (show ContDiff ℝ ∞ φ from hφ).continuous
  obtain ⟨C, hCφ⟩ := hcompact.bddAbove_image hφc.norm.continuousOn
  obtain ⟨hφI, hφeq⟩ := integral_density (g := fun x : ↥(P.carrier Ω) => φ x) hfI
    (hφc.measurable.comp measurable_subtype_coe) (fun x => hCφ ⟨x, hsub x.property, rfl⟩)
  have hdensity : ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(μ.withDensityᵥ (fun x => f x)) =
      ∫ x in (Ω : Set (Fin n → ℝ)), f x * w.value x := by
    rw [hφeq, integral_subtype_comap hC (fun x => f x * φ x)]
    have hzero (x : Fin n → ℝ) (hx : x ∉ (Ω : Set (Fin n → ℝ))) : f x * φ x = 0 := by
      have hfzero : f x = 0 := Function.notMem_support.mp fun hx' =>
        hx (hf.2.2 (subset_tsupport _ hx'))
      rw [hfzero, zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hzero x (by
      intro hxΩ
      exact hx (show x ∈ P.carrier Ω from by
        cases P with
        | dirichlet => exact hxΩ
        | neumann => exact subset_closure hxΩ))),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact integral_congr_ae (hw.symm.mono fun x hx => congrArg (f x * ·) hx)
  refine ⟨w, hw, hσI.add_vectorMeasure hφI, ?_⟩
  rw [VectorMeasure.integral_add_vectorMeasure hσI hφI, hdensity]
  have hwI := (Lp.memLp w.value).integrable (ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ p))
  have hb : |∫ x in (Ω : Set (Fin n → ℝ)), f x * w.value x| ≤ B * K * ‖w‖ := by
    calc
      _ = ‖∫ x in (Ω : Set (Fin n → ℝ)), f x * w.value x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), B * |w.value x| :=
        norm_integral_le_of_norm_le (hwI.abs.const_mul B) (ae_of_all _ fun x => by
          simp only [Real.norm_eq_abs, abs_mul]
          have hx : |f x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
          exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      _ = B * (∫ x in (Ω : Set (Fin n → ℝ)), |w.value x|) := integral_const_mul _ _
      _ ≤ B * (K * ‖w.value‖) := mul_le_mul_of_nonneg_left (hK _) hB₀
      _ ≤ B * K * ‖w‖ := by
        rw [mul_assoc B K]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (WithLp.norm_fst_le (x := w.1)) hK₀) hB₀
  exact (abs_add_le ..).trans ((add_le_add hσb hb).trans_eq (add_mul ..).symm)

private theorem bounded_density_sequence {X : Type*} {f : X → ℝ} {fs : ℕ → X → ℝ}
    (hf : ∃ B, ∀ x, ‖f x‖ ≤ B) (hfs : ∀ j, ∃ B, ∀ x, ‖fs j x‖ ≤ B)
    (ht : TendstoUniformly fs f atTop) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, ‖fs j x‖ ≤ B := by
  classical
  obtain ⟨M, hM⟩ := hf
  choose Ms hMs using hfs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 ht 1 zero_lt_one)
  let B := max 0 (M + 1) + ∑ j ∈ Finset.range N, max 0 (Ms j)
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, max 0 (Ms j) := Finset.sum_nonneg fun _ _ => le_max_left ..
  refine ⟨B, add_nonneg (le_max_left ..) hsum, fun j x => ?_⟩
  by_cases hj : N ≤ j
  · have hδ : ‖fs j x - f x‖ ≤ 1 := by simpa only [Real.dist_eq, abs_sub_comm (f x) (fs j x),
      Real.norm_eq_abs] using (hN j hj x).le
    calc
      ‖fs j x‖ ≤ ‖fs j x - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + M := add_le_add hδ (hM x)
      _ ≤ B := by rw [add_comm]; exact (le_max_right ..).trans (le_add_of_nonneg_right hsum)
  · refine (hMs j x).trans ((le_max_right 0 (Ms j)).trans ?_)
    exact (Finset.single_le_sum (f := fun j => max 0 (Ms j))
      (fun _ _ => le_max_left ..) (Finset.mem_range.mpr (lt_of_not_ge hj))).trans
      (le_add_of_nonneg_left (le_max_left ..))

/-- `eq:sc-R#pure-data`. Vague convergence uses compactly
supported continuous tests on the Dirichlet carrier. Weak convergence uses continuous tests
on the compact Neumann carrier. -/
@[expose] def CarrierMeasureConverges {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (m : ℕ → SignedMeasure ↥(P.carrier Ω))
    (lam : SignedMeasure ↥(P.carrier Ω)) : Prop :=
  match P, m, lam with
  | .dirichlet, m, lam => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(m j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•lam))
  | .neumann, m, lam => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(m j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•lam))

/-- `eq:sc-R#pure-data`. For a fixed smooth density approximation to
the corrected load, adding the densities preserves energy membership, the uniform total
variation bound, convergence on the carrier and the Neumann balance. -/
theorem eq_sc_R.pure_data {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (lam : SignedMeasure ↥(P.carrier Ω)) (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (henergy : ∀ j, IsEnergyMeasure P Ω hΩb p (lams j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hconv : CarrierMeasureConverges P Ω lams lam)
    (f : (Fin n → ℝ) → ℝ) (fs : ℕ → (Fin n → ℝ) → ℝ)
    (hf : Problem.dirichlet.IsSmoothTest Ω f) (hfs : ∀ j, Problem.dirichlet.IsSmoothTest Ω (fs j))
    (ht : TendstoUniformly fs f atTop)
    (hbal : P = .neumann →
      ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), fs j x = -lams j Set.univ) :
    let density (d : (Fin n → ℝ) → ℝ) :=
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun x => d x)
    let σs := fun j => lams j + density (fs j)
    let σ := lam + density f
    (∀ j, IsEnergyMeasure P Ω hΩb p (σs j)) ∧
    (⨆ j, (σs j).totalVariation Set.univ) < ⊤ ∧
    CarrierMeasureConverges P Ω σs σ ∧
    (P = .neumann → (∀ j, σs j Set.univ = 0) ∧ σ Set.univ = 0) := by
  dsimp only
  let X := ↥(P.carrier Ω)
  let μ := volume.comap (Subtype.val : X → (Fin n → ℝ))
  let density (d : (Fin n → ℝ) → ℝ) : SignedMeasure X := μ.withDensityᵥ (fun x => d x)
  obtain ⟨hc, hC, hs⟩ := carrier_bounded_measurable P Ω hΩb
  have hμ : μ Set.univ < ⊤ := by
    rw [show μ = volume.comap (Subtype.val : X → (Fin n → ℝ)) from rfl,
      comap_subtype_coe_apply hC, Set.image_univ, Subtype.range_coe]
    exact (measure_mono hs).trans_lt hc.measure_lt_top
  have : IsFiniteMeasure μ := ⟨hμ⟩
  have hdI {d : (Fin n → ℝ) → ℝ} (hd : Problem.dirichlet.IsSmoothTest Ω d) :
      Integrable (fun x : X => d x) μ :=
    (integrableOn_iff_comap_subtypeVal hC).1
      (hd.1.continuous.integrable_of_hasCompactSupport hd.2.1).integrableOn
  obtain ⟨B, hB₀, hB⟩ := bounded_density_sequence
    (hf.1.continuous.bounded_above_of_compact_support hf.2.1)
    (fun j => (hfs j).1.continuous.bounded_above_of_compact_support (hfs j).2.1) ht
  have hTVd (j : ℕ) : (density (fs j)).totalVariation Set.univ ≤ ENNReal.ofReal B * μ Set.univ := by
    change SignedMeasure.totalVariation (μ.withDensityᵥ (fun x : X => fs j x)) Set.univ ≤ _
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ (hdI (hfs j)),
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← lintegral_const]
    apply lintegral_mono
    intro x
    change ‖fs j (x : Fin n → ℝ)‖ₑ ≤ ENNReal.ofReal B
    exact (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (hB j x))
  have htest (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hCφ : ∀ x, ‖φ x‖ ≤ C)
      (hl : Tendsto (fun j => ∫ᵛ x, φ x ∂<•(lams j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•lam))) :
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(lams j + density (fs j))) atTop
        (𝓝 (∫ᵛ x, φ x ∂<•(lam + density f))) := by
    have hlim : Tendsto (fun j => ∫ x, fs j (x : X) * φ x ∂μ) atTop
        (𝓝 (∫ x, f (x : X) * φ x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => B * max 0 C)
        (fun j => ((hdI (hfs j)).aestronglyMeasurable.mul hφ.aestronglyMeasurable))
        (integrable_const _) (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · simp only [Real.norm_eq_abs, abs_mul]
        have hx : |fs j x| ≤ B := by simpa only [Real.norm_eq_abs] using hB j x
        have hφx : |φ x| ≤ C := by simpa only [Real.norm_eq_abs] using hCφ x
        exact mul_le_mul hx (hφx.trans (le_max_right 0 C)) (abs_nonneg _) hB₀
      · exact ((ht.tendsto_at (x : Fin n → ℝ)).mul tendsto_const_nhds)
    have hσ (j : ℕ) := integral_density (hdI (hfs j)) hφ hCφ
    have hσ₀ := integral_density (hdI hf) hφ hCφ
    have hEq (j : ℕ) :
        (∫ᵛ x, φ x ∂<•(lams j + density (fs j))) =
        (∫ᵛ x, φ x ∂<•(lams j)) + ∫ x, fs j (x : X) * φ x ∂μ := by
      rw [VectorMeasure.integral_add_vectorMeasure (signed_integrable_of_bound _ hφ hCφ) (hσ j).1,
        (hσ j).2]
    have hEq₀ :
        (∫ᵛ x, φ x ∂<•(lam + density f)) =
        (∫ᵛ x, φ x ∂<•lam) + ∫ x, f (x : X) * φ x ∂μ := by
      rw [VectorMeasure.integral_add_vectorMeasure (signed_integrable_of_bound _ hφ hCφ) hσ₀.1,
        hσ₀.2]
    rw [hEq₀]
    exact (hl.add hlim).congr fun j => (hEq j).symm
  refine ⟨fun j => energy_add_density P Ω hΩb p (lams j) (henergy j) (fs j) (hfs j), ?_, ?_⟩
  · change (⨆ j, (lams j + density (fs j)).totalVariation Set.univ) < ⊤
    have hsum : (⨆ j, (lams j + density (fs j)).totalVariation Set.univ) ≤
        (⨆ j, (lams j).totalVariation Set.univ) + ENNReal.ofReal B * μ Set.univ := by
      refine iSup_le fun j => ?_
      calc
        _ ≤ (lams j).totalVariation Set.univ + (density (fs j)).totalVariation Set.univ := by
          simp only [SignedMeasure.totalVariation_eq_variation, ← add_apply]
          exact VectorMeasure.variation_add_le Set.univ
        _ ≤ _ := add_le_add (le_iSup (fun j => (lams j).totalVariation Set.univ) j) (hTVd j)
    exact hsum.trans_lt (ENNReal.add_lt_top.mpr ⟨hTV, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ⟩)
  · cases P with
    | dirichlet =>
      refine ⟨fun φ => ?_, fun h => Problem.noConfusion h⟩
      obtain ⟨C, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
      exact htest φ φ.continuous.measurable C hCφ (hconv φ)
    | neumann =>
      have : CompactSpace X := isCompact_iff_compactSpace.mp hc
      have conv (φ : C(X, ℝ)) :
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(lams j + density (fs j))) atTop
            (𝓝 (∫ᵛ x, φ x ∂<•(lam + density f))) := by
        obtain ⟨C, hCφ⟩ := isCompact_univ.bddAbove_image φ.continuous.norm.continuousOn
        exact htest φ φ.continuous.measurable C (fun x => hCφ ⟨x, Set.mem_univ _, rfl⟩) (hconv φ)
      have hz (j : ℕ) : (lams j + density (fs j)) Set.univ = 0 := by
        have hmass : density (fs j) Set.univ = ∫ x in (Ω : Set (Fin n → ℝ)), fs j x := by
          change (μ.withDensityᵥ (fun x : X => fs j x)) Set.univ = _
          rw [withDensityᵥ_apply (hdI (hfs j)) MeasurableSet.univ, setIntegral_univ,
            integral_subtype_comap hC]
          have hout (x : Fin n → ℝ) (hx : x ∉ (Ω : Set (Fin n → ℝ))) : fs j x = 0 :=
            Function.notMem_support.mp fun hin => hx ((hfs j).2.2 (subset_tsupport _ hin))
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Problem.neumann.carrier Ω)
            (fun x hx => hout x (fun hxΩ => hx (subset_closure hxΩ))),
            ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
        rw [add_apply, hmass, hbal rfl j, add_neg_cancel]
      refine ⟨conv, fun _ => ⟨hz, ?_⟩⟩
      have hmass := conv (ContinuousMap.const X (1 : ℝ))
      have hconst (σ : SignedMeasure X) : (∫ᵛ _ : X, (1 : ℝ) ∂<•σ) = σ Set.univ := by
        have : IsFiniteMeasure σ.variation := by
          rw [← SignedMeasure.totalVariation_eq_variation]
          infer_instance
        rw [VectorMeasure.integral_const]
        exact mul_one _
      change Tendsto (fun j => ∫ᵛ _ : X, (1 : ℝ) ∂<•(lams j + density (fs j))) atTop
        (𝓝 (∫ᵛ _ : X, (1 : ℝ) ∂<•(lam + density f))) at hmass
      have hmass' := hmass.congr fun j => (hconst (lams j + density (fs j))).trans (hz j)
      exact (hconst (lam + density f)).symm.trans (tendsto_nhds_unique hmass' tendsto_const_nhds)

end PLaplace.Paper

end
