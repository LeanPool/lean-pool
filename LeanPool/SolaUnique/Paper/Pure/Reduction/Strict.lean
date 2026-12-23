/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.DualApprox
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import LeanPool.SolaUnique.Paper.Prelim.Strict
import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics
import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.LevelMeasures
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.ConstantMass
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Reduction: Strict -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff CompactlySupported ZeroAtInfty

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "E" => (Fin n → ℝ)
local notation "mΩ" => volume.restrict (Ω : Set E)

private theorem carrier_measurable (P : Problem) (Ω : TopologicalSpace.Opens E) :
    MeasurableSet (P.carrier Ω) := by
  cases P
  · exact Ω.isOpen.measurableSet
  · exact isClosed_closure.measurableSet

private theorem subset_carrier (P : Problem) (Ω : TopologicalSpace.Opens E) :
    (Ω : Set E) ⊆ P.carrier Ω := by
  cases P
  · exact Set.Subset.rfl
  · exact subset_closure

private theorem density_pairing {P : Problem}
    {hΩb : Bornology.IsBounded (Ω : Set E)} {hΩL : IsLipschitzDomain (Ω : Set E)}
    {α : SignedMeasure ↥(P.carrier Ω)}
    {L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ} (hL : IsEnergyPairing P Ω hΩb hΩL p α L)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ (Ω : Set E))
    (hF : ∀ w : ↥(P.testSubmodule Ω p), F w = ∫ x in (Ω : Set E), f x * (w : SobolevSpace Ω
        p).value x) :
    let m := volume.comap (Subtype.val : ↥(P.carrier Ω) → E)
    let μ : SignedMeasure ↥(P.carrier Ω) := m.withDensityᵥ (fun x => f (x : E))
    IsEnergyPairing P Ω hΩb hΩL p μ F ∧ μ.totalVariation Set.univ = eLpNorm f 1 mΩ := by
  let C := P.carrier Ω
  let m := volume.comap (Subtype.val : C → E)
  let d : C → ℝ := fun x => f (x : E)
  let μ : SignedMeasure C := m.withDensityᵥ d
  change IsEnergyPairing P Ω hΩb hΩL p μ F ∧ _
  have hC : MeasurableSet C := carrier_measurable P Ω
  have he := MeasurableEmbedding.subtype_coe hC
  have hmap : Measure.map (Subtype.val : C → E) m = volume.restrict C :=
    map_comap_subtype_coe hC _
  have hdi : Integrable d m := by
    change Integrable (f ∘ Subtype.val) m
    rw [← he.integrable_map_iff, hmap]
    exact (hf.continuous.integrable_of_hasCompactSupport hfc).integrableOn
  have hz (x : E) (hx : x ∉ (Ω : Set E)) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hfs h))
  have hμ : μ.totalVariation = m.withDensity (fun x => ‖d x‖ₑ) := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hdi]
  constructor
  · intro φ hφ
    obtain ⟨w, hw, _, _⟩ := hL φ hφ
    have hφc : Continuous φ := by
      cases P
      · exact hφ.1.continuous
      · exact (show ContDiff ℝ ∞ φ from hφ).continuous
    have hbound : ∃ K : ℝ, ∀ x : C, |φ x| ≤ K := by
      have hcompact : IsCompact (closure (Ω : Set E)) :=
        (Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hΩb.closure⟩)
      obtain ⟨K, hK⟩ := (hcompact.image hφc.abs).bddAbove
      refine ⟨K, fun x => hK ⟨x, ?_, rfl⟩⟩
      cases P
      · exact subset_closure x.property
      · exact x.property
    obtain ⟨K, hK⟩ := hbound
    have hφm : Measurable (fun x : C => φ x) :=
      (hφc.comp continuous_subtype_val).measurable
    refine ⟨w, hw, Radon.R2_integrable_of_bound μ hφm K hK, ?_⟩
    rw [hF, integral_congr_ae (hw.mono (fun x hx => congrArg (f x * ·) hx))]
    have hpos : IsFiniteMeasure (m.withDensity fun x => ENNReal.ofReal (d x)) :=
      isFiniteMeasure_withDensity_ofReal hdi.2
    have hneg : IsFiniteMeasure (m.withDensity fun x => ENNReal.ofReal (-d x)) :=
      isFiniteMeasure_withDensity_ofReal hdi.neg.2
    have hInt (v : Measure C) [IsFiniteMeasure v] :
        v.toSignedMeasure.Integrable (fun x : C => φ x) :=
      Radon.R2_integrable_of_bound _ hφm K hK
    have hd : Measurable d := (hf.continuous.comp continuous_subtype_val).measurable
    have hprod (g : C → ℝ) (hg : Integrable g m) :
        Integrable (fun x : C => g x * φ x) m :=
      hg.mul_bdd hφm.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hK x)
    have hposm : Measurable (fun x : C => ENNReal.ofReal (d x)) :=
      ENNReal.measurable_ofReal.comp hd
    have hnegm : Measurable (fun x : C => ENNReal.ofReal (-d x)) :=
      ENNReal.measurable_ofReal.comp hd.neg
    have hsplit : (∫ᵛ x, φ x ∂<•μ) = ∫ x : C, d x * φ x ∂m := by
      rw [show μ = _ from withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hdi,
        VectorMeasure.integral_sub_vectorMeasure (hInt _) (hInt _),
        VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
        integral_withDensity_eq_integral_toReal_smul hposm (by simp),
        integral_withDensity_eq_integral_toReal_smul hnegm (by simp)]
      simp only [ENNReal.toReal_ofReal', smul_eq_mul]
      rw [← integral_sub (hprod _ hdi.pos_part) (hprod _ hdi.neg_part)]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change max (d x) 0 * φ x - max (-d x) 0 * φ x = d x * φ x
      rw [← sub_mul]
      congr 1
      rcases le_total 0 (d x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    rw [hsplit]
    change _ = ∫ x : C, (fun y : E => f y * φ y) x ∂m
    rw [show m = volume.comap Subtype.val from rfl,
      integral_subtype_comap hC (fun y : E => f y * φ y)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [hz x (fun ho => hx (subset_carrier P Ω ho))])]
  · rw [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      eLpNorm_one_eq_lintegral_eNorm (hf.continuous.aestronglyMeasurable)]
    calc
      ∫⁻ x, ‖d x‖ₑ ∂m = ∫⁻ x in C, ‖f x‖ₑ ∂volume := by
        rw [← hmap, he.lintegral_map]
      _ = ∫⁻ x, ‖f x‖ₑ ∂volume :=
        setLIntegral_eq_of_support_subset (fun x hx => by
          by_contra hn
          exact hx (by simp [hz x (fun ho => hn (subset_carrier P Ω ho))]))
      _ = ∫⁻ x, ‖f x‖ₑ ∂mΩ :=
        (setLIntegral_eq_of_support_subset (fun x hx => by
          by_contra hn
          exact hx (by simp [hz x hn]))).symm

private theorem strict_of_dual (P : Problem) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩL : IsLipschitzDomain (Ω : Set E))
    (lam : SignedMeasure ↥(P.carrier Ω)) (lams mus : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hstrict : IsStrictlyConvergent P Ω hΩb lams lam)
    (L F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hL : ∀ j, IsEnergyPairing P Ω hΩb hΩL p (lams j) (L j))
    (hF : ∀ j, IsEnergyPairing P Ω hΩb hΩL p (mus j) (F j))
    (hclose : ∀ j, ‖F j - L j‖ ≤ 1 / ((j : ℝ) + 1))
    (hmass : ∀ j, (mus j).totalVariation Set.univ ≤
      (lams j).totalVariation Set.univ + ENNReal.ofReal (1 / ((j : ℝ) + 1))) :
    IsStrictlyConvergent P Ω hΩb mus lam := by
  let C := ↥(P.carrier Ω)
  let testNormedSpace : NormedSpace ℝ ↥(P.testSubmodule Ω p) := Submodule.normedSpace _
  have := locallyCompactSpace_problemCarrier P Ω
  have hlim : Tendsto (fun j => (lams j).totalVariation Set.univ) atTop
      (𝓝 (lam.totalVariation Set.univ)) := by
    cases P
    · exact hstrict.2
    · exact hstrict.2
  have hε := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hε' : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hε
  have hupper : Tendsto (fun j => (lams j).totalVariation Set.univ +
      ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 (lam.totalVariation Set.univ)) := by
    simpa only [add_zero] using hlim.add hε'
  have hnormLim := (ENNReal.tendsto_toReal (measure_ne_top lam.totalVariation Set.univ)).comp hupper
  have hnormOld := (ENNReal.tendsto_toReal (measure_ne_top lam.totalVariation Set.univ)).comp hlim
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hnormLim).bddAbove
  obtain ⟨N, hN⟩ := (Metric.isBounded_range_of_tendsto _ hnormOld).bddAbove
  choose T hT using (Radon.c0Action_bijective (X := C)).1
  let D (j : ℕ) := T (mus j) - T (lams j)
  have hD (j : ℕ) : ‖D j‖ ≤ M + N := by
    refine (norm_sub_le (T (mus j)) (T (lams j))).trans (add_le_add ?_ ?_)
    · rw [Radon.norm_c0Action _ _ (hT (mus j)), measureReal_def]
      exact (ENNReal.toReal_mono (by finiteness) (hmass j)).trans (hM ⟨j, rfl⟩)
    · rw [Radon.norm_c0Action _ _ (hT (lams j)), measureReal_def]
      exact hN ⟨j, rfl⟩
  have htest (φ : E → ℝ) (hφ : P.IsSmoothTest Ω φ) :
      Tendsto (fun j => (∫ᵛ x : C, φ x ∂<•(mus j)) -
        ∫ᵛ x : C, φ x ∂<•(lams j)) atTop (𝓝 0) := by
    obtain ⟨w, hw, _, _⟩ := hL 0 φ hφ
    have hunique (z : ↥(P.testSubmodule Ω p))
        (hz : (z : SobolevSpace Ω p).value =ᵐ[mΩ] φ) : z = w := by
      apply Subtype.ext
      apply Subtype.ext
      apply WithLp.ofLp_injective
      exact Prod.ext (Lp.ext (hz.trans hw.symm))
        (Lp.ext (sobolev_grad_ae_eq_of_isBounded hΩb _ _ (hz.trans hw.symm)))
    have heq (j : ℕ) : (∫ᵛ x : C, φ x ∂<•(mus j)) -
        ∫ᵛ x : C, φ x ∂<•(lams j) = (F j - L j) w := by
      obtain ⟨v₁, hv₁, _, he₁⟩ := hF j φ hφ
      obtain ⟨v₂, hv₂, _, he₂⟩ := hL j φ hφ
      rw [← he₁, ← he₂, hunique v₁ hv₁, hunique v₂ hv₂, sub_apply]
    have ht : Tendsto (fun j => ‖(F j - L j) w‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun j : ℕ => (1 / ((j : ℝ) + 1)) * ‖w‖)
        (fun j => norm_nonneg ((F j - L j) w)) (fun j => ?_) ?_
      · have hb := @ContinuousLinearMap.le_opNorm ℝ ℝ ↥(P.testSubmodule Ω p) ℝ
          _ _ _ _ testNormedSpace _ _ _ (F j - L j) w
        exact hb.trans (mul_le_mul_of_nonneg_right (hclose j) (norm_nonneg w))
      · simpa using hε.mul_const ‖w‖
    exact (tendsto_zero_iff_norm_tendsto_zero.2 ht).congr (fun j => (heq j).symm)
  have hdense (g : C₀(C, ℝ)) (hg : g ∈ smoothTestSubmodule P Ω hΩb) :
      Tendsto (fun j => D j g) atTop (𝓝 0) := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨φ, hφ, hφg⟩ := hg
      simpa only [D, sub_apply, hT, hφg] using htest φ hφ
    | zero => simp
    | add f g _ _ hf hg =>
      simpa only [map_add, add_zero] using hf.add hg
    | smul a f _ hf =>
      simpa only [map_smul, smul_eq_mul, mul_zero] using hf.const_mul a
  have hdiff (g : C₀(C, ℝ)) : Tendsto (fun j => D j g) atTop (𝓝 0) := by
    simpa only [zero_apply] using
      Testing.RR4_tendsto_of_dense D 0 hD _ (dense_smooth_testSpace P Ω hΩb)
        (fun ψ hψ => by simpa only [zero_apply] using hdense ψ hψ) g
  have happly (g : C₀(C, ℝ)) (hg : Tendsto
      (fun j => ∫ᵛ x : C, g x ∂<•(lams j)) atTop (𝓝 (∫ᵛ x : C, g x ∂<•lam))) :
      Tendsto (fun j => ∫ᵛ x : C, g x ∂<•(mus j)) atTop (𝓝 (∫ᵛ x : C, g x ∂<•lam)) := by
    simpa only [D, sub_apply, hT, sub_add_cancel, zero_add]
      using (hdiff g).add hg
  have hweak : match P, mus, lam with
    | .dirichlet, mus, lam => ∀ g : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ x, g x ∂<•(mus j)) atTop (𝓝 (∫ᵛ x, g x ∂<•lam))
    | .neumann, mus, lam => ∀ g : C(↥(Problem.neumann.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ x, g x ∂<•(mus j)) atTop (𝓝 (∫ᵛ x, g x ∂<•lam)) := by
    cases P with
    | dirichlet =>
      intro g
      exact happly ⟨g.toContinuousMap, g.hasCompactSupport.is_zero_at_infty⟩ (hstrict.1 g)
    | neumann =>
      let := M5_compactSpace_neumann_carrier Ω hΩb
      intro g
      exact happly ⟨g, by simp⟩ (hstrict.1 g)
  have htv : Tendsto (fun j => (mus j).totalVariation Set.univ) atTop
      (𝓝 (lam.totalVariation Set.univ)) := by
    apply tendsto_of_le_liminf_of_limsup_le ((lem_strict P Ω hΩb).1 mus lam hweak)
    exact (Filter.limsup_le_limsup (Eventually.of_forall hmass)).trans
      hupper.limsup_eq.le
  cases P
  · exact ⟨hweak, htv⟩
  · exact ⟨hweak, htv⟩

/-- `lem:reduction#strict`: choose compactly supported smooth densities
at tolerance `1/j` in the energy dual and in the upper bound on the mass. With natural indices
starting at zero, `1/(j+1)` is the tolerance. The densities are balanced in the Neumann problem
and their measures converge strictly on the prescribed carrier. -/
theorem lem_reduction.strict {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_hb : IsCenteredField Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (U : ℕ → SobolevSpace Ω p)
    (happrox : match P, lam, lams with
      | .dirichlet, lam, lams =>
          ∃ (g : TraceSpace Ω hΩb hΩL p) (gs : ℕ → TraceSpace Ω hΩb hΩL p),
            IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam 0 g lams (fun _ => 0) gs U
      | .neumann, lam, lams =>
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam 0 lams (fun _ => 0) U) :
    let dens (f : (Fin n → ℝ) → ℝ) : SignedMeasure ↥(P.carrier Ω) :=
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f (x : Fin n → ℝ))
    ∃ f : ℕ → (Fin n → ℝ) → ℝ,
      (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        tsupport (f j) ⊆ (Ω : Set (Fin n → ℝ))) ∧
      (∀ j, eLpNorm (f j) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        (lams j).totalVariation Set.univ + ENNReal.ofReal (1 / ((j : ℝ) + 1))) ∧
      (∀ j, ∃ L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
        IsEnergyPairing P Ω hΩb hΩL p (lams j) L ∧
        IsEnergyPairing P Ω hΩb hΩL p (dens (f j)) F ∧
        (∀ w : ↥(P.testSubmodule Ω p),
          Integrable (fun x => f j x * (w : SobolevSpace Ω p).value x)
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          F w = ∫ x in (Ω : Set (Fin n → ℝ)), f j x * (w : SobolevSpace Ω p).value x) ∧
        ‖F - L‖ ≤ 1 / ((j : ℝ) + 1)) ∧
      (P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), f j x = 0) ∧
      IsStrictlyConvergent P Ω hΩb (fun j => dens (f j)) lam := by
  intro dens
  have he : (∀ j, IsEnergyMeasure P Ω hΩb p (lams j)) ∧
      (∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b (lams j) 0 (U j)) ∧
      IsStrictlyConvergent P Ω hΩb lams lam ∧ (P = .neumann → ∀ j, lams j Set.univ = 0) := by
    cases P
    · obtain ⟨g, gs, h⟩ := happrox
      exact ⟨h.1, fun j => (h.2.1 j).1, h.2.2.1, by simp⟩
    · exact ⟨happrox.1, happrox.2.1, happrox.2.2.1, fun _ j => by
        have h := happrox.2.2.2.2.1 j
        simpa [IsNeumannBalanced] using h⟩
  have hsol := he.2.1
  simp only [SatisfiesEnergyEquation] at hsol
  choose L hL hEq using hsol
  have happ (j : ℕ) :=
    lem_dual_approx Ω hΩb hΩc hΩL p hp hpn P (lams j) (he.1 j) (L j) (hL j)
      (1 / ((j : ℝ) + 1)) (by positivity)
  choose f hf hmass hdual hbal using happ
  choose Fo hFo hdist using hdual
  have hm (j : ℕ) := density_pairing (hL j) (hf j).1 (hf j).2.1 (hf j).2.2 (hFo j)
  have hInt (j : ℕ) (w : ↥(P.testSubmodule Ω p)) :
      Integrable (fun x => f j x * (w : SobolevSpace Ω p).value x) (volume.restrict (Ω : Set
          (Fin n → ℝ))) := by
    let : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) := isFiniteMeasure_restrict.2
        hΩb.measure_lt_top.ne
    obtain ⟨K, hK⟩ := (hf j).1.continuous.norm.bddAbove_range_of_hasCompactSupport
      ((hf j).2.1.norm)
    exact ((Lp.memLp (w : SobolevSpace Ω p).value).integrable
      (ENNReal.one_le_ofReal.2 Fact.out)).bdd_mul
      (hf j).1.continuous.aestronglyMeasurable (Eventually.of_forall fun x => hK ⟨x, rfl⟩)
  refine ⟨f, hf, hmass, fun j => ⟨L j, Fo j, hL j, (hm j).1,
    fun w => ⟨hInt j w, hFo j w⟩, hdist j⟩, ?_, ?_⟩
  · intro hP j
    rw [hbal j hP, he.2.2.2 hP j]
  · exact strict_of_dual P hΩb hΩL lam lams _ he.2.2.1 L Fo hL (fun j => (hm j).1)
      hdist (fun j => (hm j).2.trans_le (hmass j))

end PLaplace.Paper

end
