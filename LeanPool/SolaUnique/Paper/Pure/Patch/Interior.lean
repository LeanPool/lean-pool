/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Paper.Pure.S1
public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Paper.Flux.L1
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

public import LeanPool.SolaUnique.Paper.Pure.Compact
public import LeanPool.SolaUnique.Paper.Pure.Patch.WholeWeak
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Patch: Interior -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal Function

namespace PLaplace.Paper
private theorem carrier_measurable {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : MeasurableSet (P.carrier Ω) := by
  cases P
  · exact Ω.isOpen.measurableSet
  · exact isClosed_closure.measurableSet
private theorem frontier_null {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))) :
    volume (frontier (Ω : Set (Fin (k + 1) → ℝ))) = 0 := by
  obtain ⟨m, Ψ, A, hcov, hΨ⟩ := exists_boundary_charts Ω hΩb hΩL
  refine measure_mono_null (t := ⋃ j : Fin m, (Ψ j).target ∩ frontier (Ω : Set _)) ?_
    (measure_iUnion_null fun j => ?_)
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨j, hj, hx⟩
  · have hface : ⇑(Ψ j) '' ((Ψ j).source ∩ {y | y (Fin.last k) = 0}) =
        (Ψ j).target ∩ frontier (Ω : Set _) := by
      rw [(hΨ j).1]
      exact (hΨ j).2.2.2.1
    exact X8_geom_frontier (hΨ j).2.1 hface
private theorem carrier_volume {k : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))) :
    (volume : Measure (Fin (k + 1) → ℝ)).restrict (P.carrier Ω) = volume.restrict (Ω : Set _) := by
  cases P
  · rfl
  · change (volume : Measure (Fin (k + 1) → ℝ)).restrict (closure (Ω : Set (Fin (k + 1) → ℝ))) = _
    have hd : Disjoint (Ω : Set (Fin (k + 1) → ℝ)) (frontier (Ω : Set _)) := by
      rw [frontier, Ω.isOpen.interior_eq]
      exact disjoint_sdiff_right
    rw [closure_eq_self_union_frontier, Measure.restrict_union hd isClosed_frontier.measurableSet,
      Measure.restrict_zero_set (frontier_null Ω hΩb hΩL), add_zero]
private theorem centered_on {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hQ : Q ≤ Ω) {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : IsCenteredField Ω p hp hpn b) : IsCenteredField Q p hp hpn b := by
  obtain ⟨ν, Λ, ⟨hbM, hbC⟩, hν, hν1, hΛ, hstr⟩ := hb
  have hμ : volume.restrict (Q : Set (Fin n → ℝ)) ≤ volume.restrict (Ω : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hQ le_rfl
  exact ⟨ν, Λ, ⟨fun z => (hbM z).mono_measure hμ, ae_mono hμ hbC⟩, hν, hν1, hΛ,
    ae_mono hμ hstr⟩
private theorem sobolev_on {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} {hs : 1 ≤ s} {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolev Ω s hs v G) (hQ : Q ≤ Ω) : MemSobolevLoc Q s hs v G := by
  refine ⟨fun V _ hV => hv.1.mono_measure ?_, fun V _ hV => hv.2.1.mono_measure ?_,
    hasWeakGradient_restrict hQ hv.2.2 EventuallyEq.rfl (Eventually.of_forall fun _ _ => rfl)⟩
  all_goals exact Measure.restrict_mono (subset_closure.trans (hV.trans hQ)) le_rfl
private theorem len_tendsto {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {s : ℝ≥0∞} {F : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hFm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hF : Tendsto (fun j => eLpNorm (F j) s μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => len (F j x)) s μ) atTop (𝓝 0) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hbound (j : ℕ) :
      eLpNorm (fun x => len (F j x)) s μ ≤ ENNReal.ofReal ‖e‖ * eLpNorm (F j) s μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (continuous_len.comp_aestronglyMeasurable (hFm j))
      (Eventually.of_forall fun x => ?_) s
    rw [Real.norm_eq_abs, abs_of_nonneg (len_nonneg _), ← norm_symm_eq_len]
    exact e.le_opNorm (F j x)
  have hc : Tendsto (fun j => ENNReal.ofReal ‖e‖ * eLpNorm (F j) s μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖e‖) hF (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hbound
private theorem carrier_density_energy {n : ℕ} (P : Problem)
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
private theorem compact_energy {k : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    (f : ℕ → (Fin (k + 1) → ℝ) → ℝ)
    (hf : IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep f)
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b
      ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin (k + 1) → ℝ))).withDensityᵥ
        (fun x => f j (x : Fin (k + 1) → ℝ))) 0 (U j))
    (hbdry : match P with
      | .dirichlet => Bornology.IsBounded (Set.range fun j =>
          (Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p))
      | .neumann => ∀ j, ∫ x in (Ω : Set (Fin (k + 1) → ℝ)), (U j).value x = 0)
    (A : Set (Fin (k + 1) → ℝ)) (hA : IsCompact A)
    (hAP : A ⊆ (Ω : Set (Fin (k + 1) → ℝ)) ∨
      (P = .neumann ∧ A = closure (Ω : Set (Fin (k + 1) → ℝ)))) :
    ∃ C : ℝ, ∀ j t, 0 < t →
      (∫⁻ x in A ∩ (Ω : Set (Fin (k + 1) → ℝ)),
        ENNReal.ofReal (len (if |(U j).value x| < t then WithLp.ofLp ((U j).grad x) else 0) ^ p))
        ≤ ENNReal.ofReal (C * (1 + t)) := by
  let X := Fin (k + 1) → ℝ
  let M := P.carrier Ω
  let μ : Measure M := volume.comap Subtype.val
  let α : ℕ → SignedMeasure M := fun j => μ.withDensityᵥ (fun x => f j (x : X))
  have hmap : μ.map (Subtype.val : M → X) = volume.restrict (Ω : Set X) := by
    rw [(MeasurableEmbedding.subtype_coe (carrier_measurable P Ω)).map_comap, Subtype.range_coe,
      carrier_volume P Ω hΩb hΩL]
  have hI : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hα : ∀ j, IsEnergyMeasure P Ω hΩb p (α j) :=
    fun j => carrier_density_energy P Ω hΩb hΩL p b (α j) (U j) (hU j)
  have hvar : ∀ j, (α j).totalVariation univ =
      eLpNorm (f j) 1 (volume.restrict (Ω : Set X)) := by
    intro j
    have he : MeasurableEmbedding (Subtype.val : M → X) := MeasurableEmbedding.subtype_coe
        (carrier_measurable P Ω)
    have hfi : Integrable (fun x : M => f j (x : X)) μ :=
      he.integrable_map_iff.mp (by rw [hmap]; exact MemLp.integrable le_top (hf.memLp j))
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hfi,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      eLpNorm_one_eq_lintegral_eNorm (hf.memLp j).aestronglyMeasurable]
    calc
      _ = ∫⁻ x : X, ‖f j x‖ₑ ∂μ.map Subtype.val := (he.lintegral_map _).symm
      _ = _ := by rw [hmap]
  have hTV : (⨆ j, (α j).totalVariation univ) < ⊤ := by
    simp_rw [hvar]
    exact hf.bounded
  obtain ⟨ν, Λ, hν, hνΛ, hbS, _⟩ := hb
  have hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
    filter_upwards [hbS.2.2.2.2] with x hx z z₁ z₂
    exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hbS.2.2.2.1)), (hx z z₁ z₂).2⟩
  refine ((lem_compact Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ P b hbS.1 hgrowth 0
    (fun _ => 0) α hα U hU hTV tendsto_const_nhds ?_).2.2.1 A hA hAP).imp fun _ h => h.1
  cases P with
  | dirichlet =>
    obtain ⟨C, hC⟩ := hbdry.exists_norm_le
    exact ⟨C, fun j => hC _ (mem_range_self j)⟩
  | neumann =>
    refine ⟨fun j => ?_, hbdry⟩
    have he : MeasurableEmbedding (Subtype.val : M → X) := MeasurableEmbedding.subtype_coe
        isClosed_closure.measurableSet
    have hfi : Integrable (fun x : M => f j (x : X)) μ :=
      he.integrable_map_iff.mp (hmap.symm ▸ MemLp.integrable le_top (hf.memLp j))
    change (μ.withDensityᵥ (fun x : M => f j (x : X))) univ + _ = 0
    have hdensity : (μ.withDensityᵥ (fun x : M => f j (x : X))) univ =
        ∫ x : M, f j (x : X) ∂μ := by
      exact (withDensityᵥ_apply hfi MeasurableSet.univ).trans setIntegral_univ
    have heq : ∫ x : M, f j (x : X) ∂μ = ∫ x in (Ω : Set X), f j x := by
      calc
        _ = ∫ x, f j x ∂μ.map (Subtype.val : M → X) := (he.integral_map _).symm
        _ = _ := by rw [hmap]
    calc
      _ = (∫ x : M, f j (x : X) ∂μ) + (0 : ℝ) :=
        congrArg₂ (· + ·) hdensity (zero_apply _)
      _ = _ := by rw [heq, hf.zeroMean rfl j, add_zero]
private theorem signed_integral_parts {X : Type*} [MeasurableSpace X] (ζ : SignedMeasure X)
    {φ : X → ℝ} (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂<•ζ) =
      (∫ x, φ x ∂ζ.toJordanDecomposition.posPart) -
        ∫ x, φ x ∂ζ.toJordanDecomposition.negPart := by
  let j := ζ.toJordanDecomposition
  have hp : j.posPart.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  have hn : j.negPart.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  calc
    _ = ∫ᵛ x, φ x ∂<•(j.posPart.toSignedMeasure - j.negPart.toSignedMeasure) := by
      exact congrArg (fun z : SignedMeasure X => ∫ᵛ x, φ x ∂<•z)
        (SignedMeasure.toSignedMeasure_toJordanDecomposition ζ).symm
    _ = _ := by
      rw [VectorMeasure.integral_sub_vectorMeasure hp hn, VectorMeasure.integral_toSignedMeasure,
        VectorMeasure.integral_toSignedMeasure]
private theorem local_integral_parts {X : Type*} [MeasurableSpace X]
    {O : Set X} (hO : MeasurableSet O) (ζ : SignedMeasure X)
    {φ : X → ℝ} (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C)
    (hφ0 : ∀ x ∉ O, φ x = 0) :
    (∫ᵛ x, φ x ∂<•ζ) =
      (∫ x : O, φ x ∂ζ.toJordanDecomposition.posPart.comap Subtype.val) -
        ∫ x : O, φ x ∂ζ.toJordanDecomposition.negPart.comap Subtype.val := by
  rw [signed_integral_parts ζ hφ C hC, integral_subtype_comap hO φ,
    integral_subtype_comap hO φ, setIntegral_eq_integral_of_forall_compl_eq_zero hφ0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hφ0]
private theorem density_map_carrier {k : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    {f : (Fin (k + 1) → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set _))) :
    (((volume : Measure (Fin (k + 1) → ℝ)).comap (Subtype.val : P.carrier Ω → _)).withDensityᵥ
      (fun x => f x)).map Subtype.val = (volume.restrict (Ω : Set _)).withDensityᵥ f := by
  let e : P.carrier Ω → (Fin (k + 1) → ℝ) := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe (carrier_measurable P Ω)
  have hmap : (volume.comap e).map e = volume.restrict (Ω : Set _) := by
    rw [he.map_comap, Subtype.range_coe, carrier_volume P Ω hΩb hΩL]
  have hi : Integrable (fun x => f (e x)) (volume.comap e) :=
    he.integrable_map_iff.mp (by rw [hmap]; exact hf)
  ext1 A hA
  rw [VectorMeasure.map_apply _ he.measurable hA, withDensityᵥ_apply hi (he.measurable hA),
    withDensityᵥ_apply hf hA]
  calc
    _ = ∫ x in A, f x ∂(volume.comap e).map e := by
      exact (he.setIntegral_map f A).symm
    _ = _ := by rw [hmap]
private theorem local_density_on {n : ℕ} {Ω Q B : TopologicalSpace.Opens (Fin n → ℝ)}
    (hBQ : B ≤ Q) (hBΩ : B ≤ Ω)
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set _)))
    (m : Radon.LocalSigned Q)
    (hm : let ζ : SignedMeasure (Fin n → ℝ) := (volume.restrict (Ω : Set (Fin n →
        ℝ))).withDensityᵥ f
      m.pos = ζ.toJordanDecomposition.posPart.comap (Subtype.val : Q → _) ∧
        m.neg = ζ.toJordanDecomposition.negPart.comap (Subtype.val : Q → _)) :
    let incl : B → Q := Set.inclusion hBQ
    [IsFiniteMeasure (m.pos.comap incl)] → [IsFiniteMeasure (m.neg.comap incl)] →
      ((m.pos.comap incl).toSignedMeasure - (m.neg.comap incl).toSignedMeasure) =
        (volume.comap (Subtype.val : B → Fin n → ℝ)).withDensityᵥ (fun x => f x) := by
  dsimp only
  intro _ _
  let incl : B → Q := Set.inclusion hBQ
  let ζ : SignedMeasure (Fin n → ℝ) := (volume.restrict (Ω : Set (Fin n → ℝ))).withDensityᵥ f
  change m.pos = ζ.toJordanDecomposition.posPart.comap (Subtype.val : Q → _) ∧
    m.neg = ζ.toJordanDecomposition.negPart.comap (Subtype.val : Q → _) at hm
  let e : B → (Fin n → ℝ) := Subtype.val
  have hE : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe B.isOpen.measurableSet
  have hIncl : MeasurableEmbedding incl := (TopologicalSpace.Opens.isOpenEmbedding_of_le
      hBQ).measurableEmbedding
  have hQ : MeasurableEmbedding (Subtype.val : Q → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  have hmap : (volume.comap e).map e = volume.restrict (B : Set _) := by
    calc
      _ = volume.restrict (range e) := hE.map_comap _
      _ = _ := congrArg (Measure.restrict volume) Subtype.range_coe
  have hfi : Integrable (fun x => f (e x)) (volume.comap e) :=
    hE.integrable_map_iff.mp (by rw [hmap]; exact hf.mono_measure (Measure.restrict_mono hBΩ
        le_rfl))
  ext1 A hA
  rw [Measure.toSignedMeasure_sub_apply hA, withDensityᵥ_apply hfi hA, Measure.real_def,
    Measure.real_def, hm.1, hm.2, hIncl.comap_apply, hIncl.comap_apply]
  have hsub : (Subtype.val : Q → Fin n → ℝ) '' (incl '' A) = e '' A := by
    rw [← image_comp]
    rfl
  erw [hQ.comap_apply, hQ.comap_apply, hsub]
  change ζ.toJordanDecomposition.posPart.real (e '' A) -
    ζ.toJordanDecomposition.negPart.real (e '' A) = _
  rw [← Measure.toSignedMeasure_sub_apply (hE.measurableSet_image' hA)]
  change ζ.toJordanDecomposition.toSignedMeasure (e '' A) = _
  rw [SignedMeasure.toSignedMeasure_toJordanDecomposition,
    withDensityᵥ_apply hf (hE.measurableSet_image' hA)]
  rw [Measure.restrict_restrict (hE.measurableSet_image' hA),
    inter_eq_left.mpr (fun x hx => hBΩ (by obtain ⟨y, _, rfl⟩ := hx; exact y.2))]
  calc
    _ = ∫ x in e '' A, f x ∂(volume.comap e).map e := by
      rw [hmap, Measure.restrict_restrict (hE.measurableSet_image' hA),
        inter_eq_left.mpr (fun x hx => by obtain ⟨y, _, rfl⟩ := hx; exact y.2)]
    _ = _ := by rw [hE.setIntegral_map, preimage_image_eq _ hE.injective]
private theorem ball_energy_density {n : ℕ} (x : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (p : ℝ) [Fact (1 ≤ p)] {f : (Fin n → ℝ) → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (euclidBall x r : Set (Fin n → ℝ)))) :
    IsBallEnergyMeasure x r hr p
      ((volume.comap (Subtype.val : euclidBall x r → (Fin n → ℝ))).withDensityᵥ (fun y => f y))
          := by
  let B := euclidBall x r
  let μ : Measure B := volume.comap Subtype.val
  let g : B → ℝ := fun y => f y
  let ζ : SignedMeasure B := μ.withDensityᵥ g
  have hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x r)
  have he : MeasurableEmbedding (Subtype.val : B → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe B.isOpen.measurableSet
  have hmap : μ.map (Subtype.val : B → Fin n → ℝ) = volume.restrict (B : Set _) := by
    change (volume.comap (Subtype.val : B → Fin n → ℝ)).map Subtype.val = _
    rw [he.map_comap, Subtype.range_coe]
  have : IsFiniteMeasure μ := ⟨by
    change (volume.comap (Subtype.val : B → Fin n → ℝ)) univ < ⊤
    rw [he.comap_apply, image_univ, Subtype.range_coe]
    exact hB.measure_lt_top⟩
  have hg : MemLp g ⊤ μ :=
    he.memLp_map_measure_iff.mp (by rw [hmap]; exact hf)
  have hgTop : eLpNormEssSup g μ < ⊤ := by
    simpa only [← eLpNorm_exponent_top hg.aestronglyMeasurable] using hg.eLpNorm_lt_top
  obtain ⟨D, hD⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hgTop
  let C : ℝ := D
  have hC : 0 ≤ C := D.2
  change ∀ᵐ y ∂μ, ‖g y‖₊ ≤ D at hD
  have hgC : ∀ᵐ y ∂μ, ‖g y‖ ≤ C := hD.mono fun _ hy => NNReal.coe_le_coe.mpr hy
  have hgI : Integrable g μ := MemLp.integrable le_top hg
  have hvar : ζ.variation ≤ ENNReal.ofReal C • μ := by
    rw [Measure.variation_withDensityᵥ hgI, ← withDensity_const]
    apply withDensity_mono
    exact hgC.mono fun y hy => by
      change ‖g y‖ₑ ≤ ENNReal.ofReal C
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hy
  have hFinite : IsFiniteMeasure ζ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation ζ]
    infer_instance
  let c := (μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal)).toReal
  change IsEnergyMeasure Problem.dirichlet B hB p ζ
  refine ⟨C * c, fun φ hφ => ?_⟩
  obtain ⟨w, hw, _⟩ := exists_sobolev_of_smooth_compactSupport hφ.1 hφ.2.1 (Ω := B) (r := p)
  refine ⟨w, hw, ?_, ?_⟩
  · obtain ⟨D, hD⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
    change Integrable (fun y : B => φ y) ζ.variation
    exact @Integrable.of_bound B ℝ _ _ ζ.variation hFinite _
      (hφ.1.continuous.comp continuous_subtype_val).aestronglyMeasurable D
      (Eventually.of_forall fun y : B => hD y)
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p)
  have hφm : MemLp (fun y : B => φ y) (ENNReal.ofReal p) μ := by
    apply he.memLp_map_measure_iff.mp
    rw [hmap]
    exact MemLp.ae_eq hw (Lp.memLp w.value)
  have hnorm : (eLpNorm (fun y : B => φ y) (ENNReal.ofReal p) μ).toReal = ‖w.value‖ := by
    change (eLpNorm (φ ∘ (Subtype.val : B → Fin n → ℝ)) (ENNReal.ofReal p) μ).toReal = _
    rw [← he.eLpNorm_map_measure, hmap, Lp.norm_def, eLpNorm_congr_ae hw]
  have ht := VectorMeasure.eNorm_integral_le_lintegral_eNorm (μ := ζ)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) (f := fun y : B => φ y)
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hφm.aestronglyMeasurable (p := 1)
  have hbound :
      ‖∫ᵛ y : B, φ y ∂<•ζ‖ₑ ≤
        ENNReal.ofReal C * (eLpNorm (fun y : B => φ y) (ENNReal.ofReal p) μ *
          (μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal))) := by
    refine ht.trans ?_
    have hB1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ₑ = 1 := by
      rw [← ofReal_norm, ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.opNorm_lsmul,
        ENNReal.ofReal_one]
    rw [hB1, one_mul]
    refine (lintegral_mono' hvar le_rfl).trans ?_
    rw [lintegral_smul_measure, ← eLpNorm_one_eq_lintegral_eNorm hφm.aestronglyMeasurable]
    exact mul_le_mul_right h1 _
  have hfin : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · simp only [ENNReal.toReal_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_div,
        sub_nonneg]
      have hp1 : 1 ≤ p := Fact.out
      have hp0 : 0 < p := zero_lt_one.trans_le hp1
      rw [ENNReal.toReal_ofReal hp0.le]
      exact inv_le_one_of_one_le₀ hp1
    · exact measure_ne_top _ _
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hφm.eLpNorm_ne_top hfin)) hbound
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC, hnorm] at hreal
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ C * (‖w.value‖ * c) := hreal
    _ = C * c * ‖w.value‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sobolev_norm_value_le w)
        (mul_nonneg hC ENNReal.toReal_nonneg)
private theorem restrict_jordan {X : Type*} [MeasurableSpace X] (ζ : SignedMeasure X)
    {O : Set X} (hO : MeasurableSet O) :
    (SignedMeasure.toJordanDecomposition (ζ.restrict O)).posPart =
        ζ.toJordanDecomposition.posPart.restrict O ∧
      (SignedMeasure.toJordanDecomposition (ζ.restrict O)).negPart =
          ζ.toJordanDecomposition.negPart.restrict O := by
  let J := ζ.toJordanDecomposition
  let J' : JordanDecomposition X :=
    ⟨J.posPart.restrict O, J.negPart.restrict O,
      J.mutuallySingular.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)⟩
  have hJ : SignedMeasure.toJordanDecomposition (ζ.restrict O) = J' := by
    apply SignedMeasure.toJordanDecomposition_eq
    change ζ.restrict O = (J.posPart.restrict O).toSignedMeasure -
      (J.negPart.restrict O).toSignedMeasure
    calc
      _ = (J.posPart.toSignedMeasure - J.negPart.toSignedMeasure).restrict O :=
        congrArg (fun z : SignedMeasure X => z.restrict O)
          (SignedMeasure.toSignedMeasure_toJordanDecomposition ζ).symm
      _ = _ := by rw [VectorMeasure.restrict_sub,
        ← Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hO,
        ← Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hO]
  exact ⟨congrArg JordanDecomposition.posPart hJ, congrArg JordanDecomposition.negPart hJ⟩
private theorem comap_restrict_subtype {X : Type*} [MeasurableSpace X]
    {O : Set X} (hO : MeasurableSet O) (μ : Measure X) :
    (μ.restrict O).comap (Subtype.val : O → X) = μ.comap Subtype.val := by
  have he := MeasurableEmbedding.subtype_coe hO
  ext1 A hA
  rw [he.comap_apply, he.comap_apply]
  exact Measure.restrict_eq_self μ (by rintro x ⟨y, _, rfl⟩; exact y.2)
private theorem negative_unit_smul {X : Type*} [MeasurableSpace X] (a : SignedMeasure X) :
    (-1 : ℝ) • a = -a := by
  ext1 E _
  rw [_root_.smul_apply, _root_.neg_apply]
  exact neg_one_mul _
private theorem toJordan_nonnegative {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition.posPart = μ ∧
      μ.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  let J : JordanDecomposition X := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have hJ : μ.toSignedMeasure.toJordanDecomposition = J :=
    SignedMeasure.toJordanDecomposition_eq (by simp [J, JordanDecomposition.toSignedMeasure])
  exact ⟨congrArg JordanDecomposition.posPart hJ, congrArg JordanDecomposition.negPart hJ⟩
private theorem density_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) {O : Set X} (hO : MeasurableSet O) :
    (μ.withDensityᵥ f).restrict O = (μ.restrict O).withDensityᵥ f := by
  ext1 A hA
  rw [VectorMeasure.restrict_apply _ hO hA, withDensityᵥ_apply hf (hA.inter hO),
    withDensityᵥ_apply hf.restrict hA, Measure.restrict_restrict hA]
private theorem density_nonnegative {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) (h : 0 ≤ᵐ[μ] f) :
    (SignedMeasure.toJordanDecomposition (μ.withDensityᵥ f)).negPart = 0 := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (f x)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hf.2
  have hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top ν _
  have hid : μ.withDensityᵥ f = ν.toSignedMeasure := by
    calc
      _ = μ.withDensityᵥ (fun x => (ENNReal.ofReal (f x)).toReal) :=
        WithDensityᵥEq.congr_ae (h.mono fun _ hx => (ENNReal.toReal_ofReal hx).symm)
      _ = _ := withDensityᵥ_toReal hf.1.aemeasurable.ennreal_ofReal hfin
  rw [hid]
  exact (toJordan_nonnegative ν).2
private theorem gap_to_boundary_pos {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (K : Set Ω) (hK : IsCompact K) :
    0 < (⨅ (y ∈ K) (z ∈ frontier (Ω : Set (Fin n → ℝ))),
          ENNReal.ofReal (len ((y : Fin n → ℝ) - z))) := by
  rcases (K ×ˢ frontier (Ω : Set (Fin n → ℝ))).eq_empty_or_nonempty with hempty | hne
  · refine ENNReal.zero_lt_top.trans_le (le_iInf₂ fun y hy => le_iInf₂ fun z hz => ?_)
    exact False.elim (by simpa [hempty] using Set.mk_mem_prod hy hz)
  · have hfront : IsCompact (frontier (Ω : Set (Fin n → ℝ))) :=
      hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hc : Continuous (fun w : Ω × (Fin n → ℝ) => len ((w.1 : Fin n → ℝ) - w.2)) :=
      A17_continuous_len_sub (continuous_subtype_val.comp continuous_fst) continuous_snd
    obtain ⟨w, hw, hmin⟩ := (hK.prod hfront).exists_isMinOn hne hc.continuousOn
    have hpos : 0 < len ((w.1 : Fin n → ℝ) - w.2) := by
      refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun hzero => ?_
      have he := A17_eq_of_len_sub_eq_zero hzero.symm
      have hw₂ := hw.2
      rw [frontier, Ω.isOpen.interior_eq] at hw₂
      exact hw₂.2 (he ▸ w.1.2)
    refine (ENNReal.ofReal_pos.mpr hpos).trans_le (le_iInf₂ fun y hy => le_iInf₂ fun z hz => ?_)
    exact ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin (y, z) (Set.mk_mem_prod hy hz))
private theorem cover_delta_pos {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Disjoint on K)) :
    (0 : ℝ) < (min (separationGap P Ω K hK hdisj) (min 1 (match P with
      | .dirichlet => ⨅ (i : Fin 4) (y ∈ K i) (z ∈ frontier (Ω : Set (Fin n → ℝ))),
        ENNReal.ofReal (len ((y : Fin n → ℝ) - z))
      | .neumann => ⊤))).toReal := by
  have hg := (separationNbhd_spec P Ω K hK hdisj).1
  apply ENNReal.toReal_pos
  · apply (lt_min hg (lt_min zero_lt_one ?_)).ne'
    cases P
    · exact A17_iInf_pos fun i => gap_to_boundary_pos Ω hΩb (K i) (hK i)
    · exact ENNReal.zero_lt_top
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top ((min_le_right _ _).trans (min_le_left _ _))

private theorem density_map_of_support {X : Type*} [MeasurableSpace X] {O : Set X}
    (hO : MeasurableSet O) {μ : Measure X} (hμ : μ.restrict O = μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    ((μ.comap (Subtype.val : O → X)).withDensityᵥ (fun x => f x)).map Subtype.val =
      μ.withDensityᵥ f := by
  have he := MeasurableEmbedding.subtype_coe hO
  have hmap : (μ.comap (Subtype.val : O → X)).map Subtype.val = μ := by
    rw [he.map_comap, Subtype.range_coe, hμ]
  have hi : Integrable (fun x : O => f x) (μ.comap Subtype.val) :=
    he.integrable_map_iff.mp (by rw [hmap]; exact hf)
  ext1 A hA
  rw [VectorMeasure.map_apply _ he.measurable hA, withDensityᵥ_apply hi (he.measurable hA),
    withDensityᵥ_apply hf hA]
  calc
    _ = ∫ x in A, f x ∂(μ.comap (Subtype.val : O → X)).map Subtype.val :=
      (he.setIntegral_map f A).symm
    _ = _ := by rw [hmap]

private theorem separated_away {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {K : Fin 4 → Set ↥(P.carrier Ω)} {lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω)}
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    {O : Set (Fin n → ℝ)} (hO : MeasurableSet O) {l : Fin 4}
    (hl : Disjoint O (Subtype.val '' K l)) :
    ((lam l : Measure ↥(P.carrier Ω)).map Subtype.val).restrict O = 0 := by
  rw [Measure.restrict_eq_zero]
  rw [Measure.map_apply measurable_subtype_coe hO]
  exact measure_mono_null (show Subtype.val ⁻¹' O ⊆ (K l)ᶜ from
    fun x hx hk => Set.disjoint_left.mp hl hx ⟨x, hk, rfl⟩)
    (hsep.carried l)

private theorem local_separated {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω)) {O : Set (Fin n → ℝ)}
    (hO : MeasurableSet O) :
    ((separatedCombination P Ω lam).map Subtype.val).restrict O =
      ∑ i, separationSign i • (((lam i : Measure ↥(P.carrier Ω)).map Subtype.val).restrict
          O).toSignedMeasure := by
  change (VectorMeasure.restrictₗ (R := ℝ) O)
    ((VectorMeasure.mapₗ (R := ℝ) Subtype.val) (separatedCombination P Ω lam)) = _
  rw [separatedCombination, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  congr 1
  change (((lam i : Measure ↥(P.carrier Ω)).toSignedMeasure.map Subtype.val).restrict O) = _
  ext1 A hA
  rw [VectorMeasure.restrict_apply _ hO hA, VectorMeasure.map_apply _ measurable_subtype_coe
      (hA.inter hO),
    Measure.toSignedMeasure_apply_measurable (measurable_subtype_coe (hA.inter hO)),
    Measure.toSignedMeasure_apply_measurable hA, Measure.real_def, Measure.real_def,
    Measure.restrict_apply hA, Measure.map_apply measurable_subtype_coe (hA.inter hO)]

private theorem local_piece_apply {n : ℕ} {P : Problem} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (μ : Measure ↥(P.carrier Ω)) {E : Set Q} (hE : MeasurableSet E) :
    (((μ.map Subtype.val : Measure (Fin n → ℝ)).restrict (Q : Set (Fin n → ℝ))).comap
      (Subtype.val : Q → (Fin n → ℝ))) E = μ (Subtype.val ⁻¹' (Subtype.val '' E)) := by
  have he : MeasurableEmbedding (Subtype.val : Q → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  rw [he.comap_apply]
  have hsub : (Subtype.val : Q → Fin n → ℝ) '' E ⊆ Q := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  rw [Measure.restrict_eq_self _ hsub,
    Measure.map_apply measurable_subtype_coe (he.measurableSet_image' hE)]

private theorem intersect_source_neighborhood {n : ℕ} (P : Problem)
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

private theorem local_energy_identity {k : ℕ} (P : Problem)
    (Ω Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) (hQ : Q ≤ Ω)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (U : SobolevSpace Ω p) {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))))
    (hU : SatisfiesEnergyEquation P Ω hΩb hΩL p b
      ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin (k + 1) → ℝ))).withDensityᵥ
        (fun x => f (x : Fin (k + 1) → ℝ))) 0 U)
    (φ : (Fin (k + 1) → ℝ) → ℝ) (hφ : Problem.dirichlet.IsSmoothTest Q φ) :
    IntegrableOn (fun x => dot (b x (WithLp.ofLp (U.grad x)))
      (WithLp.ofLp (smoothGradient φ x))) Q ∧
    (∫ x in (Q : Set (Fin (k + 1) → ℝ)), dot (b x (WithLp.ofLp (U.grad x)))
      (WithLp.ofLp (smoothGradient φ x))) = ∫ᵛ x, φ x ∂<•((volume.restrict (Ω : Set
          _)).withDensityᵥ f) := by
  have hφΩ : P.IsSmoothTest Ω φ := by
    cases P
    · exact ⟨hφ.1, hφ.2.1, hφ.2.2.trans hQ⟩
    · exact hφ.1
  obtain ⟨L, hL, hEq⟩ := hU
  obtain ⟨v, hv, _, hvEq⟩ := hL φ hφΩ
  obtain ⟨w, hw, hwG⟩ := exists_sobolev_of_smooth_compactSupport hφ.1 hφ.2.1 (Ω := Ω) (r := p)
  have heq := (sobolev_ofLp_grad_ae_eq (hv.trans hw.symm)).trans hwG
  have hG : (fun x => WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) =ᵐ[
      volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] (fun x => WithLp.ofLp (smoothGradient φ x)) :=
    heq.mono fun x hx => hx.trans (ofLp_smoothGradient φ x).symm
  obtain ⟨hi, hI⟩ := hEq v
  let g : (Fin (k + 1) → ℝ) → ℝ := fun x => dot (b x (WithLp.ofLp (U.grad x)))
    (WithLp.ofLp (smoothGradient φ x))
  have hl : (fun x => dot (b x (WithLp.ofLp (U.grad x)))
      (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) =ᵐ[volume.restrict (Ω : Set _)] g :=
    hG.mono fun x hx => congrArg (dot (b x (WithLp.ofLp (U.grad x)))) hx
  have hz : ∀ x ∉ (Q : Set (Fin (k + 1) → ℝ)), g x = 0 := by
    intro x hx
    dsimp [g]
    rw [ofLp_smoothGradient]
    have hess : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (hφ.2.2 (tsupport_fderiv_subset ℝ h)))
    simp [hess, dot]
  refine ⟨(hi.congr hl).mono_measure (Measure.restrict_mono hQ le_rfl), ?_⟩
  calc
    ∫ x in (Q : Set (Fin (k + 1) → ℝ)), g x =
        ∫ x in (Ω : Set (Fin (k + 1) → ℝ)), g x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x fun hx' => hx (hQ hx'))]
    _ = _ := by
      rw [← integral_congr_ae hl, hI, hvEq, zero_apply, add_zero,
        ← (MeasurableEmbedding.subtype_coe (carrier_measurable P Ω)).integral_map_vectorMeasure,
        density_map_carrier P Ω hΩb hΩL hf]

private theorem interior_measure_type {k : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    (I : ℕ)
    (f : Fin I → ℕ → (Fin (k + 1) → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep (f ι))
    (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) (hQ : Q ≤ Ω)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q)
    (hSeq : ∀ ι j, let ζ : SignedMeasure (Fin (k + 1) → ℝ) :=
      (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))).withDensityᵥ (f ι j)
      (mSeq ι j).pos = ζ.toJordanDecomposition.posPart.comap Subtype.val ∧
        (mSeq ι j).neg = ζ.toJordanDecomposition.negPart.comap Subtype.val)
    (hm : let ζ₀ : SignedMeasure (Fin (k + 1) → ℝ) :=
      (separatedCombination P Ω lam).map Subtype.val
      m.pos = ζ₀.toJordanDecomposition.posPart.comap Subtype.val ∧
        m.neg = ζ₀.toJordanDecomposition.negPart.comap Subtype.val) :
    -- `δ₁` and `dist(·, ⋃ᵢ Kⁱ)`, as in `lem_cover`
    let distK : (Fin (k + 1) → ℝ) → ENNReal := fun x =>
      ⨅ (i : Fin 4) (y ∈ K i), ENNReal.ofReal (len (x - (y : Fin (k + 1) → ℝ)))
    let δ₁ : ℝ :=
      (min (separationGap P Ω K hsep.compact hsep.disjoint)
        (min 1 (match P with
          | .dirichlet => ⨅ (i : Fin 4) (y ∈ K i) (z ∈ frontier (Ω : Set (Fin (k + 1) → ℝ))),
              ENNReal.ofReal (len ((y : Fin (k + 1) → ℝ) - z))
          | .neumann => ⊤))).toReal
    (∀ i : Fin 4, (Q : Set (Fin (k + 1) → ℝ)) ⊆
        Subtype.val '' separationNbhd P Ω K hsep.compact hsep.disjoint i →
        (∀ ι j, (if i = 0 ∨ i = 2 then (mSeq ι j).neg else (mSeq ι j).pos) = 0) ∧
        (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
        ((i = 0 ∨ i = 1) → ∀ E : Set Q, MeasurableSet E →
          IsPolar p (Subtype.val '' E) → (if i = 0 ∨ i = 2 then m.pos else m.neg) E = 0) ∧
        ((i = 2 ∨ i = 3) → ∃ E : Set Q, MeasurableSet E ∧
          IsPolar p (Subtype.val '' E) ∧ (if i = 0 ∨ i = 2 then m.pos else m.neg) Eᶜ = 0)) ∧
      (Disjoint (Q : Set (Fin (k + 1) → ℝ)) {x | distK x ≤ ENNReal.ofReal (δ₁ / 6)} →
        m.pos = 0 ∧ m.neg = 0 ∧
        ∀ᶠ j in atTop, ∀ ι, (mSeq ι j).pos = 0 ∧ (mSeq ι j).neg = 0) := by
  classical
  dsimp only
  let X := Fin (k + 1) → ℝ
  let μ : Measure X := volume.restrict (Ω : Set X)
  let ζ : Fin I → ℕ → SignedMeasure X := fun ι j => μ.withDensityᵥ (f ι j)
  let ζ₀ : SignedMeasure X := (separatedCombination P Ω lam).map Subtype.val
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hfI : ∀ ι j, Integrable (f ι j) μ :=
    fun ι j => MemLp.integrable le_top ((hf ι).memLp j)
  have hQm := Q.isOpen.measurableSet
  let R : SignedMeasure X → SignedMeasure X := fun α => α.restrict (Q : Set X)
  let ν : Fin 4 → Measure X := fun i => (lam i : Measure ↥(P.carrier Ω)).map Subtype.val
  let νQ : Fin 4 → Measure Q := fun i => ((ν i).restrict (Q : Set X)).comap Subtype.val
  have hR (α : SignedMeasure X) (z : Radon.LocalSigned Q)
      (hz : z.pos = α.toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
        z.neg = α.toJordanDecomposition.negPart.comap (Subtype.val : Q → X)) :
      z.pos = (R α).toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
        z.neg = (R α).toJordanDecomposition.negPart.comap (Subtype.val : Q → X) := by
    obtain ⟨hpos, hneg⟩ := restrict_jordan α hQm
    dsimp only [R]
    rw [hpos, hneg]
    exact ⟨hz.1.trans (comap_restrict_subtype hQm α.toJordanDecomposition.posPart).symm,
      hz.2.trans (comap_restrict_subtype hQm α.toJordanDecomposition.negPart).symm⟩
  have hzero (α : SignedMeasure X) (z : Radon.LocalSigned Q)
      (h : z.pos = α.toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
        z.neg = α.toJordanDecomposition.negPart.comap (Subtype.val : Q → X))
      (hz : R α = 0) : z.pos = 0 ∧ z.neg = 0 := by
    obtain ⟨hpos, hneg⟩ := hR α z h
    rw [hz, SignedMeasure.toJordanDecomposition_zero] at hpos hneg
    simpa using And.intro hpos hneg
  have hμQ : μ.restrict (Q : Set X) = volume.restrict (Q : Set X) := by
    rw [Measure.restrict_restrict hQm, inter_eq_left.mpr hQ]
  have hRseq (ι : Fin I) (j : ℕ) :
      R (ζ ι j) = (volume.restrict (Q : Set X)).withDensityᵥ (f ι j) := by
    change (μ.withDensityᵥ (f ι j)).restrict _ = _
    rw [density_restrict (hfI ι j) hQm, hμQ]
  refine ⟨fun i hi => ?_, fun hfree => ?_⟩
  · have hdis : ∀ l, l ≠ i → Disjoint (Q : Set X) (Subtype.val '' K l) := by
      intro l hli
      have hN := (separationNbhd_spec P Ω K hsep.compact hsep.disjoint).2.2
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := hx'
      obtain ⟨z, hz, hz'⟩ := hi hx
      have heq : z = y := Subtype.ext hz'
      exact Set.disjoint_left.mp (hN hli)
        (intersect_source_neighborhood P Ω K hsep.compact hsep.disjoint l hy) (heq ▸ hz)
    have hRo : R ζ₀ = separationSign i • ((ν i).restrict (Q : Set X)).toSignedMeasure := by
      change ((separatedCombination P Ω lam).map Subtype.val).restrict _ = _
      rw [local_separated P Ω lam hQm]
      apply Finset.sum_eq_single i
      · intro l _ hl
        change separationSign l • ((ν l).restrict (Q : Set X)).toSignedMeasure = 0
        rw [Measure.toSignedMeasure_congr (separated_away hsep hQm (hdis l hl))]
        simp
      · simp
    have hσ := fun ι j => ae_mono (Measure.restrict_mono hQ le_rfl) ((hf ι).sign i j)
    have hsign (ι : Fin I) (j : ℕ) :
        0 ≤ᵐ[volume.restrict (Q : Set X)] fun x => separationSign i * f ι j x := by
      filter_upwards [hσ ι j, ae_restrict_mem hQm] with x hx hxQ
      exact hx (hi hxQ)
    obtain ⟨hp0, hn0⟩ := hR ζ₀ m hm
    obtain ⟨hpos, hneg⟩ := toJordan_nonnegative ((ν i).restrict (Q : Set X))
    have hjs (ι : Fin I) (j : ℕ) := hR (ζ ι j) (mSeq ι j) (hSeq ι j)
    have htyped :
        (∀ ι j, (if i = 0 ∨ i = 2 then (mSeq ι j).neg else (mSeq ι j).pos) = 0) ∧
        (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
        (if i = 0 ∨ i = 2 then m.pos else m.neg) = νQ i := by
      by_cases hs : i = 0 ∨ i = 2
      · simp only [hs, ite_true]
        rw [hRo, separationSign, ite_eq_left hs, one_smul] at hp0 hn0
        rw [hpos] at hp0
        rw [hneg] at hn0
        refine ⟨fun ι j => ?_, by simpa using hn0, hp0⟩
        rw [(hjs ι j).2, hRseq, density_nonnegative
          ((hfI ι j).mono_measure (Measure.restrict_mono hQ le_rfl))]
        · simp
        · simpa [separationSign, hs] using hsign ι j
      · simp only [hs, ite_false]
        have hsignR : separationSign i = (-1 : ℝ) := ite_eq_right hs
        have hRo' : R ζ₀ = -((ν i).restrict (Q : Set X)).toSignedMeasure :=
          hRo.trans ((congrArg (fun c : ℝ => c • ((ν i).restrict (Q : Set X)).toSignedMeasure)
            hsignR).trans (negative_unit_smul _))
        rw [hRo', SignedMeasure.toJordanDecomposition_neg] at hp0 hn0
        change m.pos = ((ν i).restrict (Q : Set
            X)).toSignedMeasure.toJordanDecomposition.negPart.comap _ at hp0
        change m.neg = ((ν i).restrict (Q : Set
            X)).toSignedMeasure.toJordanDecomposition.posPart.comap _ at hn0
        refine ⟨fun ι j => ?_, by simpa [hneg] using hp0, by simpa [hpos] using hn0⟩
        have hnn : (0 : X → ℝ) ≤ᵐ[volume.restrict (Q : Set X)] -f ι j := by
          filter_upwards [hsign ι j] with x hx
          simpa only [separationSign, ite_eq_right hs, neg_one_mul, Pi.neg_apply] using hx
        have he : R (ζ ι j) = -((volume.restrict (Q : Set X)).withDensityᵥ (-f ι j)) := by
          rw [hRseq, withDensityᵥ_neg, neg_neg]
        rw [(hjs ι j).1, he, SignedMeasure.toJordanDecomposition_neg]
        change (SignedMeasure.toJordanDecomposition ((volume.restrict (Q : Set X)).withDensityᵥ
          (-f ι j))).negPart.comap (Subtype.val : Q → X) = 0
        rw [density_nonnegative ((hfI ι j).mono_measure (Measure.restrict_mono hQ le_rfl)).neg
            hnn]
        simp
    refine ⟨htyped.1, htyped.2.1, ?_, ?_⟩
    · intro hiD E hE hpol
      rw [htyped.2.2, local_piece_apply _ hE]
      refine hsep.diffuse i hiD _ (measurable_subtype_coe (MeasurableSet.subtype_image hQm hE)) ?_
      exact isPolar_mono (image_preimage_subset _ _) hpol
    · intro hiC
      obtain ⟨E, hE, hpol, hmE⟩ := hsep.concentrated i hiC
      let F : Set Q := Subtype.val ⁻¹' (Subtype.val '' E)
      have hFm : MeasurableSet F := measurable_subtype_coe
        (MeasurableSet.subtype_image (carrier_measurable P Ω) hE)
      refine ⟨F, hFm, isPolar_mono (image_preimage_subset _ _) hpol, ?_⟩
      rw [htyped.2.2, local_piece_apply _ hFm.compl]
      apply measure_mono_null _ hmE
      intro x hx hxE
      obtain ⟨y, hy, hyx⟩ := hx
      exact hy ⟨x, hxE, hyx.symm⟩
  · have hdis : ∀ l, Disjoint (Q : Set X) (Subtype.val '' K l) := by
      intro l
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := hx'
      apply Set.disjoint_left.mp hfree hx
      change (⨅ (i : Fin 4) (z ∈ K i), ENNReal.ofReal (len ((y : X) - (z : X)))) ≤ _
      refine (iInf_le _ l).trans ((iInf₂_le y hy).trans ?_)
      have hy0 : len ((y : X) - (y : X)) = 0 := by
        rw [sub_self, ← norm_toLp_eq_len, WithLp.toLp_zero, norm_zero]
      exact (congrArg ENNReal.ofReal hy0).trans ENNReal.ofReal_zero |>.le.trans bot_le
    have hZr : R ζ₀ = 0 := by
      change ((separatedCombination P Ω lam).map Subtype.val).restrict _ = _
      rw [local_separated P Ω lam hQm]
      apply Finset.sum_eq_zero
      intro l _
      rw [Measure.toSignedMeasure_congr (separated_away hsep hQm (hdis l))]
      simp
    obtain ⟨hpos, hneg⟩ := hzero ζ₀ m hm hZr
    refine ⟨hpos, hneg, ?_⟩
    apply Filter.eventually_all.mpr
    intro ι
    have hd := cover_delta_pos P Ω hΩb K hsep.compact hsep.disjoint
    obtain ⟨J, hJ⟩ := (hf ι).support _ (div_pos hd (by norm_num : (0 : ℝ) < 6))
    filter_upwards [eventually_ge_atTop J] with j hj
    apply hzero (ζ ι j) (mSeq ι j) (hSeq ι j)
    rw [hRseq]
    have hfj : f ι j =ᵐ[volume.restrict (Q : Set X)] 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono hQ le_rfl) (hJ j hj), ae_restrict_mem hQm]
        with x hx hq
      have hn := Set.disjoint_left.mp hfree hq
      exact hx fun l => by
        have hdlt : ENNReal.ofReal (_ / 6) <
            (⨅ (i : Fin 4) (z ∈ K i), ENNReal.ofReal (len (x - (z : X)))) :=
          lt_of_not_ge hn
        have hh := (hdlt.trans_le (iInf_le _ l)).le
        convert hh using 1
        cases P <;> rfl
    rw [WithDensityᵥEq.congr_ae hfj, withDensityᵥ_zero]

/-- `lem:patch#interior`: the interior tuple satisfies the local
flux assumptions, with the specified vague and Sobolev limits and the specified source type. -/
theorem lem_patch.interior {k : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    (I : ℕ) (hI : 1 ≤ I)
    (f : Fin I → ℕ → (Fin (k + 1) → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep (f ι))
    (U : Fin I → ℕ → SobolevSpace Ω p)
    (hU : ∀ ι j, SatisfiesEnergyEquation P Ω hΩb hΩL p b
      ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin (k + 1) → ℝ))).withDensityᵥ
        (fun x => f ι j (x : Fin (k + 1) → ℝ))) 0 (U ι j))
    (hbdry : match P with
      | .dirichlet => ∀ ι, Bornology.IsBounded (Set.range fun j =>
          (Submodule.Quotient.mk (U ι j) : TraceSpace Ω hΩb hΩL p))
      | .neumann => ∀ ι j, ∫ x in (Ω : Set (Fin (k + 1) → ℝ)), (U ι j).value x = 0)
    (u : Fin I → (Fin (k + 1) → ℝ) → ℝ) (G : Fin I → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hconv : ∀ ι, ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar (k + 1) p hp hpn →
      MemSobolev Ω s hs (u ι) (G ι) ∧
      Tendsto (fun j => eLpNorm (fun x => (U ι j).value x - u ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U ι j).grad x) - G ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0)) :
    -- `δ₁` and `dist(·, ⋃ᵢ Kⁱ)`, as in `lem_cover`
    let distK : (Fin (k + 1) → ℝ) → ENNReal := fun x =>
      ⨅ (i : Fin 4) (y ∈ K i), ENNReal.ofReal (len (x - (y : Fin (k + 1) → ℝ)))
    let δ₁ : ℝ :=
      (min (separationGap P Ω K hsep.compact hsep.disjoint)
        (min 1 (match P with
          | .dirichlet => ⨅ (i : Fin 4) (y ∈ K i) (z ∈ frontier (Ω : Set (Fin (k + 1) → ℝ))),
              ENNReal.ofReal (len ((y : Fin (k + 1) → ℝ) - z))
          | .neumann => ⊤))).toReal
    -- the Jordan pair `μ` on `Q` is the restriction to `Q` of the Jordan parts of `ζ`
    let Represents : (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) →
        SignedMeasure (Fin (k + 1) → ℝ) → Radon.LocalSigned Q → Prop := fun Q ζ μ =>
      μ.pos = (ζ.toJordanDecomposition.posPart : Measure (Fin (k + 1) → ℝ)).comap
          (Subtype.val : Q → (Fin (k + 1) → ℝ)) ∧
        μ.neg = (ζ.toJordanDecomposition.negPart : Measure (Fin (k + 1) → ℝ)).comap
          (Subtype.val : Q → (Fin (k + 1) → ℝ))
    -- (L2) with the named limit `m`
    let VagueTo : (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) →
        (Fin I → ℕ → Radon.LocalSigned Q) → Radon.LocalSigned Q → Prop := fun Q mSeq m =>
      ∀ (ι : Fin I) (φ : C_c(Q, ℝ)),
        Tendsto (fun j => (∫ x, φ x ∂(mSeq ι j).pos) - ∫ x, φ x ∂(mSeq ι j).neg)
          atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))
    -- the sign structure on a patch `O` of type `i`, and on a source-free patch
    let TypeClaims : Set (Fin (k + 1) → ℝ) → (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) →
        (Fin I → ℕ → Radon.LocalSigned Q) → Radon.LocalSigned Q → Prop := fun O Q mSeq m =>
      (∀ i : Fin 4, O ⊆ Subtype.val '' separationNbhd P Ω K hsep.compact hsep.disjoint i →
        (∀ ι j, (if i = 0 ∨ i = 2 then (mSeq ι j).neg else (mSeq ι j).pos) = 0) ∧
        (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
        ((i = 0 ∨ i = 1) → ∀ E : Set Q, MeasurableSet E →
          IsPolar p (Subtype.val '' E) → (if i = 0 ∨ i = 2 then m.pos else m.neg) E = 0) ∧
        ((i = 2 ∨ i = 3) → ∃ E : Set Q, MeasurableSet E ∧
          IsPolar p (Subtype.val '' E) ∧ (if i = 0 ∨ i = 2 then m.pos else m.neg) Eᶜ = 0)) ∧
      (Disjoint O {x | distK x ≤ ENNReal.ofReal (δ₁ / 6)} →
        m.pos = 0 ∧ m.neg = 0 ∧
        ∀ᶠ j in atTop, ∀ ι, (mSeq ι j).pos = 0 ∧ (mSeq ι j).neg = 0)
    -- the separated measure `λ̂` on `ℝⁿ`
    let lamHat : SignedMeasure (Fin (k + 1) → ℝ) :=
      (separatedCombination P Ω lam).map Subtype.val
    ∀ (x₀ : Fin (k + 1) → ℝ) (r : ℝ), 0 < r →
      closure (euclidBall x₀ r : Set (Fin (k + 1) → ℝ)) ⊆ (Ω : Set (Fin (k + 1) → ℝ)) →
      let Q := euclidBall x₀ r
      ∀ (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q),
        (∀ ι j, Represents Q
          ((volume.restrict (Ω : Set (Fin (k + 1) → ℝ))).withDensityᵥ (f ι j)) (mSeq ι j)) →
        Represents Q lamHat m →
        SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq
            (fun ι j x => (U ι j).value x) ∧
          VagueTo Q mSeq m ∧
          -- `v_ι := û^ι`, with the gradient `Dû^ι`
          (∀ ι, IsLocalFluxLimit Q p hp hpn (fun j x => (U ι j).value x) (u ι) (G ι)) ∧
          TypeClaims (Q : Set (Fin (k + 1) → ℝ)) Q mSeq m := by
  classical
  dsimp only
  intro x₀ r _ hQcl mSeq m hSeq hm
  let X := Fin (k + 1) → ℝ
  let Q := euclidBall x₀ r
  let W := (Ω : Set X)
  let Z := closure W
  let μ : Measure X := volume.restrict W
  let ζ : Fin I → ℕ → SignedMeasure X := fun ι j => μ.withDensityᵥ (f ι j)
  let ζ₀ : SignedMeasure X := (separatedCombination P Ω lam).map Subtype.val
  let D := fun ι j x => WithLp.ofLp ((U ι j).grad x)
  let v := fun ι j x => (U ι j).value x
  have hQ : Q ≤ Ω := subset_closure.trans hQcl
  have hQc : IsCompact (closure (Q : Set X)) :=
    (Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)).isCompact_closure
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hfI : ∀ ι j, Integrable (f ι j) μ :=
    fun ι j => MemLp.integrable le_top ((hf ι).memLp j)
  have hc : IsCenteredField Ω p hp hpn b := by
    obtain ⟨ν, Λ, _, _, hS, _⟩ := hb
    exact ⟨ν, Λ, hS⟩
  have hp1 : 1 ≤ p := le_of_lt (one_lt_two.trans hp)
  have hSob : ∀ ι j, MemSobolevLoc Q p hp1 (v ι j) (D ι j) :=
    fun ι j => sobolev_on (memSobolev_of_sobolevSpace (U ι j)) hQ
  have hConv (ι : Fin I) (s : ℝ) (hs : 1 ≤ s) (hsp : s < sStar (k + 1) p hp hpn) :
      MemSobolevLoc Q s hs (u ι) (G ι) ∧
        ∀ V : TopologicalSpace.Opens X, IsCompact (closure (V : Set X)) →
          closure (V : Set X) ⊆ Q →
          Tendsto (fun j => eLpNorm (v ι j - u ι) (ENNReal.ofReal s)
            (volume.restrict (V : Set X))) atTop (𝓝 0) ∧
          Tendsto (fun j => eLpNorm (fun x => len (D ι j x - G ι x)) (ENNReal.ofReal s)
            (volume.restrict (V : Set X))) atTop (𝓝 0) := by
    obtain ⟨hu, huv, hug⟩ := hconv ι s hs hsp
    have hg : Tendsto (fun j => eLpNorm (fun x => len (D ι j x - G ι x))
        (ENNReal.ofReal s) μ) atTop (𝓝 0) :=
      len_tendsto
        (fun j => (memSobolev_of_sobolevSpace (U ι j)).2.1.aestronglyMeasurable.sub
          hu.2.1.aestronglyMeasurable) hug
    refine ⟨sobolev_on hu hQ, fun V _ hV => ?_⟩
    have hle : volume.restrict (V : Set X) ≤ μ :=
      Measure.restrict_mono (subset_closure.trans (hV.trans hQ)) le_rfl
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds huv (fun _ => bot_le)
      (fun _ => eLpNorm_mono_measure _ hle),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => bot_le)
        (fun _ => eLpNorm_mono_measure _ hle)⟩
  have hTrunc (ι : Fin I) (t : ℝ) (ht : 0 < t) (y : X) (ρ : ℝ)
      (hB : closure (euclidBall y ρ : Set X) ⊆ Q) :
      (⨆ j : ℕ, ∫⁻ x in (euclidBall y ρ : Set X),
        ENNReal.ofReal (len (if |v ι j x| < t then D ι j x else 0) ^ p)) < ⊤ := by
    have hbdryι : match P with
        | .dirichlet => Bornology.IsBounded (range fun j =>
            (Submodule.Quotient.mk (U ι j) : TraceSpace Ω hΩb hΩL p))
        | .neumann => ∀ j, ∫ x in W, (U ι j).value x = 0 := by
      cases P
      · exact hbdry ι
      · exact hbdry ι
    have hCompact : ∃ C : ℝ, ∀ j t, 0 < t →
        (∫⁻ x in closure (Q : Set X) ∩ W, ENNReal.ofReal
          (len (if |v ι j x| < t then D ι j x else 0) ^ p)) ≤ ENNReal.ofReal (C * (1 + t)) := by
      apply compact_energy P Ω hΩb hΩc hΩL p hp hpn b hb K lam hsep (f ι)
        (hf ι) (U ι) (hU ι) ?_ (closure (Q : Set X)) hQc (Or.inl hQcl)
      cases P
      · exact hbdryι
      · exact hbdryι
    obtain ⟨C, hC⟩ := hCompact
    have hset : (euclidBall y ρ : Set X) ⊆ closure (Q : Set X) ∩ W := fun x hx =>
      ⟨subset_closure (hB (subset_closure hx)), hQ (hB (subset_closure hx))⟩
    refine lt_of_le_of_lt (iSup_le fun j => ?_) (ENNReal.ofReal_lt_top (r := C * (1 + t)))
    exact (lintegral_mono_set hset).trans (hC j t ht)
  have hVague (ι : Fin I) (φ : C_c(Q, ℝ)) :
      Tendsto (fun j => (∫ x, φ x ∂(mSeq ι j).pos) - ∫ x, φ x ∂(mSeq ι j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg)) := by
    let ψ : X → ℝ := Function.extend (Subtype.val : Q → X) φ 0
    have hψc : Continuous ψ :=
      HasCompactSupport.continuous_extend_zero Q.isOpen φ.continuous φ.hasCompactSupport
    have hψs : HasCompactSupport ψ := φ.hasCompactSupport.extend_zero continuous_subtype_val
    have hψq (x : Q) : ψ x = φ x := Subtype.val_injective.extend_apply _ _ x
    have hψ0 : ∀ x ∉ (Q : Set X), ψ x = 0 := by
      intro x hx
      exact Function.extend_apply' _ _ _ (by rintro ⟨y, rfl⟩; exact hx y.2)
    obtain ⟨C, hC⟩ := hψc.bounded_above_of_compact_support hψs
    let φZ : C(Z, ℝ) := ⟨ψ ∘ Subtype.val, hψc.comp continuous_subtype_val⟩
    have he := MeasurableEmbedding.subtype_coe (s := Z) isClosed_closure.measurableSet
    let e : ↥(P.carrier Ω) → Z := Set.inclusion (carrier_subset_closure P Ω)
    let ζZ : SignedMeasure Z := (separatedCombination P Ω lam).map e
    have hmap : ζZ.map Subtype.val = ζ₀ := by
      change ((separatedCombination P Ω lam).map e).map (Subtype.val : Z → X) = _
      ext1 E hE
      rw [VectorMeasure.map_apply _ he.measurable hE,
        VectorMeasure.map_apply _ (measurable_inclusion _) (he.measurable hE)]
      change _ = (separatedCombination P Ω lam).map Subtype.val E
      rw [VectorMeasure.map_apply _ measurable_subtype_coe hE]
      rfl
    have hμ : μ.restrict Z = μ := Measure.restrict_eq_self_of_ae_mem
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => subset_closure hx)
    have hlocal (α : SignedMeasure X) (z : Radon.LocalSigned Q)
        (h : z.pos = α.toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
          z.neg = α.toJordanDecomposition.negPart.comap (Subtype.val : Q → X)) :
        (∫ᵛ x, ψ x ∂<•α) = (∫ x, φ x ∂z.pos) - ∫ x, φ x ∂z.neg := by
      rw [local_integral_parts Q.isOpen.measurableSet α hψc.measurable C hC hψ0, h.1, h.2]
      simp_rw [hψq]
      rfl
    have hweak := lem_patch.whole_weak p hp hpn P Ω hΩb b hb K lam hsep I f hf ι φZ
    have hintegral :
        (fun j => ∫ᵛ x : Z, φZ x ∂<•((μ.comap (Subtype.val : Z → X)).withDensityᵥ
          (fun x => f ι j (x : X)))) =
          fun j => (∫ x, φ x ∂(mSeq ι j).pos) - ∫ x, φ x ∂(mSeq ι j).neg := by
      funext j
      change (∫ᵛ x : Z, ψ x ∂<•((μ.comap (Subtype.val : Z → X)).withDensityᵥ
          (fun x => f ι j (x : X)))) = _
      rw [← he.integral_map_vectorMeasure, density_map_of_support isClosed_closure.measurableSet
        hμ (hfI ι j)]
      exact hlocal (ζ ι j) (mSeq ι j) (hSeq ι j)
    have hlim : (∫ᵛ x : Z, φZ x ∂<•ζZ) = (∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg := by
      change (∫ᵛ x : Z, ψ x ∂<•ζZ) = _
      rw [← he.integral_map_vectorMeasure, hmap]
      exact hlocal ζ₀ m hm
    change Tendsto _ atTop (𝓝 (∫ᵛ x : Z, φZ x ∂<•ζZ)) at hweak
    rw [hintegral, hlim] at hweak
    exact hweak
  refine ⟨?_, hVague, fun ι => ⟨D ι, hSob ι, hConv ι, fun t ht y ρ _ => hTrunc ι t ht y ρ⟩, ?_⟩
  · refine ⟨centered_on hQ hc, D, hSob, ?_, ⟨m, hVague⟩, u, G,
      fun ι => ⟨hConv ι, fun t ht y ρ _ => hTrunc ι t ht y ρ⟩⟩
    intro ι j
    refine ⟨?_, ?_⟩
    · intro y ρ hρ hB
      let B := euclidBall y ρ
      have hBQ : B ≤ Q := subset_closure.trans hB
      let incl : B → Q := Set.inclusion hBQ
      have hfinite (μ' : Measure Q) (hLF : IsLocallyFiniteMeasure μ') :
          IsFiniteMeasure (μ'.comap incl) := by
        let _ : IsLocallyFiniteMeasure μ' := hLF
        have hK : IsCompact ((Subtype.val : Q → X) ⁻¹' closure (B : Set X)) := by
          rw [Subtype.isCompact_iff, image_preimage_eq_of_subset
            (fun x hx => ⟨⟨x, hB hx⟩, rfl⟩)]
          exact (Metric.isBounded_ball.subset (euclidBall_subset_ball y ρ)).isCompact_closure
        refine ⟨?_⟩
        rw [(TopologicalSpace.Opens.isOpenEmbedding_of_le hBQ).measurableEmbedding.comap_apply]
        exact (measure_mono (by rintro _ ⟨a, _, rfl⟩; exact subset_closure a.2)).trans_lt
          hK.measure_lt_top
      let _ : IsFiniteMeasure ((mSeq ι j).pos.comap incl) :=
        hfinite _ (mSeq ι j).pos_lf
      let _ : IsFiniteMeasure ((mSeq ι j).neg.comap incl) :=
        hfinite _ (mSeq ι j).neg_lf
      change IsBallEnergyMeasure y ρ hρ p
        (((mSeq ι j).pos.comap incl).toSignedMeasure - ((mSeq ι j).neg.comap incl).toSignedMeasure)
      have hh := local_density_on hBQ (hBQ.trans hQ) (hfI ι j) (mSeq ι j) (hSeq ι j)
      rw [hh]
      exact ball_energy_density y ρ hρ p
        (((hf ι).memLp j).mono_measure (Measure.restrict_mono (hBQ.trans hQ) le_rfl))
    · intro φ hφ
      obtain ⟨hint, hEq⟩ := local_energy_identity P Ω Q hQ hΩb hΩL p b (U ι j)
        (hfI ι j) (hU ι j) φ hφ
      refine ⟨hint, hEq.trans ?_⟩
      obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
      change (∫ᵛ x, φ x ∂<•ζ ι j) = _
      rw [local_integral_parts Q.isOpen.measurableSet (ζ ι j) hφ.1.continuous.measurable C hC
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)))]
      have hh : (mSeq ι j).pos = (ζ ι j).toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
          (mSeq ι j).neg = (ζ ι j).toJordanDecomposition.negPart.comap (Subtype.val : Q → X) :=
        hSeq ι j
      rw [hh.1, hh.2]
      rfl
  · cases P
    · exact interior_measure_type .dirichlet Ω hΩb p hp hpn b hb K lam hsep I f hf
        Q hQ mSeq m hSeq hm
    · exact interior_measure_type .neumann Ω hΩb p hp hpn b hb K lam hsep I f hf Q hQ mSeq m hSeq hm

end PLaplace.Paper

end
