/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.GlobalSymbolAdjoint
public import LeanPool.AtiyahSinger.Analysis.PseudodifferentialAdjoint
public import LeanPool.AtiyahSinger.Analysis.PseudodifferentialSpace

import LeanPool.AtiyahSinger.Analysis.CompactLocalSymbolCalculus

/-!
# Principal classes of actual Hermitian PDO adjoints

Public module ID: M0871.

D02/D05/A02: retain the principal class in the local weighted construction of
SG III.3.11, then assemble it using (3.17)-(3.19). These global quotient and
cross-density statements are project consequences, not new numbered book lemmas.
The metrics stay fixed. A density change cancels at principal order, while the
actual adjoint difference has order m-1. No ellipticity is assumed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory PseudodifferentialOperator
open scoped Manifold ContDiff SchwartzMap Matrix.Norms.Elementwise ComplexConjugate


variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E F : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, InnerProductSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]

variable [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hHE : IsSmoothHermitianBundle (n := n) (r := r) E]
  [hHF : IsSmoothHermitianBundle (n := n) (r := q) F]
  [hT : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MeasurableSpace M] [hBorel : BorelSpace M]
  {μ : Measure M} [hμ : IsSmoothPositiveMeasure (n := n) μ]

include hM hHE hHF hT hSC hC hBorel hμ

omit hHE hHF hT hSC hC [MeasurableSpace M] hBorel hμ in
/-- Use the reverse chart frames with a specified quantization and symbol. -/
def swappedChartPiece {m l : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := r) (q := q) E F m)
    (w : SymbolFunction n q r) (hw : IsSymbol Set.univ l w)
    (W : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin q)) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin r)))
    (hW : ∀ v z, W v z = quantize w v z) :
    PseudodifferentialPiece (n := n) (r := q) (q := r) F E l where
  chart := L.chart
  chart_mem_atlas := L.chart_mem_atlas
  input := L.output
  output := L.input
  input_support_in_output_frame := L.output_support_in_input_frame
  output_support_in_input_frame := L.input_support_in_output_frame
  operator := W
  symbol := w
  isSymbol := hw
  operator_apply := hW

omit hSC hC [MeasurableSpace M] hBorel hμ in
private theorem isGlobalSymbol_swappedChartPiece_sub_adjoint {m : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := r) (q := q) E F m)
    (w : SymbolFunction n q r) (hw : IsSymbol Set.univ m w)
    (W : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin q)) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin r)))
    (hW : ∀ v z, W v z = quantize w v z)
    (β ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hβK : ∀ z ∈ tsupport L.input.cutoff ∪ tsupport L.output.cutoff, β z = 1)
    (hρpos : ∀ z ∈ L.chart.target, 0 < ρ z)
    (GE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (GF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q))
    (hGE : letI := L.input.frame_mem_atlas
      ∀ z ∈ L.chart.target ∩ L.chart.symm ⁻¹' L.input.frame.baseSet,
        GE z = hermitianFrameGram E L.input.frame (L.chart.symm z))
    (hGF : letI := L.output.frame_mem_atlas
      ∀ z ∈ L.chart.target ∩ L.chart.symm ⁻¹' L.output.frame.baseSet,
        GF z = hermitianFrameGram F L.output.frame (L.chart.symm z)) :
    let A := cutoffMatrix β (fun z ↦ (ρ z)⁻¹ • (GE z).inverse)
    let B := cutoffMatrix β (fun z ↦ ρ z • GF z)
    let a : SymbolFunction n r q := fun z ξ ↦ cutoffAmplitude β β L.symbol z z ξ
    let d := w - matrixSymbol A B (symbolAdjoint a)
    let b := zeroExtendedSymbol Set.univ β d
    IsSymbol Set.univ (m - 1) b → HasCompactSupport b →
      IsGlobalSymbol (n := n) (r := q) (q := r) F E (m - 1)
        ((swappedChartPiece L w hw W hW).globalSymbolFunction -
          globalSymbolAdjoint (r := r) (q := q) L.globalSymbolFunction) := by
  classical
  let V := EuclideanSpace ℝ (Fin n)
  let H (s : ℕ) := EuclideanSpace ℂ (Fin s)
  let c := L.chart
  let := L.input.frame_mem_atlas
  let := L.output.frame_mem_atlas
  intro A B a d b hb hbc
  let LT := swappedChartPiece L w hw W hW
  let R := swappedChartPiece L b hb (quantizeSchwartz (m - 1) b hb hbc)
    (quantizeSchwartz_apply (m - 1) b hb hbc)
  have heq : LT.globalSymbolFunction -
      globalSymbolAdjoint (r := r) (q := q) L.globalSymbolFunction =
      R.globalSymbolFunction := by
    funext x ξ
    by_cases hx : x ∈ c.source ∩ L.input.frame.baseSet ∩ L.output.frame.baseSet
    · have hz : c x ∈ symbolChartDomain E F c L.input.frame L.output.frame :=
        ⟨⟨c.map_source hx.1.1,
          by simpa only [Set.mem_preimage, c.left_inv hx.1.1] using hx.1.2⟩,
          by simpa only [Set.mem_preimage, c.left_inv hx.1.1] using hx.2⟩
      have hz' : c x ∈ symbolChartDomain F E c L.output.frame L.input.frame :=
        ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩
      have hGEeq := hGE (c x) (show c x ∈ c.target ∩ c.symm ⁻¹' L.input.frame.baseSet
        from ⟨hz.1.1, hz.1.2⟩)
      have hGFeq := hGF (c x) (show c x ∈ c.target ∩ c.symm ⁻¹' L.output.frame.baseSet
        from ⟨hz.1.1, hz.2⟩)
      let t : SymbolFunction n q r :=
        matrixSymbol (fun z ↦ (GE z).inverse) GF (symbolAdjoint L.symbol)
      have hcoord :
          globalSymbolInChart F E LT.globalSymbolFunction c L.output.frame L.input.frame
              (c x) (covectorInChart c x ξ) -
            globalSymbolInChart F E
              (globalSymbolAdjoint (r := r) (q := q) L.globalSymbolFunction)
              c L.output.frame L.input.frame (c x) (covectorInChart c x ξ) =
          globalSymbolInChart F E R.globalSymbolFunction c L.output.frame L.input.frame
              (c x) (covectorInChart c x ξ) := by
        erw [LT.globalSymbolInChart_globalSymbolFunction _ _ hz',
          R.globalSymbolInChart_globalSymbolFunction _ _ hz']
        change ((L.input.cutoff (c x) * L.output.cutoff (c x) : ℝ) : ℂ) •
            w (c x) (covectorInChart c x ξ) -
            globalSymbolInChart F E
              (globalSymbolAdjoint (r := r) (q := q) L.globalSymbolFunction)
              c L.output.frame L.input.frame (c x) (covectorInChart c x ξ) =
          ((L.input.cutoff (c x) * L.output.cutoff (c x) : ℝ) : ℂ) •
            b (c x) (covectorInChart c x ξ)
        rw [globalSymbolInChart_globalSymbolAdjoint _ _ _ _ _ _ hz.1.2 hz.2,
          L.globalSymbolInChart_globalSymbolFunction _ _ hz, ← hGEeq, ← hGFeq]
        have htrans (η : V) :
            (GE (c x)).inverse.comp
              ((((L.output.cutoff (c x) * L.input.cutoff (c x) : ℝ) : ℂ) •
                L.symbol (c x) η).adjoint.comp (GF (c x))) =
              ((L.input.cutoff (c x) * L.output.cutoff (c x) : ℝ) : ℂ) • t (c x) η := by
          ext v : 1
          change (GE (c x)).inverse
            (((((L.output.cutoff (c x) * L.input.cutoff (c x) : ℝ) : ℂ) •
              L.symbol (c x) η).adjoint) (GF (c x) v)) =
            ((L.input.cutoff (c x) * L.output.cutoff (c x) : ℝ) : ℂ) •
              (GE (c x)).inverse ((L.symbol (c x) η).adjoint (GF (c x) v))
          simp only [map_smulₛₗ, Complex.conj_ofReal, smul_apply, RingHom.id_apply,
            mul_comm (L.output.cutoff (c x))]
        rw [htrans]
        by_cases hin : L.input.cutoff (c x) = 0
        · simp [hin]
        have hone : β (c x) = 1 := hβK _ (Or.inl (subset_tsupport _ hin))
        have ha (η : V) : symbolAdjoint a (c x) η = symbolAdjoint L.symbol (c x) η := by
          simp [symbolAdjoint, a, cutoffAmplitude, hone]
        have hdiag (η : V) : matrixSymbol A B (symbolAdjoint a) (c x) η = t (c x) η := by
          change (A (c x)).comp ((symbolAdjoint a (c x) η).comp (B (c x))) = _
          rw [ha]
          ext v : 1
          change β (c x) • ((ρ (c x))⁻¹ • (GE (c x)).inverse
            (symbolAdjoint L.symbol (c x) η (β (c x) • (ρ (c x) • GF (c x) v)))) =
              (GE (c x)).inverse (symbolAdjoint L.symbol (c x) η (GF (c x) v))
          simp only [hone, ContinuousLinearMap.map_smul_of_tower, smul_smul, one_mul,
            inv_mul_cancel₀ (ne_of_gt (hρpos _ (c.map_source hx.1.1))), one_smul]
        simp only [b, zeroExtendedSymbol, Set.mem_univ, ite_true, hone,
          Complex.ofReal_one, one_smul, d, Pi.sub_apply, hdiag, smul_sub]
      -- The Gram operators belong to the original installed metrics on these exact frames.
      rw [globalSymbolInChart_covectorInChart _ _ _ c L.chart_mem_atlas
          L.output.frame L.input.frame x hx.1.1 ξ,
        globalSymbolInChart_covectorInChart _ _ _ c L.chart_mem_atlas
          L.output.frame L.input.frame x hx.1.1 ξ,
        globalSymbolInChart_covectorInChart _ _ _ c L.chart_mem_atlas
          L.output.frame L.input.frame x hx.1.1 ξ] at hcoord
      ext v : 1
      have hv := congrArg (fun D : H q →L[ℂ] H r ↦
        L.input.frame.symmL ℂ x (D (L.output.frame.continuousLinearMapAt ℂ x v))) hcoord
      change L.input.frame.symmL ℂ x
        (L.input.frame.continuousLinearMapAt ℂ x (LT.globalSymbolFunction x ξ
            (L.output.frame.symmL ℂ x (L.output.frame.continuousLinearMapAt ℂ x v))) -
          L.input.frame.continuousLinearMapAt ℂ x
            (globalSymbolAdjoint (r := r) (q := q) L.globalSymbolFunction x ξ
              (L.output.frame.symmL ℂ x (L.output.frame.continuousLinearMapAt ℂ x v)))) =
        L.input.frame.symmL ℂ x (L.input.frame.continuousLinearMapAt ℂ x
          (R.globalSymbolFunction x ξ
            (L.output.frame.symmL ℂ x (L.output.frame.continuousLinearMapAt ℂ x v)))) at hv
      simpa only [Pi.sub_apply, sub_apply, map_sub,
        L.output.frame.symmL_continuousLinearMapAt hx.2,
        L.input.frame.symmL_continuousLinearMapAt hx.1.2] using hv
    · have hx' : x ∉ L.chart.source ∩ L.output.frame.baseSet ∩ L.input.frame.baseSet := by
        simpa only [Set.inter_right_comm] using hx
      have hxL : x ∉ L.chart.source ∩ L.input.frame.baseSet ∩ L.output.frame.baseSet := hx
      have hzero : L.globalSymbolFunction x ξ = 0 := by
        simp only [PseudodifferentialPiece.globalSymbolFunction, ite_eq_right hxL]
      have hzeroAdj : globalSymbolAdjoint (r := r) (q := q) L.globalSymbolFunction x ξ = 0 := by
        simp [globalSymbolAdjoint, hzero]
      simp only [Pi.sub_apply, hzeroAdj, sub_zero,
        PseudodifferentialPiece.globalSymbolFunction, LT, R, swappedChartPiece, ite_eq_right hx']
  change IsGlobalSymbol (n := n) (r := q) (q := r) F E (m - 1)
    (LT.globalSymbolFunction - globalSymbolAdjoint (r := r) (q := q) L.globalSymbolFunction)
  rw [heq]
  exact R.isGlobalSymbol_globalSymbolFunction

omit hM hHE hHF hT hSC hC [MeasurableSpace M] hBorel hμ in
/-- Weighted adjoints retain the expected symbol up to one lower order. -/
theorem isSymbol_weightedAdjointDifference {m : ℝ}
    (a p : SymbolFunction n r q) (q₀ : SymbolFunction n q r)
    (hq₀ : IsSymbol Set.univ m q₀) (hpLow : IsSymbol Set.univ (m - 1) (p - a))
    (hqLow : IsSymbol Set.univ (m - 1) (q₀ - symbolAdjoint p))
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q))
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
    (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) :
    IsSymbol Set.univ (m - 1)
      (amplitudeSymbol (matrixAmplitude A B q₀) - matrixSymbol A B (symbolAdjoint a)) := by
  have h₁ := isSymbol_amplitudeSymbol_matrixAmplitude_sub m q₀ hq₀ A B hA hcA hB hcB
  have h₂ := isSymbol_matrixSymbol Set.univ isOpen_univ (m - 1)
    (q₀ - symbolAdjoint p) hqLow A B hA.contDiffOn hB.contDiffOn
  have h₃ := isSymbol_matrixSymbol Set.univ isOpen_univ (m - 1)
    (symbolAdjoint (p - a)) (hpLow.symbolAdjoint isOpen_univ) A B hA.contDiffOn hB.contDiffOn
  have hsub : symbolAdjoint (p - a) = symbolAdjoint p - symbolAdjoint a := by
    funext z ξ
    exact map_sub ContinuousLinearMap.adjoint (p z ξ) (a z ξ)
  have heq : amplitudeSymbol (matrixAmplitude A B q₀) - matrixSymbol A B (symbolAdjoint a) =
      (amplitudeSymbol (matrixAmplitude A B q₀) - matrixSymbol A B q₀) +
        matrixSymbol A B (q₀ - symbolAdjoint p) + matrixSymbol A B (symbolAdjoint (p - a)) := by
    rw [hsub]
    ext z ξ v
    simp only [matrixSymbol, Pi.sub_apply, Pi.add_apply, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel_nf
  rw [heq]
  exact (h₁.add isOpen_univ h₂).add isOpen_univ h₃

omit hHE hHF in
private theorem isSmoothingOperator_zero :
    IsSmoothingOperator μ (0 : smoothSections (n := n) (r := q) F →ₗ[ℂ]
      smoothSections (n := n) (r := r) E) := by
  let K₀ : SmoothKernel (n := n) (r := q) (q := r) F E :=
    { toFun := fun _ _ ↦ 0
      isSmooth := by
        intro e f _ _
        change ContMDiffOn _ _ ∞ (fun z : M × M ↦
          kernelInFrames F E (fun _ _ ↦ 0) e f z) _
        simp only [kernelInFrames, ContinuousLinearMap.zero_comp,
          ContinuousLinearMap.comp_zero]
        exact contMDiffOn_const }
  refine ⟨K₀, ?_⟩
  ext u x
  simp [SmoothKernel.toLinearMap, SmoothKernel.apply, K₀]

-- The weighted local representation retains its pairing and principal remainders together.
/-- A single local adjoint representation retains its map and its Hermitian principal class. -/
theorem PseudodifferentialPiece.exists_representation_formalAdjoint {m : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := r) (q := q) E F m)
    (T : smoothSections (n := n) (r := q) F →ₗ[ℂ]
      smoothSections (n := n) (r := r) E)
    (hT : ∀ u v, smoothSectionPairing μ F (L.toLinearMap u) v =
      smoothSectionPairing μ E u (T v)) :
    ∃ (N : ℕ) (L' : Fin N → PseudodifferentialPiece (n := n) (r := q) (q := r) F E m),
      IsSmoothingOperator μ (T - ∑ j, (L' j).toLinearMap) ∧
        globalPrincipalSymbolClass F E m (∑ j, (L' j).globalSymbol) =
          globalPrincipalSymbolAdjoint (globalPrincipalSymbolClass E F m L.globalSymbol) := by
  classical
  let h := SmoothHermitianMetric.ofInnerProduct (n := n) (r := r) E
  let k := SmoothHermitianMetric.ofInnerProduct (n := n) (r := q) F
  let V := EuclideanSpace ℝ (Fin n)
  let H (s : ℕ) := EuclideanSpace ℂ (Fin s)
  let c := L.chart
  let := L.input.frame_mem_atlas
  let := L.output.frame_mem_atlas
  -- A common plateau lies strictly inside the original chart and both original frames.
  let K := tsupport L.input.cutoff ∪ tsupport L.output.cutoff
  let U := c.target ∩ c.symm ⁻¹' (L.input.frame.baseSet ∩ L.output.frame.baseSet)
  have hK : IsCompact K := L.input.compact_support.union L.output.compact_support
  have hU : IsOpen U := c.continuousOn_symm.isOpen_inter_preimage c.open_target
    (L.input.frame.open_baseSet.inter L.output.frame.open_baseSet)
  have hKU : K ⊆ U := by
    rintro z (hz | hz)
    · exact ⟨(L.input.support_subset hz).1, (L.input.support_subset hz).2,
        L.input_support_in_output_frame hz⟩
    · exact ⟨(L.output.support_subset hz).1, L.output_support_in_input_frame hz,
        (L.output.support_subset hz).2⟩
  obtain ⟨β, hβ, hcβ, hsβ, honeβ⟩ := exists_compact_cutoff_one_near K U hK hU hKU
  have hβK (z : V) (hz : z ∈ K) : β z = 1 :=
    (interior_subset (s := {z : V | β z = 1})) (honeβ hz)
  obtain ⟨χ, hχ, hcχ, _, honeχ⟩ :=
    exists_compact_cutoff_one_near (tsupport β) Set.univ hcβ isOpen_univ (Set.subset_univ _)
  -- Compactify the original Schwartz operator before constructing its Hermitian adjoint.
  let p₀ := cutoffSymbol β β L.symbol
  have hp₀ : IsSymbol Set.univ m p₀ :=
    isSymbol_cutoffSymbol m L.symbol L.isSymbol β β hβ hβ hcβ hcβ
  let P₀ := amplitudeOperator m (cutoffAmplitude β β L.symbol)
    (isAmplitude_cutoffAmplitude m L.symbol L.isSymbol β β hβ hβ)
    (hasCompactSupport_cutoffAmplitude L.symbol β β hcβ hcβ)
  have hP₀ (v : 𝓢(V, H r)) (z : V) : P₀ v z = quantize p₀ v z := by
    rw [show P₀ v z = amplitudeApply (cutoffAmplitude β β L.symbol) v z from
      amplitudeOperator_apply m _ _ _ v z]
    exact (congrFun (quantize_amplitudeSymbol m _
      (isAmplitude_cutoffAmplitude m L.symbol L.isSymbol β β hβ hβ)
      (hasCompactSupport_cutoffAmplitude L.symbol β β hcβ hcβ) v) z).symm
  have hP₀support : HasOperatorSupport (tsupport β) P₀ := by
    simpa only [Set.union_self] using
      hasOperatorSupport_cutoff m L.symbol L.isSymbol β β hβ hβ hcβ hcβ
  have hp₀compact : HasCompactSupport p₀ :=
    hcβ.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_symbol_subset_of_hasOperatorSupport m p₀ hp₀ P₀ hP₀
        (tsupport β) (isClosed_tsupport β) hP₀support)
  let Q := localFormalAdjoint m p₀ hp₀ P₀ hP₀ (tsupport β) hcβ hP₀support
  let q₀ := adjointSymbol χ p₀
  have hq₀ : IsSymbol Set.univ m q₀ :=
    isSymbol_adjointSymbol m p₀ hp₀ hp₀compact χ hχ hcχ
  have hQ (v : 𝓢(V, H q)) (z : V) : Q v z = quantize q₀ v z :=
    localFormalAdjoint_apply m p₀ hp₀ P₀ hP₀ (tsupport β) hcβ hP₀support
      χ hχ hcχ honeχ v z
  have hQpair : IsSchwartzFormalAdjoint P₀ Q :=
    isSchwartzFormalAdjoint_localFormalAdjoint m p₀ hp₀ P₀ hP₀
      (tsupport β) hcβ hP₀support
  -- The density and its inverse need smoothness only on this chart target.
  obtain ⟨ρ, hρ, hρpos, hρmap⟩ := hμ.exists_smooth_density c L.chart_mem_atlas
  obtain ⟨GE, hGE, hGEinv, hGEpair⟩ := exists_chart_gram_operator h c
    L.chart_mem_atlas L.input.frame
  obtain ⟨GF, hGF, _, hGFpair⟩ := exists_chart_gram_operator k c L.chart_mem_atlas L.output.frame
  have hUE : U ⊆ c.target ∩ c.symm ⁻¹' L.input.frame.baseSet :=
    fun z hz ↦ ⟨hz.1, hz.2.1⟩
  have hUF : U ⊆ c.target ∩ c.symm ⁻¹' L.output.frame.baseSet :=
    fun z hz ↦ ⟨hz.1, hz.2.2⟩
  let A : V → H r →L[ℂ] H r := cutoffMatrix β (fun z ↦ (ρ z)⁻¹ • (GE z).inverse)
  let B : V → H q →L[ℂ] H q := cutoffMatrix β (fun z ↦ ρ z • GF z)
  have hA : ContDiff ℝ ∞ A := contDiff_cutoffMatrix U hU _
    (((hρ.mono (fun _ (hz : _ ∈ U) ↦ hz.1)).inv
      (fun z (hz : z ∈ U) ↦ ne_of_gt (hρpos z hz.1))).smul (hGEinv.mono hUE)) β hβ hsβ
  have hB : ContDiff ℝ ∞ B := contDiff_cutoffMatrix U hU _
    ((hρ.mono (fun _ (hz : _ ∈ U) ↦ hz.1)).smul (hGF.mono hUF)) β hβ hsβ
  have hcA : HasCompactSupport A := hasCompactSupport_cutoffMatrix β _ hcβ
  have hcB : HasCompactSupport B := hasCompactSupport_cutoffMatrix β _ hcβ
  let W := (matrixMultiplierCLM A hA hcA).comp
    (Q.comp (matrixMultiplierCLM B hB hcB))
  let w := amplitudeSymbol (matrixAmplitude A B q₀)
  have hw : IsSymbol Set.univ m w :=
    isSymbol_amplitudeSymbol m _ (isAmplitude_matrixAmplitude m q₀ hq₀ A B hA hB)
      (hasCompactSupport_matrixAmplitude A B q₀ hcA hcB)
  have hW (v : 𝓢(V, H q)) (z : V) : W v z = quantize w v z := by
    change matrixMultiplierCLM A hA hcA (Q (matrixMultiplierCLM B hB hcB v)) z = _
    rw [matrixMultiplierCLM_apply, hQ]
    exact (quantize_matrixAmplitude m q₀ hq₀ A B hA hcA hB hcB v z).symm
  let LT := swappedChartPiece L w hw W hW
  have hpair : IsMetricFormalAdjoint h k μ L.toLinearMap LT.toLinearMap := by
    intro u v
    let u₀ := L.input.localize L.chart_mem_atlas u
    let v₀ := L.output.localize L.chart_mem_atlas v
    let b := matrixMultiplierCLM B hB hcB v₀
    have hu₀zero (z : V) (hz : z ∉ tsupport L.input.cutoff) : u₀ z = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hz' ↦ hz (L.input.tsupport_localizedFunction_subset u hz'))
    have hv₀zero (z : V) (hz : z ∉ tsupport L.output.cutoff) : v₀ z = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hz' ↦ hz (L.output.tsupport_localizedFunction_subset v hz'))
    have hβgrowth : (fun z : V ↦ (β z : ℂ)).HasTemperateGrowth :=
      (hcβ.comp_left (g := Complex.ofRealCLM) rfl).hasTemperateGrowth
        (Complex.ofRealCLM.contDiff.comp hβ)
    have hβu : SchwartzMap.smulLeftCLM (H r) (fun z ↦ (β z : ℂ)) u₀ = u₀ := by
      ext z : 1
      rw [SchwartzMap.smulLeftCLM_apply_apply hβgrowth]
      by_cases hz : z ∈ tsupport L.input.cutoff
      · rw [hβK z (Or.inl hz), Complex.ofReal_one, one_smul]
      · rw [hu₀zero z hz, smul_zero]
    have hP₀apply (z : V) : P₀ u₀ z = β z • L.operator u₀ z := by
      rw [show P₀ u₀ z = amplitudeApply (cutoffAmplitude β β L.symbol) u₀ z from
        amplitudeOperator_apply m _ _ _ u₀ z]
      rw [amplitudeApply_cutoffAmplitude m L.symbol L.isSymbol β β hβ hβ hcβ hcβ,
        hβu, ← L.operator_apply]
    have hb (z : V) : b z = ρ z • GF z (v₀ z) := by
      rw [show b z = B z (v₀ z) from matrixMultiplierCLM_apply B hB hcB v₀ z]
      change β z • (ρ z • GF z (v₀ z)) = _
      by_cases hz : z ∈ tsupport L.output.cutoff
      · rw [hβK z (Or.inr hz), one_smul]
      · rw [hv₀zero z hz, map_zero, smul_zero, smul_zero]
    have hWapply (z : V) :
        W v₀ z = β z • ((ρ z)⁻¹ • (GE z).inverse (Q b z)) :=
      matrixMultiplierCLM_apply A hA hcA (Q b) z
    -- Move each global pairing into this single original chart using its prescribed density.
    have hleftChart := installedMetric_chartPairing_extend_left k L.output L.chart_mem_atlas
      ρ hρ.continuousOn (fun z hz ↦ (hρpos z hz).le) hρmap GF
      (fun z hz a b ↦ (hGFpair z (L.output.support_subset hz)).2 a b) v (L.operator u₀)
    have hrightChart := installedMetric_chartPairing_extend_right h L.input L.chart_mem_atlas
      ρ hρ.continuousOn (fun z hz ↦ (hρpos z hz).le) hρmap GE
      (fun z hz a b ↦ (hGEpair z (L.input.support_subset hz)).2 a b) u (W v₀)
    have hleft (z : V) : inner ℂ (P₀ u₀ z) (b z) =
        inner ℂ (L.operator u₀ z) (ρ z • GF z (v₀ z)) := by
      rw [hP₀apply, hb]
      by_cases hz : z ∈ tsupport L.output.cutoff
      · rw [hβK z (Or.inr hz), one_smul]
      · simp [hv₀zero z hz]
    have hright (z : V) : inner ℂ (u₀ z) (ρ z • GE z (W v₀ z)) =
        inner ℂ (u₀ z) (Q b z) := by
      by_cases hz : z ∈ tsupport L.input.cutoff
      · have hzE := L.input.support_subset hz
        obtain ⟨J, hJ⟩ := (hGEpair z hzE).1
        have hGI (a : H r) : GE z ((GE z).inverse a) = a := by
          rw [← hJ, ContinuousLinearMap.inverse_equiv]
          exact J.apply_symm_apply a
        rw [hWapply, hβK z (Or.inl hz), one_smul, ContinuousLinearMap.map_smul_of_tower, hGI,
          smul_smul, mul_inv_cancel₀ (ne_of_gt (hρpos z hzE.1)), one_smul]
      · simp [hu₀zero z hz]
    change k.sectionPairing μ (L.output.extend L.chart_mem_atlas (L.operator u₀)) v =
      h.sectionPairing μ u (L.input.extend L.chart_mem_atlas (W v₀))
    rw [hleftChart, hrightChart]
    calc
      _ = ∫ z, inner ℂ (P₀ u₀ z) (b z) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun z ↦ (hleft z).symm))
      _ = ∫ z, inner ℂ (u₀ z) (Q b z) := hQpair u₀ b
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun z ↦ (hright z).symm))
  -- The original pairing identifies the supplied map with this very same local piece.
  have hmap : T = LT.toLinearMap :=
    (show IsMetricFormalAdjoint h k μ L.toLinearMap T from hT).unique hpair
  refine ⟨1, fun _ ↦ LT, ?_, ?_⟩
  · rw [hmap, Fin.sum_univ_one, sub_self]
    exact isSmoothingOperator_zero
  rw [Fin.sum_univ_one, globalPrincipalSymbolAdjoint_class]
  apply (globalPrincipalSymbolClass_eq_iff F E m _ _).mpr
  -- Retain all three remainders of order m-1 before canceling the density weights.
  let a : SymbolFunction n r q := fun z ξ ↦ cutoffAmplitude β β L.symbol z z ξ
  have hpLow : IsSymbol Set.univ (m - 1) (p₀ - a) := by
    have h := hasSymbolExpansion_cutoffSymbol m L.symbol L.isSymbol β β hβ hβ hcβ hcβ 1
    simpa only [Nat.cast_one, Finset.sum_range_one, amplitudeExpansionTerm_zero] using h
  have hqLow : IsSymbol Set.univ (m - 1) (q₀ - symbolAdjoint p₀) :=
    isSymbol_adjointSymbol_sub m p₀ hp₀ hp₀compact χ hχ hcχ (by
      intro z hz
      apply interior_subset (honeχ _)
      exact tsupport_symbol_subset_of_hasOperatorSupport m p₀ hp₀ P₀ hP₀
        (tsupport β) (isClosed_tsupport β) hP₀support hz)
  let d : SymbolFunction n q r := w - matrixSymbol A B (symbolAdjoint a)
  have hd : IsSymbol Set.univ (m - 1) d :=
    isSymbol_weightedAdjointDifference a p₀ q₀ hq₀ hpLow hqLow A B hA hcA hB hcB
  -- A final compact plateau packages that lower-order difference as a genuine global symbol.
  let b := zeroExtendedSymbol Set.univ β d
  have hb : IsSymbol Set.univ (m - 1) b :=
    isSymbol_zeroExtendedSymbol Set.univ isOpen_univ (m - 1) β hβ hcβ
      (Set.subset_univ _) d hd
  have hbc : HasCompactSupport b :=
    hasCompactSupport_zeroExtendedSymbol Set.univ β d hcβ
  have hGEeq (z : V) (hz : z ∈ c.target ∩ c.symm ⁻¹' L.input.frame.baseSet) :
      GE z = hermitianFrameGram E L.input.frame (c.symm z) := by
    ext v : 1
    apply ext_inner_left ℂ
    intro u
    rw [← (hGEpair z hz).2 u v, hermitianFrameGram_inner]
    rfl
  have hGFeq (z : V) (hz : z ∈ c.target ∩ c.symm ⁻¹' L.output.frame.baseSet) :
      GF z = hermitianFrameGram F L.output.frame (c.symm z) := by
    ext v : 1
    apply ext_inner_left ℂ
    intro u
    rw [← (hGFpair z hz).2 u v, hermitianFrameGram_inner]
    rfl
  exact isGlobalSymbol_swappedChartPiece_sub_adjoint L w hw W hW β ρ hβK hρpos
    GE GF hGEeq hGFeq hb hbc

namespace PseudodifferentialOperator

variable {m : ℝ} (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ m)

-- Kernel adjunction and finite assembly retain the same density and native metrics.
/-- The actual Hermitian adjoint has the fiber adjoint of the original principal class. -/
theorem principalSymbol_formalAdjoint :
    P.formalAdjoint.principalSymbol = globalPrincipalSymbolAdjoint P.principalSymbol := by
  classical
  let h := SmoothHermitianMetric.ofInnerProduct (n := n) (r := r) E
  let k := SmoothHermitianMetric.ofInnerProduct (n := n) (r := q) F
  obtain ⟨N, L, K, hK⟩ := P.isPseudodifferentialOperator
  let A (j : Fin N) : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ m :=
    ⟨(L j).toLinearMap, (L j).isPseudodifferentialOperator m⟩
  let Q (j : Fin N) : pseudodifferentialSpace (n := n) (r := q) (q := r) F E μ m :=
    (A j).formalAdjoint.toSpace
  have hT (j : Fin N) : IsMetricFormalAdjoint h k μ (L j).toLinearMap (Q j).val :=
    (A j).isFormalAdjoint_formalAdjoint
  obtain ⟨K', _, hK'⟩ := exists_installedMetricAdjoint_kernel (μ := μ) K
  have hKernelPair : IsMetricFormalAdjoint h k μ (K.toLinearMap μ) (K'.toLinearMap μ) := hK'
  let R : pseudodifferentialSpace (n := n) (r := q) (q := r) F E μ m :=
    ⟨K'.toLinearMap μ, IsSmoothingOperator.isPseudodifferentialOperator m _ ⟨K', rfl⟩⟩
  let S := pseudodifferentialOperatorOfSpace ((∑ j, Q j) + R)
  -- The actual finite sum satisfies the original same-metric integral identity.
  have hsum (s : Finset (Fin N)) :
      IsMetricFormalAdjoint h k μ ((∑ j ∈ s, (L j).toLinearMap) + K.toLinearMap μ)
        ((∑ j ∈ s, (Q j).val) + K'.toLinearMap μ) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, zero_add] using hKernelPair
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj, add_assoc] using (hT j).add ih
  have hrepr : P.toLinearMap = (∑ j, (L j).toLinearMap) + K.toLinearMap μ := by
    rw [hK]
    abel
  have hS : IsMetricFormalAdjoint h k μ P.toLinearMap S.toLinearMap := by
    rw [hrepr]
    simpa only [S, pseudodifferentialOperatorOfSpace, Submodule.coe_add,
      Submodule.coe_sum, R] using hsum Finset.univ
  have heq : P.formalAdjoint.toLinearMap = S.toLinearMap :=
    (show IsMetricFormalAdjoint h k μ P.toLinearMap P.formalAdjoint.toLinearMap from
      P.isFormalAdjoint_formalAdjoint).unique hS
  rw [P.formalAdjoint.principalSymbol_eq_of_toLinearMap_eq μ S heq]
  -- Each local class and the kernel class come from this same assembled representation.
  let σ := principalSymbolLinearMap (n := n) (r := q) (q := r) F E μ m
  have hpiece (j : Fin N) : σ (Q j) =
      globalPrincipalSymbolAdjoint (globalPrincipalSymbolClass E F m (L j).globalSymbol) := by
    obtain ⟨N', L', hrem, hclass⟩ := (L j).exists_representation_formalAdjoint (Q j).val (hT j)
    exact ((pseudodifferentialOperatorOfSpace (Q j)).principalSymbol_eq_of_representation
      N' L' hrem).trans hclass
  have hkernel : σ R = 0 :=
    (pseudodifferentialOperatorOfSpace R).principalSymbol_eq_zero_of_isSmoothingOperator ⟨K', rfl⟩
  change σ ((∑ j, Q j) + R) = _
  rw [map_add, map_sum, hkernel, add_zero]
  simp_rw [hpiece]
  rw [P.principalSymbol_eq_of_representation N L ⟨K, hK⟩, map_sum]
  have hfinite (s : Finset (Fin N)) :
      globalPrincipalSymbolAdjoint
          (∑ j ∈ s, globalPrincipalSymbolClass E F m (L j).globalSymbol) =
        ∑ j ∈ s, globalPrincipalSymbolAdjoint
          (globalPrincipalSymbolClass E F m (L j).globalSymbol) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, globalPrincipalSymbolAdjoint_zero]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, globalPrincipalSymbolAdjoint_add, ih]
  exact (hfinite Finset.univ).symm

/-- With fixed metrics, changing the density preserves the adjoint principal class. -/
theorem principalSymbol_formalAdjoint_eq_of_toLinearMap_eq
    (ν : Measure M) [IsSmoothPositiveMeasure (n := n) ν]
    (Q : PseudodifferentialOperator (n := n) (r := r) (q := q) E F ν m)
    (h : P.toLinearMap = Q.toLinearMap) :
    P.formalAdjoint.principalSymbol = Q.formalAdjoint.principalSymbol := by
  -- Only the original operator class is compared across the two densities.
  rw [P.principalSymbol_formalAdjoint, Q.principalSymbol_formalAdjoint,
    P.principalSymbol_eq_of_toLinearMap_eq ν Q h]

/-- The actual change of adjoint under a density change loses at least one order. -/
theorem isPseudodifferentialOperator_sub_formalAdjoint_of_toLinearMap_eq
    (ν : Measure M) [IsSmoothPositiveMeasure (n := n) ν]
    (Q : PseudodifferentialOperator (n := n) (r := r) (q := q) E F ν m)
    (h : P.toLinearMap = Q.toLinearMap) :
    IsPseudodifferentialOperator F E μ (m - 1)
      (P.formalAdjoint.toLinearMap - Q.formalAdjoint.toLinearMap) := by
  -- Reweight the actual smooth remainder without changing the adjoint section map.
  let R : PseudodifferentialOperator (n := n) (r := q) (q := r) F E μ m :=
    ⟨Q.formalAdjoint.toLinearMap,
      (isPseudodifferentialOperator_measure_iff (μ := ν) μ m _).mp
        Q.formalAdjoint.isPseudodifferentialOperator⟩
  apply (P.formalAdjoint.principalSymbol_eq_iff R).mp
  exact (P.principalSymbol_formalAdjoint_eq_of_toLinearMap_eq ν Q h).trans
    (Q.formalAdjoint.principalSymbol_eq_of_toLinearMap_eq μ R rfl)

end PseudodifferentialOperator

end AtiyahSinger
