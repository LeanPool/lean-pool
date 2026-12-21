/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.GlobalPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.PseudodifferentialRegularity

/-!
# Compact full symbols for actual PDO pieces

Public module ID: M0363.

A compact spatial plateau equal to one on the original output cutoff support
replaces a piece by one with a compact uncut full symbol. Its actual global section
map and transported globalSymbol representative remain unchanged. This supplies
compact symbols for the product-frequency construction with the original action.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory Set
open scoped Manifold ContDiff SchwartzMap Topology

variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (E F : M → Type*)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M]
  [IsSmoothComplexBundle (n := n) (r := r) E]
  [IsSmoothComplexBundle (n := n) (r := q) F]

variable {E F}

/-- Every piece admits a compact uncut full symbol with the same section action
and exactly the same transported globalSymbol representative. -/
theorem PseudodifferentialPiece.exists_compactSymbol {d : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := r) (q := q) E F d) :
    ∃ K : PseudodifferentialPiece (n := n) (r := r) (q := q) E F d,
      HasCompactSupport K.symbol ∧ K.toLinearMap = L.toLinearMap ∧
        K.globalSymbol = L.globalSymbol := by
  classical
  let X := EuclideanSpace ℝ (Fin n)
  obtain ⟨O, hO, hKO, _, hcO⟩ := exists_open_between_and_isCompact_closure
    L.output.compact_support isOpen_univ (Set.subset_univ _)
  obtain ⟨χ, hχ, _, hsχ, honeχ⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hO (isClosed_tsupport L.output.cutoff) hKO
  have hχK : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [show tsupport χ = closure O from congrArg closure hsχ]
    exact hcO
  have hone (x : X) (hx : x ∈ tsupport L.output.cutoff) : χ x = 1 := (honeχ x).mp hx
  let a := zeroExtendedSymbol Set.univ χ L.symbol
  have ha : IsSymbol Set.univ d a :=
    isSymbol_zeroExtendedSymbol Set.univ isOpen_univ d χ hχ hχK
      (Set.subset_univ _) L.symbol L.isSymbol
  have haK : HasCompactSupport a := hasCompactSupport_zeroExtendedSymbol _ χ L.symbol hχK
  let K : PseudodifferentialPiece (n := n) (r := r) (q := q) E F d :=
    { L with
      symbol := a
      isSymbol := ha
      operator := quantizeSchwartz d a ha haK
      operator_apply := quantizeSchwartz_apply d a ha haK }
  have hquant (u : 𝓢(X, EuclideanSpace ℂ (Fin r))) (x : X) :
      quantize a u x = (χ x : ℂ) • quantize L.symbol u x := by
    simp only [a, zeroExtendedSymbol, Set.mem_univ, ↓reduceIte, quantize, smul_apply]
    simp_rw [smul_comm (Complex.exp _) (χ x : ℂ)]
    rw [integral_smul, smul_comm]
  refine ⟨K, haK, ?_, ?_⟩
  · apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext x
    change K.output.extendedFunction (K.operator (K.input.localize K.chart_mem_atlas u)) x =
      L.output.extendedFunction (L.operator (L.input.localize L.chart_mem_atlas u)) x
    by_cases hx : x ∈ L.chart.source
    · simp only [K, BundleChartCutoff.extendedFunction, ite_eq_left hx,
        quantizeSchwartz_apply, hquant, map_smul]
      by_cases ho : L.output.cutoff (L.chart x) = 0
      · simp [ho]
      rw [hone _ (subset_tsupport _ ho), Complex.ofReal_one, one_smul, L.operator_apply]
    · simp only [K, BundleChartCutoff.extendedFunction, ite_eq_right hx]
  · -- The plateau also cancels in the transported representative before the principal quotient.
    apply Subtype.ext
    funext x ξ
    change K.globalSymbolFunction x ξ = L.globalSymbolFunction x ξ
    simp only [K, PseudodifferentialPiece.globalSymbolFunction]
    split_ifs
    · by_cases ho : L.output.cutoff (L.chart x) = 0
      · simp [ho]
      simp only [a, zeroExtendedSymbol, Set.mem_univ, ↓reduceIte,
        hone _ (subset_tsupport _ ho), Complex.ofReal_one, one_smul]
    · rfl

/-- A finite symbol sum with a specified remainder has the same bounded realization. -/
theorem PseudodifferentialOperator.comp_sobolevRealization_eq_sum_add
    [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
    {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (D : SmoothBundlePresentation (n := n) (r := q) F)
    (P : ι → PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 1)
    (Q : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 1)
    (J : smoothSections (n := n) (r := r) E →ₗ[ℂ] smoothSections (n := n) (r := q) F)
    (hQ : Q.toLinearMap = (∑ i, (P i).toLinearMap) + J)
    (C : D.SobolevSpace 0 →L[ℂ] Y) (g : smoothSections (n := n) (r := q) F →ₗ[ℂ] Y)
    (hC : ∀ u, C (D.smoothToSobolev 0 u) = g u)
    (S : X →L[ℂ] Y) (I : A.SobolevSpace 1 →L[ℂ] X)
    (hS : ∀ u, S (I (A.smoothToSobolev 1 u)) = g (J u)) :
    C.comp (Q.sobolevRealization A D 1 0 (by norm_num)) =
      C.comp (∑ i, (P i).sobolevRealization A D 1 0 (by norm_num)) + S.comp I := by
  apply DFunLike.coe_injective
  apply (A.denseRange_smoothToSobolev 1).equalizer
    (C.comp (Q.sobolevRealization A D 1 0 (by norm_num))).continuous
    (C.comp (∑ i, (P i).sobolevRealization A D 1 0 (by norm_num)) + S.comp I).continuous
  funext u
  change C (Q.sobolevRealization A D 1 0 (by norm_num) (A.smoothToSobolev 1 u)) =
    C ((∑ i, (P i).sobolevRealization A D 1 0 (by norm_num)) (A.smoothToSobolev 1 u)) +
      S (I (A.smoothToSobolev 1 u))
  simp only [hS, sum_apply, PseudodifferentialOperator.sobolevRealization_smoothToSobolev,
    ← map_sum, hC]
  simp only [hQ, LinearMap.add_apply, LinearMap.sum_apply, map_add]

/-- Finite coefficient sums act on the same pure sections after taking their bounded extensions. -/
theorem finiteExtensionSum_apply_pure
    {J Coefficient Parameter Image Domain Intermediate Target : Type*} [Fintype J]
    [AddCommGroup Coefficient] [Module ℂ Coefficient]
    [AddCommGroup Parameter] [Module ℂ Parameter]
    [AddCommGroup Image] [Module ℂ Image]
    [NormedAddCommGroup Domain] [NormedSpace ℂ Domain]
    [NormedAddCommGroup Intermediate] [NormedSpace ℂ Intermediate]
    [NormedAddCommGroup Target] [NormedSpace ℂ Target]
    (input : Coefficient → Parameter → Domain)
    (output : Image →ₗ[ℂ] Parameter →ₗ[ℂ] Target)
    (piece : J → Coefficient →ₗ[ℂ] Image) (remainder : Coefficient →ₗ[ℂ] Image)
    (C : Intermediate →L[ℂ] Target) (P : J → Domain →L[ℂ] Intermediate)
    (S : Domain →L[ℂ] Target)
    (hP : ∀ j u v, C (P j (input u v)) = output (piece j u) v)
    (hS : ∀ u v, S (input u v) = output (remainder u) v)
    (u : Coefficient) (v : Parameter) :
    (C.comp (∑ j, P j) + S) (input u v) = output (((∑ j, piece j) + remainder) u) v := by
  let eval := output.flip v
  change C ((∑ j, P j) (input u v)) + S (input u v) = eval (((∑ j, piece j) + remainder) u)
  rw [sum_apply, map_sum, hS, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum]
  exact congrArg (· + output (remainder u) v) (Finset.sum_congr rfl (fun j _ ↦ hP j u v))

/-- A finite operator sum and its remainder retain their separate error bounds. -/
theorem norm_comp_sum_add_sub_le {ι X Y Z : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (C : Y →L[ℂ] Z) (P T : ι → X →L[ℂ] Y) (S R B : X →L[ℂ] Z)
    (hB : B = C.comp (∑ i, P i) + S)
    (c : ι → ℝ) (ε : ℝ) (hP : ∀ i, ‖P i - T i‖ ≤ c i * ε) (hS : ‖R - S‖ < ε) :
    ‖B - (C.comp (∑ i, T i) + R)‖ ≤ (‖C‖ * (∑ i, c i) + 1) * ε := by
  rw [hB]
  have hdiff : (C.comp (∑ i, P i) + S) - (C.comp (∑ i, T i) + R) =
      C.comp (∑ i, (P i - T i)) + (S - R) := by
    ext u
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, sum_apply,
      map_sub, Finset.sum_sub_distrib]
    abel
  have hfirst : ‖C.comp (∑ i, (P i - T i))‖ ≤ (‖C‖ * ∑ i, c i) * ε := by
    apply (C.opNorm_comp_le _).trans
    calc
      ‖C‖ * ‖∑ i, (P i - T i)‖ ≤ ‖C‖ * ∑ i, ‖P i - T i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖C‖ * ∑ i, c i * ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hP i)) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_assoc]
  rw [hdiff]
  have hsecond : ‖S - R‖ ≤ ε := (norm_sub_rev _ _).trans_le (le_of_lt hS)
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

end AtiyahSinger
