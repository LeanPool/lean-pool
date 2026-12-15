/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Algebra.Hermitian.MaximallyMixed
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Optimization.MatrixProjectiveDistance
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Real.BirkhoffBoundaryDiameter
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Real.BirkhoffProjectiveGeometry
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Support.ProjectionOrder
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Spectral.Radius.TraceNormEigenvalueBound

/-!
# Trace-norm contraction from projective diameter

Wolf's Equation (8.92) bounds the trace-norm contraction of a positive
trace-preserving map by the projective diameter of its image. Mixing the
inputs with the same full-rank state allows the diameter over interior
inputs to bound the output trace distance for every input pair. Jordan
normalization of the input difference then supplies the multiplicative
trace-norm bound. The same coefficient controls all nonstationary
eigenvalues, including complex eigenvalues, and yields geometric bounds
for powers around a normalized fixed point.

For positive trace-preserving maps in nonzero input dimension, finite
projective diameter is equivalent to equality of the kernels of all
density outputs. A common proper support is allowed.
-/

@[expose] public section

open Filter Set SemidefiniteProgram
open scoped MatrixOrder ComplexOrder ENNReal Topology

namespace Matrix

variable {D D' : ℕ}

local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℂ
local notation "Herm[" d "]" => HermitianMatrix (Fin d)
local notation "Cone[" d "]" => HermitianMatrix.psdCone (Fin d)

/-- Restrict a positive linear map to the real submodule of Hermitian matrices. -/
noncomputable def positiveHermitianLift (T : Mat[D] →ₗ[ℂ] Mat[D'])
    (hT : ∀ A, A.PosSemidef → (T A).PosSemidef) : Herm[D] →ₗ[ℝ] Herm[D'] where
  toFun A := HermitianMatrix.ofMatrix _ (T (HermitianMatrix.toMatrix _ A))
    (isHermitian_map_of_positive hT (HermitianMatrix.toMatrix_isHermitian _ A))
  map_add' A B := HermitianMatrix.toMatrix_injective (by simp)
  map_smul' r A := HermitianMatrix.toMatrix_injective (by simp)

private theorem toMatrix_positiveHermitianLift (T : Mat[D] →ₗ[ℂ] Mat[D'])
    (hT : ∀ A, A.PosSemidef → (T A).PosSemidef) (A : Herm[D]) :
    HermitianMatrix.toMatrix _ (positiveHermitianLift T hT A) =
      T (HermitianMatrix.toMatrix _ A) := by
  simp [positiveHermitianLift]

/-- The projective diameter of a positive matrix map, computed on the
positive-definite interior of the PSD cone in the real Hermitian space. -/
noncomputable def positiveMapProjectiveDiameter (T : Mat[D] →ₗ[ℂ] Mat[D'])
    (hT : ∀ A, A.PosSemidef → (T A).PosSemidef) : ℝ≥0∞ :=
  Cone[D].projectiveDiameter Cone[D'] (positiveHermitianLift T hT)

private theorem traceDistance_map_le_of_posDef
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {A B : Mat[D]} (hA : A.PosDef) (hB : B.PosDef) (htA : A.trace = 1) (htB : B.trace = 1) :
    traceDistance (T A) (T B) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal := by
  let a := HermitianMatrix.ofMatrix (Fin D) A hA.isHermitian
  let b := HermitianMatrix.ofMatrix (Fin D) B hB.isHermitian
  let S := positiveHermitianLift T hT
  have ha : a ∈ interior (Cone[D] : Set (Herm[D])) :=
    (HermitianMatrix.mem_interior_psdCone_iff_posDef _ _).2 (by simpa [a] using hA)
  have hb : b ∈ interior (Cone[D] : Set (Herm[D])) :=
    (HermitianMatrix.mem_interior_psdCone_iff_posDef _ _).2 (by simpa [b] using hB)
  have hSa : HermitianMatrix.toMatrix _ (S a) = T A := by
    simp [S, a, toMatrix_positiveHermitianLift]
  have hSb : HermitianMatrix.toMatrix _ (S b) = T B := by
    simp [S, b, toMatrix_positiveHermitianLift]
  have hSa₀ : S a ∈ Cone[D'] := by
    rw [HermitianMatrix.mem_psdCone_iff, hSa]
    exact hT _ hA.posSemidef
  have hSb₀ : S b ∈ Cone[D'] := by
    rw [HermitianMatrix.mem_psdCone_iff, hSb]
    exact hT _ hB.posSemidef
  have htrace := HermitianMatrix.traceDistance_le_projectiveContractionFactor hSa₀ hSb₀
    (by rw [hSa, htr, htA]) (by rw [hSb, htr, htB])
  rw [hSa, hSb] at htrace
  apply htrace.trans (ProperCone.projectiveContractionFactor_toReal_mono ?_)
  exact le_iSup_of_le ⟨a, ha⟩ (le_iSup_of_le ⟨b, hb⟩ le_rfl)

/-- The trace distance of two outputs of a positive trace-preserving map is
bounded by the tanh coefficient of the interior projective diameter. The inputs
may be singular, and no faithfulness of the outputs is required. -/
theorem traceDistance_map_le_projectiveDiameter
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {A B : Mat[D]} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htA : A.trace = 1) (htB : B.trace = 1) :
    traceDistance (T A) (T B) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal := by
  let _ : NeZero D := ⟨fun hD ↦ by
    subst D
    simp [trace] at htA⟩
  let e (n : ℕ) : ℝ := (1 / 2) * (1 / ((n : ℝ) + 1))
  have he₀ (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he₁ (n : ℕ) : e n < 1 := by
    have hd : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hd
    dsimp [e]
    linarith
  let mix (n : ℕ) (X : Mat[D]) : Mat[D] :=
    ((1 - e n : ℝ) : ℂ) • X + (e n : ℂ) • maximallyMixedOn (dA := D)
  have hpd (n : ℕ) {X : Mat[D]} (hX : X.PosSemidef) : (mix n X).PosDef := by
    simpa only [mix, Complex.coe_smul] using
      PosDef.posSemidef_add (hX.smul (sub_nonneg.mpr (he₁ n).le))
        ((maximallyMixedOn_posDef (dA := D)).smul (he₀ n))
  have hmixtr (n : ℕ) {X : Mat[D]} (htX : X.trace = 1) : (mix n X).trace = 1 := by
    simp [mix, trace_add, trace_smul, htX, maximallyMixedOn_trace]
  have hlim : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero, e] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
  have hcoef : Tendsto (fun n ↦ 1 - e n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim
  have hlim' := hcoef.mul_const (traceDistance (T A) (T B))
  rw [one_mul] at hlim'
  apply le_of_tendsto' hlim'
  intro n
  have hb := traceDistance_map_le_of_posDef hT htr (hpd n hA) (hpd n hB)
    (hmixtr n htA) (hmixtr n htB)
  have hd : T (mix n A) - T (mix n B) = ((1 - e n : ℝ) : ℂ) • (T A - T B) := by
    simp only [mix, map_add, map_smul, add_sub_add_right_eq_sub, smul_sub]
  rw [traceDistance_eq_traceNorm, hd, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (he₁ n).le)] at hb
  rw [traceDistance_eq_traceNorm]
  linarith

/-- The projective diameter coefficient bounds one-step contraction on
the entire traceless Hermitian space, not only density pairs. -/
theorem traceNorm_map_le_projectiveDiameter_of_traceless_hermitian
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) {H : Mat[D]} (hH : H.IsHermitian) (htH : H.trace = 0) :
    traceNorm (T H) ≤ traceNorm H *
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal := by
  by_cases hH₀ : H = 0
  · simp [hH₀]
  obtain ⟨t, ht, P, Q, hP, htP, hQ, htQ, _, hscale, hnorm⟩ :=
    exists_orthogonal_density_jordan_normalization hH htH hH₀
  have hb := traceDistance_map_le_projectiveDiameter hT htr hP hQ htP htQ
  rw [traceDistance_eq_traceNorm] at hb
  have htNorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  rw [hnorm, hscale, map_smul, map_sub, traceNorm_smul, htNorm]
  nlinarith only [mul_le_mul_of_nonneg_left hb ht.le]

/-- Wolf's Equation (8.92). For a positive trace-preserving linear map,
the trace-norm contraction on density-matrix differences is bounded by
the tanh of one quarter of its projective diameter, or one at infinity. -/
theorem traceNorm_map_sub_le_projectiveDiameter
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {A B : Mat[D]} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htA : A.trace = 1) (htB : B.trace = 1) :
    traceNorm (T A - T B) ≤ traceNorm (A - B) *
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal := by
  rw [← map_sub]
  exact traceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr
    (hA.isHermitian.sub hB.isHermitian) (by rw [trace_sub, htA, htB, sub_self])

private theorem rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (H : Mat[D]) (hH : H.IsHermitian) (htH : H.trace = 0) :
    rectangularTraceNorm (T H) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal *
        rectangularTraceNorm H := by
  simpa only [rectangularTraceNorm_square, mul_comm] using
    traceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr hH htH

/-- The modulus of every eigenvalue other than one is bounded by the
projective diameter coefficient. No complete positivity is required. -/
theorem norm_le_projectiveDiameter_of_ne_one_eigenvalue
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) {z : ℂ} (hz : z ≠ 1) (heig : Module.End.HasEigenvalue T z) :
    ‖z‖ ≤ (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal :=
  norm_le_of_ne_one_eigenvalue_of_traceNorm_contracts
    (fun _ hH => isHermitian_map_of_positive hT hH) htr ENNReal.toReal_nonneg
    (rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr) hz heig

private theorem projectiveContractionFactor_toReal_lt_one {δ : ℝ≥0∞} (hδ : δ ≠ ⊤) :
    (ProperCone.projectiveContractionFactor δ).toReal < 1 := by
  have hnonneg : 0 ≤ Real.tanh (δ.toReal / 4) := by
    simpa only [zero_div, Real.tanh_zero] using
      Real.birkhoff_tanh_quarter_mono (a := 0) ENNReal.toReal_nonneg
  rw [ProperCone.projectiveContractionFactor, ite_eq_right hδ, ENNReal.toReal_ofReal hnonneg]
  exact Real.tanh_lt_one _

/-- Finite projective diameter puts every eigenvalue other than one
strictly inside the unit disc. -/
theorem norm_lt_one_of_ne_one_eigenvalue_of_projectiveDiameter_ne_top
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hδ : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {z : ℂ} (hz : z ≠ 1) (heig : Module.End.HasEigenvalue T z) :
    ‖z‖ < 1 :=
  (norm_le_projectiveDiameter_of_ne_one_eigenvalue hT htr hz heig).trans_lt
    (projectiveContractionFactor_toReal_lt_one hδ)

/-- In finite projective diameter, a trace-one fixed point spans the
whole complex fixed space. A stationary state need not have full rank. -/
theorem fixedPoint_eq_trace_smul_of_projectiveDiameter_ne_top
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hδ : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {σ X : Mat[D]} (htσ : σ.trace = 1) (hσ : T σ = σ) (hX : T X = X) :
    X = X.trace • σ := by
  let W := X - X.trace • σ
  have hW : T W = W := by
    simp only [W, map_sub, map_smul, hX, hσ]
  have hWtr : W.trace = 0 := by
    simp only [W, trace_sub, trace_smul, htσ, smul_eq_mul, mul_one, sub_self]
  have hW₀ : W = 0 := by
    by_contra hn
    have heig : Module.End.HasEigenvector T 1 W := ⟨by simpa only [Module.End.mem_eigenspace_iff,
      one_smul] using hW, hn⟩
    have h := norm_le_of_traceless_eigenvector_of_traceNorm_contracts
      (fun _ hH => isHermitian_map_of_positive hT hH) htr ENNReal.toReal_nonneg
      (rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr) heig hWtr
    rw [norm_one] at h
    exact (not_lt_of_ge h) (projectiveContractionFactor_toReal_lt_one hδ)
  exact sub_eq_zero.mp hW₀

/-- The trace-norm estimate on differences of density matrices iterates
with the same rate and without a prefactor. -/
theorem traceNorm_pow_map_sub_le_projectiveDiameter
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {A B : Mat[D]} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htA : A.trace = 1) (htB : B.trace = 1) (k : ℕ) :
    traceNorm ((T ^ k) A - (T ^ k) B) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal ^ k *
        traceNorm (A - B) := by
  rw [← map_sub]
  have ht : (A - B).trace = 0 := by rw [trace_sub, htA, htB, sub_self]
  simpa only [rectangularTraceNorm_square] using
    rectangularTraceNorm_pow_apply_le_of_contracts_traceless_hermitian
      (fun _ hH => isHermitian_map_of_positive hT hH) htr ENNReal.toReal_nonneg
      (rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr)
      k (hA.isHermitian.sub hB.isHermitian) ht

/-- Centering an arbitrary complex matrix at a trace-one fixed point
gives the geometric trace-norm bound, with prefactor two. -/
theorem traceNorm_pow_apply_sub_trace_smul_le_projectiveDiameter
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) {σ : Mat[D]}
    (htσ : σ.trace = 1) (hσ : T σ = σ) (X : Mat[D]) (k : ℕ) :
    traceNorm ((T ^ k) X - X.trace • σ) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal ^ k *
        (2 * traceNorm (X - X.trace • σ)) := by
  have hσpow : (T ^ k) σ = σ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hσ]
  have ht : (X - X.trace • σ).trace = 0 := by
    rw [trace_sub, trace_smul, htσ, smul_eq_mul, mul_one, sub_self]
  have h := rectangularTraceNorm_pow_apply_le_of_contracts_traceless
    (fun _ hH => isHermitian_map_of_positive hT hH) htr ENNReal.toReal_nonneg
    (rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr) k ht
  simpa only [rectangularTraceNorm_square, map_sub, map_smul, hσpow] using h

/-- There is no nontrivial length-two Jordan chain at eigenvalue one:
if the first residual is fixed, it must be zero. -/
theorem eq_fixed_of_sub_fixed_of_projectiveDiameter_ne_top
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hδ : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {σ X : Mat[D]} (htσ : σ.trace = 1) (hσ : T σ = σ)
    (hX : T (T X - X) = T X - X) : T X = X := by
  have ht : (T X - X).trace = 0 := by rw [trace_sub, htr, sub_self]
  have h := fixedPoint_eq_trace_smul_of_projectiveDiameter_ne_top hT htr hδ htσ hσ hX
  rw [ht, zero_smul] at h
  exact sub_eq_zero.mp h

/-- Finite projective diameter gives trace-norm convergence of the
powers to the fixed line, with the input trace as its coefficient. -/
theorem tendsto_traceNorm_pow_apply_sub_trace_smul_of_projectiveDiameter_ne_top
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hδ : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {σ : Mat[D]} (htσ : σ.trace = 1) (hσ : T σ = σ) (X : Mat[D]) :
    Tendsto (fun k : ℕ => traceNorm ((T ^ k) X - X.trace • σ)) atTop (𝓝 0) := by
  let q := (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal
  have hq : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg
      (projectiveContractionFactor_toReal_lt_one hδ)
  refine squeeze_zero (g := fun k : ℕ => q ^ k * (2 * traceNorm (X - X.trace • σ)))
    (fun _ => traceNorm_nonneg _) (fun k => ?_) ?_
  · exact traceNorm_pow_apply_sub_trace_smul_le_projectiveDiameter hT htr htσ hσ X k
  · simpa only [zero_mul] using hq.mul_const (2 * traceNorm (X - X.trace • σ))

private theorem positiveHermitianLift_mem
    (T : Mat[D] →ₗ[ℂ] Mat[D']) (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    {A : Herm[D]} (hA : A ∈ Cone[D]) : positiveHermitianLift T hT A ∈ Cone[D'] := by
  rw [HermitianMatrix.mem_psdCone_iff, toMatrix_positiveHermitianLift]
  exact hT _ hA

private theorem toMatrix_ne_zero_of_ne_zero {d : ℕ} {a : Herm[d]} (ha : a ≠ 0) :
    HermitianMatrix.toMatrix _ a ≠ 0 := by
  intro h
  exact ha (HermitianMatrix.toMatrix_injective (by simpa using h))

private theorem exists_pos_smul_density [NeZero D] {x : Herm[D]} (hx : x ∈ Cone[D])
    (hx₀ : x ≠ 0) : ∃ a : Herm[D], HermitianMatrix.toMatrix _ a ∈ densityMatrices D ∧
      ∃ s : ℝ, 0 < s ∧ x = s • a := by
  let X := HermitianMatrix.toMatrix _ x
  have hp : X.PosSemidef := hx
  have htr := (Complex.nonneg_iff.mp hp.trace_nonneg)
  have heq : X.trace = (X.trace.re : ℂ) := Complex.ext rfl (by simpa using htr.2.symm)
  have hpos : 0 < X.trace.re := by
    refine lt_of_le_of_ne htr.1 ?_
    intro h
    apply toMatrix_ne_zero_of_ne_zero hx₀
    exact hp.trace_eq_zero_iff.mp (by rw [heq, ← h]; simp)
  let A := normalizePosSemidef (0 : Fin D) X
  have hA : A.PosSemidef := normalizePosSemidef_posSemidef _ hp
  let a := HermitianMatrix.ofMatrix _ A hA.isHermitian
  have had : HermitianMatrix.toMatrix (Fin D) a ∈ densityMatrices D := by
    change A.PosSemidef ∧ A.trace = 1
    exact ⟨hA, normalizePosSemidef_trace (0 : Fin D) hp⟩
  refine ⟨a, had, X.trace.re, hpos, ?_⟩
  apply HermitianMatrix.toMatrix_injective
  rw [HermitianMatrix.toMatrix_smul]
  exact (trace_re_smul_normalizePosSemidef (0 : Fin D) hp).symm

private theorem map_ne_zero_of_density
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (htr : ∀ A, (T A).trace = A.trace)
    {A : Mat[D]} (hA : A ∈ densityMatrices D) : T A ≠ 0 := by
  intro hz
  have ht := htr A
  rw [hz, trace_zero, hA.2] at ht
  exact zero_ne_one ht

private theorem positiveHermitianLift_ne_zero_of_density
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) {x : Herm[D]}
    (hx : HermitianMatrix.toMatrix _ x ∈ densityMatrices D) :
    positiveHermitianLift T hT x ≠ 0 := by
  intro hz
  have h := toMatrix_positiveHermitianLift T hT x
  rw [hz, HermitianMatrix.toMatrix_zero] at h
  exact map_ne_zero_of_density htr hx h.symm

/-- Finite interior projective diameter forces every pair of density outputs
to have the same kernel, even when both outputs are singular.
Uses the pairwise support criterion of Wolf, *Quantum Channels & Operations*,
Proposition 8.4. -/
theorem kernel_eq_of_positiveMapProjectiveDiameter_ne_top
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hd : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {A B : Mat[D]} (hA : A ∈ densityMatrices D) (hB : B ∈ densityMatrices D) :
    ∀ z, T A *ᵥ z = 0 ↔ T B *ᵥ z = 0 := by
  let S : Herm[D] →L[ℝ] Herm[D'] := (positiveHermitianLift T hT).toContinuousLinearMap
  let a := HermitianMatrix.ofMatrix _ A hA.1.isHermitian
  let b := HermitianMatrix.ofMatrix _ B hB.1.isHermitian
  let u := HermitianMatrix.ofMatrix (Fin D) (1 : Mat[D]) PosDef.one.isHermitian
  have hu : u ∈ interior (Cone[D] : Set (Herm[D])) := by
    apply (HermitianMatrix.mem_interior_psdCone_iff_posDef (Fin D) u).mpr
    exact PosDef.one
  have hTa : HermitianMatrix.toMatrix _ (S a) = T A := toMatrix_positiveHermitianLift T hT a
  have hTb : HermitianMatrix.toMatrix _ (S b) = T B := toMatrix_positiveHermitianLift T hT b
  have hA₀ := map_ne_zero_of_density htr hA
  have hB₀ := map_ne_zero_of_density htr hB
  have hSa₀ : S a ≠ 0 := fun h ↦ hA₀ (by rw [← hTa, h, HermitianMatrix.toMatrix_zero])
  have hSb₀ : S b ≠ 0 := fun h ↦ hB₀ (by rw [← hTb, h, HermitianMatrix.toMatrix_zero])
  have hsa : (HermitianMatrix.toMatrix _ (S a)).PosSemidef := by rw [hTa]; exact hT _ hA.1
  have hsb : (HermitianMatrix.toMatrix _ (S b)).PosSemidef := by rw [hTb]; exact hT _ hB.1
  have hle : (Cone[D']).projectiveEDist (S a) (S b) ≤ positiveMapProjectiveDiameter T hT :=
    ProperCone.projectiveEDist_map_le_diameter_of_cone
      (C := Cone[D]) (K := Cone[D']) (T := S) HermitianMatrix.psdCone_salient
      (fun _ hx ↦ positiveHermitianLift_mem T hT hx) hu
      (show a ∈ Cone[D] from hA.1) (show b ∈ Cone[D] from hB.1) hSa₀ hSb₀
  have hfin := ne_top_of_le_ne_top hd hle
  obtain ⟨hlo, hhi⟩ := (ProperCone.projectiveEDist_ne_top_iff (C := Cone[D']) hSa₀ hSb₀).1 hfin
  have hab := (HermitianMatrix.lowerRatio_pos_iff_kernel_le (A := S a) (B := S b)
    hsa hsb (by rwa [hTb])).1 hlo
  have hba := (HermitianMatrix.lowerRatio_pos_iff_kernel_le (A := S b) (B := S a)
    hsb hsa (by rwa [hTa])).1 hhi
  intro z
  exact ⟨by simpa only [hTa, hTb] using hab z, by simpa only [hTa, hTb] using hba z⟩

/-- Common output kernels yield one uniform positive lower order scale. -/
theorem exists_uniform_order_of_common_kernel [NeZero D]
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    (hk : ∀ A ∈ densityMatrices D, ∀ B ∈ densityMatrices D,
      ∀ z, T A *ᵥ z = 0 ↔ T B *ᵥ z = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ A ∈ densityMatrices D, ∀ B ∈ densityMatrices D,
      (T A - c • T B).PosSemidef := by
  let K := T '' densityMatrices D
  have hK : IsCompact K := densityMatrices_isCompact.image T.continuous_of_finiteDimensional
  have hn : K.Nonempty := (densityMatrices_nonempty (Nat.pos_of_ne_zero (NeZero.ne D))).image T
  have hp (A : Mat[D']) (hA : A ∈ K) : A.PosSemidef := by
    obtain ⟨B, hB, rfl⟩ := hA
    exact hT _ hB.1
  have hnz (A : Mat[D']) (hA : A ∈ K) : A ≠ 0 := by
    obtain ⟨B, hB, rfl⟩ := hA
    exact map_ne_zero_of_density htr hB
  have hker (A : Mat[D']) (hA : A ∈ K) (B : Mat[D']) (hB : B ∈ K) :
      ∀ z, A *ᵥ z = 0 ↔ B *ᵥ z = 0 := by
    obtain ⟨a, ha, rfl⟩ := hA
    obtain ⟨b, hb, rfl⟩ := hB
    exact hk a ha b hb
  obtain ⟨c, hc, hcomp⟩ :=
    exists_pos_sub_smul_posSemidef_of_isCompact_of_common_kernel hK hn hp hnz hker
  exact ⟨c, hc, fun A hA B hB ↦ hcomp _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩⟩

private theorem projectiveEDist_le_of_uniform_output_order
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ A ∈ densityMatrices D, ∀ B ∈ densityMatrices D,
      (T A - c • T B).PosSemidef)
    {a b : Herm[D]} (ha : HermitianMatrix.toMatrix _ a ∈ densityMatrices D)
    (hb : HermitianMatrix.toMatrix _ b ∈ densityMatrices D) :
    (Cone[D']).projectiveEDist (positiveHermitianLift T hT a)
      (positiveHermitianLift T hT b) ≤ ENNReal.ofReal (-Real.log (c * c)) := by
  let S : Herm[D] →ₗ[ℝ] Herm[D'] := positiveHermitianLift T hT
  have hcone {x : Herm[D]} (hx : HermitianMatrix.toMatrix _ x ∈ densityMatrices D) :
      S x ∈ Cone[D'] := positiveHermitianLift_mem T hT hx.1
  have hne {x : Herm[D]} (hx : HermitianMatrix.toMatrix _ x ∈ densityMatrices D) :
      S x ≠ 0 := positiveHermitianLift_ne_zero_of_density hT htr hx
  have hlower {a b : Herm[D]} (ha : HermitianMatrix.toMatrix _ a ∈ densityMatrices D)
      (hb : HermitianMatrix.toMatrix _ b ∈ densityMatrices D) :
      c ≤ (Cone[D']).lowerRatio (S a) (S b) := by
    apply le_csSup
      (ProperCone.lowerRatio_bddAbove_of_salient (C := Cone[D']) HermitianMatrix.psdCone_salient
        (a := S a) (hcone hb) (hne hb))
    refine ⟨hc.le, (HermitianMatrix.sub_smul_mem_psdCone_iff (S a) (S b) c).mpr ?_⟩
    apply Matrix.le_iff.mpr
    change (HermitianMatrix.toMatrix _ (positiveHermitianLift T hT a) -
      c • HermitianMatrix.toMatrix _ (positiveHermitianLift T hT b)).PosSemidef
    rw [toMatrix_positiveHermitianLift, toMatrix_positiveHermitianLift]
    exact hcomp _ ha _ hb
  have h₁ := hlower ha hb
  have h₂ := hlower hb ha
  rw [ProperCone.projectiveEDist_eq_ofReal (C := Cone[D']) (hne ha) (hne hb)
    (hc.trans_le h₁) (hc.trans_le h₂), ProperCone.finiteProjectiveDistance]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log (mul_pos hc hc)
    (mul_le_mul h₁ h₂ hc.le (hc.le.trans h₁))))

/-- A common positive lower order scale for all density outputs bounds the
projective diameter by the negative logarithm of its square. -/
theorem positiveMapProjectiveDiameter_le_of_uniform_output_order [NeZero D]
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ A ∈ densityMatrices D, ∀ B ∈ densityMatrices D,
      (T A - c • T B).PosSemidef) :
    positiveMapProjectiveDiameter T hT ≤ ENNReal.ofReal (-Real.log (c * c)) := by
  let S : Herm[D] →ₗ[ℝ] Herm[D'] := positiveHermitianLift T hT
  unfold positiveMapProjectiveDiameter ProperCone.projectiveDiameter
  refine iSup_le fun ⟨x, hx⟩ ↦ iSup_le fun ⟨y, hy⟩ ↦ ?_
  have nonzero {z : Herm[D]} (hz : z ∈ interior (Cone[D] : Set (Herm[D]))) : z ≠ 0 := by
    intro heq
    have hpz := (HermitianMatrix.mem_interior_psdCone_iff_posDef _ _).mp hz
    rw [heq, HermitianMatrix.toMatrix_zero] at hpz
    exact (lt_irrefl (0 : ℂ)) (by simpa using hpz.trace_pos)
  obtain ⟨a, ha, s, hs, hsa⟩ := exists_pos_smul_density (D := D) (interior_subset hx) (nonzero hx)
  obtain ⟨b, hb, r, hr, hrb⟩ := exists_pos_smul_density (D := D) (interior_subset hy) (nonzero hy)
  change (Cone[D']).projectiveEDist (S x) (S y) ≤ _
  have hcone {v : Herm[D]} (hv : HermitianMatrix.toMatrix _ v ∈ densityMatrices D) :
      S v ∈ Cone[D'] := positiveHermitianLift_mem T hT hv.1
  have hne {v : Herm[D]} (hv : HermitianMatrix.toMatrix _ v ∈ densityMatrices D) :
      S v ≠ 0 := positiveHermitianLift_ne_zero_of_density hT htr hv
  rw [hsa, hrb, map_smul, map_smul,
    ProperCone.projectiveEDist_pos_smul_pos_smul (C := Cone[D']) HermitianMatrix.psdCone_salient
      (hcone ha) (hcone hb) (hne ha) (hne hb) hs hr]
  exact projectiveEDist_le_of_uniform_output_order hT htr hc hcomp ha hb

/-- For a positive trace-preserving matrix map, its interior projective
diameter is finite exactly when all density outputs have the same kernel.
The forward implication uses Wolf's Proposition 8.4; the reverse implication
uses compactness to make the lower order scale uniform. -/
theorem positiveMapProjectiveDiameter_ne_top_iff_common_kernel [NeZero D]
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) :
    positiveMapProjectiveDiameter T hT ≠ ⊤ ↔
      ∀ A ∈ densityMatrices D, ∀ B ∈ densityMatrices D,
        ∀ z, T A *ᵥ z = 0 ↔ T B *ᵥ z = 0 := by
  refine ⟨fun h A hA B hB ↦
    kernel_eq_of_positiveMapProjectiveDiameter_ne_top hT htr h hA hB, ?_⟩
  intro hk
  obtain ⟨c, hc, hcomp⟩ := exists_uniform_order_of_common_kernel hT htr hk
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (positiveMapProjectiveDiameter_le_of_uniform_output_order hT htr hc hcomp)

private theorem lowerRatio_mul_diagonal_le {x y : Herm[D']}
    (hx : x ∈ Cone[D']) (hy : y ∈ Cone[D']) (hy₀ : y ≠ 0) (k : Fin D') :
    Cone[D'].lowerRatio x y * (HermitianMatrix.toMatrix _ y k k).re ≤
      (HermitianMatrix.toMatrix _ x k k).re := by
  let r := Cone[D'].lowerRatio x y
  have hm := (ProperCone.lowerRatio_mem_of_salient (C := Cone[D'])
    (HermitianMatrix.psdCone_salient (n := Fin D')) hx hy hy₀).2
  have hp := Matrix.le_iff.mp
    ((HermitianMatrix.sub_smul_mem_psdCone_iff x y r).mp hm)
  have hd := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := k))).1
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.sub_re, Complex.real_smul,
    Complex.re_ofReal_mul] at hd
  exact sub_nonneg.mp hd

/-- Two diagonal comparisons on a pair of density outputs lower-bound the
interior diameter. Boundary inputs are valid witnesses by the boundary
extension of Hilbert distance. In particular, zero cross-ratio numerator
rules out finite diameter. -/
theorem one_le_exp_diameter_mul_sq_of_output_diagonals
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hfin : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {A B : Mat[D]} (hA : A ∈ densityMatrices D) (hB : B ∈ densityMatrices D)
    {i j : Fin D'} {c : ℝ} (hc : 0 ≤ c)
    (hi : 0 < (T B i i).re) (hj : 0 < (T A j j).re)
    (hAB : (T A i i).re ≤ c * (T B i i).re)
    (hBA : (T B j j).re ≤ c * (T A j j).re) :
    1 ≤ Real.exp (positiveMapProjectiveDiameter T hT).toReal * (c * c) := by
  let S : Herm[D] →L[ℝ] Herm[D'] := (positiveHermitianLift T hT).toContinuousLinearMap
  let a := HermitianMatrix.ofMatrix (Fin D) A hA.1.isHermitian
  let b := HermitianMatrix.ofMatrix (Fin D) B hB.1.isHermitian
  let u := HermitianMatrix.ofMatrix (Fin D) (1 : Mat[D]) PosDef.one.isHermitian
  have ha : a ∈ Cone[D] := hA.1
  have hb : b ∈ Cone[D] := hB.1
  have hu : u ∈ interior (Cone[D] : Set (Herm[D])) :=
    (HermitianMatrix.mem_interior_psdCone_iff_posDef _ _).2 PosDef.one
  have hSa : S a ∈ Cone[D'] := positiveHermitianLift_mem T hT ha
  have hSb : S b ∈ Cone[D'] := positiveHermitianLift_mem T hT hb
  have hneA : S a ≠ 0 := positiveHermitianLift_ne_zero_of_density hT htr hA
  have hneB : S b ≠ 0 := positiveHermitianLift_ne_zero_of_density hT htr hB
  have hdist : Cone[D'].projectiveEDist (S a) (S b) ≤ positiveMapProjectiveDiameter T hT :=
    ProperCone.projectiveEDist_map_le_diameter_of_cone (C := Cone[D]) (K := Cone[D'])
      (T := S) (HermitianMatrix.psdCone_salient (n := Fin D'))
      (fun _ hx ↦ positiveHermitianLift_mem T hT hx) hu ha hb hneA hneB
  rw [← ENNReal.ofReal_toReal hfin] at hdist
  have h := (ProperCone.projectiveEDist_le_ofReal_iff_one_le_mul_lowerRatios
    (C := Cone[D'])
    (HermitianMatrix.psdCone_salient (n := Fin D')) hSa hneA hSb hneB ENNReal.toReal_nonneg).1 hdist
  have hea : HermitianMatrix.toMatrix _ (S a) = T A := toMatrix_positiveHermitianLift T hT a
  have heb : HermitianMatrix.toMatrix _ (S b) = T B := toMatrix_positiveHermitianLift T hT b
  have h₁ := lowerRatio_mul_diagonal_le hSa hSb hneB i
  have h₂ := lowerRatio_mul_diagonal_le hSb hSa hneA j
  rw [hea, heb] at h₁ h₂
  have h₁' : Cone[D'].lowerRatio (S a) (S b) ≤ c :=
    le_of_mul_le_mul_right (h₁.trans hAB) hi
  have h₂' : Cone[D'].lowerRatio (S b) (S a) ≤ c :=
    le_of_mul_le_mul_right (h₂.trans hBA) hj
  have h₀ := (ProperCone.lowerRatio_mem_of_salient (C := Cone[D'])
    (HermitianMatrix.psdCone_salient (n := Fin D')) hSb hSa hneA).1
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul h₁' h₂' h₀ hc) (Real.exp_pos _).le)

end Matrix
