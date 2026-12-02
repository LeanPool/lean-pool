/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.TraceNorm.RectangularTraceNorm
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Algebra.Hermitian.PositiveSemidefiniteNormalization

/-!
# Algebra of the rectangular nuclear norm

Attained operator-contraction duality gives the triangle inequality, complex
scalar homogeneity and finite-sum estimates for the actual rectangular trace
norm. No positivity, Hermiticity or equality of ket and bra dimensions is
required. Empty matrix spaces are allowed.

These are original proofs of the scalar norm properties used to reinsert
physical matrix entries and sum expanded branches in *Polynomial PEPS
approximation of gapped square-grid ground states*, Theorem 5.2,
`04-compression.tex:518–561`, immutable revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
No OpenAI Lean code is copied or adapted.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The zero rectangular matrix has zero nuclear norm, including empty
domains and codomains. -/
@[simp]
theorem rectangularTraceNorm_zero : rectangularTraceNorm (0 : Matrix m n ℂ) = 0 := by
  apply le_antisymm
  · apply rectangularTraceNorm_le_of_forall_contraction
    intro U _
    simp
  · exact rectangularTraceNorm_nonneg _

/-- The triangle inequality for arbitrary rectangular complex matrices.
Source: the branch sum in Theorem 5.2, `04-compression.tex:540–549`. -/
theorem rectangularTraceNorm_add_le (A B : Matrix m n ℂ) :
    rectangularTraceNorm (A + B) ≤ rectangularTraceNorm A + rectangularTraceNorm B := by
  apply rectangularTraceNorm_le_of_forall_contraction
  intro U hU
  rw [conjTranspose_add, Matrix.add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_trace_conjTranspose_mul_le_rectangularTraceNorm A U hU)
    (norm_trace_conjTranspose_mul_le_rectangularTraceNorm B U hU))

/-- Complex scalar homogeneity of the rectangular nuclear norm preserves
arbitrary phases. Source: the coefficient sum in Theorem 5.2,
`04-compression.tex:518–549`. -/
@[simp]
theorem rectangularTraceNorm_smul (c : ℂ) (A : Matrix m n ℂ) :
    rectangularTraceNorm (c • A) = ‖c‖ * rectangularTraceNorm A := by
  apply le_antisymm
  · apply rectangularTraceNorm_le_of_forall_contraction
    intro U hU
    rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, norm_smul, norm_star]
    exact mul_le_mul_of_nonneg_left
      (norm_trace_conjTranspose_mul_le_rectangularTraceNorm A U hU) (norm_nonneg c)
  · obtain ⟨U, hU, heq⟩ := exists_contraction_trace_conjTranspose_mul_eq A
    have h := norm_trace_conjTranspose_mul_le_rectangularTraceNorm (c • A) U hU
    rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, norm_smul, norm_star,
      heq, Complex.norm_of_nonneg (rectangularTraceNorm_nonneg A)] at h
    exact h

/-- A finite rectangular matrix sum is bounded by the sum of its nuclear
norms. The empty sum has no exceptional case. Source: Theorem 5.2,
`eq:compression-total-error`. -/
theorem rectangularTraceNorm_sum_le {ι : Type*} (s : Finset ι)
    (A : ι → Matrix m n ℂ) :
    rectangularTraceNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, rectangularTraceNorm (A i) := by
  apply rectangularTraceNorm_le_of_forall_contraction
  intro U hU
  rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ norm_trace_conjTranspose_mul_le_rectangularTraceNorm (A i) U hU)

/-- Complex branch coefficients enter the nuclear-norm sum through their
absolute values. Source: Theorem 5.2, `04-compression.tex:518–549`. -/
theorem rectangularTraceNorm_sum_smul_le {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (A : ι → Matrix m n ℂ) :
    rectangularTraceNorm (∑ i ∈ s, c i • A i) ≤
      ∑ i ∈ s, ‖c i‖ * rectangularTraceNorm (A i) := by
  simpa only [rectangularTraceNorm_smul] using
    rectangularTraceNorm_sum_le s (fun i ↦ c i • A i)

/-- Adjoint contraction tests give the nuclear norm bound in the opposite
rectangular orientation. -/
theorem rectangularTraceNorm_conjTranspose_le [DecidableEq m] (A : Matrix m n ℂ) :
    rectangularTraceNorm Aᴴ ≤ rectangularTraceNorm A := by
  apply rectangularTraceNorm_le_of_forall_contraction
  intro U hU
  have hpair : ((Aᴴ)ᴴ * U).trace = star ((Aᴴ * Uᴴ).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, trace_mul_comm]
  rw [hpair, norm_star]
  exact norm_trace_conjTranspose_mul_le_rectangularTraceNorm A Uᴴ
    (by simpa only [l2_opNorm_conjTranspose] using hU)

/-- Passing to the adjoint preserves the nuclear norm, also when the
rectangular domain and codomain have unequal or zero dimensions. -/
@[simp]
theorem rectangularTraceNorm_conjTranspose [DecidableEq m] (A : Matrix m n ℂ) :
    rectangularTraceNorm Aᴴ = rectangularTraceNorm A := by
  exact le_antisymm (rectangularTraceNorm_conjTranspose_le A)
    (by simpa only [conjTranspose_conjTranspose] using rectangularTraceNorm_conjTranspose_le Aᴴ)

/-- Independent isometric embeddings of the ket and bra spaces preserve the
nuclear norm of an arbitrary rectangular matrix. This gives exact physical
reinsertion without any positivity hypothesis. Source: Theorem 5.2,
`04-compression.tex:535–538`. -/
theorem rectangularTraceNorm_isometry_sandwich
    {p q : Type*} [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq q]
    (A : Matrix m n ℂ) (K : Matrix p m ℂ) (L : Matrix q n ℂ)
    (hK : Kᴴ * K = 1) (hL : Lᴴ * L = 1) :
    rectangularTraceNorm (K * A * Lᴴ) = rectangularTraceNorm A := by
  classical
  have hKn := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hK
  have hLn := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hL
  apply le_antisymm
  · exact rectangularTraceNorm_mul_conjTranspose_le A K L hKn hLn
  · have h := rectangularTraceNorm_mul_conjTranspose_le (K * A * Lᴴ) Kᴴ Lᴴ
      (by simpa only [l2_opNorm_conjTranspose] using hKn)
      (by simpa only [l2_opNorm_conjTranspose] using hLn)
    have heq : Kᴴ * (K * A * Lᴴ) * (Lᴴ)ᴴ = A := by
      simp only [conjTranspose_conjTranspose, ← Matrix.mul_assoc, hK, Matrix.one_mul]
      rw [Matrix.mul_assoc, hL, Matrix.mul_one]
    simpa only [heq] using h

/-- Independently reindexing the row and column spaces preserves the rectangular
trace norm, including when either space is empty. -/
theorem rectangularTraceNorm_reindex
    {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (e : m ≃ p) (f : n ≃ q) (A : Matrix m n ℂ) :
    rectangularTraceNorm (reindex e f A) = rectangularTraceNorm A := by
  classical
  let K : Matrix p m ℂ := (1 : Matrix m m ℂ).submatrix e.symm id
  let L : Matrix q n ℂ := (1 : Matrix n n ℂ).submatrix f.symm id
  have hK : Kᴴ * K = 1 := by
    simp only [K, conjTranspose_submatrix, conjTranspose_one,
      submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  have hL : Lᴴ * L = 1 := by
    simp only [L, conjTranspose_submatrix, conjTranspose_one,
      submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  have hKA : K * A = A.submatrix e.symm id :=
    one_submatrix_mul e.symm (Equiv.refl m) A
  have hKAL : K * A * Lᴴ = reindex e f A := by
    rw [hKA]
    simp only [L, conjTranspose_submatrix, conjTranspose_one]
    exact mul_submatrix_one (Equiv.refl n) f.symm (A.submatrix e.symm id)
  rw [← hKAL]
  exact rectangularTraceNorm_isometry_sandwich A K L hK hL

/-- Insert a fixed basis coordinate into the first factor of a product
register. This embedding is isometric and makes no assumption on the size
of the second register. -/
def basisRegisterInjection {X a : Type*} [DecidableEq X] [DecidableEq a]
    (x : X) : Matrix (X × a) a ℂ :=
  fun i j ↦ if i.1 = x then (1 : Matrix a a ℂ) i.2 j else 0

/-- The basis-register insertion is isometric, including a zero-dimensional
inserted domain. -/
theorem basisRegisterInjection_conjTranspose_mul_self
    {X a : Type*} [Fintype X] [Fintype a] [DecidableEq X] [DecidableEq a]
    (x : X) : (basisRegisterInjection (a := a) x)ᴴ *
      basisRegisterInjection (a := a) x = (1 : Matrix a a ℂ) := by
  ext i j
  simp [basisRegisterInjection, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, eq_comm]

/-- A pair of independent basis-register embeddings gives exactly a
matrix-unit Kronecker insertion. Source: Theorem 5.2,
`04-compression.tex:535–538`. -/
theorem basisRegisterInjection_sandwich_eq_single_kronecker
    {X Y a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq X] [DecidableEq Y] [DecidableEq a] [DecidableEq b]
    (x : X) (y : Y) (A : Matrix a b ℂ) :
    basisRegisterInjection x * A * (basisRegisterInjection y)ᴴ = single x y 1 ⊗ₖ A := by
  ext ⟨x', i⟩ ⟨y', j⟩
  by_cases hx : x' = x
  · subst x'
    by_cases hy : y' = y
    · subst y'
      simp [basisRegisterInjection, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
    · simp [basisRegisterInjection, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
        hy, Ne.symm hy]
  · simp [basisRegisterInjection, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      hx, Ne.symm hx]

/-- Reinserting an arbitrary affected physical basis matrix unit preserves
the rectangular nuclear norm exactly. Source: Theorem 5.2,
`04-compression.tex:535–538`. -/
@[simp]
theorem rectangularTraceNorm_single_kronecker
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x : X) (y : Y) (A : Matrix m n ℂ) :
    rectangularTraceNorm (single x y 1 ⊗ₖ A) = rectangularTraceNorm A := by
  classical
  rw [← basisRegisterInjection_sandwich_eq_single_kronecker]
  exact rectangularTraceNorm_isometry_sandwich A _ _
    (basisRegisterInjection_conjTranspose_mul_self x)
    (basisRegisterInjection_conjTranspose_mul_self y)

/-- A square matrix has trace norm `0` only if it is `0`. -/
theorem rectangularTraceNorm_eq_zero_iff (A : Matrix n n ℂ) :
    rectangularTraceNorm A = 0 ↔ A = 0 := by
  let e := Fintype.equivFin n
  rw [← rectangularTraceNorm_reindex e e A, rectangularTraceNorm_square, traceNorm_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  simpa using congrArg (reindex e.symm e.symm) h

/-- `|tr(Y K)| ≤ ‖K‖ ‖Y‖₁` for square matrices, with the operator norm of `K` and the trace
norm of `Y`. -/
theorem norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm (Y K : Matrix n n ℂ) :
    ‖(Y * K).trace‖ ≤ ‖K‖ * rectangularTraceNorm Y := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  have hpos : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hU : ‖(‖K‖⁻¹ : ℂ) • K‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  have h := norm_trace_conjTranspose_mul_le_rectangularTraceNorm Yᴴ _ hU
  rw [conjTranspose_conjTranspose, rectangularTraceNorm_conjTranspose, Matrix.mul_smul,
    trace_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h
  rwa [inv_mul_le_iff₀ hpos] at h

/-- The Hermitian part of a square complex matrix, on an arbitrary finite coordinate type. -/
def matrixHermitianPart {k : Type*} (A : Matrix k k ℂ) : Matrix k k ℂ :=
  (1 / 2 : ℂ) • (A + Aᴴ)

/-- The Hermitian part is Hermitian. -/
theorem matrixHermitianPart_isHermitian {k : Type*} [Finite k]
    (A : Matrix k k ℂ) : (matrixHermitianPart A).IsHermitian := by
  classical
  let := Fintype.ofFinite k
  simp [matrixHermitianPart, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, add_comm]

/-- Every square complex matrix decomposes into its Hermitian part and `I` times the Hermitian
part of `-I • A`. -/
theorem eq_matrixHermitianPart_add_I_smul {k : Type*} [Finite k] (A : Matrix k k ℂ) :
    A = matrixHermitianPart A + Complex.I • matrixHermitianPart (-Complex.I • A) := by
  classical
  let := Fintype.ofFinite k
  ext i j
  simp only [matrixHermitianPart, conjTranspose_smul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Taking the Hermitian part does not increase the rectangular trace norm. -/
theorem rectangularTraceNorm_matrixHermitianPart_le (A : Matrix n n ℂ) :
    rectangularTraceNorm (matrixHermitianPart A) ≤ rectangularTraceNorm A := by
  rw [matrixHermitianPart, rectangularTraceNorm_smul]
  have htri := rectangularTraceNorm_add_le A Aᴴ
  rw [rectangularTraceNorm_conjTranspose] at htri
  norm_num
  linarith only [htri]

/-- Relative to a Hermitian target, replacing an arbitrary matrix by its Hermitian part
does not increase trace-norm distance. -/
theorem rectangularTraceNorm_sub_matrixHermitianPart_le (Y X : Matrix n n ℂ) (hY : Y.IsHermitian) :
    rectangularTraceNorm (Y - matrixHermitianPart X) ≤ rectangularTraceNorm (Y - X) := by
  have heq : Y - matrixHermitianPart X = matrixHermitianPart (Y - X) := by
    simp only [matrixHermitianPart, Matrix.conjTranspose_sub, hY.eq]
    module
  rw [heq]
  exact rectangularTraceNorm_matrixHermitianPart_le (Y - X)

open scoped MatrixOrder in
/-- For a positive semidefinite matrix, the rectangular trace norm is its real trace. -/
theorem rectangularTraceNorm_eq_re_trace_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    rectangularTraceNorm A = A.trace.re := by
  classical
  rw [Matrix.rectangularTraceNorm_eq_re_trace_abs, CFC.abs_of_nonneg _ hA.nonneg]

/-- Total trace normalization of a positive matrix changes it in trace norm by exactly its
trace defect. -/
theorem rectangularTraceNorm_normalizePosSemidef_sub (x₀ : n)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    rectangularTraceNorm (Matrix.normalizePosSemidef x₀ A - A) = |1 - A.trace.re| := by
  classical
  let A₀ := Matrix.normalizePosSemidef x₀ A
  have hscale : (A.trace.re : ℂ) • A₀ = A := by
    simpa only [A₀] using Matrix.trace_re_smul_normalizePosSemidef x₀ hA
  have hA₀psd : A₀.PosSemidef := Matrix.normalizePosSemidef_posSemidef x₀ hA
  have hA₀trace : A₀.trace = 1 := Matrix.normalizePosSemidef_trace x₀ hA
  have heq : A₀ - A = ((1 - A.trace.re : ℝ) : ℂ) • A₀ := by
    calc
      A₀ - A = A₀ - (A.trace.re : ℂ) • A₀ :=
        congrArg (fun B : Matrix n n ℂ ↦ A₀ - B) hscale.symm
      _ = ((1 - A.trace.re : ℝ) : ℂ) • A₀ := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_one]
        ring
  rw [heq, Matrix.rectangularTraceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    rectangularTraceNorm_eq_re_trace_of_posSemidef hA₀psd, hA₀trace, Complex.one_re, mul_one]

/-- Trace-norm accuracy of a compressed density controls both its normalization error and
the error in every linear energy objective. -/
theorem compressedDensity_trace_energy_perturbation (τ σ K : Matrix n n ℂ) (ε : ℝ)
    (hε : Matrix.rectangularTraceNorm (σ - τ) ≤ ε) :
    ‖σ.trace - τ.trace‖ ≤ ε ∧
      |(σ * K).trace.re - (τ * K).trace.re| ≤ ‖K‖ * ε := by
  have htrace := Matrix.norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm
    (σ - τ) (1 : Matrix n n ℂ)
  rw [Matrix.mul_one, Matrix.trace_sub] at htrace
  have hone : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := (IsStarProjection.one _).norm_le
  have htrace' : ‖σ.trace - τ.trace‖ ≤ ε :=
    htrace.trans ((mul_le_mul hone hε (Matrix.rectangularTraceNorm_nonneg _) (by norm_num)).trans
      (one_mul ε).le)
  refine ⟨htrace', ?_⟩
  have henergy := Matrix.norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm (σ - τ) K
  have heq : ((σ - τ) * K).trace = (σ * K).trace - (τ * K).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub]
  rw [heq] at henergy
  calc
    |(σ * K).trace.re - (τ * K).trace.re| = |((σ * K).trace - (τ * K).trace).re| := by
      rw [Complex.sub_re]
    _ ≤ ‖(σ * K).trace - (τ * K).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ‖K‖ * Matrix.rectangularTraceNorm (σ - τ) := henergy
    _ ≤ ‖K‖ * ε := mul_le_mul_of_nonneg_left hε (norm_nonneg K)

/-- A positive approximate solution can be repaired to an exact density at trace-norm cost
at most twice its error from any trace-one target. -/
theorem exists_normalizedPositiveMatrix_close_of_close (x₀ : n) (τ σ : Matrix n n ℂ) (ε : ℝ)
    (hτtrace : τ.trace = 1) (hσpsd : σ.PosSemidef)
    (hclose : rectangularTraceNorm (σ - τ) ≤ ε) :
    ∃ σ₀ : Matrix n n ℂ, σ₀.PosSemidef ∧ σ₀.trace = 1 ∧
      rectangularTraceNorm (σ₀ - τ) ≤ 2 * ε := by
  let σ₀ := Matrix.normalizePosSemidef x₀ σ
  have htrace := (compressedDensity_trace_energy_perturbation τ σ 0 ε hclose).1
  have hdefect : |1 - σ.trace.re| ≤ ε := by
    calc
      |1 - σ.trace.re| = |(σ.trace - τ.trace).re| := by
        rw [hτtrace, Complex.sub_re, Complex.one_re, abs_sub_comm]
      _ ≤ ‖σ.trace - τ.trace‖ := Complex.abs_re_le_norm _
      _ ≤ ε := htrace
  have hnorm : rectangularTraceNorm (σ₀ - σ) = |1 - σ.trace.re| :=
    rectangularTraceNorm_normalizePosSemidef_sub x₀ hσpsd
  refine ⟨σ₀, Matrix.normalizePosSemidef_posSemidef x₀ hσpsd,
    Matrix.normalizePosSemidef_trace x₀ hσpsd, ?_⟩
  have heq : σ₀ - τ = (σ₀ - σ) + (σ - τ) := by abel
  rw [heq]
  exact (Matrix.rectangularTraceNorm_add_le _ _).trans (by linarith)

open scoped MatrixOrder in
/-- The trace norm of a Hermitian matrix is the sum of the traces of its positive and
negative spectral parts. -/
theorem IsHermitian.rectangularTraceNorm_eq_re_trace_posPart_add_negPart
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    rectangularTraceNorm H = ((H⁺).trace).re + ((H⁻).trace).re := by
  rw [rectangularTraceNorm_eq_re_trace_abs,
    ← CFC.posPart_add_negPart H (isSelfAdjoint_iff.mpr hH), trace_add,
    Complex.add_re]

open scoped MatrixOrder in
/-- A Hermitian trace-norm bound is equivalent to a semidefinite decomposition into positive
and negative matrix variables. Landau, Vazirani and Vidick, arXiv:1307.5143v1, equation
`eq:conv`, `algo53.tex`, lines 472–476. -/
theorem hermitian_rectangularTraceNorm_le_iff_exists_posSemidef_sub
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (η : ℝ) :
    rectangularTraceNorm H ≤ η ↔
      ∃ P N : Matrix n n ℂ,
        P.PosSemidef ∧ N.PosSemidef ∧ H = P - N ∧ P.trace.re + N.trace.re ≤ η := by
  constructor
  · intro hnorm
    refine ⟨H⁺, H⁻, Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H),
      Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H), ?_, ?_⟩
    · exact (CFC.posPart_sub_negPart H (isSelfAdjoint_iff.mpr hH)).symm
    · rwa [← hH.rectangularTraceNorm_eq_re_trace_posPart_add_negPart]
  · rintro ⟨P, N, hP, hN, rfl, htrace⟩
    calc
      rectangularTraceNorm (P - N) ≤
          rectangularTraceNorm P + rectangularTraceNorm (-N) := by
        simpa only [sub_eq_add_neg] using rectangularTraceNorm_add_le P (-N)
      _ = P.trace.re + N.trace.re := by
        rw [show -N = (-1 : ℂ) • N by module, rectangularTraceNorm_smul,
          rectangularTraceNorm_eq_re_trace_abs,
          CFC.abs_of_nonneg _ hP.nonneg,
          rectangularTraceNorm_eq_re_trace_abs,
          CFC.abs_of_nonneg _ hN.nonneg]
        norm_num
      _ ≤ η := htrace

/-- The difference of two density matrices has rectangular trace norm at most `2`. -/
theorem rectangularTraceNorm_sub_le_two_of_density
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAt : A.trace = 1) (hBt : B.trace = 1) :
    rectangularTraceNorm (A - B) ≤ 2 := by
  calc
    rectangularTraceNorm (A - B) ≤ rectangularTraceNorm A + rectangularTraceNorm (-B) := by
      simpa only [sub_eq_add_neg] using rectangularTraceNorm_add_le A (-B)
    _ = 2 := by
      rw [show -B = (-1 : ℂ) • B by simp, rectangularTraceNorm_smul, norm_neg, norm_one,
        one_mul, rectangularTraceNorm_eq_re_trace_of_posSemidef hA,
        rectangularTraceNorm_eq_re_trace_of_posSemidef hB, hAt, hBt]
      norm_num

end Matrix
