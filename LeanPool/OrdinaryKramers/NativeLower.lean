/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing

/-!
# Exact C110 six-label matching fixture

This development concerns finite physical spectroscopy of Kramers ground doublets.
The two data sets in C110 v0.3, equation (18), are actual Gram matrices.
A proper submenu means a label list omits at least one of the six native labels;
it does not impose distinct routed controller states.
-/

@[expose] public section

noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Kronecker
open Matrix

namespace C110.MatchingFixture

/-- The six distinct physical labels of the matching fixture. -/
abbrev Label := Fin 6
/-- The two spin coordinates of one Kramers doublet. -/
abbrev Spin := Fin 2
/-- The twelve-dimensional ambient coordinate index for six doublets. -/
abbrev Ambient := Label × Spin
/-- A complex two-by-two matrix acting on one doublet. -/
abbrev Block := Matrix Spin Spin ℂ

/-- The literal anti-Hermitian Pauli gain iX. -/
def ix : Block := !![(0 : ℂ), Complex.I; Complex.I, 0]

/-- The literal anti-Hermitian Pauli gain iY. -/
def iy : Block := !![(0 : ℂ), 1; -1, 0]

/-- The literal anti-Hermitian Pauli gain iZ. -/
def iz : Block := !![Complex.I, (0 : ℂ); 0, -Complex.I]

/-- Boolean true is the plus menu. The lower blocks use adjoints. -/
def gain (plus : Bool) (i j : Label) : Block :=
  if i = 0 ∧ j = 1 then ix
  else if i = 1 ∧ j = 0 then -ix
  else if i = 2 ∧ j = 3 then iy
  else if i = 3 ∧ j = 2 then -iy
  else if i = 4 ∧ j = 5 then (if plus then iz else -iz)
  else if i = 5 ∧ j = 4 then (if plus then -iz else iz)
  else 1

/-- Equation (18), before flattening the two complex coordinates per label. -/
def gblock (plus : Bool) (i j : Label) : Block :=
  if i = j then 1 else (1 / 8 : ℂ) • gain plus i j

/-- The 12-dimensional source Gram matrix, with diagonal blocks I₂. -/
def gram (plus : Bool) : Matrix Ambient Ambient ℂ :=
  fun a b => gblock plus a.1 b.1 a.2 b.2

/-- An omitted endpoint chooses a common proper Pauli rotation on the submenu. -/
def gauge (omitted : Label) : Block :=
  if omitted.val < 2 then iy else if omitted.val < 4 then ix else 1

private theorem ix_unitary : ixᴴ * ix = 1 ∧ ix * ixᴴ = 1 := by
  constructor <;> (ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [ix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply, Complex.star_def, Complex.I_mul_I])

private theorem iy_unitary : iyᴴ * iy = 1 ∧ iy * iyᴴ = 1 := by
  constructor <;> (ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [iy, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply, Complex.star_def, Complex.I_mul_I])

private theorem iz_mul_ix : iz * ix = -(ix * iz) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [ix, iz, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem iz_mul_iy : iz * iy = -(iy * iz) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [iy, iz, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem iz_unitary : izᴴ * iz = 1 ∧ iz * izᴴ = 1 := by
  constructor <;> (ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [iz, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply, Complex.star_def, Complex.I_mul_I])

private theorem neg_unitary (A : Block) (h : Aᴴ * A = 1 ∧ A * Aᴴ = 1) :
    (-A)ᴴ * (-A) = 1 ∧ (-A) * (-A)ᴴ = 1 := by
  simpa using h

theorem actual_gain_is_unitary (s : Bool) (i j : Label) :
    (gain s i j)ᴴ * gain s i j = 1 ∧ gain s i j * (gain s i j)ᴴ = 1 := by
  unfold gain
  split
  · exact ix_unitary
  · split
    · exact neg_unitary ix ix_unitary
    · split
      · exact iy_unitary
      · split
        · exact neg_unitary iy iy_unitary
        · split
          · cases s
            · exact neg_unitary iz iz_unitary
            · exact iz_unitary
          · split
            · cases s
              · exact iz_unitary
              · exact neg_unitary iz iz_unitary
            · simp

/-- The gains in (2) and (18) lie in SU(2), not just U(2). -/
theorem actual_gain_det_one (s : Bool) (i j : Label) : (gain s i j).det = 1 := by
  have hx : ix.det = 1 := by
    norm_num [ix, Matrix.det_fin_two, Complex.I_mul_I]
  have hy : iy.det = 1 := by
    norm_num [iy, Matrix.det_fin_two]
  have hz : iz.det = 1 := by
    norm_num [iz, Matrix.det_fin_two, Complex.I_mul_I]
  have hneg (A : Block) (h : A.det = 1) : (-A).det = 1 := by
    norm_num [Matrix.det_neg, h]
  unfold gain
  split
  · exact hx
  · split
    · exact hneg ix hx
    · split
      · exact hy
      · split
        · exact hneg iy hy
        · split
          · cases s
            · exact hneg iz hz
            · exact hz
          · split
            · cases s
              · exact hz
              · exact hneg iz hz
            · simp

theorem gauge_unitary (omitted : Label) :
    (gauge omitted)ᴴ * gauge omitted = 1 ∧ gauge omitted * (gauge omitted)ᴴ = 1 := by
  unfold gauge
  split
  · exact iy_unitary
  · split
    · exact ix_unitary
    · simp

private theorem excluded_pair (i j a b k : Label) (hi : i ≠ k) (hj : j ≠ k)
    (hk : k = a ∨ k = b) : ¬ (i = a ∧ j = b) := by
  rintro ⟨rfl, rfl⟩
  rcases hk with h | h
  · exact hi h.symm
  · exact hj h.symm

private theorem proper_gain_intertwine (omitted i j : Label)
    (hi : i ≠ omitted) (hj : j ≠ omitted) :
    gain false i j * gauge omitted = gauge omitted * gain true i j := by
  by_cases h0 : omitted.val < 2
  · have ho : omitted = 0 ∨ omitted = 1 := by
      fin_cases omitted <;> simp_all
    simp only [gauge, ite_eq_left h0, gain, ite_eq_right (excluded_pair i j 0 1 omitted hi hj ho),
      ite_eq_right (excluded_pair i j 1 0 omitted hi hj ho.symm)]
    split <;> try rfl
    split <;> simp
    split <;> simp [iz_mul_iy]
  · by_cases h2 : omitted.val < 4
    · have ho : omitted = 2 ∨ omitted = 3 := by
        fin_cases omitted <;> simp_all
      simp only [gauge, ite_eq_right h0, ite_eq_left h2, gain,
        ite_eq_right (excluded_pair i j 2 3 omitted hi hj ho),
        ite_eq_right (excluded_pair i j 3 2 omitted hi hj ho.symm)]
      split
      · rfl
      · split
        · simp
        · split
          · simp [iz_mul_ix]
          · split <;> simp [iz_mul_ix]
    · have ho : omitted = 4 ∨ omitted = 5 := by
        fin_cases omitted <;> simp_all
      simp [gauge, h0, h2, gain, excluded_pair i j 4 5 omitted hi hj ho,
        excluded_pair i j 5 4 omitted hi hj ho.symm]

theorem proper_block_intertwine (omitted i j : Label) (hi : i ≠ omitted) (hj : j ≠ omitted) :
    gblock false i j * gauge omitted = gauge omitted * gblock true i j := by
  by_cases hij : i = j
  · simp [gblock, hij]
  simp only [gblock, ite_eq_right hij, Matrix.smul_mul, Matrix.mul_smul]
  rw [proper_gain_intertwine omitted i j hi hj]

theorem proper_block_recovered (omitted i j : Label) (hi : i ≠ omitted) (hj : j ≠ omitted) :
    (gauge omitted)ᴴ * gblock false i j * gauge omitted = gblock true i j := by
  rw [Matrix.mul_assoc, proper_block_intertwine omitted i j hi hj, ← Matrix.mul_assoc,
    (gauge_unitary omitted).1, one_mul]

/-- The six-cycle underlying (19), not a readout available to ≤5 native labels. -/
def cycleProduct (plus : Bool) : Block :=
  gblock plus 0 1 * gblock plus 1 2 * gblock plus 2 3 *
    gblock plus 3 4 * gblock plus 4 5 * gblock plus 5 0

private theorem pauli_xyz : ix * iy * iz = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [ix, iy, iz, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]

theorem cycle_plus : cycleProduct true = (1 / 8 : ℂ)^6 • (1 : Block) := by
  simp [cycleProduct, gblock, gain, smul_smul, pauli_xyz]
  norm_num

theorem cycle_minus : cycleProduct false = -(1 / 8 : ℂ)^6 • (1 : Block) := by
  simp [cycleProduct, gblock, gain, smul_smul, pauli_xyz, neg_smul]
  norm_num

theorem six_label_cyclic_gram_trace_difference :
    Matrix.trace (cycleProduct true) - Matrix.trace (cycleProduct false) =
      4 * (1 / 8 : ℂ)^6 := by
  rw [cycle_plus, cycle_minus, Matrix.trace_smul, Matrix.trace_smul]
  simp [Matrix.trace, Matrix.diag]
  ring


private theorem ix_adjoint : ixᴴ = -ix := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [ix, Matrix.conjTranspose_apply, Complex.star_def]

private theorem iy_adjoint : iyᴴ = -iy := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [iy, Matrix.conjTranspose_apply, Complex.star_def]

private theorem iz_adjoint : izᴴ = -iz := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [iz, Matrix.conjTranspose_apply, Complex.star_def]

private theorem gain_adjoint (s : Bool) (i j : Label) :
    (gain s i j)ᴴ = gain s j i := by
  fin_cases i <;> fin_cases j <;>
    simp [gain, ix_adjoint, iy_adjoint]
  all_goals cases s <;> simp [iz_adjoint]

theorem gram_hermitian (s : Bool) : (gram s).IsHermitian := by
  ext a b
  change star (gblock s b.1 a.1 b.2 a.2) = gblock s a.1 b.1 a.2 b.2
  have h : (gblock s b.1 a.1)ᴴ = gblock s a.1 b.1 := by
    by_cases he : a.1 = b.1
    · simp [gblock, he]
    · rw [gblock, gblock, ite_eq_right (Ne.symm he), ite_eq_right he, Matrix.conjTranspose_smul,
        gain_adjoint]
      simp
  exact congrFun (congrFun h a.2) b.2

theorem gram_diag (s : Bool) (a : Ambient) : gram s a a = 1 := by
  simp [gram, gblock]

private theorem gain_row_abs (s : Bool) (i j : Label) (a : Spin) :
    ∑ b : Spin, ‖gain s i j a b‖ = 1 := by
  unfold gain
  split
  · fin_cases a <;> norm_num [ix, Fin.sum_univ_two]
  · split
    · fin_cases a <;> norm_num [ix, Fin.sum_univ_two]
    · split
      · fin_cases a <;> norm_num [iy, Fin.sum_univ_two]
      · split
        · fin_cases a <;> norm_num [iy, Fin.sum_univ_two]
        · split
          · cases s <;> fin_cases a <;> norm_num [iz, Fin.sum_univ_two]
          · split
            · cases s <;> fin_cases a <;> norm_num [iz, Fin.sum_univ_two]
            · fin_cases a <;> norm_num [Matrix.one_apply, Fin.sum_univ_two]

private theorem gram_block_row_abs (s : Bool) (i j : Label) (a : Spin) :
    ∑ b : Spin, ‖gblock s i j a b‖ = if i = j then 1 else 1 / 8 := by
  by_cases h : i = j
  · simp only [gblock, ite_eq_left h]
    fin_cases a <;> norm_num [Matrix.one_apply, Fin.sum_univ_two]
  · simp only [gblock, ite_eq_right h, Matrix.smul_apply, smul_eq_mul, norm_mul,
      ← Finset.mul_sum, gain_row_abs]
    norm_num

theorem gram_offdiag_row_abs (s : Bool) (a : Ambient) :
    ∑ b ∈ Finset.univ.erase a, ‖gram s a b‖ = 5 / 8 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), gram_diag, norm_one]
  unfold gram
  rw [Fintype.sum_prod_type]
  simp_rw [gram_block_row_abs]
  have hsum : ∑ j : Label, (if a.1 = j then (1 : ℝ) else 1 / 8) =
      ∑ j : Label, ((1 / 8 : ℝ) + if j = a.1 then 7 / 8 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = a.1 <;> norm_num [h, eq_comm]
  rw [hsum, Finset.sum_add_distrib]
  norm_num

/-- The exact lower spectral edge certified by row dominance in Appendix D.1. -/
theorem gram_eigenvalue_lower (s : Bool) (j : Ambient) :
    3 / 8 ≤ (gram_hermitian s).eigenvalues j := by
  let h := gram_hermitian s
  let v := h.eigenvectorBasis j
  have hvec :
      Module.End.HasEigenvector (Matrix.toLin' (gram s)) ((h.eigenvalues j : ℝ) : ℂ) ⇑v := by
    constructor
    · apply Module.End.mem_eigenspace_iff.mpr
      funext k
      change (gram s *ᵥ v.ofLp) k = (h.eigenvalues j : ℂ) * v.ofLp k
      have hv := congrFun (h.mulVec_eigenvectorBasis j) k
      change (gram s *ᵥ v.ofLp) k = (h.eigenvalues j : ℝ) • v.ofLp k at hv
      exact hv.trans Complex.real_smul
    · intro hzero
      exact h.eigenvectorBasis.toBasis.ne_zero j (WithLp.ofLp_injective _ hzero)
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_of_hasEigenvector hvec)
  rw [Metric.mem_closedBall, gram_diag, gram_offdiag_row_abs, dist_eq_norm] at hk
  have hr := (Complex.abs_re_le_norm _).trans hk
  change 3 / 8 ≤ h.eigenvalues j
  simp at hr
  linarith [(abs_le.mp hr).1]

theorem gram_psd (s : Bool) : (gram s).PosSemidef :=
  (gram_hermitian s).posSemidef_iff_eigenvalues_nonneg.mpr fun j =>
    le_trans (by norm_num) (gram_eigenvalue_lower s j)

/-- A single physical realization on C^12 for each sign, as in D.1. -/
def gramRoot (s : Bool) : Matrix Ambient Ambient ℂ := CFC.sqrt (gram s)

theorem gramRoot_inner (s : Bool) : (gramRoot s)ᴴ * gramRoot s = gram s := by
  have h : (gramRoot s).IsHermitian := (CFC.sqrt_nonneg (gram s)).posSemidef.isHermitian
  rw [h.eq]
  exact CFC.sqrt_mul_sqrt_self (gram s) (gram_psd s).nonneg

/-- The two-column isometric frame obtained by selecting the native label. -/
def frame (s : Bool) (i : Label) : Matrix Ambient Spin ℂ :=
  (gramRoot s).submatrix id (fun a => (i, a))

theorem frame_cross (s : Bool) (i j : Label) :
    (frame s i)ᴴ * frame s j = gblock s i j := by
  ext a b
  exact congrFun (congrFun (gramRoot_inner s) (i, a)) (j, b)

/-- Literal two-column pair radii are 1/8 times a unitary at every distinct pair. -/
theorem exact_frame_overlap (s : Bool) (i j : Label) (hij : i ≠ j) :
    (frame s i)ᴴ * frame s j = (1 / 8 : ℂ) • gain s i j ∧
    (gain s i j)ᴴ * gain s i j = 1 ∧ gain s i j * (gain s i j)ᴴ = 1 := by
  refine ⟨?_, actual_gain_is_unitary s i j⟩
  simp [frame_cross, gblock, hij]

/-- Source-form overlap including the special-unitary, not merely unitary, gain. -/
theorem exact_frame_overlap_SU2 (s : Bool) (i j : Label) (hij : i ≠ j) :
    (frame s i)ᴴ * frame s j = (1 / 8 : ℂ) • gain s i j ∧
    (gain s i j)ᴴ * gain s i j = 1 ∧ gain s i j * (gain s i j)ᴴ = 1 ∧
    (gain s i j).det = 1 :=
  ⟨(exact_frame_overlap s i j hij).1, (exact_frame_overlap s i j hij).2.1,
    (exact_frame_overlap s i j hij).2.2, actual_gain_det_one s i j⟩

theorem frame_iso (s : Bool) (i : Label) : (frame s i)ᴴ * frame s i = 1 := by
  simp [frame_cross, gblock]

/-- Actual ground projector of the flat Hamiltonian I-P_i, not a projected surrogate. -/
def projector (s : Bool) (i : Label) : Matrix Ambient Ambient ℂ :=
  frame s i * (frame s i)ᴴ

theorem projector_idempotent (s : Bool) (i : Label) :
    projector s i * projector s i = projector s i := by
  unfold projector
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((frame s i)ᴴ),
    frame_iso]
  simp

theorem six_label_physical_projector_trace (s : Bool) :
    Matrix.trace (projector s 0 * projector s 1 * projector s 2 *
      projector s 3 * projector s 4 * projector s 5) = Matrix.trace (cycleProduct s) := by
  unfold projector cycleProduct
  simp only [← frame_cross, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem six_label_physical_trace_difference :
    Matrix.trace (projector true 0 * projector true 1 * projector true 2 *
      projector true 3 * projector true 4 * projector true 5) -
    Matrix.trace (projector false 0 * projector false 1 * projector false 2 *
      projector false 3 * projector false 4 * projector false 5) =
    4 * (1 / 8 : ℂ)^6 := by
  simp_rw [six_label_physical_projector_trace]
  exact six_label_cyclic_gram_trace_difference



section GramTransfer

variable {d k : Type*} [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]

omit [DecidableEq d] in
private theorem gram_norm_sq (A : Matrix d k ℂ) (x : EuclideanSpace ℂ k) :
    ‖A.toEuclideanLin x‖ ^ 2 =
      RCLike.re (inner ℂ x ((Aᴴ * A).toEuclideanLin x)) := by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), Matrix.toLpLin_mul_same,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]

omit [Fintype k] [DecidableEq k] in
/-- Equal rectangular Grams imply a unitary on the common whole ambient space.
    This uses no full-rank assumption on the selected columns. -/
theorem exists_total_unitary_of_equal_gram [Finite k] (A B : Matrix d k ℂ) (hAB : Aᴴ * A = Bᴴ * B) :
    ∃ U : Matrix d d ℂ, U * A = B ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  classical
  let : Fintype k := Fintype.ofFinite k
  let f := A.toEuclideanLin
  let g := B.toEuclideanLin
  have hn (x) : ‖f x‖ = ‖g x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by dsimp [f, g]; rw [gram_norm_sq, gram_norm_sq, hAB])
  have hk : f.ker ≤ g.ker := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp ((hn x).symm.trans (by simp [hx]))
  let l : f.range →ₗ[ℂ] EuclideanSpace ℂ d :=
    (f.ker.liftQ g hk).comp f.quotKerEquivRange.symm.toLinearMap
  have hl (x) (hx : f x ∈ f.range) : l ⟨f x, hx⟩ = g x := by
    simp [l, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.liftQ_apply]
  let iso : f.range →ₗᵢ[ℂ] EuclideanSpace ℂ d :=
    { toLinearMap := l
      norm_map' := by
        intro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := hy
        change ‖l ⟨f x, LinearMap.mem_range_self f x⟩‖ = ‖f x‖
        exact (congrArg norm (hl x (LinearMap.mem_range_self f x))).trans (hn x).symm }
  let full := iso.extend
  have hsurj : Function.Surjective full :=
    LinearMap.injective_iff_surjective.mp full.injective
  let e := LinearIsometryEquiv.ofSurjective full hsurj
  let b := EuclideanSpace.basisFun d ℂ
  let U := LinearMap.toMatrix b.toBasis b.toBasis e.toLinearEquiv.toLinearMap
  have hU : U.toEuclideanLin = e.toLinearEquiv.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  have hu : U ∈ Matrix.unitaryGroup d ℂ := e.toMatrix_mem_unitaryGroup b b
  refine ⟨U, ?_, ?_, Matrix.mem_unitaryGroup_iff.mp hu⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, hU]
    apply LinearMap.ext
    intro x
    change full (f x) = g x
    exact (LinearIsometry.extend_apply iso ⟨f x, LinearMap.mem_range_self f x⟩).trans (hl x _)
  · exact Unitary.star_mul_self_of_mem hu

end GramTransfer

section RoutedMeasurements

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Treat a family of physical frames as one rectangular map, even with repeated native labels. -/
def collectedFrames (F : κ → Matrix Ambient Spin ℂ) :
    Matrix Ambient (Spin × κ) ℂ :=
  fun a b => F b.2 a b.1

omit [Fintype κ] [DecidableEq κ] in
private theorem collectedFrames_inner (F : κ → Matrix Ambient Spin ℂ)
    (a b : Spin × κ) :
    ((collectedFrames F)ᴴ * collectedFrames F) a b = ((F a.2)ᴴ * F b.2) a.1 b.1 := rfl

/-- The exact routed physical matrix for flat natives I-P.
    T is the full scalar controller, including native identity shifts, detunings and strength.
    The block order is (native ambient coordinate, controller slot). -/
def routed (s : Bool) (ℓ : κ → Label) (T : Matrix κ κ ℂ) :
    Matrix (Ambient × κ) (Ambient × κ) ℂ :=
  (1 : Matrix Ambient Ambient ℂ) ⊗ₖ T - Matrix.blockDiagonal (fun a => projector s (ℓ a))

omit [Fintype κ] in
private theorem lift_ambient (U : Matrix Ambient Ambient ℂ) :
    U ⊗ₖ (1 : Matrix κ κ ℂ) = Matrix.blockDiagonal (fun _ : κ => U) := by
  ext a b
  by_cases h : a.2 = b.2
  · simp [Matrix.blockDiagonal_apply, Matrix.one_apply, h]
  · simp [Matrix.blockDiagonal_apply, h]

theorem routed_physical_similarity (ℓ : κ → Label) (T : Matrix κ κ ℂ)
    (omitted : Label) (hℓ : ∀ a, ℓ a ≠ omitted) :
    ∃ D : Matrix (Ambient × κ) (Ambient × κ) ℂ,
      Dᴴ * D = 1 ∧ D * Dᴴ = 1 ∧
      D * routed true ℓ T * Dᴴ = routed false ℓ T := by
  let W := gauge omitted
  let A := collectedFrames (fun a => frame true (ℓ a))
  let B := collectedFrames (fun a => frame false (ℓ a) * W)
  have hAB : Aᴴ * A = Bᴴ * B := by
    ext a b
    simp only [A, B, collectedFrames_inner, frame_cross, Matrix.conjTranspose_mul]
    have h := proper_block_recovered omitted (ℓ a.2) (ℓ b.2) (hℓ _) (hℓ _)
    have hh : (Wᴴ * (frame false (ℓ a.2))ᴴ) * (frame false (ℓ b.2) * W) =
        gblock true (ℓ a.2) (ℓ b.2) := by
      calc
        _ = Wᴴ * ((frame false (ℓ a.2))ᴴ * frame false (ℓ b.2)) * W := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [frame_cross]; exact h
    exact (congrFun (congrFun hh a.1) b.1).symm
  obtain ⟨U, hU, hu1, hu2⟩ := exists_total_unitary_of_equal_gram A B hAB
  have hframe (k : κ) : U * frame true (ℓ k) = frame false (ℓ k) * W := by
    ext a b
    exact congrFun (congrFun hU a) (b,k)
  have hproj (k : κ) : U * projector true (ℓ k) * Uᴴ = projector false (ℓ k) := by
    calc
      _ = (U * frame true (ℓ k)) * (U * frame true (ℓ k))ᴴ := by
        simp only [projector, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hframe, Matrix.conjTranspose_mul]
        unfold projector
        calc
          _ = frame false (ℓ k) * (W * Wᴴ) * (frame false (ℓ k))ᴴ := by
            simp only [Matrix.mul_assoc]
          _ = _ := by rw [(gauge_unitary omitted).2]; simp
  refine ⟨U ⊗ₖ (1 : Matrix κ κ ℂ), ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hu1]
    simp
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hu2]
    simp
  · unfold routed
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp [hu2]
    · rw [lift_ambient, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
        ← Matrix.blockDiagonal_mul]
      congr 1
      exact funext hproj

/-- All eigenvalues with multiplicity match, for arbitrary complex controllers at any
    strength/offset, provided at least one native label is omitted. -/
theorem width_five_exact_charpoly (ℓ : κ → Label) (T : Matrix κ κ ℂ)
    (omitted : Label) (hℓ : ∀ a, ℓ a ≠ omitted) :
    (routed true ℓ T).charpoly = (routed false ℓ T).charpoly := by
  obtain ⟨D, hD, -, h⟩ := routed_physical_similarity ℓ T omitted hℓ
  rw [← h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hD, one_mul]


theorem at_most_five_controller_states_cospectral {n : ℕ} (hn : n ≤ 5)
    (ℓ : Fin n → Label) (T : Matrix (Fin n) (Fin n) ℂ) :
    (routed true ℓ T).charpoly = (routed false ℓ T).charpoly := by
  have h : ∃ omitted, ∀ a, ℓ a ≠ omitted := by
    by_contra h
    have hsurj : Function.Surjective ℓ := fun b => Classical.byContradiction fun hb =>
      h ⟨b, fun a ha => hb ⟨a, ha⟩⟩
    have hc := Fintype.card_le_of_surjective ℓ hsurj
    simp at hc
    omega
  obtain ⟨omitted, ho⟩ := h
  exact width_five_exact_charpoly ℓ T omitted ho

end RoutedMeasurements



/-- A valid width-five query chooses the number of slots, label routing, and the
    full scalar controller/offset matrix. Repeated labels are explicitly allowed. -/
structure Query5 where
  /-- Number of controller slots, between zero and five inclusive. -/
  count : Fin 6
  /-- Physical label addressed by each controller slot; repetitions are allowed. -/
  labels : Fin count.val → Label
  /-- Complex matrix specifying the controller on the chosen slots. -/
  controller : Matrix (Fin count.val) (Fin count.val) ℂ

/-- The characteristic polynomial encodes the full physical spectrum including multiplicities. -/
def spectrumReadout (s : Bool) (q : Query5) : Polynomial ℂ :=
  (routed s q.labels q.controller).charpoly

theorem physical_spectrum_readout_equal (q : Query5) :
    spectrumReadout true q = spectrumReadout false q :=
  at_most_five_controller_states_cospectral (by omega) q.labels q.controller

/-- Any deterministic policy using only previous (even full-spectrum) readouts. -/
def adaptiveTranscript (next : List (Polynomial ℂ) → Query5) (s : Bool) :
    ℕ → List (Polynomial ℂ)
  | 0 => []
  | n+1 => let hist := adaptiveTranscript next s n; hist ++ [spectrumReadout s (next hist)]

theorem adaptive_transcript_unchanged (next : List (Polynomial ℂ) → Query5) (n : ℕ) :
    adaptiveTranscript next true n = adaptiveTranscript next false n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [adaptiveTranscript, ih, physical_spectrum_readout_equal]

/-- In contrast to their identical proper-submenu responses, the full six-label
    menus are not related by one common ambient unitary. This is not the different
    five-label real no-revisit fixture of Section 4.3. -/
theorem actual_six_menu_not_unitary_equivalent :
    ¬ ∃ U : Matrix Ambient Ambient ℂ, Uᴴ * U = 1 ∧
      ∀ i : Label, U * projector true i * Uᴴ = projector false i := by
  rintro ⟨U, hU, hp⟩
  have hm (A B : Matrix Ambient Ambient ℂ) :
      (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, one_mul]
  have he : Matrix.trace (projector false 0 * projector false 1 * projector false 2 *
      projector false 3 * projector false 4 * projector false 5) =
      Matrix.trace (projector true 0 * projector true 1 * projector true 2 *
      projector true 3 * projector true 4 * projector true 5) := by
    simp only [← hp, hm]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]
  have hg := six_label_physical_trace_difference
  rw [he, sub_self] at hg
  norm_num at hg



section PhysicalPromises

/-- Centered flat physical native Hamiltonian. -/
def nativeHamiltonian (s : Bool) (i : Label) : Matrix Ambient Ambient ℂ :=
  1 - projector s i

theorem projector_hermitian (s : Bool) (i : Label) : (projector s i).IsHermitian := by
  simp [Matrix.IsHermitian, projector]

theorem projector_rank_two (s : Bool) (i : Label) : (projector s i).rank = 2 := by
  rw [projector, Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self,
    frame_iso, Matrix.rank_one]
  decide

theorem native_hermitian (s : Bool) (i : Label) : (nativeHamiltonian s i).IsHermitian :=
  Matrix.isHermitian_one.sub (projector_hermitian s i)

theorem native_idempotent (s : Bool) (i : Label) : IsIdempotentElem (nativeHamiltonian s i) := by
  change (1 - projector s i) * (1 - projector s i) = 1 - projector s i
  rw [sub_mul, one_mul, Matrix.mul_sub, mul_one, projector_idempotent, sub_self, sub_zero]

theorem native_spectrum_zero_one (s : Bool) (i : Label) :
    spectrum ℂ (nativeHamiltonian s i) = {0, 1} := by
  have hprod : nativeHamiltonian s i * projector s i = 0 := by
    simp [nativeHamiltonian, sub_mul, projector_idempotent]
  have hP : projector s i ≠ 0 := by
    intro h
    have h' := projector_rank_two s i
    rw [h, Matrix.rank_zero] at h'
    omega
  have hN : nativeHamiltonian s i ≠ 0 := by
    intro h
    have he : projector s i = 1 := (sub_eq_zero.mp h).symm
    have h' := projector_rank_two s i
    rw [he, Matrix.rank_one] at h'
    simp at h'
  apply Set.Subset.antisymm ((native_idempotent s i).spectrum_subset ℂ)
  intro z hz
  have hz' : z = 0 ∨ z = 1 := by simpa using hz
  rcases hz' with rfl | rfl
  · simp only [spectrum.mem_iff, map_zero, zero_sub]
    intro hU
    have hu : IsUnit (nativeHamiltonian s i) := by simpa using hU.neg
    exact hP (hu.mul_left_cancel (by simpa using hprod))
  · simp only [spectrum.mem_iff, map_one, nativeHamiltonian, sub_sub_cancel]
    intro hU
    apply hN
    apply hU.mul_left_cancel
    simp [nativeHamiltonian, projector_idempotent, Matrix.mul_sub]

/-- Entrywise complex conjugation, separated from Hermitian transpose. -/
def entryConj {a b : Type*} (A : Matrix a b ℂ) : Matrix a b ℂ :=
  A.map (starRingEnd ℂ)

private theorem entryConj_mul {a b c : Type*} [Fintype b]
    (A : Matrix a b ℂ) (B : Matrix b c ℂ) : entryConj (A * B) = entryConj A * entryConj B :=
  Matrix.map_mul (f := starRingEnd ℂ)

private theorem entryConj_transpose {a b : Type*} (A : Matrix a b ℂ) :
    entryConj Aᴴ = (entryConj A)ᴴ := by
  ext i j
  rfl

private theorem entryConj_psd (A : Matrix Ambient Ambient ℂ) (hA : A.PosSemidef) :
    (entryConj A).PosSemidef := by
  let B := CFC.sqrt A
  have hb : B.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hf : A = Bᴴ * B := by
    rw [hb.eq]
    exact (CFC.sqrt_mul_sqrt_self A hA.nonneg).symm
  rw [hf, entryConj_mul, entryConj_transpose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The real unitary matrix in the common Kramers antiunitary Jv = J₀·conj(v). -/
def jMatrix : Matrix Ambient Ambient ℂ := (1 : Matrix Label Label ℂ) ⊗ₖ iy

theorem jMatrix_unitary : jMatrixᴴ * jMatrix = 1 ∧ jMatrix * jMatrixᴴ = 1 := by
  unfold jMatrix
  constructor
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, iy_unitary.1]
    simp
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, iy_unitary.2]
    simp

theorem jMatrix_real : entryConj jMatrix = jMatrix := by
  ext a b
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  fin_cases p <;> fin_cases q <;>
    simp [jMatrix, entryConj, iy, Matrix.one_apply, apply_ite]

theorem jMatrix_square : jMatrix * entryConj jMatrix = -1 := by
  rw [jMatrix_real, jMatrix, ← Matrix.mul_kronecker_mul, one_mul]
  have h : iy * iy = -1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [iy, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]
  ext a b
  by_cases hh : a = b
  · subst b
    simp
  · rcases eq_or_ne a.1 b.1 with h₁ | h₁
    · have h₂ : a.2 ≠ b.2 := fun t => hh (Prod.ext h₁ t)
      simp [Matrix.one_apply, h₁, h₂, hh]
    · simp [Matrix.one_apply, h₁, hh]

/-- Conjugating an operator by the actual common Kramers antiunitary. -/
def kConj (A : Matrix Ambient Ambient ℂ) : Matrix Ambient Ambient ℂ :=
  jMatrix * entryConj A * jMatrixᴴ

private theorem kConj_mul (A B : Matrix Ambient Ambient ℂ) :
    kConj (A * B) = kConj A * kConj B := by
  unfold kConj
  rw [entryConj_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc jMatrixᴴ jMatrix, jMatrix_unitary.1, one_mul]

private theorem kConj_sub (A B : Matrix Ambient Ambient ℂ) :
    kConj (A - B) = kConj A - kConj B := by
  have h : entryConj (A - B) = entryConj A - entryConj B := by
    ext i j
    change star (A i j - B i j) = star (A i j) - star (B i j)
    exact map_sub (starRingEnd ℂ) _ _
  simp [kConj, h, Matrix.mul_sub, Matrix.sub_mul]

private theorem kConj_one : kConj 1 = 1 := by
  have h : entryConj (1 : Matrix Ambient Ambient ℂ) = 1 := by
    ext i j
    simp [entryConj, Matrix.one_apply, apply_ite]
  simp [kConj, h, jMatrix_unitary.2]

private theorem kConj_psd (A : Matrix Ambient Ambient ℂ) (hA : A.PosSemidef) :
    (kConj A).PosSemidef :=
  (entryConj_psd A hA).mul_mul_conjTranspose_same jMatrix

private theorem lift_mul_blocks (X Y : Block) (A : Matrix Ambient Ambient ℂ)
    (i j : Label) (a b : Spin) :
    ((((1 : Matrix Label Label ℂ) ⊗ₖ X) * A) *
      ((1 : Matrix Label Label ℂ) ⊗ₖ Y)) (i,a) (j,b) =
    ((X * Matrix.of (fun p q => A (i,p) (j,q))) * Y) a b := by
  have h (p : Spin) (k : Label) :
      (((1 : Matrix Label Label ℂ) ⊗ₖ X) * A) (i,a) (k,p) = ∑ q, X a q * A (i,q) (k,p) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [h, Matrix.mul_apply]
  rfl

private theorem spin_kconj (B : Block) (h : B = ix ∨ B = iy ∨ B = iz ∨ B = 1) :
    iy * entryConj B * iyᴴ = B := by
  rcases h with rfl | rfl | rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [iy, ix, iz, entryConj, Matrix.conjTranspose_apply, Complex.star_def,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] <;>
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Complex.star_def]

private theorem spin_kconj_neg (B : Block) (h : iy * entryConj B * iyᴴ = B) :
    iy * entryConj (-B) * iyᴴ = -B := by
  have ht : entryConj (-B) = -entryConj B := by
    ext i j
    change star (- B i j) = -star (B i j)
    exact map_neg (starRingEnd ℂ) _
  simp [ht, h]

private theorem gain_kconj (s : Bool) (i j : Label) :
    iy * entryConj (gain s i j) * iyᴴ = gain s i j := by
  have hx := spin_kconj ix (Or.inl rfl)
  have hy := spin_kconj iy (Or.inr (Or.inl rfl))
  have hz := spin_kconj iz (Or.inr (Or.inr (Or.inl rfl)))
  have h0 := spin_kconj 1 (Or.inr (Or.inr (Or.inr rfl)))
  simp only [gain]
  split
  · exact hx
  · split
    · exact spin_kconj_neg ix hx
    · split
      · exact hy
      · split
        · exact spin_kconj_neg iy hy
        · split
          · cases s
            · exact spin_kconj_neg iz hz
            · exact hz
          · split
            · cases s
              · exact hz
              · exact spin_kconj_neg iz hz
            · exact h0

private theorem gblock_kconj (s : Bool) (i j : Label) :
    iy * entryConj (gblock s i j) * iyᴴ = gblock s i j := by
  by_cases hij : i = j
  · simp only [gblock, ite_eq_left hij]
    exact spin_kconj 1 (Or.inr (Or.inr (Or.inr rfl)))
  · simp only [gblock, ite_eq_right hij]
    have hC : entryConj ((1 / 8 : ℂ) • gain s i j) = (1 / 8 : ℂ) • entryConj (gain s i j) := by
      ext a b
      change star ((1/8:ℂ) * gain s i j a b) = (1/8:ℂ) * star (gain s i j a b)
      simp
    rw [hC, Matrix.mul_smul, Matrix.smul_mul, gain_kconj]

theorem gram_kramers (s : Bool) : kConj (gram s) = gram s := by
  ext a b
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  simp only [kConj, jMatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    lift_mul_blocks]
  exact congrFun (congrFun (gblock_kconj s i j) p) q

theorem gramRoot_kramers (s : Bool) : kConj (gramRoot s) = gramRoot s := by
  have hq : (kConj (gramRoot s)).PosSemidef :=
    kConj_psd _ (CFC.sqrt_nonneg (gram s)).posSemidef
  suffices h : kConj (gramRoot s) * kConj (gramRoot s) = gram s from
    (CFC.sqrt_unique h hq.nonneg).symm
  rw [← kConj_mul, show gramRoot s * gramRoot s = gram s from
    CFC.sqrt_mul_sqrt_self (gram s) (gram_psd s).nonneg, gram_kramers]

/-- The actual coordinate selector of the two columns of a given native frame. -/
def labelSelector (i : Label) : Matrix Ambient Ambient ℂ :=
  Matrix.diagonal (fun a => if a.1 = i then 1 else 0)

private theorem selector_kramers (i : Label) : kConj (labelSelector i) = labelSelector i := by
  ext a b
  obtain ⟨j,p⟩ := a
  obtain ⟨k,q⟩ := b
  simp only [kConj, jMatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    lift_mul_blocks]
  have hb : Matrix.of (fun a b : Spin => entryConj (labelSelector i) (j,a) (k,b)) =
      if j = k ∧ j = i then 1 else 0 := by
    ext a b
    change star (Matrix.diagonal (fun x : Ambient => if x.1 = i then (1 : ℂ) else 0)
      (j,a) (k,b)) = (if j = k ∧ j = i then (1 : Block) else 0) a b
    rw [Matrix.diagonal_apply]
    by_cases h : j = k
    · subst k
      by_cases ht : j = i
      · rw [ite_eq_left (And.intro rfl ht)]
        by_cases ha : a = b
        · subst b
          simp [ht]
        · have hp : (j,a) ≠ (j,b) := fun hh => ha (congrArg Prod.snd hh)
          rw [ite_eq_right hp]
          simp [ha]
      · simp [ht]
    · have hp : (j,a) ≠ (k,b) := fun hh => h (congrArg Prod.fst hh)
      simp [hp, h]
  rw [hb]
  by_cases h : j = k ∧ j = i
  · rcases h with ⟨rfl, rfl⟩
    simp [labelSelector, Matrix.diagonal_apply, Matrix.one_apply, iy_unitary.2]
  · rw [ite_eq_right h]
    simp only [mul_zero, zero_mul, Matrix.zero_apply]
    by_cases hjk : j = k
    · have hne : j ≠ i := fun hh => h ⟨hjk, hh⟩
      simp [labelSelector, Matrix.diagonal_apply, hne]
    · simp [labelSelector, hjk]

private theorem projector_through_selector (s : Bool) (i : Label) :
    projector s i = gramRoot s * labelSelector i * gramRoot s := by
  have hH : (gramRoot s)ᴴ = gramRoot s := ((CFC.sqrt_nonneg (gram s)).posSemidef.isHermitian).eq
  ext a b
  unfold projector
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  have hq (p : Spin) : star (gramRoot s b (i,p)) = gramRoot s (i,p) b :=
    congrFun (congrFun hH (i,p)) b
  simp only [frame, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, hq]
  simp [labelSelector, Matrix.mul_diagonal, mul_ite, ite_mul]

/-- Both exact physical menus obey the same Kramers antiunitary; its square is −I
    by `jMatrix_square`. -/
theorem native_kramers (s : Bool) (i : Label) :
    kConj (nativeHamiltonian s i) = nativeHamiltonian s i := by
  rw [nativeHamiltonian, kConj_sub, kConj_one, projector_through_selector, kConj_mul, kConj_mul,
    gramRoot_kramers, selector_kramers]


open scoped Matrix.Norms.L2Operator in
theorem native_unit_operator_norm (s : Bool) (i : Label) : ‖nativeHamiltonian s i‖ = 1 := by
  let H := nativeHamiltonian s i
  have hn : H ≠ 0 := by
    intro h
    have he : projector s i = 1 := (sub_eq_zero.mp h).symm
    have hr := projector_rank_two s i
    rw [he, Matrix.rank_one] at hr
    simp at hr
  have h := Matrix.l2_opNorm_conjTranspose_mul_self H
  have hH : Hᴴ = H := (native_hermitian s i).eq
  have hI : H * H = H := native_idempotent s i
  rw [hH, hI] at h
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hn)
  rw [← h, mul_one]

theorem exact_ground_space (s : Bool) (i : Label) (v : Ambient → ℂ) :
    nativeHamiltonian s i *ᵥ v = 0 ↔ projector s i *ᵥ v = v := by
  simp [nativeHamiltonian, Matrix.sub_mulVec, sub_eq_zero, eq_comm]

theorem projector_kramers (s : Bool) (i : Label) : kConj (projector s i) = projector s i := by
  rw [projector_through_selector, kConj_mul, kConj_mul, gramRoot_kramers, selector_kramers]

theorem actual_six_menu_not_antiunitary_equivalent :
    ¬ ∃ U : Matrix Ambient Ambient ℂ, Uᴴ * U = 1 ∧
      ∀ i : Label, U * entryConj (projector true i) * Uᴴ = projector false i := by
  rintro ⟨U, hU, hp⟩
  apply actual_six_menu_not_unitary_equivalent
  refine ⟨U * jMatrixᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, one_mul, jMatrix_unitary.2]
  · intro i
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = U * (jMatrixᴴ * projector true i * jMatrix) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        have h := projector_kramers true i
        change jMatrix * entryConj (projector true i) * jMatrixᴴ = projector true i at h
        have hf : jMatrixᴴ * projector true i * jMatrix = entryConj (projector true i) := by
          calc
            _ = jMatrixᴴ * (jMatrix * entryConj (projector true i) * jMatrixᴴ) * jMatrix :=
              congrArg (fun M : Matrix Ambient Ambient ℂ => jMatrixᴴ * M * jMatrix) h.symm
            _ = (jMatrixᴴ * jMatrix) * entryConj (projector true i) * (jMatrixᴴ * jMatrix) := by
              simp only [Matrix.mul_assoc]
            _ = _ := by rw [jMatrix_unitary.1]; simp
        rw [hf, hp]

end PhysicalPromises


section Irreducibility

theorem gram_isUnit (s : Bool) : IsUnit (gram s) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, (gram_hermitian s).det_eq_prod_eigenvalues]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  change Complex.ofReal ((gram_hermitian s).eigenvalues j) ≠ 0
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt ((show (0 : ℝ) < 3 / 8 by norm_num).trans_le
    (gram_eigenvalue_lower s j)))

theorem root_spans_native_ambient (s : Bool) : IsUnit (gramRoot s) := by
  have h : IsUnit (gramRoot s * gramRoot s) := by
    rw [show gramRoot s * gramRoot s = gram s from
      CFC.sqrt_mul_sqrt_self _ (gram_psd s).nonneg]
    exact gram_isUnit s
  exact isUnit_of_mul_isUnit_left h

private theorem scalar_of_commutes_pauli (M : Block)
    (hx : M * ix = ix * M) (hy : M * iy = iy * M) :
    ∃ c : ℂ, M = c • (1 : Block) := by
  have h1 := congrFun (congrFun hx 0) 1
  have h2 := congrFun (congrFun hx 0) 0
  have h3 := congrFun (congrFun hy 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, ix, iy] at h1 h2 h3
  change M 0 0 * Complex.I + M 0 1 * 0 = 0 * M 0 1 + Complex.I * M 1 1 at h1
  change M 0 0 * 0 + M 0 1 * Complex.I = 0 * M 0 0 + Complex.I * M 1 0 at h2
  change M 0 0 * 0 + M 0 1 * (-1) = 0 * M 0 0 + 1 * M 1 0 at h3
  have hd : M 0 0 = M 1 1 := mul_right_cancel₀ Complex.I_ne_zero (by simpa [mul_comm] using h1)
  have ho : M 0 1 = M 1 0 := mul_right_cancel₀ Complex.I_ne_zero (by simpa [mul_comm] using h2)
  have hz1 : M 0 1 = 0 := by linear_combination (-1/2 : ℂ) * h3 + (1/2 : ℂ) * ho
  have hz2 : M 1 0 = 0 := ho.symm.trans hz1
  refine ⟨M 0 0, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [← hd, hz1, hz2]

private theorem cancel_block_radius {X Y : Block}
    (h : (1 / 8 : ℂ) • X = (1 / 8 : ℂ) • Y) : X = Y := by
  ext a b
  exact mul_left_cancel₀ (by norm_num : (1 / 8 : ℂ) ≠ 0) (congrFun (congrFun h a) b)

/-- No invisible commutant survives in either exact C^12 matching menu (D.1). -/
theorem actual_projector_commutant_scalar (s : Bool)
    (T : Matrix Ambient Ambient ℂ) (hT : ∀ i, T * projector s i = projector s i * T) :
    ∃ c : ℂ, T = c • (1 : Matrix Ambient Ambient ℂ) := by
  let R (i : Label) := (frame s i)ᴴ * T * frame s i
  have hright (i : Label) : T * frame s i = frame s i * R i := by
    have hp : projector s i * frame s i = frame s i := by
      rw [projector, Matrix.mul_assoc, frame_iso]
      simp
    calc
      _ = (T * projector s i) * frame s i := by rw [Matrix.mul_assoc, hp]
      _ = _ := by
        rw [hT]
        simp only [projector, R, Matrix.mul_assoc]
  have hleft (i : Label) : (frame s i)ᴴ * T = R i * (frame s i)ᴴ := by
    have hp : (frame s i)ᴴ * projector s i = (frame s i)ᴴ := by
      rw [projector, ← Matrix.mul_assoc, frame_iso]
      simp
    calc
      _ = (frame s i)ᴴ * (projector s i * T) := by rw [← Matrix.mul_assoc, hp]
      _ = _ := by
        rw [← hT]
        simp only [projector, R, Matrix.mul_assoc]
  have hc (i j : Label) : R i * gblock s i j = gblock s i j * R j := by
    calc
      R i * gblock s i j = R i * ((frame s i)ᴴ * frame s j) :=
        congrArg (fun M : Block => R i * M) (frame_cross s i j).symm
      _ = (R i * (frame s i)ᴴ) * frame s j := (Matrix.mul_assoc _ _ _).symm
      _ = ((frame s i)ᴴ * T) * frame s j :=
        congrArg (fun M : Matrix Spin Ambient ℂ => M * frame s j) (hleft i).symm
      _ = (frame s i)ᴴ * (T * frame s j) := Matrix.mul_assoc _ _ _
      _ = (frame s i)ᴴ * (frame s j * R j) :=
        congrArg (fun M : Matrix Ambient Spin ℂ => (frame s i)ᴴ * M) (hright j)
      _ = ((frame s i)ᴴ * frame s j) * R j := (Matrix.mul_assoc _ _ _).symm
      _ = gblock s i j * R j := congrArg (fun M : Block => M * R j) (frame_cross s i j)
  have hid (i j : Label) (h : gblock s i j = (1 / 8 : ℂ) • (1 : Block)) : R i = R j := by
    have z := hc i j
    rw [h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at z
    exact cancel_block_radius z
  have hall (i : Label) : R i = R 0 := by
    fin_cases i
    · rfl
    · exact (hid 1 2 (by simp [gblock, gain])).trans (hid 2 0 (by simp [gblock, gain]))
    · exact hid 2 0 (by simp [gblock, gain])
    · exact hid 3 0 (by simp [gblock, gain])
    · exact hid 4 0 (by simp [gblock, gain])
    · exact hid 5 0 (by simp [gblock, gain])
  have hX : R 0 * ix = ix * R 0 := by
    have h := hc 0 1
    have hg : gblock s 0 1 = (1 / 8 : ℂ) • ix := by simp [gblock, gain]
    rw [hg, hall 1, Matrix.mul_smul, Matrix.smul_mul] at h
    exact cancel_block_radius h
  have hY : R 0 * iy = iy * R 0 := by
    have h := hc 2 3
    have hg : gblock s 2 3 = (1 / 8 : ℂ) • iy := by simp [gblock, gain]
    rw [hg, hall 2, hall 3, Matrix.mul_smul, Matrix.smul_mul] at h
    exact cancel_block_radius h
  obtain ⟨c, hC⟩ := scalar_of_commutes_pauli (R 0) hX hY
  have hJ : T * gramRoot s = (c • (1 : Matrix Ambient Ambient ℂ)) * gramRoot s := by
    ext a b
    have hq : T * frame s b.1 = c • frame s b.1 := by
      rw [hright b.1, hall, hC, Matrix.mul_smul]
      simp
    have hz : (c • (1 : Matrix Ambient Ambient ℂ)) * gramRoot s = c • gramRoot s := by
      rw [Matrix.smul_mul]
      simp
    rw [hz]
    exact congrFun (congrFun hq a) b.2
  exact ⟨c, (root_spans_native_ambient s).mul_right_cancel hJ⟩

theorem actual_native_commutant_scalar (s : Bool)
    (T : Matrix Ambient Ambient ℂ)
    (hT : ∀ i, T * nativeHamiltonian s i = nativeHamiltonian s i * T) :
    ∃ c : ℂ, T = c • (1 : Matrix Ambient Ambient ℂ) := by
  apply actual_projector_commutant_scalar s T
  intro i
  simpa [nativeHamiltonian, Matrix.mul_sub, Matrix.sub_mul] using hT i

end Irreducibility


section QuantitativeSeparation

open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private theorem isometric_frame_opNorm (Q : Matrix d Spin ℂ) (hq : Qᴴ * Q = 1) : ‖Q‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Q
  rw [hq, norm_one] at h
  nlinarith [norm_nonneg Q]

private theorem trace_two_opNorm (B : Block) : ‖Matrix.trace B‖ ≤ 2 * ‖B‖ := by
  have hh (j : Spin) : ‖B j j‖ ≤ ‖B‖ := by
    let v : EuclideanSpace ℂ Spin := PiLp.single 2 j 1
    have hv : ‖v‖ = 1 := by simp [v]
    have h := PiLp.norm_apply_le ((EuclideanSpace.equiv Spin ℂ).symm (B *ᵥ v)) j
    have hv' : v.ofLp = Pi.single j (1 : ℂ) := by
      ext a
      simp [v, PiLp.single_apply, Pi.single_apply, apply_ite]
    have hc := B.l2_opNorm_mulVec v
    rw [hv, mul_one] at hc
    refine (show ‖B j j‖ ≤ ‖(EuclideanSpace.equiv Spin ℂ).symm (B *ᵥ v)‖ from ?_).trans hc
    have hcoord : ((EuclideanSpace.equiv Spin ℂ).symm (B *ᵥ v.ofLp)) j = B j j := by
      change (B *ᵥ v.ofLp) j = B j j
      rw [hv', Matrix.mulVec_single_one]
      rfl
    rw [hcoord] at h
    exact h
  unfold Matrix.trace
  rw [Fin.sum_univ_two]
  apply (norm_add_le _ _).trans
  change ‖B 0 0‖ + ‖B 1 1‖ ≤ 2 * ‖B‖
  linarith [hh 0, hh 1]

private theorem trace_one_rank_two_factor (Q : Matrix d Spin ℂ) (hq : Qᴴ * Q = 1)
    (A : Matrix d d ℂ) :
    ‖Matrix.trace (A * (Q * Qᴴ))‖ ≤ 2 * ‖A‖ := by
  have h : Matrix.trace (A * (Q * Qᴴ)) = Matrix.trace (Qᴴ * A * Q) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hn := isometric_frame_opNorm Q hq
  rw [h]
  apply (trace_two_opNorm _).trans
  have hb := (Matrix.l2_opNorm_mul (Qᴴ * A) Q).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Qᴴ A) (norm_nonneg _))
  rw [Matrix.l2_opNorm_conjTranspose, hn, one_mul, mul_one] at hb
  linarith

/-- Orthogonal projector represented by an isometric two-column frame. -/
def frameProjector (Q : Matrix d Spin ℂ) : Matrix d d ℂ := Q * Qᴴ

private theorem frame_projection_opNorm_le (Q : Matrix d Spin ℂ) (hq : Qᴴ * Q = 1) :
    ‖frameProjector Q‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_mul Q Qᴴ
  rwa [Matrix.l2_opNorm_conjTranspose, isometric_frame_opNorm Q hq, one_mul] at h

/-- Ordered product of six matrices indexed by the manuscript's labels. -/
def sixProduct (A : Label → Matrix d d ℂ) : Matrix d d ℂ :=
  A 0 * A 1 * A 2 * A 3 * A 4 * A 5

/-- Dimension-independent trace telescoping: every summand includes a rank-two factor. -/
theorem six_projectors_trace_lipschitz (F G : Label → Matrix d Spin ℂ)
    (hf : ∀ i, (F i)ᴴ * F i = 1) (hg : ∀ i, (G i)ᴴ * G i = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ i, ‖frameProjector (F i) - frameProjector (G i)‖ ≤ δ) :
    ‖Matrix.trace (sixProduct (frameProjector ∘ F)) -
      Matrix.trace (sixProduct (frameProjector ∘ G))‖ ≤ 12 * δ := by
  let P := frameProjector ∘ F
  let Q := frameProjector ∘ G
  have hP (i) : ‖P i‖ ≤ 1 := frame_projection_opNorm_le _ (hf i)
  have hQ (i) : ‖Q i‖ ≤ 1 := frame_projection_opNorm_le _ (hg i)
  have hright {A B : Matrix d d ℂ} (a : ‖A‖ ≤ δ) (b : ‖B‖ ≤ 1) : ‖A * B‖ ≤ δ :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul a b (norm_nonneg _) hδ)
  have hleft {A B : Matrix d d ℂ} (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ δ) : ‖A * B‖ ≤ δ :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul a b (norm_nonneg _) (by norm_num))
  have hone {A B : Matrix d d ℂ} (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul a b (norm_nonneg _) (by norm_num))
  let a0 := (P 0 - Q 0) * P 1 * P 2 * P 3 * P 4
  let a1 := Q 0 * (P 1 - Q 1) * P 2 * P 3 * P 4
  let a2 := Q 0 * Q 1 * (P 2 - Q 2) * P 3 * P 4
  let a3 := Q 0 * Q 1 * Q 2 * (P 3 - Q 3) * P 4
  let a4 := Q 0 * Q 1 * Q 2 * Q 3 * (P 4 - Q 4)
  let a5 := Q 1 * Q 2 * Q 3 * Q 4 * (P 5 - Q 5)
  have b0 : ‖a0‖ ≤ δ := hright (hright (hright (hright (hclose 0) (hP 1)) (hP 2)) (hP 3)) (hP 4)
  have b1 : ‖a1‖ ≤ δ := hright (hright (hright (hleft (hQ 0) (hclose 1)) (hP 2)) (hP 3)) (hP 4)
  have b2 : ‖a2‖ ≤ δ := hright (hright (hleft (hone (hQ 0) (hQ 1)) (hclose 2)) (hP 3)) (hP 4)
  have b3 : ‖a3‖ ≤ δ :=
    hright (hleft (hone (hone (hQ 0) (hQ 1)) (hQ 2)) (hclose 3)) (hP 4)
  have b4 : ‖a4‖ ≤ δ := hleft (hone (hone (hone (hQ 0) (hQ 1)) (hQ 2)) (hQ 3)) (hclose 4)
  have b5 : ‖a5‖ ≤ δ := hleft (hone (hone (hone (hQ 1) (hQ 2)) (hQ 3)) (hQ 4)) (hclose 5)
  have ht : sixProduct P - sixProduct Q =
      a0 * P 5 + a1 * P 5 + a2 * P 5 + a3 * P 5 + a4 * P 5 + Q 0 * a5 := by
    dsimp only [sixProduct, a0, a1, a2, a3, a4, a5]
    noncomm_ring
  have hb (A : Matrix d d ℂ) (h : ‖A‖ ≤ δ) : ‖Matrix.trace (A * P 5)‖ ≤ 2 * δ :=
    (trace_one_rank_two_factor _ (hf 5) A).trans (by linarith)
  have hb5 : ‖Matrix.trace (Q 0 * a5)‖ ≤ 2 * δ := by
    rw [Matrix.trace_mul_comm]
    exact (trace_one_rank_two_factor _ (hg 0) a5).trans (by linarith)
  change ‖Matrix.trace (sixProduct P) - Matrix.trace (sixProduct Q)‖ ≤ _
  rw [← Matrix.trace_sub, ht]
  simp only [Matrix.trace_add]
  calc
    _ ≤ ‖Matrix.trace (a0 * P 5) + Matrix.trace (a1 * P 5) + Matrix.trace (a2 * P 5) +
        Matrix.trace (a3 * P 5) + Matrix.trace (a4 * P 5)‖ + ‖Matrix.trace (Q 0 * a5)‖ :=
      norm_add_le _ _
    _ ≤ _ := by
      have h01 := norm_add_le (Matrix.trace (a0 * P 5)) (Matrix.trace (a1 * P 5))
      have h012 := norm_add_le (Matrix.trace (a0 * P 5) + Matrix.trace (a1 * P 5))
        (Matrix.trace (a2 * P 5))
      have h0123 := norm_add_le ((Matrix.trace (a0 * P 5) + Matrix.trace (a1 * P 5)) +
        Matrix.trace (a2 * P 5)) (Matrix.trace (a3 * P 5))
      have h01234 := norm_add_le ((Matrix.trace (a0 * P 5) + Matrix.trace (a1 * P 5)) +
        Matrix.trace (a2 * P 5) + Matrix.trace (a3 * P 5)) (Matrix.trace (a4 * P 5))
      linarith [hb _ b0, hb _ b1, hb _ b2, hb _ b3, hb _ b4]

omit [DecidableEq d] in
private theorem embedded_frame_cross (s : Bool) (ι : Matrix d Ambient ℂ) (hι : ιᴴ * ι = 1)
    (i j : Label) :
    (ι * frame s i)ᴴ * (ι * frame s j) = gblock s i j := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (frame s i)ᴴ * (ιᴴ * ι) * frame s j := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hι]; simp [frame_cross]

omit [DecidableEq d] in
private theorem trace_six_general (F : Label → Matrix d Spin ℂ) :
    Matrix.trace (sixProduct (fun i => frameProjector (F i))) =
      Matrix.trace (((F 0)ᴴ * F 1) * ((F 1)ᴴ * F 2) * ((F 2)ᴴ * F 3) *
        ((F 3)ᴴ * F 4) * ((F 4)ᴴ * F 5) * ((F 5)ᴴ * F 0)) := by
  unfold sixProduct frameProjector
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq d] in
private theorem trace_embedded_six (s : Bool) (ι : Matrix d Ambient ℂ) (hι : ιᴴ * ι = 1) :
    Matrix.trace (sixProduct (fun i => frameProjector (ι * frame s i))) =
      Matrix.trace (cycleProduct s) := by
  rw [trace_six_general]
  simp only [embedded_frame_cross s ι hι, cycleProduct]

/-- The exact orbit separation in (19), in any common finite-dimensional padding. -/
theorem matching_menus_separation (ιplus ιminus : Matrix d Ambient ℂ)
    (hplus : ιplusᴴ * ιplus = 1) (hminus : ιminusᴴ * ιminus = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ i : Label, ‖frameProjector (ιplus * frame true i) -
      frameProjector (ιminus * frame false i)‖ ≤ δ) :
    (1 / 786432 : ℝ) ≤ δ := by
  have hF (i) := embedded_frame_cross true ιplus hplus i i
  have hG (i) := embedded_frame_cross false ιminus hminus i i
  simp only [gblock] at hF hG
  have hb := six_projectors_trace_lipschitz
    (fun i => ιplus * frame true i) (fun i => ιminus * frame false i) hF hG δ hδ hclose
  change ‖Matrix.trace (sixProduct (fun i => frameProjector (ιplus * frame true i))) -
    Matrix.trace (sixProduct (fun i => frameProjector (ιminus * frame false i)))‖ ≤ 12 * δ at hb
  rw [trace_embedded_six true ιplus hplus, trace_embedded_six false ιminus hminus,
    six_label_cyclic_gram_trace_difference] at hb
  have hn : ‖4 * (1 / 8 : ℂ)^6‖ = (1 / 65536 : ℝ) := by
    norm_num [norm_mul, norm_pow]
  rw [hn] at hb
  linarith

/-- No common output can be that close to both menus after common-space alignment;
    together with adaptive transcript equality, the worst-case floor is 1/1572864. -/
theorem matching_menus_common_output_floor (ιplus ιminus : Matrix d Ambient ℂ)
    (hplus : ιplusᴴ * ιplus = 1) (hminus : ιminusᴴ * ιminus = 1)
    (E : Label → Matrix d d ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hp : ∀ i, ‖frameProjector (ιplus * frame true i) - E i‖ ≤ ε)
    (hm : ∀ i, ‖frameProjector (ιminus * frame false i) - E i‖ ≤ ε) :
    (1 / 1572864 : ℝ) ≤ ε := by
  have h := matching_menus_separation ιplus ιminus hplus hminus (2*ε) (by linarith) (fun i => by
    have he := norm_sub_le (frameProjector (ιplus * frame true i) - E i)
      (frameProjector (ιminus * frame false i) - E i)
    rw [sub_sub_sub_cancel_right] at he
    linarith [hp i, hm i])
  linarith


omit [DecidableEq d] in
/-- The six-cycle trace is independent of separately padding a family into a larger space. -/
theorem trace_six_under_isometry {e : Type*} [Fintype e] [DecidableEq e]
    (I : Matrix d e ℂ) (hI : Iᴴ * I = 1)
    (F : Label → Matrix e Spin ℂ) :
    Matrix.trace (sixProduct (fun i => frameProjector (I * F i))) =
      Matrix.trace (sixProduct (fun i => frameProjector (F i))) := by
  have hcross (i j : Label) : (I * F i)ᴴ * (I * F j) = (F i)ᴴ * F j := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (F i)ᴴ * (Iᴴ * I) * F j := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hI]; simp
  simp only [trace_six_general, hcross]

omit [DecidableEq d] in
private theorem embedded_isometric_frame {e : Type*} [Fintype e] [DecidableEq e]
    (J : Matrix d e ℂ) (h : Jᴴ * J = 1) (R : Matrix e Spin ℂ) (hr : Rᴴ * R = 1) :
    (J * R)ᴴ * (J * R) = 1 := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Rᴴ * (Jᴴ * J) * R := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp [hr]

/-- The worst-case floor also allows unrelated comparison ambient spaces for the
    two menus and independent alignments of the same valid output into them. -/
theorem independent_comparison_output_floor {e dp dm : Type*}
    [Fintype e] [DecidableEq e] [Fintype dp] [DecidableEq dp] [Fintype dm] [DecidableEq dm]
    (E : Label → Matrix e Spin ℂ) (hE : ∀ i, (E i)ᴴ * E i = 1)
    (P₁ : Matrix dp Ambient ℂ) (P₂ : Matrix dm Ambient ℂ)
    (J₁ : Matrix dp e ℂ) (J₂ : Matrix dm e ℂ)
    (hP₁ : P₁ᴴ * P₁ = 1) (hP₂ : P₂ᴴ * P₂ = 1)
    (hJ₁ : J₁ᴴ * J₁ = 1) (hJ₂ : J₂ᴴ * J₂ = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hp : ∀ i, ‖frameProjector (P₁ * frame true i) - frameProjector (J₁ * E i)‖ ≤ ε)
    (hm : ∀ i, ‖frameProjector (P₂ * frame false i) - frameProjector (J₂ * E i)‖ ≤ ε) :
    (1 / 1572864 : ℝ) ≤ ε := by
  have h₁ (i : Label) := embedded_isometric_frame P₁ hP₁ (frame true i) (frame_iso true i)
  have h₂ (i : Label) := embedded_isometric_frame P₂ hP₂ (frame false i) (frame_iso false i)
  have hp' := six_projectors_trace_lipschitz (fun i => P₁ * frame true i) (fun i => J₁ * E i)
    h₁ (fun i => embedded_isometric_frame J₁ hJ₁ (E i) (hE i)) ε hε hp
  have hm' := six_projectors_trace_lipschitz (fun i => P₂ * frame false i) (fun i => J₂ * E i)
    h₂ (fun i => embedded_isometric_frame J₂ hJ₂ (E i) (hE i)) ε hε hm
  change ‖Matrix.trace (sixProduct (fun i => frameProjector (P₁ * frame true i))) -
    Matrix.trace (sixProduct (fun i => frameProjector (J₁ * E i)))‖ ≤ _ at hp'
  change ‖Matrix.trace (sixProduct (fun i => frameProjector (P₂ * frame false i))) -
    Matrix.trace (sixProduct (fun i => frameProjector (J₂ * E i)))‖ ≤ _ at hm'
  rw [trace_embedded_six true P₁ hP₁, trace_six_under_isometry J₁ hJ₁ E] at hp'
  rw [trace_embedded_six false P₂ hP₂, trace_six_under_isometry J₂ hJ₂ E] at hm'
  let t := Matrix.trace (sixProduct (fun i => frameProjector (E i)))
  have ht := norm_sub_le (Matrix.trace (cycleProduct true)-t) (Matrix.trace (cycleProduct false)-t)
  rw [sub_sub_sub_cancel_right, six_label_cyclic_gram_trace_difference] at ht
  have hn : ‖4 * (1 / 8 : ℂ)^6‖ = (1 / 65536 : ℝ) := by norm_num [norm_mul, norm_pow]
  rw [hn] at ht
  change ‖Matrix.trace (cycleProduct true) - t‖ ≤ _ at hp'
  change ‖Matrix.trace (cycleProduct false) - t‖ ≤ _ at hm'
  linarith


theorem no_adaptive_width_five_uniform_accuracy {e dp dm : Type*}
    [Fintype e] [DecidableEq e] [Fintype dp] [DecidableEq dp] [Fintype dm] [DecidableEq dm]
    (next : List (Polynomial ℂ) → Query5) (count : ℕ)
    (estimate : List (Polynomial ℂ) → Label → Matrix e Spin ℂ)
    (hE : ∀ t i, (estimate t i)ᴴ * estimate t i = 1)
    (P₁ : Matrix dp Ambient ℂ) (P₂ : Matrix dm Ambient ℂ)
    (J₁ : Matrix dp e ℂ) (J₂ : Matrix dm e ℂ)
    (hP₁ : P₁ᴴ * P₁ = 1) (hP₂ : P₂ᴴ * P₂ = 1)
    (hJ₁ : J₁ᴴ * J₁ = 1) (hJ₂ : J₂ᴴ * J₂ = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hp : ∀ i, ‖frameProjector (P₁ * frame true i) -
      frameProjector (J₁ * estimate (adaptiveTranscript next true count) i)‖ ≤ ε)
    (hm : ∀ i, ‖frameProjector (P₂ * frame false i) -
      frameProjector (J₂ * estimate (adaptiveTranscript next false count) i)‖ ≤ ε) :
    (1 / 1572864 : ℝ) ≤ ε := by
  simp only [← adaptive_transcript_unchanged next count] at hm
  exact independent_comparison_output_floor
    (estimate (adaptiveTranscript next true count)) (hE _) P₁ P₂ J₁ J₂
    hP₁ hP₂ hJ₁ hJ₂ ε hε hp hm

end QuantitativeSeparation


section PrintedControllerModel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Printed static access model for the chosen flat natives. The scalar controller
    matrix C includes the programmed coupling multiplied by its actual strength and
    any allowed diagonal offsets. The summands act on the whole C^12 at each slot. -/
def actualMeasurement (s : Bool) (ℓ : κ → Label) (C : Matrix κ κ ℂ) :
    Matrix (Ambient × κ) (Ambient × κ) ℂ :=
  Matrix.blockDiagonal (fun a => nativeHamiltonian s (ℓ a)) +
    (1 : Matrix Ambient Ambient ℂ) ⊗ₖ C

omit [Fintype κ] in
theorem actualMeasurement_is_routed (s : Bool) (ℓ : κ → Label) (C : Matrix κ κ ℂ) :
    actualMeasurement s ℓ C = routed s ℓ (1 + C) := by
  have h : Matrix.blockDiagonal (fun a => nativeHamiltonian s (ℓ a)) =
      1 - Matrix.blockDiagonal (fun a => projector s (ℓ a)) := by
    unfold nativeHamiltonian
    change Matrix.blockDiagonal ((1 : κ → Matrix Ambient Ambient ℂ) - _) = _
    rw [Matrix.blockDiagonal_sub, Matrix.blockDiagonal_one]
  rw [actualMeasurement, h, routed, Matrix.kronecker_add, Matrix.one_kronecker_one]
  abel

omit [Fintype κ] in
/-- Hermitian scalar control gives an actual Hermitian physical measurement matrix. -/
theorem actualMeasurement_hermitian (s : Bool) (ℓ : κ → Label) (C : Matrix κ κ ℂ)
    (hC : C.IsHermitian) : (actualMeasurement s ℓ C).IsHermitian := by
  change (actualMeasurement s ℓ C)ᴴ = actualMeasurement s ℓ C
  rw [actualMeasurement, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hC.eq, Matrix.blockDiagonal_conjTranspose]
  congr 1
  congr 1
  funext a
  exact (native_hermitian s (ℓ a)).eq

theorem actual_width_five_static_spectra {n : ℕ} (hn : n ≤ 5)
    (ℓ : Fin n → Label) (K : Matrix (Fin n) (Fin n) ℂ) (h : ℝ) (offset : Fin n → ℝ) :
    (actualMeasurement true ℓ ((h : ℂ) • K + Matrix.diagonal (fun i => (offset i : ℂ)))).charpoly =
    (actualMeasurement false ℓ
      ((h : ℂ) • K + Matrix.diagonal (fun i => (offset i : ℂ)))).charpoly := by
  simp only [actualMeasurement_is_routed]
  exact at_most_five_controller_states_cospectral hn ℓ _

end PrintedControllerModel

end C110.MatchingFixture
