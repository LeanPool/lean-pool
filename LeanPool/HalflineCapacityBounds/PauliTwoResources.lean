/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Convex.Extreme

/-! Pauli Two Resources for the accepted finite-energy statements. -/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace C112

/-- The ambient space of complex two-by-two matrices. -/
abbrev H2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Four real coordinates, including the imaginary off-diagonal direction. -/
def hermitianCoordinates (x : Fin 4 → ℝ) : H2 :=
  !![(x 0 : ℂ), (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
     (x 2 : ℂ) - (x 3 : ℂ) * Complex.I, (x 1 : ℂ)]

theorem coordinates_hermitian (x : Fin 4 → ℝ) :
    (hermitianCoordinates x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianCoordinates, sub_eq_add_neg]

/-- The real-linear map from four real coordinates to a Hermitian two-by-two matrix. -/
def coordinateMap : (Fin 4 → ℝ) →ₗ[ℝ] H2 where
  toFun := hermitianCoordinates
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermitianCoordinates, add_mul] <;> ring
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermitianCoordinates, Complex.real_smul] <;> ring

theorem coordinates_eq_zero (x : Fin 4 → ℝ) (h : hermitianCoordinates x = 0) : x = 0 := by
  have h00 := congrArg (fun A : H2 => (A 0 0).re) h
  have h11 := congrArg (fun A : H2 => (A 1 1).re) h
  have h01r := congrArg (fun A : H2 => (A 0 1).re) h
  have h01i := congrArg (fun A : H2 => (A 0 1).im) h
  simp [hermitianCoordinates] at h00 h11 h01r h01i
  ext i
  fin_cases i <;> assumption

/-- The real-linear functional taking the real part of the trace after multiplication by M. -/
def traceReal {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun A := (Matrix.trace (M * A)).re
  map_add' A B := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' r A := by simp [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]

/-- The three real trace constraints for particle number and the two resource moments. -/
def constraints (E Q : H2) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi ![(traceReal (1 : H2)).comp coordinateMap,
    (traceReal E).comp coordinateMap, (traceReal Q).comp coordinateMap]

theorem constraints_kernel (E Q : H2) :
    ∃ x : Fin 4 → ℝ, x ≠ 0 ∧ constraints E Q x = 0 := by
  by_contra h
  have hinj : Function.Injective (constraints E Q) := by
    apply (injective_iff_map_eq_zero (constraints E Q)).2
    intro x hx
    by_contra hx0
    exact h ⟨x, hx0, hx⟩
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Fintype.card_fin] at hdim
  omega

theorem trace_product_im_zero {n : Type*} [Fintype n]
    {E A : Matrix n n ℂ} (hE : E.IsHermitian) (hA : A.IsHermitian) :
    (Matrix.trace (E * A)).im = 0 := by
  have hc : star (Matrix.trace (E * A)) = Matrix.trace (E * A) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE.eq, hA.eq,
      Matrix.trace_mul_comm]
  have hi := congrArg Complex.im hc
  simp at hi
  linarith

theorem real_trace_zero_to_trace_zero {n : Type*} [Fintype n]
    {E A : Matrix n n ℂ} (hE : E.IsHermitian) (hA : A.IsHermitian)
    (h : (Matrix.trace (E * A)).re = 0) : Matrix.trace (E * A) = 0 := by
  apply Complex.ext
  · exact h
  · exact trace_product_im_zero hE hA

/-- The essential four-versus-three kernel theorem, for actual complex traces. -/
theorem two_resources_nonzero (E Q : H2) (hE : E.IsHermitian) (hQ : Q.IsHermitian) :
    ∃ A : H2, A.IsHermitian ∧ A ≠ 0 ∧
      Matrix.trace A = 0 ∧ Matrix.trace (E * A) = 0 ∧ Matrix.trace (Q * A) = 0 := by
  obtain ⟨x, hx, hk⟩ := constraints_kernel E Q
  refine ⟨hermitianCoordinates x, coordinates_hermitian x,
    fun h => hx (coordinates_eq_zero x h), ?_, ?_, ?_⟩
  · have h0 := congrFun hk 0
    have hr : (Matrix.trace ((1 : H2) * hermitianCoordinates x)).re = 0 := by
      simpa [constraints, traceReal, coordinateMap] using h0
    simpa using real_trace_zero_to_trace_zero Matrix.isHermitian_one
      (coordinates_hermitian x) hr
  · have h1 := congrFun hk 1
    exact real_trace_zero_to_trace_zero hE (coordinates_hermitian x)
      (by simpa [constraints, traceReal, coordinateMap] using h1)
  · have h2 := congrFun hk 2
    exact real_trace_zero_to_trace_zero hQ (coordinates_hermitian x)
      (by simpa [constraints, traceReal, coordinateMap] using h2)


theorem scalar_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {r : ℝ} (hr : 0 ≤ r) :
    (0 : Matrix n n ℂ) ≤ algebraMap ℝ (Matrix n n ℂ) r := by
  rw [Matrix.nonneg_iff_posSemidef]
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ (r : ℂ)
  exact_mod_cast hr

theorem scalar_le {n : Type*} [Fintype n] [DecidableEq n]
    {r s : ℝ} (hrs : r ≤ s) :
    algebraMap ℝ (Matrix n n ℂ) r ≤ algebraMap ℝ (Matrix n n ℂ) s := by
  apply sub_nonneg.mp
  rw [← map_sub]
  exact scalar_nonneg (sub_nonneg.mpr hrs)

/-- Uniform strict matrix margins imply a genuinely PSD-preserving two-sided perturbation. -/
theorem strict_margin_perturb {n : Type*} [Fintype n] [DecidableEq n]
    (G A : Matrix n n ℂ) (hA : A.IsHermitian) {δ : ℝ} (hδ : 0 < δ)
    (hlo : algebraMap ℝ (Matrix n n ℂ) δ ≤ G)
    (hhi : G ≤ 1 - algebraMap ℝ (Matrix n n ℂ) δ) :
    ∃ ε : ℝ, 0 < ε ∧
      (G + ε • A).PosSemidef ∧ (1 - (G + ε • A)).PosSemidef ∧
      (G - ε • A).PosSemidef ∧ (1 - (G - ε • A)).PosSemidef := by
  let ε := δ / (‖A‖ + 1)
  have hden : 0 < ‖A‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hn : ‖ε • A‖ ≤ δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    dsimp [ε]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    nlinarith [norm_nonneg A]
  have hsa : IsSelfAdjoint (ε • A) := (IsSelfAdjoint.of_nonneg hε.le).smul hA.isSelfAdjoint
  have hu : ε • A ≤ algebraMap ℝ (Matrix n n ℂ) δ :=
    (hsa.le_algebraMap_norm_self).trans (scalar_le hn)
  have hl : -(algebraMap ℝ (Matrix n n ℂ) δ) ≤ ε • A :=
    (neg_le_neg (scalar_le hn)).trans (hsa.neg_algebraMap_norm_le_self)
  refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
  · apply Matrix.nonneg_iff_posSemidef.mp
    have hh := add_le_add hlo hl
    simpa using hh
  · apply Matrix.nonneg_iff_posSemidef.mp
    apply sub_nonneg.mpr
    have hh := add_le_add hhi hu
    simpa using hh
  · apply Matrix.nonneg_iff_posSemidef.mp
    have hh := add_le_add hlo (neg_le_neg hu)
    simpa [sub_eq_add_neg] using hh
  · apply Matrix.nonneg_iff_posSemidef.mp
    apply sub_nonneg.mpr
    have hh := add_le_add hhi (neg_le_neg hl)
    simpa [sub_eq_add_neg] using hh


theorem fractional_diagonal_perturb (occ : Fin 2 → ℝ)
    (hocc : ∀ i, 0 < occ i ∧ occ i < 1) (A : H2) (hA : A.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧
      (diagonal (fun i => (occ i : ℂ)) + ε • A).PosSemidef ∧
      (1 - (diagonal (fun i => (occ i : ℂ)) + ε • A)).PosSemidef ∧
      (diagonal (fun i => (occ i : ℂ)) - ε • A).PosSemidef ∧
      (1 - (diagonal (fun i => (occ i : ℂ)) - ε • A)).PosSemidef := by
  let δ := min (min (occ 0) (occ 1)) (min (1 - occ 0) (1 - occ 1))
  have hδ : 0 < δ := by
    dsimp [δ]
    simp only [lt_min_iff]
    exact ⟨⟨(hocc 0).1, (hocc 1).1⟩,
      ⟨sub_pos.mpr (hocc 0).2, sub_pos.mpr (hocc 1).2⟩⟩
  have hlow : ∀ i : Fin 2, δ ≤ occ i := by
    intro i
    fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hupp : ∀ i : Fin 2, δ ≤ 1 - occ i := by
    intro i
    fin_cases i
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  apply strict_margin_perturb _ A hA hδ
  · rw [Matrix.le_iff, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ (occ i : ℂ) - (δ : ℂ)
    exact_mod_cast sub_nonneg.mpr (hlow i)
  · rw [Matrix.le_iff, Matrix.algebraMap_eq_diagonal,
      ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ (1 : ℂ) - (δ : ℂ) - (occ i : ℂ)
    exact_mod_cast (by linarith [hupp i] : 0 ≤ 1 - δ - occ i)

theorem block_psd {n m : Type*} [Finite n] [Finite m]
    {A : Matrix n n ℂ} {D : Matrix m m ℂ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  let : Fintype n := Fintype.ofFinite n
  let : Fintype m := Fintype.ofFinite m
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact hA.isHermitian.fromBlocks (by simp) hD.isHermitian
  · intro x
    have ha := hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have hd := hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Function.comp_def,
      Finset.sum_add_distrib, Finset.mul_sum] using add_nonneg ha hd


/-- Embed a two-by-two matrix in the leading block and set the other blocks to zero. -/
def liftCorner {m : Type*} (A : H2) : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ :=
  Matrix.fromBlocks A 0 0 0

theorem lift_hermitian {m : Type*} {A : H2} (hA : A.IsHermitian) :
    (liftCorner (m := m) A).IsHermitian :=
  hA.fromBlocks (by simp) Matrix.isHermitian_zero

theorem lift_ne_zero {m : Type*} {A : H2} (hA : A ≠ 0) :
    liftCorner (m := m) A ≠ 0 := by
  intro h
  apply hA
  ext i j
  exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)

theorem trace_lift {m : Type*} [Fintype m] (A : H2) :
    Matrix.trace (liftCorner (m := m) A) = Matrix.trace A := by
  simp [liftCorner, Matrix.trace, Fintype.sum_sum_type]

theorem trace_mul_lift {m : Type*} [Fintype m]
    (E : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ) (A : H2) :
    Matrix.trace (E * liftCorner A) = Matrix.trace ((E.submatrix Sum.inl Sum.inl) * A) := by
  simp [liftCorner, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type]

theorem trace_preserved {n : Type*} [Fintype n]
    (G A E : Matrix n n ℂ) (ε : ℝ) (h : Matrix.trace (E * A) = 0) :
    Matrix.trace (E * (G + ε • A)) = Matrix.trace (E * G) ∧
    Matrix.trace (E * (G - ε • A)) = Matrix.trace (E * G) := by
  simp [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, h]

/-- A finite Pauli matrix in spectral block coordinates, with an arbitrary untouched complement. -/
def spectralBlock {m : Type*} (occ : Fin 2 → ℝ) (D : Matrix m m ℂ) :
    Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ :=
  Matrix.fromBlocks (diagonal (fun i => (occ i : ℂ))) 0 0 D

theorem spectralBlock_perturb {m : Type*} [Finite m] [DecidableEq m]
    (occ : Fin 2 → ℝ) (hocc : ∀ i, 0 < occ i ∧ occ i < 1)
    (D : Matrix m m ℂ) (hD : D.PosSemidef) (hDc : (1 - D).PosSemidef)
    (A : H2) (hA : A.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧
      (spectralBlock occ D + ε • liftCorner A).PosSemidef ∧
      (1 - (spectralBlock occ D + ε • liftCorner A)).PosSemidef ∧
      (spectralBlock occ D - ε • liftCorner A).PosSemidef ∧
      (1 - (spectralBlock occ D - ε • liftCorner A)).PosSemidef := by
  obtain ⟨ε, he, hp, hpc, hm, hmc⟩ := fractional_diagonal_perturb occ hocc A hA
  have hplus : spectralBlock occ D + ε • liftCorner A =
      Matrix.fromBlocks (diagonal (fun i => (occ i : ℂ)) + ε • A) 0 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [spectralBlock, liftCorner]
  have hminus : spectralBlock occ D - ε • liftCorner A =
      Matrix.fromBlocks (diagonal (fun i => (occ i : ℂ)) - ε • A) 0 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [spectralBlock, liftCorner]
  have hcomp (B : H2) :
      (1 : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ) - Matrix.fromBlocks B 0 0 D =
        Matrix.fromBlocks (1 - B) 0 0 (1 - D) := by
    rw [← Matrix.fromBlocks_one]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  refine ⟨ε, he, ?_, ?_, ?_, ?_⟩
  · rw [hplus]; exact block_psd hp hD
  · rw [hplus, hcomp]; exact block_psd hpc hDc
  · rw [hminus]; exact block_psd hm hD
  · rw [hminus, hcomp]; exact block_psd hmc hDc


/-- Positive contractions with the same particle trace and two resource traces as G. -/
def sameMomentsPauli {n : Type*} [Fintype n] [DecidableEq n]
    (G E Q : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {X | X.PosSemidef ∧ (1 - X).PosSemidef ∧ Matrix.trace X = Matrix.trace G ∧
    Matrix.trace (E * X) = Matrix.trace (E * G) ∧
    Matrix.trace (Q * X) = Matrix.trace (Q * G)}

/-- The condition that all rows and columns outside the leading two indices vanish. -/
def supportedCorner {m : Type*} (A : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ) : Prop :=
  (∀ i j, A (Sum.inr i) j = 0) ∧ (∀ i j, A i (Sum.inr j) = 0)

/-- Two strictly fractional complex eigen-coordinates admit a nonzero supported
Hermitian split preserving particle number and two arbitrary Hermitian resources.
The complement is arbitrary Pauli-feasible and may include boundary occupations.
This is an explicit spectral-coordinate theorem, not an optimizer-existence theorem. -/
theorem spectral_two_resources_split {m : Type*} [Fintype m] [DecidableEq m]
    (occ : Fin 2 → ℝ) (hocc : ∀ i, 0 < occ i ∧ occ i < 1)
    (D : Matrix m m ℂ) (hD : D.PosSemidef) (hDc : (1 - D).PosSemidef)
    (E Q : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ)
    (hE : E.IsHermitian) (hQ : Q.IsHermitian) :
    ∃ (A : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ) (ε : ℝ),
      A.IsHermitian ∧ A ≠ 0 ∧ supportedCorner A ∧ 0 < ε ∧
      Matrix.trace A = 0 ∧ Matrix.trace (E * A) = 0 ∧ Matrix.trace (Q * A) = 0 ∧
      spectralBlock occ D + ε • A ∈ sameMomentsPauli (spectralBlock occ D) E Q ∧
      spectralBlock occ D - ε • A ∈ sameMomentsPauli (spectralBlock occ D) E Q := by
  obtain ⟨B, hB, hB0, ht, he, hq⟩ := two_resources_nonzero
    (E.submatrix Sum.inl Sum.inl) (Q.submatrix Sum.inl Sum.inl)
    (hE.submatrix _) (hQ.submatrix _)
  obtain ⟨ε, hε, hp, hpc, hm, hmc⟩ := spectralBlock_perturb occ hocc D hD hDc B hB
  have htA : Matrix.trace (liftCorner (m := m) B) = 0 := by rw [trace_lift, ht]
  have heA : Matrix.trace (E * liftCorner B) = 0 := by rw [trace_mul_lift, he]
  have hqA : Matrix.trace (Q * liftCorner B) = 0 := by rw [trace_mul_lift, hq]
  have htrace := trace_preserved (spectralBlock occ D) (liftCorner B) 1 ε
    (by simpa using htA)
  have henergy := trace_preserved (spectralBlock occ D) (liftCorner B) E ε heA
  have hposition := trace_preserved (spectralBlock occ D) (liftCorner B) Q ε hqA
  refine ⟨liftCorner B, ε, lift_hermitian hB, lift_ne_zero hB0, ?_, hε,
    htA, heA, hqA, ?_, ?_⟩
  · constructor
    · intro i j; cases j <;> simp [liftCorner]
    · intro i j; cases i <;> simp [liftCorner]
  · exact ⟨hp, hpc, by simpa using htrace.1, henergy.1, hposition.1⟩
  · exact ⟨hm, hmc, by simpa using htrace.2, henergy.2, hposition.2⟩

theorem split_not_extreme {n : Type*}
    (G A : Matrix n n ℂ) (S : Set (Matrix n n ℂ)) (ε : ℝ) (hε : 0 < ε)
    (hA : A ≠ 0) (hp : G + ε • A ∈ S) (hm : G - ε • A ∈ S) :
    G ∉ S.extremePoints ℝ := by
  intro hext
  have heq := (mem_extremePoints_iff_left.mp hext).2
    (G + ε • A) hp (G - ε • A) hm (mem_openSegment_add_sub G (ε • A))
  have hs : ε • A = 0 := by
    apply add_left_cancel (a := G)
    simpa using heq
  exact hA ((smul_eq_zero.mp hs).resolve_left (ne_of_gt hε))

theorem spectral_two_resources_not_extreme {m : Type*} [Fintype m] [DecidableEq m]
    (occ : Fin 2 → ℝ) (hocc : ∀ i, 0 < occ i ∧ occ i < 1)
    (D : Matrix m m ℂ) (hD : D.PosSemidef) (hDc : (1 - D).PosSemidef)
    (E Q : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ)
    (hE : E.IsHermitian) (hQ : Q.IsHermitian) :
    spectralBlock occ D ∉ (sameMomentsPauli (spectralBlock occ D) E Q).extremePoints ℝ := by
  obtain ⟨A, ε, _, hA, _, hε, _, _, _, hp, hm⟩ :=
    spectral_two_resources_split occ hocc D hD hDc E Q hE hQ
  exact split_not_extreme _ A _ ε hε hA hp hm

/-- Any feasible set containing the unchanged-moment Pauli fiber inherits the
same obstruction to extremality; in particular two resource upper budgets do. -/
theorem spectral_not_extreme_of_fiber_subset {m : Type*} [Fintype m] [DecidableEq m]
    (occ : Fin 2 → ℝ) (hocc : ∀ i, 0 < occ i ∧ occ i < 1)
    (D : Matrix m m ℂ) (hD : D.PosSemidef) (hDc : (1 - D).PosSemidef)
    (E Q : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ)
    (hE : E.IsHermitian) (hQ : Q.IsHermitian)
    (S : Set (Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ))
    (hS : sameMomentsPauli (spectralBlock occ D) E Q ⊆ S) :
    spectralBlock occ D ∉ S.extremePoints ℝ := by
  obtain ⟨A, ε, _, hA, _, hε, _, _, _, hp, hm⟩ :=
    spectral_two_resources_split occ hocc D hD hDc E Q hE hQ
  exact split_not_extreme _ A S ε hε hA (hS hp) (hS hm)


end C112
