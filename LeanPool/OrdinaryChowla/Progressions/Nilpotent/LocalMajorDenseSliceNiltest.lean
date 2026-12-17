/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Circle
public import LeanPool.OrdinaryChowla.Progressions.Estimates.VectorApproximationPrecomposition
public import LeanPool.OrdinaryChowla.Progressions.Geometry.RealCoordinateFunctionals
public import LeanPool.OrdinaryChowla.Progressions.Fourier.BohrNiltestBudget
public import LeanPool.OrdinaryChowla.Progressions.Geometry.FiniteSupportCutoffTransfer
public import LeanPool.OrdinaryChowla.Progressions.Lattices.ScaledLatticeCovolume
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import LeanPool.OrdinaryChowla.Progressions.Fourier.QuarticBohrProgression
public import LeanPool.OrdinaryChowla.Progressions.Lattices.ComparableResidueProgressionPartition
public import LeanPool.OrdinaryChowla.Progressions.Estimates.LowerTriangularMinor
public import LeanPool.OrdinaryChowla.Progressions.Estimates.UniformCommutingCircleDecomposition
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealFiniteZeroExtension
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! # Niltest Scaling, Real Evaluation and Constant Polynomial Phases -/

@[expose] public section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

/-- Multiply the observable by `c` and scale both bounds by `‖c‖`. -/
noncomputable def scaleComplex (T : D.Niltest w) (c : ℂ) : D.Niltest w where
  orbit := T.orbit
  observable := fun x => c * T.observable x
  normBound := ‖c‖₊ * T.normBound
  lipBound := ‖c‖₊ * T.lipBound
  norm_le x := by
    simpa only [norm_mul, NNReal.coe_mul, coe_nnNorm] using
      mul_le_mul_of_nonneg_left (T.norm_le x) (norm_nonneg c)
  lipschitz := by
    let := D.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mul, coe_nnNorm, mul_assoc] using
      mul_le_mul_of_nonneg_left (T.lipschitz.dist_le_mul x y) (norm_nonneg c)

theorem scaleComplex_eval (T : D.Niltest w) (c : ℂ) (x : σ → ℤ) :
    (T.scaleComplex c).eval x = c * T.eval x := rfl

theorem scaleComplex_evalCyclic (T : D.Niltest w) (c : ℂ) (N : ℕ) (x : σ → ZMod N) :
    (T.scaleComplex c).evalCyclic N x = c * T.evalCyclic N x := rfl

theorem scaleComplex_norm (T : D.Niltest w) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    (T.scaleComplex c).normBound ≤ T.normBound := by
  change ‖c‖₊ * T.normBound ≤ T.normBound
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)

theorem scaleComplex_complexity (T : D.Niltest w) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {p : ℝ} (hT : T.ComplexityLE p) : (T.scaleComplex c).ComplexityLE p := by
  refine ⟨hT.1, ?_⟩
  change Real.log (2 + ‖c‖ * (T.normBound : ℝ) + ‖c‖ * (T.lipBound : ℝ)) ≤ p
  have hn := mul_le_mul_of_nonneg_right hc T.normBound.coe_nonneg
  have hl := mul_le_mul_of_nonneg_right hc T.lipBound.coe_nonneg
  exact (Real.log_le_log (by positivity) (by linarith)).trans hT.2

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct Manifold ContDiff

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

/-- Evaluate the niltest along its polynomial orbit at real arguments. -/
noncomputable def evalReal (T : D.Niltest w) (x : σ → ℝ) : ℂ :=
  T.observable (QuotientGroup.mk (D.filtration.realification.polynomialOrbitRealEval w x T.orbit))

theorem evalReal_integer (T : D.Niltest w) (x : σ → ℤ) :
    T.evalReal (fun i => (x i : ℝ)) = T.eval x := by
  unfold evalReal eval
  rw [NilpotentLieFiltration.polynomialOrbitRealEval_integer]

theorem norm_evalReal_le (T : D.Niltest w) (x : σ → ℝ) : ‖T.evalReal x‖ ≤ T.normBound :=
  T.norm_le _

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

/-- Normalize the niltest by multiplying its observable by `exp (-p)`. -/
noncomputable def expNormalize (T : D.Niltest w) (p : ℝ) : D.Niltest w :=
  T.scaleComplex (Real.exp (-p) : ℂ)

theorem expNormalize_norm (T : D.Niltest w) {p : ℝ} (hT : T.ComplexityLE p) :
    (T.expNormalize p).normBound ≤ 1 := by
  have hb := T.observable_budget hT
  have hl := T.lipBound.coe_nonneg
  have hn : (T.normBound : ℝ) ≤ Real.exp p := by linarith
  change ‖(Real.exp (-p) : ℂ)‖₊ * T.normBound ≤ 1
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_mul, coe_nnNorm, NNReal.coe_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-p))]
  calc
    _ ≤ Real.exp (-p) * Real.exp p := mul_le_mul_of_nonneg_left hn (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem expNormalize_complexity (T : D.Niltest w) {p : ℝ} (hT : T.ComplexityLE p) :
    (T.expNormalize p).ComplexityLE p := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hT.1.1
  apply T.scaleComplex_complexity _ hT
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-p))]
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem expNormalize_eval (T : D.Niltest w) (p : ℝ) (x : σ → ℤ) :
    (T.expNormalize p).eval x = (Real.exp (-p) : ℂ) * T.eval x := rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

theorem exists_bounded_niltest_pair_sum {J σ L K : Type*} [Fintype J] [Nonempty J]
    [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
    {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold K t e) (w : σ → ℕ)
    (gD : D.filtration.realification.PolynomialOrbit w)
    (gE : E.filtration.realification.PolynomialOrbit w)
    (A : J → D.Niltest w) (B : J → E.Niltest w) (c : J → ℂ) {p : ℝ}
    (hAnorm : ∀ j, (A j).normBound ≤ 1) (hBnorm : ∀ j, (B j).normBound ≤ 1)
    (hA : ∀ j, (A j).ComplexityLE p) (hB : ∀ j, (B j).ComplexityLE p)
    (hAg : ∀ j, (A j).orbit = gD) (hBg : ∀ j, (B j).orbit = gE)
    (hc : ∀ j, ‖c j‖ ≤ 2) :
    ∃ N : ℕ, 0 < N ∧ N = 2 * Fintype.card J ∧
      ∃ (A' : Fin N → D.Niltest w) (B' : Fin N → E.Niltest w),
        (∀ j, (A' j).normBound ≤ 1) ∧ (∀ j, (B' j).normBound ≤ 1) ∧
        (∀ j, (A' j).ComplexityLE p) ∧ (∀ j, (B' j).ComplexityLE p) ∧
        (∀ j, (A' j).orbit = gD) ∧ (∀ j, (B' j).orbit = gE) ∧
        ∀ x, ∑ j, (A' j).eval x * (B' j).eval x =
          ∑ j, ((A j).eval x * (B j).eval x) * c j := by
  classical
  let f := (Fintype.equivFin (Bool × J)).symm
  let A' (j : Fin (Fintype.card (Bool × J))) :=
    (A (f j).2).scaleComplex (c (f j).2 / 2)
  let B' (j : Fin (Fintype.card (Bool × J))) := B (f j).2
  refine ⟨Fintype.card (Bool × J), Fintype.card_pos, ?_, A', B', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_bool]
  · intro j
    exact ((A (f j).2).scaleComplex_norm (norm_complex_half_le_one (hc (f j).2))).trans (hAnorm _)
  · intro j
    exact hBnorm _
  · intro j
    exact (A (f j).2).scaleComplex_complexity (norm_complex_half_le_one (hc (f j).2)) (hA _)
  · intro j
    exact hB _
  · intro j
    exact hAg _
  · intro j
    exact hBg _
  · intro x
    exact (f.sum_comp (fun j => (c j.2 / 2 * (A j.2).eval x) * (B j.2).eval x)).trans
      (sum_double_half_products (fun j => (A j).eval x) (fun j => (B j).eval x) c)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

/-- Multiply the niltest by the constant Fourier phase of `a`. -/
noncomputable def phaseShift (T : D.Niltest w) (a : ℝ) : D.Niltest w :=
  T.scaleComplex (Real.fourierChar a : ℂ)

@[simp] theorem phaseShift_orbit (T : D.Niltest w) (a : ℝ) :
    (T.phaseShift a).orbit = T.orbit := rfl

@[simp] theorem phaseShift_normBound (T : D.Niltest w) (a : ℝ) :
    (T.phaseShift a).normBound = T.normBound := by
  have hn : ‖(Real.fourierChar a : ℂ)‖₊ = 1 := by
    apply NNReal.coe_injective
    exact Circle.norm_coe _
  change ‖(Real.fourierChar a : ℂ)‖₊ * T.normBound = T.normBound
  rw [hn, one_mul]

@[simp] theorem phaseShift_lipBound (T : D.Niltest w) (a : ℝ) :
    (T.phaseShift a).lipBound = T.lipBound := by
  have hn : ‖(Real.fourierChar a : ℂ)‖₊ = 1 := by
    apply NNReal.coe_injective
    exact Circle.norm_coe _
  change ‖(Real.fourierChar a : ℂ)‖₊ * T.lipBound = T.lipBound
  rw [hn, one_mul]

@[simp] theorem phaseShift_complexity_iff (T : D.Niltest w) (a p : ℝ) :
    (T.phaseShift a).ComplexityLE p ↔ T.ComplexityLE p := by
  simp only [ComplexityLE, phaseShift_normBound, phaseShift_lipBound]

@[simp] theorem phaseShift_eval (T : D.Niltest w) (a : ℝ) (u : σ → ℤ) :
    (T.phaseShift a).eval u = (Real.fourierChar a : ℂ) * T.eval u := rfl

@[simp] theorem phaseShift_evalReal (T : D.Niltest w) (a : ℝ) (u : σ → ℝ) :
    (T.phaseShift a).evalReal u = (Real.fourierChar a : ℂ) * T.evalReal u := rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalTorus

instance zeroAlgebraSubsingleton : Subsingleton (Algebra 0) :=
  inferInstanceAs (Subsingleton (Fin 0 → ℚ))

/-- Filtration of degree `s` on the zero-dimensional torus Lie algebra. -/
def trivialFiltration (s : ℕ) : NilpotentLieFiltration (Algebra 0) s where
  layer _ := ⊤
  antitone _ _ _ := le_rfl
  one_eq_top := rfl
  lie_mem _ _ := Submodule.mem_top
  terminal := by
    apply le_antisymm _ bot_le
    intro x _
    simpa only [Submodule.mem_bot] using (Subsingleton.elim x 0)

theorem trivialFiltration_basis_layers (s j : ℕ) :
    (trivialFiltration s).layer j = Submodule.span ℚ ((basis 0) '' {_i : Fin 0 | j ≤ (0 : ℕ)}) := by
  ext x
  rw [Subsingleton.elim x 0]
  simp only [Submodule.zero_mem]

theorem trivial_lattice_inner_grid (s : ℕ) :
    scaledIntegerGrid 1 ⊆ bchSubgroupCoordinates (basis 0) (⊤ :
      Subgroup (trivialFiltration s).Group) := by
  intro x _
  trivial

theorem trivial_lattice_outer_grid (s : ℕ) :
    bchSubgroupCoordinates (basis 0) (⊤ : Subgroup (trivialFiltration s).Group) ⊆
      denominatorGrid 1 := by
  intro x _
  exact ⟨0, fun i => Fin.elim0 i⟩

/-- The trivial torus as a filtered nilmanifold of degree `s`. -/
noncomputable def trivialNilmanifold (s : ℕ) : RationalFilteredNilmanifold (Algebra 0) s 0 :=
  (trivialFiltration s).ofAdaptedBasis (basis 0) (fun _ => 0) (trivialFiltration_basis_layers s)
    ⊤ 1 (by omega) (trivial_lattice_inner_grid s) (trivial_lattice_outer_grid s)

theorem trivialNilmanifold_geometry (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (trivialNilmanifold s).GeometryComplexityLE p := by
  apply (trivialFiltration s).ofAdaptedBasis_geometry (basis 0) (fun _ => 0)
    (trivialFiltration_basis_layers s) ⊤ 1 (by omega)
    (trivial_lattice_inner_grid s) (trivial_lattice_outer_grid s) hp (by simpa using hp)
  · simpa only [Nat.cast_one] using Real.one_le_exp hp
  · intro i
    exact Fin.elim0 i

theorem trivialNilmanifold_const_one_complexity (s : ℕ) {σ : Type*} (w : σ → ℕ) {p : ℝ}
    (hp : 2 ≤ p) :
    (RationalFilteredNilmanifold.Niltest.const (trivialNilmanifold s) w 1).ComplexityLE p := by
  refine ⟨trivialNilmanifold_geometry s (by linarith), ?_⟩
  change Real.log (2 + (‖(1 : ℂ)‖₊ : ℝ) + (0 : ℝ)) ≤ p
  simp only [nnNorm_one, NNReal.coe_one, add_zero]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num at *
  linarith

end Erdos3.RationalTorus

end

section

namespace Erdos3

open MvPolynomial

variable {U : Type*}

/-- Constant niltest for the Fourier phase of the constant coefficient of `P`. -/
noncomputable def zeroDegreePolynomialPhaseNiltest (w : U → ℕ)
    (P : MvPolynomial U ℝ) : (RationalTorus.trivialNilmanifold 0).Niltest w :=
  RationalFilteredNilmanifold.Niltest.const (RationalTorus.trivialNilmanifold 0) w
    (Real.fourierChar (P.coeff 0) : ℂ)

@[simp] theorem zeroDegreePolynomialPhaseNiltest_normBound (w : U → ℕ)
    (P : MvPolynomial U ℝ) :
    (zeroDegreePolynomialPhaseNiltest w P).normBound = 1 := by
  apply NNReal.eq
  exact Circle.norm_coe _

theorem zeroDegreePolynomialPhaseNiltest_complexity (w : U → ℕ)
    (P : MvPolynomial U ℝ) {p : ℝ} (hp : 2 ≤ p) :
    (zeroDegreePolynomialPhaseNiltest w P).ComplexityLE p := by
  refine ⟨RationalTorus.trivialNilmanifold_geometry 0 (by linarith), ?_⟩
  change Real.log (2 + (‖(Real.fourierChar (P.coeff 0) : ℂ)‖₊ : ℝ) + 0) ≤ p
  simp only [coe_nnNorm, Circle.norm_coe, add_zero]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num at h ⊢
  linarith

theorem zeroDegreePolynomialPhaseNiltest_evalReal (w : U → ℕ)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ 0) (u : U → ℝ) :
    (zeroDegreePolynomialPhaseNiltest w P).evalReal u =
      (Real.fourierChar (eval u P) : ℂ) := by
  have heq : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)
  change (Real.fourierChar (P.coeff 0) : ℂ) = (Real.fourierChar (eval u P) : ℂ)
  conv_rhs => rw [heq, eval_C]

theorem exists_zeroDegreePolynomialPhaseNiltest (w : U → ℕ)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ 0) :
    ∃ T : (RationalTorus.trivialNilmanifold 0).Niltest w,
      T.normBound = 1 ∧ T.ComplexityLE 2 ∧
      ∀ u : U → ℝ, T.evalReal u = (Real.fourierChar (eval u P) : ℂ) :=
  ⟨zeroDegreePolynomialPhaseNiltest w P,
    zeroDegreePolynomialPhaseNiltest_normBound w P,
    zeroDegreePolynomialPhaseNiltest_complexity w P le_rfl,
    zeroDegreePolynomialPhaseNiltest_evalReal w P hP⟩

end Erdos3

end

section

namespace Erdos3.OrdinaryPolynomialPhase

/-- Unit weights on the empty set of translation variables for ordinary phases. -/
def weight : Fin 0 → ℕ := fun _ => 1

theorem weight_pos : ∀ i, 0 < weight i := fun i => Fin.elim0 i

theorem weight_le (s : ℕ) : ∀ i, weight i ≤ s := fun i => Fin.elim0 i

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3

theorem major_phase_nine_tenths :
    1 - 2 * Real.pi * (1 / (20 * Real.pi)) = (9 / 10 : ℝ) := by
  field_simp
  ring

end Erdos3

end

end OAI
