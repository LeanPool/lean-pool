/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Factor
public import LeanPool.OrdinaryChowla.PrimeTwist.ClearEval
public import Mathlib.Algebra.BigOperators.ModEq

/-! # The lattice correction on each integer residue -/

@[expose] public noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.Horizontal
open PrimeTwist.Spectrum

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

/-- Integer value of the polynomial with coefficients `D`. -/
def intVal (A : ℕ) (D : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ range (A + 1), D j * (n : ℤ) ^ j

theorem intVal_cast (A : ℕ) (D : ℕ → ℤ) (n : ℕ) :
    (intVal A D n : ℝ) = rightEval A D n := by
  simp [intVal, rightEval, coeffEval]

/-- Real representative obtained by reducing the integer value modulo `M` and dividing by `m`. -/
def rep (A : ℕ) (D : ℕ → ℤ) (m M b : ℕ) : ℝ :=
  ((intVal A D b % (M : ℤ) : ℤ) : ℝ) / m

theorem rep_le (A : ℕ) (D : ℕ → ℤ) {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (b : ℕ) : |rep A D m M b| ≤ M := by
  have h : 0 < (M : ℤ) := by exact_mod_cast hM
  have hp : (0 : ℝ) ≤ ((intVal A D b % (M : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg (intVal A D b) h.ne'
  have hb : ((intVal A D b % (M : ℤ) : ℤ) : ℝ) < M := by
    exact_mod_cast Int.emod_lt_of_pos (intVal A D b) h
  rw [rep, abs_of_nonneg (by positivity)]
  exact (div_le_self hp (by exact_mod_cast hm)).trans hb.le

theorem rep_diff (A : ℕ) (D : ℕ → ℤ) {m w n b : ℕ} (hm : 0 < m)
    (hb : n % (w * m) = b) :
    ∃ z : ℤ, rep A D m (w * m) b - rightEval A D n / m = (w : ℝ) * z := by
  let M := w * m
  have he : (n : ℤ) ≡ b [ZMOD (M : ℤ)] := by
    rw [Int.natCast_modEq_iff]
    rw [← hb]
    exact (Nat.mod_modEq n M).symm
  have hd : intVal A D n ≡ intVal A D b [ZMOD (M : ℤ)] :=
    Int.ModEq.sum (fun j _ => (he.pow j).mul_left (D j))
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp (hd.trans (Int.mod_modEq _ _).symm)
  have hz' := congrArg (fun z : ℤ => (z : ℝ)) hz
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hz'
  refine ⟨z, ?_⟩
  rw [rep, ← intVal_cast, ← sub_div, div_eq_iff (by positivity : (m : ℝ) ≠ 0)]
  refine hz'.trans ?_
  unfold M
  push_cast
  ring

theorem line_mem (D : RationalFilteredNilmanifold L s d) {U : L} {k : ℕ}
    (hu : (fun i => D.basis.repr U i) ∈ denominatorGrid k) (z : ℤ) :
    line D.filtration U ((↑(D.grid * k) : ℝ) * z) ∈ D.realLattice := by
  obtain ⟨w, hw⟩ := hu
  let c : ℚ := (↑(D.grid * k) : ℚ) * z
  let x : D.filtration.Group := ⟨c • U⟩
  have hx : D.basis.equivFun x.coord ∈ scaledIntegerGrid D.grid := by
    refine ⟨fun i => z * w i, ?_⟩
    funext i
    change D.basis.repr (c • U) i = (D.grid : ℚ) * ↑(z * w i)
    have hw' : (k : ℚ) * D.basis.repr U i = w i := hw i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, ← hw']
    unfold c
    push_cast
    ring
  have hx' := D.inner_grid hx
  change (⟨D.basis.equivFun.symm (D.basis.equivFun x.coord)⟩ : D.filtration.Group) ∈
    D.lattice at hx'
  rw [LinearEquiv.symm_apply_apply] at hx'
  refine Subgroup.mem_map.mpr ⟨x, hx', ?_⟩
  apply NilpotentLieBCHGroup.ext
  change (1 : ℝ) ⊗ₜ[ℚ] (c • U) = (↑(D.grid * k) * z : ℝ) • ((1 : ℝ) ⊗ₜ[ℚ] U)
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Rat.smul_def,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_one]
  simp [c]

/-- The rational term in the logarithm is the only residue-dependent
correction on the right. -/
theorem right_log (A : ℕ) (D : ℕ → ℤ) (m : ℕ) (b : ℝ) (U : L) :
    ∃ r : Log (ℝ ⊗[ℚ] L), Degree A r ∧ ∀ n, valAt r n =
      (b - rightEval A D n / m) • ((1 : ℝ) ⊗ₜ[ℚ] U) := by
  let V := (1 : ℝ) ⊗ₜ[ℚ] U
  let a : ℕ → ℝ ⊗[ℚ] L := fun i => ((D i : ℝ) / m) • V
  let c : ℕ → ℝ ⊗[ℚ] L := fun _ => b • V
  refine ⟨polyLog 0 c - polyLog A a,
    degree_sub (degree_mono (degree_polyLog 0 c) (Nat.zero_le _)) (degree_polyLog A a),
    fun n => ?_⟩
  change VectorPolynomial.eval (fun _ => (n : ℚ)) (_ - _) = _
  rw [map_sub]
  change valAt (polyLog 0 c) n - valAt (polyLog A a) n = _ • V
  rw [valAt_polyLog, valAt_polyLog, sub_smul]
  congr 1
  · simp [c]
  · rw [rightEval, coeffEval, sum_div, Finset.sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_pow, Rat.cast_natCast]
    dsimp only [a]
    rw [smul_smul]
    congr 1
    ring

theorem scalar_log {f : Log (ℝ ⊗[ℚ] L)} {t : ℕ} (hf : Degree t f) (χ : L →ₗ[ℚ] ℚ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ t ∧ ∀ n : ℕ,
      P.eval (n : ℝ) = Subdirect.realForm χ (valAt f n) := by
  let a := fun i => VectorPolynomial.coefficients f (Finsupp.single () i)
  let c := fun i => Subdirect.realForm χ (a i)
  refine ⟨∑ i ∈ range (t + 1), Polynomial.C (c i) * Polynomial.X ^ i, ?_, fun n => ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
  · rw [show f = polyLog t a from eq_polyLog hf, valAt_polyLog, map_sum, Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_pow, Rat.cast_natCast, map_smul, smul_eq_mul, mul_comm]

end Chowla.Horizontal
