/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Liouville.Symplectic
public import Mathlib.LinearAlgebra.SymplecticGroup

/- Source: https://github.com/gpartin/LeanLiouvilleDerivation/blob/ed7ee9c2fe7cf856f0020e9b3c0983a662db2159/LeanLiouvilleDerivation/MathlibSymplectic.lean (MIT upstream; new pool contribution under Apache 2.0). -/

/-! # Orientation-preserving native Jacobian in Mathlib's symplectic group

Both real and imaginary coordinates of both native fields are retained, for
both consecutive committed configurations. The exact Fréchet derivative of
any finite number of unrestricted updates has its matrix in the independently
defined real symplectic group. This gives determinant +1 rather than merely
absolute Jacobian determinant one. No model linearization assumption is imposed.
-/

@[expose] public section
namespace Liouville
open Matrix
noncomputable section

/-- An index of each real and imaginary component of the native two-field state. -/
abbrev RealCoord (S : Type) := (Bool × S × Fin 3) × Bool
/-- A real coordinate index of either member of the two-snapshot phase state. -/
abbrev PhaseCoord (S : Type) := RealCoord S ⊕ RealCoord S

/-- Read the real or imaginary component indicated by the coordinate index. -/
def realRead {S : Type} (q : Coord S) (i : RealCoord S) : ℝ :=
  if i.2 then (q i.1).im else (q i.1).re

/-- The native basis probe of the indicated real coordinate. -/
def realProbe {S : Type} (i : RealCoord S) : Coord S :=
  coordProbe i.1 (if i.2 then Complex.I else 1)

/-- Read the indicated real coordinate from a pair of complete native snapshots. -/
def phaseRead {S : Type} (z : Coord S × Coord S) : PhaseCoord S → ℝ :=
  Sum.elim (realRead z.1) (realRead z.2)

/-- The phase-space basis probe for one member of the native snapshot pair. -/
def phaseProbe {S : Type} (i : PhaseCoord S) : Coord S × Coord S :=
  Sum.elim (fun c => (realProbe c, 0)) (fun c => (0, realProbe c)) i

theorem realRead_probe {S : Type} [DecidableEq S] (i j : RealCoord S) :
    realRead (realProbe i) j = (Pi.single i (1 : ℝ) : RealCoord S → ℝ) j := by
  rcases i with ⟨i, b⟩
  rcases j with ⟨j, c⟩
  by_cases h : j = i
  · subst j
    cases b <;> cases c <;> simp [realRead, realProbe, coordProbe]
  · cases b <;> cases c <;> simp [realRead, realProbe, coordProbe, h]

theorem phaseRead_probe {S : Type} [DecidableEq S] (i j : PhaseCoord S) :
    phaseRead (phaseProbe i) j = (Pi.single i (1 : ℝ) : PhaseCoord S → ℝ) j := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change realRead (realProbe i) j = _
      rw [realRead_probe]
      simp [Pi.single_apply]
    | inr j => simp [phaseRead, phaseProbe, realRead]
  | inr i =>
    cases j with
    | inl j => simp [phaseRead, phaseProbe, realRead]
    | inr j =>
      change realRead (realProbe i) j = _
      rw [realRead_probe]
      simp [Pi.single_apply]

theorem phaseRead_probe_eq {S : Type} [DecidableEq S] (i : PhaseCoord S) :
    phaseRead (phaseProbe i) = Pi.single i 1 := funext (phaseRead_probe i)

theorem realRead_pair {S : Type} [Fintype S] (q r : Coord S) :
    (∑ i : RealCoord S, realRead q i * realRead r i) = coordPair q r := by
  rw [Fintype.sum_prod_type]
  unfold coordPair
  apply Finset.sum_congr rfl
  intro i hi
  simp [realRead, add_comm]

/-- The independent library uses `J=[0,-I;I,0]`; the native form has the
opposite global sign. Both signs give exactly the same symplectic group. -/
theorem phaseRead_symplectic_form {S : Type} [Fintype S] [DecidableEq S]
    (u v : Coord S × Coord S) :
    phaseRead u ⬝ᵥ (Matrix.J (RealCoord S) ℝ *ᵥ phaseRead v) =
      -nativeCanonicalForm u v := by
  rw [Matrix.J, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, zero_add, add_zero]
  unfold dotProduct
  rw [Fintype.sum_sum_type]
  simp only [phaseRead, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  rw [realRead_pair, realRead_pair]
  unfold nativeCanonicalForm
  ring

/-- The actual real Jacobian matrix of the iterated native two-snapshot update. -/
def phaseJacobian {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (bond : E → LeanDirac.Bond S) (n : ℕ) (z : Coord S × Coord S) :
    Matrix (PhaseCoord S) (PhaseCoord S) ℝ :=
  fun i j => phaseRead ((fderiv ℝ ((nativePairStep h bond)^[n]) z) (phaseProbe j)) i

/-- Each column is the actual differentiated update on a coordinate probe. -/
theorem phaseJacobian_column {S E : Type} [Fintype S] [Fintype E] [DecidableEq S]
    (h : ℝ) (bond : E → LeanDirac.Bond S) (n : ℕ) (z : Coord S × Coord S)
    (i : PhaseCoord S) :
    phaseJacobian h bond n z *ᵥ Pi.single i 1 =
      phaseRead ((fderiv ℝ ((nativePairStep h bond)^[n]) z) (phaseProbe i)) := by
  rw [Matrix.mulVec_single_one]
  rfl

private theorem matrix_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
  rw [Matrix.mulVec_single_one]
  simp [Matrix.col]

/-- The native full-action Hessian supplies symplecticity of every pair of
actual Jacobian columns. The independent Mathlib matrix predicate follows
entrywise in the whole real coordinate chart. -/
theorem phaseJacobian_mem_symplecticGroup {S E : Type} [Fintype S] [Fintype E]
    [DecidableEq S] (h : ℝ) (bond : E → LeanDirac.Bond S) (n : ℕ)
    (z : Coord S × Coord S) :
    phaseJacobian h bond n z ∈ Matrix.symplecticGroup (RealCoord S) ℝ := by
  apply SymplecticGroup.mem_iff'.2
  let A := phaseJacobian h bond n z
  let J := Matrix.J (RealCoord S) ℝ
  change Aᵀ * J * A = J
  ext i j
  calc
    (Aᵀ * J * A) i j = Pi.single i 1 ⬝ᵥ ((Aᵀ * J * A) *ᵥ Pi.single j 1) :=
      (matrix_entry _ i j).symm
    _ = (A *ᵥ Pi.single i 1) ⬝ᵥ (J *ᵥ (A *ᵥ Pi.single j 1)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    _ = -nativeCanonicalForm
        ((fderiv ℝ ((nativePairStep h bond)^[n]) z) (phaseProbe i))
        ((fderiv ℝ ((nativePairStep h bond)^[n]) z) (phaseProbe j)) := by
      dsimp [A, J]
      rw [phaseJacobian_column, phaseJacobian_column, phaseRead_symplectic_form]
    _ = -nativeCanonicalForm (phaseProbe i) (phaseProbe j) := by
      rw [nativePairStep_iterate_symplectic]
    _ = Pi.single i 1 ⬝ᵥ (J *ᵥ Pi.single j 1) := by
      dsimp [J]
      rw [← phaseRead_symplectic_form, phaseRead_probe_eq, phaseRead_probe_eq]
    _ = J i j := matrix_entry _ i j

/-- The signed Jacobian determinant is exactly positive one for every finite
native history, from Mathlib's independently proved symplectic determinant
theorem. -/
theorem phaseJacobian_det_eq_one {S E : Type} [Fintype S] [Fintype E]
    [DecidableEq S] (h : ℝ) (bond : E → LeanDirac.Bond S) (n : ℕ)
    (z : Coord S × Coord S) : (phaseJacobian h bond n z).det = 1 :=
  SymplecticGroup.det_eq_one (phaseJacobian_mem_symplecticGroup h bond n z)

/-- Explicit nondegeneracy of the readout: the real and imaginary components
are not lost by the coordinate chart. -/
theorem phaseRead_injective {S : Type} : Function.Injective (phaseRead (S := S)) := by
  intro u v huv
  apply Prod.ext
  · funext i
    apply Complex.ext
    · exact congrFun huv (Sum.inl (i, false))
    · exact congrFun huv (Sum.inl (i, true))
  · funext i
    apply Complex.ext
    · exact congrFun huv (Sum.inr (i, false))
    · exact congrFun huv (Sum.inr (i, true))

/-- Equal readouts determine the same complete native snapshot pair. -/
theorem phaseRead_eq_imp_eq {S : Type} (u v : Coord S × Coord S)
    (h : phaseRead u = phaseRead v) : u = v :=
  phaseRead_injective h

end
end Liouville
