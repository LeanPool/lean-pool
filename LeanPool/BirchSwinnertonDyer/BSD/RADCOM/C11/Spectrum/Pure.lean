/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.WordLine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Probe
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Mass
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.Splitter
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Binary

/-!
# Pure theta words

On two columns, choose an integral basis with duals `p`, `r`.
A pure word combines one-column theta words in these two new coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open AG CategoryTheory C11EC

/-- A basis `z`, `w` of integer binary vectors together with its dual basis `p`, `r`. -/
structure BiDir where
  /-- The first basis vector. -/
  z : BVec
  /-- The second basis vector. -/
  w : BVec
  /-- The dual vector pairing to 1 with `z` and to 0 with `w`. -/
  p : BVec
  /-- The dual vector pairing to 0 with `z` and to 1 with `w`. -/
  r : BVec
  pz : p ⬝ᵥ z = 1
  pw : p ⬝ᵥ w = 0
  rz : r ⬝ᵥ z = 0
  rw' : r ⬝ᵥ w = 1

namespace BiDir

/-- The standard coordinate basis of binary vectors with its dual. -/
@[simps] def std : BiDir :=
  ⟨fstDir, sndDir, fstDir, sndDir, by simp [dotProduct, Fin.sum_univ_two],
    by simp [dotProduct, Fin.sum_univ_two], by simp [dotProduct, Fin.sum_univ_two],
    by simp [dotProduct, Fin.sum_univ_two]⟩

variable (B : BiDir)

/-- The basis with the two vectors and their duals interchanged. -/
@[simps] def swap : BiDir :=
  ⟨B.w, B.z, B.r, B.p, B.rw', B.rz, B.pw, B.pz⟩

/-- The sheared basis replacing `z` by `z + n • w`, with dual `r` adjusted to `r - n • p`. -/
@[simps] def slide (n : ℤ) : BiDir :=
  ⟨B.z + n • B.w, B.w, B.p, B.r - n • B.p,
    by rw [dotProduct_add, dotProduct_smul, B.pw, B.pz, smul_zero, add_zero], B.pw,
    by simp only [dotProduct_add, dotProduct_smul, sub_dotProduct, smul_dotProduct,
             B.pz, B.rz, B.pw, B.rw']; simp,
    by rw [sub_dotProduct, smul_dotProduct, B.pw, B.rw', smul_zero, sub_zero]⟩

theorem exists_z {z : BVec} (h : IsCoprime (z 0) (z 1)) : ∃ B : BiDir, B.z = z := by
  obtain ⟨w, hw⟩ := exists_perp_dot_one h
  refine ⟨⟨z, w, -perp w, perp z, ?_, by rw [neg_dotProduct, perp_dot_self, neg_zero],
      perp_dot_self z, hw⟩, rfl⟩
  rw [← hw, neg_dotProduct, perp_dot, perp_dot]
  ring

theorem primitive_z : IsCoprime (B.z 0) (B.z 1) :=
  ⟨B.p 0, B.p 1, by simpa only [dotProduct, Fin.sum_univ_two] using B.pz⟩

theorem primitive_p : IsCoprime (B.p 0) (B.p 1) :=
  ⟨B.z 0, B.z 1, by
      simpa only [dotProduct, Fin.sum_univ_two] using
        (dotProduct_comm _ _).trans B.pz⟩

/-- The 2 by 2 matrix whose columns are the basis vectors `z` and `w`. -/
def mat : BMat := Matrix.of fun i j => ![B.z, B.w] j i
/-- The 2 by 2 matrix whose rows are the dual vectors `p` and `r`. -/
def dual : BMat := Matrix.of ![B.p, B.r]

theorem dual_mat : B.dual * B.mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact B.pz
  · exact B.pw
  · exact B.rz
  · exact B.rw'

theorem mat_dual : B.mat * B.dual = 1 :=
  mul_eq_one_comm.mp B.dual_mat

theorem zw_pr (i j) : B.z i * B.p j + B.w i * B.r j = (if i = j then 1 else 0) := by
  have h := congrFun (congrFun B.mat_dual i) j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h
  exact h

theorem det_pr : IsUnit (B.p 0 * B.r 1 - B.p 1 * B.r 0) := by
  have : IsUnit B.dual.det := IsUnit.of_mul_eq_one B.mat.det (by
    rw [← Matrix.det_mul, dual_mat, Matrix.det_one])
  rw [Matrix.det_fin_two] at this
  exact this

end BiDir

/-- Formal signed sums of single channels. -/
abbrev MonoWord (I : Type) := FreeAddCommGroup (Channel I)

variable {I : Type}

/-- The additive extension to mono words of evaluating the mass `v` on the column `x`. -/
def monoScore (v : Mass I) (x : QCol I) : MonoWord I →+ ℝ :=
  FreeAddCommGroup.lift (fun a => (v a).quad x)

@[simp] theorem monoScore_of (v : Mass I) (x : QCol I) (a) :
    monoScore v x (FreeAddCommGroup.of a) = (v a).quad x :=
  FreeAddCommGroup.lift_apply_of ..

variable [Fintype I]

/-- The additive map sending a channel to the theta line pulled back along its marking. -/
def monoLine : MonoWord I →+ Line (mp I) :=
  FreeAddCommGroup.lift (fun a => theta.pull (markG a axis))

@[simp] theorem monoLine_of (a : Channel I) :
    monoLine (FreeAddCommGroup.of a) = theta.pull (markG a axis) :=
  FreeAddCommGroup.lift_apply_of ..

/-- The line of a mono word placed in the single column selected by the vector `p`. -/
def onlyLine (p : BVec) : MonoWord I →+ Line (mp (I × Fin 2)) :=
  (Line.pullAdd (pick (fun _ => p))).comp monoLine

/-- The pure line combining the word `U` in the dual coordinate `p` with `V` in the dual coordinate
`r`. -/
def BiDir.pureLine (B : BiDir) (U V : MonoWord I) : Line (mp (I × Fin 2)) :=
  onlyLine B.p U + onlyLine B.r V

theorem BiDir.swap_pureLine (B : BiDir) (U V : MonoWord I) :
    B.swap.pureLine U V = B.pureLine V U := add_comm _ _

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
