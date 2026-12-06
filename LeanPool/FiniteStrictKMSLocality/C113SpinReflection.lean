/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PhysicalSpinLocality
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Fin.Rev

/-! Spatial reflection of the actual physical spin chain. -/

@[expose] public section

namespace C113

open scoped BigOperators

/-- Reverse the physical site order in the computational basis. -/
def spinReflectConfig (n : ℕ) : SpinConfig n ≃ SpinConfig n where
  toFun v s := v s.rev
  invFun v s := v s.rev
  left_inv v := by funext s; exact congrArg v (Fin.rev_rev s)
  right_inv v := by funext s; exact congrArg v (Fin.rev_rev s)

@[simp] theorem spinReflectConfig_apply {n : ℕ} (v : SpinConfig n) (s : Fin n) :
    spinReflectConfig n v s = v s.rev := rfl

@[simp] theorem spinReflectConfig_involutive {n : ℕ} (v : SpinConfig n) :
    spinReflectConfig n (spinReflectConfig n v) = v :=
  (spinReflectConfig n).left_inv v

@[simp] theorem spinReflectConfig_add {n : ℕ} (u v : SpinConfig n) :
    spinReflectConfig n (u + v) = spinReflectConfig n u + spinReflectConfig n v := rfl

/-- Physical reflection as an algebra equivalence on the full spin matrix algebra. -/
def spinReflection (n : ℕ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ ≃ₐ[ℂ] Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (spinReflectConfig n)

@[simp] theorem spinReflection_apply {n : ℕ}
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) (u v : SpinConfig n) :
    spinReflection n M u v = M (spinReflectConfig n u) (spinReflectConfig n v) := rfl

@[simp] theorem spinReflection_involutive {n : ℕ}
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    spinReflection n (spinReflection n M) = M := by
  ext u v
  simp

/-- Reflect each of the two physical Pauli-label vectors. -/
def spinReflectLabel {n : ℕ} (p : PauliLabel n) : PauliLabel n :=
  (spinReflectConfig n p.1, spinReflectConfig n p.2)

@[simp] theorem spinReflectLabel_involutive {n : ℕ} (p : PauliLabel n) :
    spinReflectLabel (spinReflectLabel p) = p := by
  rcases p with ⟨x, z⟩
  simp [spinReflectLabel]

private theorem spinDot_reflect {n : ℕ} (z v : SpinConfig n) :
    spinDot (spinReflectConfig n z) (spinReflectConfig n v) = spinDot z v :=
  Equiv.sum_comp (Fin.revPerm (n := n)) (fun s ↦ z s * v s)

@[simp] theorem spinReflection_pauliWord {n : ℕ} (x z : SpinConfig n) :
    spinReflection n (pauliWordMatrix x z) =
      pauliWordMatrix (spinReflectConfig n x) (spinReflectConfig n z) := by
  ext u v
  have hcond : spinReflectConfig n u = x + spinReflectConfig n v ↔
      u = spinReflectConfig n x + v := by
    constructor
    · intro h
      simpa using congrArg (spinReflectConfig n) h
    · intro h
      simpa using congrArg (spinReflectConfig n) h
  have hdot : spinDot z (spinReflectConfig n v) = spinDot (spinReflectConfig n z) v := by
    simpa using (spinDot_reflect z (spinReflectConfig n v)).symm
  simp only [spinReflection_apply, pauliWordMatrix, hcond, hdot]

theorem pauliCoord_spinReflection {n : ℕ} (p : PauliLabel n)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    (pauliBasis n).repr (spinReflection n M) (spinReflectLabel p) = (pauliBasis n).repr M p := by
  have h : (pauliBasis n).coord (spinReflectLabel p) ∘ₗ (spinReflection n).toLinearMap =
      (pauliBasis n).coord p := by
    apply (pauliBasis n).ext
    intro q
    have he : spinReflectLabel q = spinReflectLabel p ↔ q = p := by
      constructor
      · intro h
        simpa using congrArg spinReflectLabel h
      · exact congrArg spinReflectLabel
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, pauliBasis_apply,
      spinReflection_pauliWord]
    rw [show pauliWordMatrix (spinReflectConfig n q.1) (spinReflectConfig n q.2) =
      pauliBasis n (spinReflectLabel q) from (pauliBasis_apply n (spinReflectLabel q)).symm,
      ← pauliBasis_apply n q]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, he]
  exact LinearMap.congr_fun h M

theorem spinReflectLabel_interval_iff {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (p : PauliLabel n) :
    spinLabelSupported (spinInterval n (n - b) (n - a)) (spinReflectLabel p) ↔
      spinLabelSupported (spinInterval n a b) p := by
  have hmem (s : Fin n) :
      s.rev ∈ spinInterval n a b ↔ s ∈ spinInterval n (n - b) (n - a) := by
    change (a ≤ s.rev.val ∧ s.rev.val < b) ↔ (n - b ≤ s.val ∧ s.val < n - a)
    rw [Fin.val_rev]
    have hs := s.isLt
    omega
  constructor
  · intro h s hs
    have h' : s.rev ∉ spinInterval n (n - b) (n - a) := by
      exact mt (hmem s.rev).mpr (by simpa using hs)
    simpa [spinReflectLabel] using h s.rev h'
  · intro h s hs
    exact h s.rev (mt (hmem s).mp hs)

/-- Physical reflection carries the interval from a through b-1 to the
interval from n-b through n-a-1. -/
theorem spinReflection_mem_interval_iff {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    spinReflection n M ∈ spinLocalSubspace (spinInterval n (n - b) (n - a)) ↔
      M ∈ spinLocalSubspace (spinInterval n a b) := by
  simp only [spin_mem_local_iff_pauliCoord]
  constructor
  · intro h p hp
    rw [← pauliCoord_spinReflection p M]
    exact h _ (mt (spinReflectLabel_interval_iff hab hb p).mp hp)
  · intro h p hp
    rw [← spinReflectLabel_involutive p] at hp ⊢
    rw [pauliCoord_spinReflection]
    exact h _ (mt (spinReflectLabel_interval_iff hab hb (spinReflectLabel p)).mpr hp)

theorem spinReflectLabel_fitsWidth_iff {n k : ℕ} (hk : k ≤ n) (p : PauliLabel n) :
    spinLabelFitsWidth k (spinReflectLabel p) ↔ spinLabelFitsWidth k p := by
  have step (q : PauliLabel n) (hq : spinLabelFitsWidth k q) :
      spinLabelFitsWidth k (spinReflectLabel q) := by
    obtain ⟨a, ha, hsupport⟩ := (spinLabelFitsWidth_iff_bounded hk q).mp hq
    refine ⟨n - (a + k), ?_⟩
    rw [show n - (a + k) + k = n - a by omega]
    exact (spinReflectLabel_interval_iff (by omega) ha q).mpr hsupport
  exact ⟨fun h ↦ by simpa using step _ h, step p⟩

/-- Reflection preserves the zero forbidden-tail condition for arbitrary
physical spin matrices. -/
theorem spinReflection_forbiddenTailZero_iff {n k : ℕ} (hk : k ≤ n)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    spinForbiddenTailZero k (spinReflection n M) ↔ spinForbiddenTailZero k M := by
  simp only [spinForbiddenTailZero_iff_pauli]
  constructor
  · intro h p hp
    rw [← pauliCoord_spinReflection p M]
    exact h _ (mt (spinReflectLabel_fitsWidth_iff hk p).mp hp)
  · intro h p hp
    rw [← spinReflectLabel_involutive p] at hp ⊢
    rw [pauliCoord_spinReflection]
    exact h _ (mt (spinReflectLabel_fitsWidth_iff hk (spinReflectLabel p)).mpr hp)

end C113

end
