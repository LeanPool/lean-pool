/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SpinReflection
public import LeanPool.FiniteStrictKMSLocality.C113JWPhysical
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Reflection of the field, bond, and thermal-conjugation data. -/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator
open NormedSpace

noncomputable section

namespace C113

private theorem spinReflectConfig_siteBit {n : ℕ} (s : Fin n) :
    spinReflectConfig n (JW.siteBit s) = JW.siteBit s.rev := by
  funext t
  simp only [spinReflectConfig_apply, JW.siteBit, Fin.rev_eq_iff]

@[simp] theorem spinReflectConfig_zero (n : ℕ) :
    spinReflectConfig n 0 = 0 := rfl

@[simp] theorem spinReflection_siteX {n : ℕ} (s : Fin n) :
    spinReflection n (JW.siteX s) = JW.siteX s.rev := by
  simp [JW.siteX, spinReflectConfig_siteBit]

@[simp] theorem spinReflection_siteZ {n : ℕ} (s : Fin n) :
    spinReflection n (JW.siteZ s) = JW.siteZ s.rev := by
  simp [JW.siteZ, spinReflectConfig_siteBit]

private theorem siteX_commute {n : ℕ} (s t : Fin n) :
    JW.siteX s * JW.siteX t = JW.siteX t * JW.siteX s := by
  simp only [JW.siteX, pauliWordMatrix_mul, spinDot_zero_left, binarySign_zero, one_smul, add_zero]
  rw [add_comm]

/-- Reflection reverses the positive-field and positive-bond arrays of the
physical open Ising Hamiltonian. -/
theorem spinReflection_physicalHamiltonian {n : ℕ}
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) :
    spinReflection (n + 1) (JW.physicalHamiltonian h J) =
      JW.physicalHamiltonian (h ∘ Fin.rev) (J ∘ Fin.rev) := by
  unfold JW.physicalHamiltonian
  simp only [map_sub, map_neg, map_sum, map_smul, map_mul, spinReflection_siteX,
    spinReflection_siteZ, Fin.rev_castSucc, Fin.rev_succ, Function.comp_apply]
  have hfield :
      (∑ s : Fin (n + 1), (h s : ℂ) • JW.siteZ s.rev) =
        ∑ s : Fin (n + 1), (h s.rev : ℂ) • JW.siteZ s := by
    apply Fintype.sum_equiv Fin.revPerm
    intro s
    simp
  have hbond :
      (∑ s : Fin n, (J s : ℂ) • (JW.siteX s.rev.succ * JW.siteX s.rev.castSucc)) =
        ∑ s : Fin n, (J s.rev : ℂ) • (JW.siteX s.castSucc * JW.siteX s.succ) := by
    apply Fintype.sum_equiv Fin.revPerm
    intro s
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [siteX_commute]
  rw [hfield, hbond]

@[simp] theorem spinReflection_real_smul {n : ℕ} (a : ℝ) (M : JW.SpinMatrix n) :
    spinReflection n (a • M) = a • spinReflection n M := rfl

@[simp] theorem spinReflection_conjTranspose {n : ℕ} (M : JW.SpinMatrix n) :
    spinReflection n M.conjTranspose = (spinReflection n M).conjTranspose := rfl

theorem spinReflection_trace {n : ℕ} (M : JW.SpinMatrix n) :
    (spinReflection n M).trace = M.trace :=
  (spinReflectConfig n).sum_comp (fun v ↦ M v v)

@[simp] theorem spinReflection_exp {n : ℕ} (M : JW.SpinMatrix n) :
    spinReflection n (exp M) = exp (spinReflection n M) := by
  let _ : NormedAlgebra ℚ (JW.SpinMatrix n) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (spinReflection n)
    (spinReflection n).toLinearMap.continuous_of_finiteDimensional M

/-- Reflection transports thermal conjugation to the reflected open chain,
with the same real inverse temperature. -/
theorem spinReflection_physical_gibbs {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ)
    (β : ℝ) (M : JW.SpinMatrix (n + 1)) :
    let K := (-β / 2 : ℝ) • JW.physicalHamiltonian h J
    let K' := (-β / 2 : ℝ) • JW.physicalHamiltonian (h ∘ Fin.rev) (J ∘ Fin.rev)
    spinReflection (n + 1) (exp K * M * (exp K)⁻¹) =
      exp K' * spinReflection (n + 1) M * (exp K')⁻¹ := by
  dsimp only
  simp only [← Matrix.exp_neg, map_mul, spinReflection_exp, map_neg, spinReflection_real_smul,
    spinReflection_physicalHamiltonian]

/-- The physical right-boundary injectivity statement follows exactly from
the left-boundary one for the reflected Ising field and bond arrays. -/
theorem ising_right_boundary_tail_injective_of_left {n k : ℕ} (hk : k ≤ n + 1)
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hleft : ∀ A : JW.SpinMatrix (n + 1),
      A ∈ spinLocalSubspace (spinInterval (n + 1) 0 k) → A.trace = 0 →
        let M := exp ((-β / 2 : ℝ) • JW.physicalHamiltonian (h ∘ Fin.rev) (J ∘ Fin.rev))
        spinForbiddenTailZero k (M * A * M⁻¹) → A = 0)
    (A : JW.SpinMatrix (n + 1))
    (hA : A ∈ spinLocalSubspace (spinInterval (n + 1) (n + 1 - k) (n + 1)))
    (ht : A.trace = 0)
    (hf : let M := exp ((-β / 2 : ℝ) • JW.physicalHamiltonian h J)
      spinForbiddenTailZero k (M * A * M⁻¹)) :
    A = 0 := by
  apply (spinReflection (n + 1)).injective
  rw [map_zero]
  apply hleft
  · have hmem := (spinReflection_mem_interval_iff (Nat.sub_le _ _) (Nat.le_refl _) A).mpr hA
    rw [Nat.sub_self, show n + 1 - (n + 1 - k) = k by omega] at hmem
    exact hmem
  · simpa only [spinReflection_trace] using ht
  · dsimp only at hf ⊢
    rw [← spinReflection_physical_gibbs h J β A]
    exact (spinReflection_forbiddenTailZero_iff hk _).mpr hf

end C113
