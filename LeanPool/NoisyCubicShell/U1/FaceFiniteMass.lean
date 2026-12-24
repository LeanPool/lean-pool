/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FacePhysicalCode

/-! # Face Finite Mass -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Output law induced by the deterministic extraction of one local triangle. -/
def pushFiniteMass {Q A : Type*} [Fintype Q] (μ : Q → ℝ) (f : Q → A) (a : A) : ℝ := by
  classical exact ∑ q, if f q = a then μ q else 0

theorem pushFiniteMass_nonneg {Q A : Type*} [Fintype Q] (μ : Q → ℝ) (f : Q → A)
    (hμ : ∀ q, 0 ≤ μ q) (a : A) : 0 ≤ pushFiniteMass μ f a := by
  exact sum_nonneg fun q _ => by split <;> [exact hμ q; exact le_rfl]

theorem finiteEventMass_push {Q A : Type*} [Fintype Q] [Fintype A] (μ : Q → ℝ) (f : Q → A)
    (E : A → Prop) :
    finiteEventMass (pushFiniteMass μ f) E = finiteEventMass μ (fun q => E (f q)) := by
  classical
  unfold finiteEventMass pushFiniteMass
  have h (a : A) :
    (if E a then (∑ q : Q, if f q = a then μ q else 0) else 0) =
      ∑ q : Q, if f q = a then (if E a then μ q else 0) else 0 :=
    by
    by_cases he : E a
    · simp [he]
    · simp [he]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp

/-- The XOR union bound keeps the local output dependence unrestricted. -/
theorem finite_xor_error {Q I : Type*} [Fintype Q] [Fintype I] (μ : Q → ℝ) (hμ : ∀ q, 0 ≤ μ q)
    (c : I → Bit) (v : I → Bit) (out : Q → I → Bit) :
    finiteEventMass μ (fun q => (∑ i, c i * out q i) ≠ ∑ i, c i * v i) ≤
      ∑ i, finiteEventMass μ (fun q => out q i ≠ v i) :=
  by
  classical
  unfold finiteEventMass
  rw [sum_comm]
  apply sum_le_sum
  intro q _
  by_cases h : (∑ i, c i * out q i) ≠ ∑ i, c i * v i
  · have H : ∃ i, out q i ≠ v i := by
      by_contra he
      push Not at he
      apply h
      exact sum_congr rfl fun i _ => congrArg (c i * ·) (he i)
    obtain ⟨i, hi⟩ := H
    dsimp only
    rw [ite_eq_left h]
    have e :=
      single_le_sum (f := fun j : I =>
        @ite ℝ (out q j ≠ v j) (Classical.propDecidable _) (μ q) 0)
        (fun _ _ => by split <;> [exact hμ q; exact le_rfl]) (mem_univ i)
    rwa [ite_eq_left hi] at e
  · dsimp only
    rw [ite_eq_right h]
    exact sum_nonneg (fun _ _ => by split <;> [exact hμ q; exact le_rfl])

theorem finiteEventMass_nonneg {Q : Type*} [Fintype Q] (μ : Q → ℝ) (hμ : ∀ q, 0 ≤ μ q)
    (E : Q → Prop) : 0 ≤ finiteEventMass μ E := by
  exact sum_nonneg (fun q _ => by split <;> [exact hμ q; exact le_rfl])

end
end U1.OpenFace
