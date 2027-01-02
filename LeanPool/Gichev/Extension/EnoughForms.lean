/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Basis
public import LeanPool.Gichev.Extension.UnitSystem

/-!
# Independent harmonic forms of a given degree
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Angular Cartesian

variable {n : ℕ}

lemma ortho_independent (n : ℕ) : LinearIndependent ℝ (basisForm (n:=n)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro v hv
  have H := (asExpansion v).polar.unique (by
    intro z hz t
    rw [Expansion.polar_value, ←basis_sum v (Set.Ioo_subset_Icc_self hz), hv, map_zero])
  have nz (i j : ℕ) : base i j ≠ 0 := by
    intro e
    exact base_endpoint i j (by rw [e];simp)
  obtain ⟨a, b, c⟩ := H
  rintro (_|⟨i, (_|_)⟩)
  · exact Polynomial.C_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (nz n 0))
  · exact Polynomial.C_eq_zero.mp ((mul_eq_zero.mp (c i)).resolve_right
      (show q i ≠ 0 from nz _ _))
  exact Polynomial.C_eq_zero.mp ((mul_eq_zero.mp (b i)).resolve_right
    (show q i ≠ 0 from nz _ _))

theorem enough (n : ℕ) (A : Set Form) (hf : A.Finite) (h : A.ncard < 2 * n + 1) :
    ∃ p, Harmonic n p ∧ p ∉ Submodule.span ℝ A := by
  classical
  let : Fintype A := hf.fintype
  by_contra! hno
  have incl : Submodule.span ℝ (Set.range (basisForm (n:=n))) ≤ Submodule.span ℝ A :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩;exact hno _ (basis_harmonic i))
  let : Module.Finite ℝ (Submodule.span ℝ A) := Module.Finite.span_of_finite ℝ hf
  have B := (Submodule.finrank_mono incl).trans (finrank_span_le_card A (R:=ℝ))
  rw [finrank_span_eq_card (ortho_independent n)] at B
  have W : Fintype.card (Index n) = 2 * n + 1 := by simp [Index, mul_comm]
  rw [W] at B
  have D : A.ncard = A.toFinset.card := by simp
  rw [D] at h
  exact h.not_ge B

end SplitRoots.Joint
end
