/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Balance
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Solution

/-!
# Exact specialization of the nonsingular systems theorem

The full statement is recorded here to explain the reduction to the
identity matrix. The unconditional proof in WhiteheadDirect.IdentityBridge
uses only the formalized identity case.
-/

@[expose] public section

open CyclicTowers.Presentation
namespace WhiteheadDirect

noncomputable section
variable {G : Type} [Group G] {m n : ℕ}

/-- Every equation is evaluated in the very same overgroup, with the
same values for all variables. -/
def SimultaneousSolution (w : Fin m → Equation G (Fin n)) : Prop :=
  ∃ (H : Type) (_ : Group H) (f : G →* H) (x : Fin n → H),
    Function.Injective f ∧
      ∀ i, Monoid.Coprod.lift f (FreeGroup.lift x) (w i) = 1

theorem solution_iff_injective (w : Fin m → Equation G (Fin n)) :
    SimultaneousSolution w ↔ Function.Injective (solutionMap w) := by
  constructor
  · rintro ⟨H,_,f,x,hf,hx⟩
    let e := Monoid.Coprod.lift f (FreeGroup.lift x)
    have hle : Subgroup.normalClosure (Set.range w) ≤ e.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i,rfl⟩
      exact hx i
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply le_bot_iff.mp
    intro g hg
    rw [Subgroup.mem_bot]
    apply hf
    rw [map_one]
    have h : e (Monoid.Coprod.inl g) = 1 :=
      hle ((solutionMap_eq_one w g).mp (MonoidHom.mem_ker.mp hg))
    simpa [e] using h
  · exact IdentitySystem.solution_of_injective w

/-- The rational exponent matrix of a finite system of equations. -/
def exponentRows (w : Fin m → Equation G (Fin n)) (i : Fin m) (j : Fin n) : ℚ :=
  ((exponent j (w i)).toAdd : ℚ)

/-- Howie's conjecture for finite systems over small groups. -/
def Howie : Prop :=
  ∀ (G : Type) [Group G] (m n : ℕ) (w : Fin m → Equation G (Fin n)),
    LinearIndependent ℚ (exponentRows w) → SimultaneousSolution w

theorem identity_rows_independent (w : Fin m → Equation G (Fin m))
    (h : ∀ i j, exponent j (w i) = Multiplicative.ofAdd (if i = j then 1 else 0)) :
    LinearIndependent ℚ (exponentRows w) := by
  have hr : exponentRows w = ⇑(Pi.basisFun ℚ (Fin m)) := by
    funext i j
    rw [exponentRows,h,Pi.basisFun_apply,Pi.single_apply]
    by_cases hij : i = j <;> simp [hij,eq_comm]
  rw [hr]
  exact (Pi.basisFun ℚ (Fin m)).linearIndependent

theorem Howie.identity (h : Howie) (G : Type) [Group G] : IdentityInjectivity G := by
  intro m _ w hw
  exact (solution_iff_injective w).mp (h G m m w (identity_rows_independent w hw))

theorem Howie.coefficients (h : Howie) : Coefficients :=
  coefficients_of_all h.identity

end
end WhiteheadDirect
