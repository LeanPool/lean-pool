/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.OrbitNet.Coefficient
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AdaptedPolynomialSubstitution

/-! # Polynomial sequences on an arbitrary fixed filtered quotient -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.OrbitNet

variable {V ι : Type*} [LieRing V] [LieAlgebra ℚ V] [Module ℝ V] {s : ℕ}
  (G : NilpotentLieFiltration V s) (Γ : Subgroup G.Group)

/-- Polynomial orbit in one variable of weight one. -/
abbrev Orbit := G.PolynomialOrbit (fun _ : Unit => 1)

/-- Value of the orbit at time `t` projected modulo the lattice. -/
def point (g : Orbit G) (t : ℤ) : G.Group ⧸ Γ :=
  QuotientGroup.mk (G.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => t) g)

/-- The quotient has a bounded representative in polynomial coefficient
coordinates, with the same values at all integer times. -/
def Reduction (e : Module.Basis ι ℝ V) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ g : Orbit G, ∃ g' : Orbit G,
      (∀ t : ℤ, point G Γ g' t = point G Γ g t) ∧
      ∀ α : Unit →₀ ℕ, ∀ i : ι, |e.repr (coefficients g'.log α) i| ≤ M

/-- Pullback of the observable along the exponential chart followed by
the quotient projection. -/
def chart (F : G.Group ⧸ Γ → ℂ) (x : V) : ℂ :=
  F (QuotientGroup.mk (⟨x⟩ : G.Group))

theorem chart_labels [Finite ι] (e : Module.Basis ι ℝ V) (F : G.Group ⧸ Γ → ℂ)
    (hr : Reduction G Γ e) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hF : ∀ x y : V, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |e.repr x i| ≤ B) → (∀ i, |e.repr y i| ≤ B) →
      (∀ i, |e.repr x i - e.repr y i| ≤ ε) →
      ‖chart G Γ F x - chart G Γ F y‖ ≤ A * B ^ r * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1 / η)) ∧
        ∃ code : Orbit G → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖F (point G Γ x t) - F (point G Γ y t)‖ ≤ η := by
  let _ := Fintype.ofFinite ι
  obtain ⟨M, hM, hrep⟩ := hr
  refine labels_of_representatives (s := s) e (fun g t => F (point G Γ g t))
    (chart G Γ F) hA r hF hM ?_
  intro g
  obtain ⟨g', he, hcoeff⟩ := hrep g
  refine ⟨g'.log, g'.degreeLE, ?_, hcoeff⟩
  intro t
  exact congrArg F (he t).symm

end Chowla.OrbitNet
