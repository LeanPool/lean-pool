/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Rigidity
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Reduction
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Pinch

/-! Conditional reduction of the theorem to finite ribbon constructions and
the boundary lemma. The constructions and surgery are explicit hypotheses. -/

@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
open Monoid

variable {G : Type*} [Group G] {m : ℕ} {rows : Fin m → Row G m}

/-- A word realized before cancellation still has a nonempty outer list. -/
def Realized (rows : Fin m → Row G m) (x : Word G m) : Prop :=
  ∃ (D V : Type) (_ : Fintype D) (_ : Fintype V) (M : MarkedDiagram rows D V),
    M.outer ≠ [] ∧ M.value = x

/-- The six operations needed to read the inductive normal-closure witness. -/
structure Constructions (rows : Fin m → Row G m) : Prop where
  pos : ∀ i, Realized rows (rows i).word
  neg : ∀ i, Realized rows (rows i).word⁻¹
  mul : ∀ {x y}, Realized rows x → Realized rows y → Realized rows (x * y)
  conjCoefficient : ∀ (a : G) {x}, Realized rows x →
    Realized rows (Coprod.inl a * x * (Coprod.inl a)⁻¹)
  conjGenerator : ∀ (j : Fin m) {x}, Realized rows x →
    Realized rows (Coprod.inr (FreeGroup.of j) * x * (Coprod.inr (FreeGroup.of j))⁻¹)
  conjInverse : ∀ (j : Fin m) {x}, Realized rows x →
    Realized rows ((Coprod.inr (FreeGroup.of j))⁻¹ * x * Coprod.inr (FreeGroup.of j))

theorem Constructions.realize (ops : Constructions rows) {x : Word G m}
    (h : NonemptyProduct (fun i => (rows i).word) x) : Realized rows x := by
  induction h with
  | pos i => exact ops.pos i
  | neg i => exact ops.neg i
  | mul _ _ hx hy => exact ops.mul hx hy
  | conjCoefficient a _ ih => exact ops.conjCoefficient a ih
  | conjGenerator j _ ih => exact ops.conjGenerator j ih
  | conjInverse j _ ih => exact ops.conjInverse j ih

/-- This is the only consequence of the boundary theorem needed for surgery. -/
def OneCorner (rows : Fin m → Row G m) : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] (C : ClosedDiagram rows D V),
    C.ribbon.Connected → C.ribbon.Planar → ∀ (u : D → G) (p : D),
      (∀ d, d ≠ p → C.ribbon.coeff d = u (C.ribbon.θ d) * (u (C.ribbon.σ d))⁻¹) →
      C.ribbon.coeff p = u (C.ribbon.θ p) * (u (C.ribbon.σ p))⁻¹

theorem Boundary.oneCorner (hb : Boundary rows) : OneCorner rows := by
  intro D V _ _ C hc hp u p hu
  exact C.corner_rigidity hb hc hp u p hu

/-- A local surgery, on the same finite types. The two erased darts may
remain isolated. No assumption on the value being a coefficient is made. -/
def Cap (rows : Fin m → Row G m) : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] (M : MarkedDiagram rows D V)
    (pre post : List D) (x y : D), M.outer = pre ++ x :: y :: post →
      M.ribbon.σ x = y → M.ribbon.color x = M.ribbon.color y →
      M.ribbon.coeff x = 1 → M.ribbon.sign y = -M.ribbon.sign x →
      ∃ N : MarkedDiagram rows D V, N.outer = pre ++ post ∧ N.value = M.value

variable {D V : Type}

theorem MarkedDiagram.adjacent (M : MarkedDiagram rows D V)
    {pre post : List D} {x y : D} (h : M.outer = pre ++ x :: y :: post) :
    M.ribbon.σ x = y := by
  have hc := M.circle
  rw [h] at hc
  simp only [List.append_assoc, List.cons_append] at hc
  change ((M.marker :: pre) ++ x :: y :: (post ++ [M.marker])).IsChain _ at hc
  exact (List.isChain_append_cons_cons.mp hc).2.1

/-- The cancellation induction depends only on the local cap operation. -/
theorem MarkedDiagram.coefficient_eq_one [Finite D] [Finite V]
    (M : MarkedDiagram rows D V) (cap : Cap rows) (g : G) (he : M.value = Coprod.inl g) :
    g = 1 := by
  let := Fintype.ofFinite D
  let := Fintype.ofFinite V
  let := Fintype.ofFinite D
  let := Fintype.ofFinite V
  suffices ∀ n : ℕ, ∀ N : MarkedDiagram rows D V,
      N.outer.length = n → N.value = Coprod.inl g → g = 1 from this _ M rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N hn hv
    by_cases h : N.outer = []
    · apply (Coprod.inl_injective (N := FreeGroup (Fin m)))
      rw [map_one, ← hv, N.value_empty h]
    obtain ⟨pre, post, x, y, hl, hcol, hx, hy⟩ :=
      Pinch.marked_pinch N.ribbon.color N.ribbon.sign N.ribbon.coeff N.outer h N.unit
        (N.ribbon.coeff N.marker) g hv
    obtain ⟨N', hl', hv'⟩ := cap D V N pre post x y hl (N.adjacent hl) hcol hx hy
    refine ih N'.outer.length ?_ N' rfl (hv'.trans hv)
    simp only [hl, hl', List.length_append, List.length_cons] at hn ⊢
    omega

/-- The theorem for explicit row representatives, conditional on exactly
the realization operations, cap construction and boundary theorem. -/
theorem target_of_boundary (rows : Fin m → Row G m) (ops : Constructions rows)
    (surgery : OneCorner rows → Cap rows)
    (boundary : (∀ i j, exponent (rows i).word j = if i = j then 1 else 0) →
      Boundary rows) :
    target (fun i => (rows i).word) := by
  apply (target_iff_nonemptyProduct _).mpr
  intro hw g hg
  obtain ⟨D, V, fD, fV, M, _, he⟩ := ops.realize hg
  exact M.coefficient_eq_one (surgery (boundary hw).oneCorner) g he

end IdentitySystem.Diagrams
