/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Coordinate
public import LeanPool.OrdinaryChowla.Subdirect.RealForm
public import LeanPool.OrdinaryChowla.Subdirect.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Alternatives for the subgroup on a compared edge -/

@[expose] public section
noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {K : LieSubalgebra ℚ (Bool → L)}

/-- Lie algebra homomorphism projecting to one of the two factors. -/
abbrev evaluate (L : Type*) [LieRing L] [LieAlgebra ℚ L] (i : Bool) :
    (Bool → L) →ₗ⁅ℚ⁆ L :=
  liePiEval (M:=fun _ : Bool => L) i

/-- Homomorphism from the Boolean product to the ordered pair of components. -/
def pair (L : Type*) [LieRing L] [LieAlgebra ℚ L] :
    (Bool → L) →ₗ⁅ℚ⁆ (L × L) :=
  LieHom.prod (evaluate L false) (evaluate L true)

theorem pair_inj : Function.Injective (pair L) := by
  intro x y h
  funext i
  cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem mem_pair (x : Bool → L) : (x false, x true) ∈ K.map (pair L) ↔ x ∈ K := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (show y = x from pair_inj (show pair L y = pair L x from hxy)) ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

theorem no_left (h : Excludes K) : ¬ LeftCenter (K.map (pair L)) := by
  intro hl
  apply h false
  intro x hx
  apply (mem_pair _).mp
  simpa using hl x hx

theorem no_right (h : Excludes K) : ¬ RightCenter (K.map (pair L)) := by
  intro hr
  apply h true
  intro x hx
  apply (mem_pair _).mp
  simpa using hr x hx

/-- The realified form vanishes on one projection of the subalgebra. -/
def Kills (K : LieSubalgebra ℚ (Bool → L)) (i : Bool) (χ : L →ₗ[ℚ] ℚ) : Prop :=
  ∀ x ∈ realificationLieSubalgebra K,
    realForm χ (realificationLieHom (evaluate L i) x) = 0

/-- The first projection agrees with the second after applying the specified automorphism. -/
def Identifies (K : LieSubalgebra ℚ (Bool → L)) (φ : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∀ x ∈ realificationLieSubalgebra K,
    realificationLieHom (evaluate L false) x =
      realificationLieHom φ.toLieHom (realificationLieHom (evaluate L true) x)

theorem kills_of_zero {i : Bool} {χ : L →ₗ[ℚ] ℚ} (h : ∀ x ∈ K, χ (x i) = 0) :
    Kills K i χ := by
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    change realForm χ (r ⊗ₜ[ℚ] x.val i) = 0
    rw [realForm_tmul, h _ x.property, Rat.cast_zero, mul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]

theorem identifies_of_graph {φ : L ≃ₗ⁅ℚ⁆ L}
    (h : Subdirect.Graph (K.map (pair L)) φ) : Identifies K φ := by
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    exact congrArg (fun z => r ⊗ₜ[ℚ] z)
      ((h _ _).mp ((mem_pair x.val).mpr x.property))
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem pair_alternatives (G : Geometry s d)
    (hcent : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (hp : 0 ≤ p) (hg : G.model.GeometryComplexityLE p)
    {K : LieSubalgebra ℚ (Bool → G.L)}
    (hK : Small (square G) K p) (he : Excludes K) :
    (∃ (i : Bool) (χ : G.L →ₗ[ℚ] ℚ), χ ≠ 0 ∧ Horizontal χ ∧
      (∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (p + 2) ^ 30) ∧ Kills K i χ) ∨
    (∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (p + 2) ^ 8) ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤
        (p + 2) ^ 8)) := by
  obtain ⟨v, hv, hv'⟩ := hK
  have hs : Submodule.span ℚ (Set.range ((pair G.L).toLinearMap ∘ v)) =
      (K.map (pair G.L)).toSubmodule := by
    rw [Set.range_comp, ← Submodule.map_span, hv]
    rfl
  have hh (i : Bool) (l) (j : Fin d) :
      rationalLogHeight (G.model.basis.repr (v l i) j) ≤ p := by
    rw [← proj_rat G]
    exact hv' _ _
  rcases log_alternatives (e:=G.model.basis) G.model.filtration.lowerCentralSeries_eq_bot
      hcent hp hg.1 hg.2.2.1 _ hs (hh false) (hh true) with
    ⟨χ, ⟨hne, hhor, hk⟩, hχ⟩ | hl | hr | ⟨φ, hφ, h₁, h₂⟩
  · left
    rcases hk with h|h
    · exact ⟨false, χ, hne, hhor, hχ, kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
    · exact ⟨true, χ, hne, hhor, hχ, kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
  · exact (no_left he hl).elim
  · exact (no_right he hr).elim
  · exact Or.inr ⟨φ, identifies_of_graph hφ, h₁, h₂⟩

end Chowla.Terminal
