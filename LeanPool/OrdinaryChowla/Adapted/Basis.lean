/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.AdaptedBasisNilmanifold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A controlled change of basis for a fixed nilmanifold

The adapted basis uses the same index type as the original basis. The
rational and real Lie groups, lattices and filtrations remain unchanged.
-/

@[expose] public noncomputable section
open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}

/-- The index `n` allows the basis to be constructed first in the intrinsic
dimension and then taken in the original index type without transporting
the original model. -/
structure Control (D : RationalFilteredNilmanifold L s d) (p : ℝ) (n : ℕ) where
  /-- Rational basis adapted to the filtration and the lattice. -/
  basis : Basis (Fin n) ℚ L
  /-- Layer assigned to each basis vector, in nondecreasing order. -/
  weight : Fin n → ℕ
  sorted : Monotone weight
  central : IsCentralLieBasis basis
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (basis '' {i | j ≤ weight i})
  /-- Common integer controlling both lattice inclusions in the adapted coordinates. -/
  grid : ℕ
  grid_pos : 0 < grid
  inner : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates basis D.lattice
  outer : bchSubgroupCoordinates basis D.lattice ⊆ denominatorGrid grid
  grid_le : (grid : ℝ) ≤ exp ((p + 3) ^ 9)
  forward : ∀ i j, RationalHeightLE (D.basis.repr (basis i) j) ⌈exp p⌉₊
  backward : ∀ i j, RationalHeightLE (basis.repr (D.basis i) j)
    (rationalSolveHeight n ⌈exp p⌉₊)
  bracket : ∀ i j k, rationalLogHeight (lieStructureConstants basis i j k) ≤ (p + 3) ^ 11
  nonneg : 0 ≤ p
  original : D.GeometryComplexityLE p

theorem exists_control (D : RationalFilteredNilmanifold L s d)
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    Nonempty (Control D p d) := by
  have hr : finrank ℚ L = d := by rw [finrank_eq_card_basis D.basis, Fintype.card_fin]
  suffices Nonempty (Control D p (finrank ℚ L)) by rwa [hr] at this
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p + 1 := by
    rw [Fintype.card_fin]; linarith [hD.1]
  obtain ⟨b, w, N, hw, hc, hl, hb, hi, hs, hN, hN', hin, hout⟩ :=
    D.filtration.exists_adapted_basis_and_grid D.basis (fun i => D.layerBasis i)
      (fun i => (D.layerBasis i).span_eq) D.lattice (one_le_ceil_exp p) D.grid_pos
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.2 i j k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid (by linarith : 0 ≤ p + 1) hd (ceil_exp_le_exp_add_one hp)
      (hD.2.1.trans (exp_le_exp.mpr (by linarith)))
  have he : p + 1 + 2 = p + 3 := by ring
  rw [he] at hN' hs
  exact ⟨⟨b, w, hw, hc, hl, N, hN, hin, hout, hN', hb, hi,
    fun i j k => (rationalLogHeight_le_iff _ _).mpr (hs i j k), hp, hD⟩⟩

namespace Control

variable {D : RationalFilteredNilmanifold L s d} (A : Control D p d)

/-- The original filtration and lattice presented in the adapted basis. -/
def model : RationalFilteredNilmanifold L s d :=
  D.filtration.ofAdaptedBasis A.basis A.weight A.layers D.lattice A.grid A.grid_pos A.inner A.outer

theorem model_layers (j : ℕ) :
    A.model.filtration.layer j = Submodule.span ℚ (A.model.basis '' {i | j ≤ A.weight i}) :=
  A.layers j

theorem geometry : A.model.GeometryComplexityLE ((p + 3) ^ 11) := by
  have hp := A.nonneg
  have hb : 1 ≤ p + 3 := by linarith
  have h₁ : p + 3 ≤ (p + 3) ^ 11 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ 11 by decide)
  exact D.filtration.ofAdaptedBasis_geometry A.basis A.weight A.layers D.lattice
    A.grid A.grid_pos A.inner A.outer (by positivity) (by linarith [A.original.1])
    (A.grid_le.trans (exp_le_exp.mpr (pow_le_pow_right₀ hb (by decide)))) A.bracket

theorem forward_height (i j : Fin d) :
    rationalLogHeight (D.basis.repr (A.model.basis i) j) ≤ p + 1 :=
  rationalLogHeight_le_of_height (A.forward i j) (ceil_exp_le_exp_add_one A.nonneg)

theorem inverse_bound (A : Control D p d) :
    (rationalSolveHeight d ⌈exp p⌉₊:ℝ) ≤ exp ((p + 3) ^ 5) := by
  rw [show p + 3 = p + 1 + 2 by ring]
  exact rationalSolveHeight_le_budget d ⌈exp p⌉₊ (by linarith [A.nonneg])
    (by linarith [A.original.1]) (ceil_exp_le_exp_add_one A.nonneg)

theorem backward_height (i j : Fin d) :
    rationalLogHeight (A.model.basis.repr (D.basis i) j) ≤ (p + 3) ^ 5 :=
  rationalLogHeight_le_of_height (A.backward i j) A.inverse_bound

end Control
end Chowla.Adapted
