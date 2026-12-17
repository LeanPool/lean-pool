/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Linear.NativeRankQuotientOrbit

/-! # Product Polynomial Maps -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct

namespace NilpotentLieFiltration

theorem piRealOrbit_projection_log {ι σ : Type*} [Fintype ι]
    {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}
    (F : ∀ i, NilpotentLieFiltration (L i) s) {w : σ → ℕ}
    (g : ∀ i, (F i).realification.PolynomialOrbit w) (a : ι) :
    VectorPolynomial.map ((realificationLieHom (liePiEval a)).toLinearMap.restrictScalars ℚ)
      (piRealOrbit F g).log = (g a).log := by
  classical
  apply coefficients.injective
  ext α
  simp only [coefficients_map, piRealOrbit, polynomialOrbitOfLog_log, map_sum,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single a]
  · exact realProductSingle_projection a _
  · intro j _ hja
    exact realProductSingle_projection_ne (Ne.symm hja) _
  · simp

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) (f : κ → ι)

/-- Send a coordinate of the restricted product to its index in the full product. -/
noncomputable def productRestrictionIndex
    (k : Fin (Fintype.card (Σ j : κ, Fin (d (f j))))) :
    Fin (Fintype.card (Σ i, Fin (d i))) :=
  let z := (Fintype.equivFin (Σ j : κ, Fin (d (f j)))).symm k
  Fintype.equivFin (Σ i, Fin (d i)) ⟨f z.1, z.2⟩

theorem productRestriction_layers (j : ℕ) (x : ∀ i, L i)
    (hx : x ∈ (pi D).filtration.layer j) :
    liePiMap (fun k => liePiEval (R := ℚ) (f k)) x ∈ (pi (fun k => D (f k))).filtration.layer
      j := by
  apply (mem_pi_layer (fun k => (D (f k)).filtration) j _).mpr
  intro k
  exact (mem_pi_layer (fun i => (D i).filtration) j x).mp hx (f k)

theorem productRestriction_lattice :
    (pi D).lattice ≤ (pi (fun j => D (f j))).lattice.comap
      (mapOfSteps (hL := (pi D).filtration.lowerCentralSeries_eq_bot)
        (hM := (pi (fun j => D (f j))).filtration.lowerCentralSeries_eq_bot)
        (liePiMap (fun j => liePiEval (R := ℚ) (f j)))) := by
  intro x hx
  apply (mem_piBCHSubgroup _ _ _).mpr
  intro j
  exact (mem_piBCHSubgroup _ _ x).mp hx (f j)

theorem productRestriction_realLattice (x : (pi D).RealGroup) (hx : x ∈ (pi D).realLattice) :
    realificationMap (hnil := (pi D).filtration.lowerCentralSeries_eq_bot)
      (hM := (pi (fun j => D (f j))).filtration.lowerCentralSeries_eq_bot)
      (liePiMap (fun j => liePiEval (R := ℚ) (f j))) x ∈ (pi (fun j => D (f j))).realLattice :=
  realificationMap_subgroup _ _ _ (productRestriction_lattice D f) hx

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
