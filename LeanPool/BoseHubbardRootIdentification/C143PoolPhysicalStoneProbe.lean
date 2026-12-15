/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143PoolStoneAdapterProbe
public import LeanPool.BoseHubbardRootIdentification.C143DrivenRealization

/-! Apply the stock Stone adapter to the literal C143 occupation Hamiltonian. -/

@[expose] public section

noncomputable section

open scoped LinearPMap

namespace AbPhLean.C143Pool

open C143OccupationHilbert C143DrivenDomain

variable {V : Type*} [Fintype V]

/-- The exact unbounded Bose–Hubbard Hamiltonian is the prescribed operator. -/
def physicalStone (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (β : ℂ) : StoneAdapter (drivenHamiltonian G J U hJ hU β) :=
  StoneAdapter.ofSelfAdjoint (drivenHamiltonian_selfAdjoint G J U hJ hU β)

/-- The signed unitary group on the original completed occupation space. -/
def physicalPropagator (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (β : ℂ) (t : ℝ) : Hilbert V ≃ₗᵢ[ℂ] Hilbert V :=
  (physicalStone G J U hJ hU β).schrodinger t

/-- The original unbounded operator, on its original domain, generates the stock group. -/
theorem physicalPropagator_hasDerivAt (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (x : (drivenHamiltonian G J U hJ hU β).domain)
    (t : ℝ) : HasDerivAt (fun s : ℝ => physicalPropagator G J U hJ hU β s (x : Hilbert V))
      ((-Complex.I) • physicalPropagator G J U hJ hU β t (drivenHamiltonian G J U hJ hU β x)) t :=
  (physicalStone G J U hJ hU β).hasDerivAt_schrodinger x t

end AbPhLean.C143Pool
