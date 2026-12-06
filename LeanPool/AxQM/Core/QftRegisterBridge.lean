/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/- Lean Pool ported this file to its pinned dependencies and module paths. -/

module

public import LeanPool.AxQM.Core.QuditPowTower
public import LeanPool.AxQM.Postulates.API.QftGateEvolution
public import LeanPool.AxQM.Postulates.API.SystemIsoComm
public import LeanPool.AxQM.Postulates.API.LeftPairGate

/-!
# The quantum Fourier transform on a qubit tower

The register identification `quditPowTower n` transports the QFT on a register of dimension
`2^(n+1)` to a tower of `n+1` qubits. The same identification transports the Figure 5.1 circuit
and intertwines the actions on pure states. For the computational-basis expansion, see
`LeanPool/AxQM/Core/QftTowerBasis.lean`.
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

noncomputable section

namespace AxQM

/-- **The quantum Fourier transform transported onto the qubit tower.** The QFT
`qftEvolution (2ⁿ⁺¹)` of the single register `qudit (2ⁿ⁺¹)`, carried onto the right-nested
`(n+1)`-qubit control tower
`qtower n qubit` along the register bridge `quditPowTower n`. This is the QFT as an `Evolution` on
the tensor register the whole-circuit measured-QFT reduction (Problem 5.2) operates over. -/
def qftTowerEvolution (n : ℕ) : Evolution (qtower n qubit) :=
  Evolution.congr (quditPowTower n) (qftEvolution (2 ^ (n + 1)))

/-- **The transported QFT is the transported Figure 5.1 circuit.** `qftTowerEvolution n` equals the
transport of the wire-addressed gate composition `qftCircuitEvolution (n+1)` (Hadamards,
controlled-`Rₖ` rotations, swap layer), because on the single register the two agree
(`qftEvolution_eq_qftCircuitEvolution`). This is the form the wire-addressed reduction
rewrites gate by gate. -/
theorem qftTowerEvolution_eq_congr_qftCircuitEvolution (n : ℕ) :
    qftTowerEvolution n = Evolution.congr (quditPowTower n) (qftCircuitEvolution (n + 1)) := by
  rw [qftTowerEvolution, qftEvolution_eq_qftCircuitEvolution]

/-- **The register bridge intertwines the two QFTs.** Running the transported QFT
`qftTowerEvolution n` on a transported input `Φ ψ` equals transporting the single-register QFT
output `Φ (qftEvolution (2ⁿ⁺¹) ψ)` (`Φ = quditPowTower n`): the transported operator genuinely *is*
the quantum Fourier transform read through the register identification, not merely some unitary on
the tower. The specialisation of `Evolution.congr_evolvePure_congr` to the QFT and the bridge. -/
theorem qftTowerEvolution_evolvePure_congr (n : ℕ) (ψ : PureState (qudit (2 ^ (n + 1)))) :
    (qftTowerEvolution n).evolvePure (PureState.congr (quditPowTower n) ψ)
      = PureState.congr (quditPowTower n) ((qftEvolution (2 ^ (n + 1))).evolvePure ψ) :=
  Evolution.congr_evolvePure_congr (quditPowTower n) (qftEvolution (2 ^ (n + 1))) ψ

end AxQM
