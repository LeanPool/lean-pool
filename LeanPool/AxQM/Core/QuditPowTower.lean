/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/- Lean Pool ported this file to its pinned dependencies and module paths. -/

module

public import LeanPool.AxQM.Core.MultiControlledReduction
public import LeanPool.AxQM.Postulates.API.QuditDimCongr
public import LeanPool.AxQM.Postulates.API.QuditTensorFactor
public import LeanPool.AxQM.Postulates.API.SystemIsoComm

/-!
# Qudit registers encoded as qubit towers

The fixed big-endian product basis identifies a register of dimension `2^(n+1)` with a
right-nested tower of `n+1` qubits. The successor lemma computes how the isomorphism splits
a computational-basis state into its leading qubit and remaining register state.
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

noncomputable section

namespace AxQM

/-- **The qudit-to-tower register bridge** `qudit (2ⁿ⁺¹) ≃ₛ qtower n qubit`: the system isomorphism
identifying the `2ⁿ⁺¹`-level register with the right-nested `(n+1)`-qubit control tower
`qtower n qubit`. Built by induction on
`n`: the base `qudit (2¹) = qubit = qtower 0 qubit` is the identity, and each step peels the leading
qubit off the front with the tensor-factorisation iso `quditProdIso 2 (2ⁿ⁺¹)` — after the
`quditDimCongr` cast reconciling `2ⁿ⁺² = 2·2ⁿ⁺¹` (`pow_succ'`) — then tensors the identity on that
qubit with the tail bridge. Its action on the computational basis peels wire by wire
(`quditPowTower_congr_quditBasis_succ`). -/
def quditPowTower : (n : ℕ) → (qudit (2 ^ (n + 1))) ≃ₛ (qtower n qubit)
  | 0 => QSystem.Iso.refl qubit
  | n + 1 =>
      (quditDimCongr (pow_succ' 2 (n + 1))).trans
        ((quditProdIso 2 (2 ^ (n + 1))).trans
          ((QSystem.Iso.refl qubit).tmul (quditPowTower n)))

/-- Base unfolding of the register bridge: the single-qubit register `qudit (2¹)` is
`qtower 0 qubit` under the identity. -/
@[simp] theorem quditPowTower_zero : quditPowTower 0 = QSystem.Iso.refl qubit := rfl

/-- Step unfolding of the register bridge: cast `2ⁿ⁺² = 2·2ⁿ⁺¹`, peel the leading qubit with
`quditProdIso 2 (2ⁿ⁺¹)`, then tensor the identity on that qubit with the tail bridge. -/
theorem quditPowTower_succ (n : ℕ) :
    quditPowTower (n + 1)
      = (quditDimCongr (pow_succ' 2 (n + 1))).trans
          ((quditProdIso 2 (2 ^ (n + 1))).trans
            ((QSystem.Iso.refl qubit).tmul (quditPowTower n))) :=
  rfl

/-- **Basis peel for the register bridge.** On a computational-basis ket the bridge splits off the
leading (most-significant) qubit: writing the register index big-endian as `x·2ⁿ⁺¹ + y`
(`finProdFinEquiv (x, y)`, cast into `Fin (2ⁿ⁺²)`), the transported state is `|x⟩ ⊗ Φₙ |y⟩` with
`Φₙ = quditPowTower n` the tail bridge and `x : Fin 2` the leading bit. The recursive
computational-basis correctness of `quditPowTower`, obtained by feeding the tensor-factorisation
action `quditProdIso_congr_quditBasis` through the successor unfolding. -/
theorem quditPowTower_congr_quditBasis_succ (n : ℕ) (x : Fin 2) (y : Fin (2 ^ (n + 1))) :
    PureState.congr (quditPowTower (n + 1))
        (quditBasis ((finCongr (pow_succ' 2 (n + 1))).symm (finProdFinEquiv (x, y))))
      = (quditBasis x).tmul (PureState.congr (quditPowTower n) (quditBasis y)) := by
  -- Unfold one step, then push `PureState.congr` through the three iso factors using their action
  -- lemmas. `erw` is needed for the `congr_trans` steps: the composite's codomain
  -- `qubit ⊗ qtower n qubit` is only *definitionally* `qtower (n+1) qubit`, so keyed `rw` matching
  -- of the shared system metavariable fails; `rfl` closes the final `qudit 2` vs `qubit` defeq.
  rw [quditPowTower_succ]
  erw [PureState.congr_trans, quditDimCongr_congr_quditBasis, Equiv.apply_symm_apply,
    PureState.congr_trans, quditProdIso_congr_quditBasis, PureState.congr_tmul,
    PureState.congr_refl]
  rfl

end AxQM
