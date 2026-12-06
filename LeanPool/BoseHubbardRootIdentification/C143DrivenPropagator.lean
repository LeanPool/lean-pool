/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143PoolPhysicalStoneProbe

/-! Constant-setting Schrödinger dynamics on the completed C143 occupation space. -/

@[expose] public section

noncomputable section

open scoped LinearPMap

namespace AbPhLean.C143DrivenDomain

open C143OccupationHilbert

universe u
variable {V : Type u} [Fintype V]

/-- Schrödinger evolution `e^(-it A(β))` with the manuscript's sign. -/
abbrev settingPropagator (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (β : ℂ) (t : ℝ) : Hilbert V ≃ₗᵢ[ℂ] Hilbert V :=
  C143Pool.physicalPropagator G J U hJ hU β t

/-- The actual evolution at zero time is the identity. -/
theorem settingPropagator_zero (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (ψ : Hilbert V) :
    settingPropagator G J U hJ hU β 0 ψ = ψ :=
  (C143Pool.physicalStone G J U hJ hU β).schrodinger_zero ψ

/-- The actual constant-setting orbit is continuous on each fixed initial vector. -/
theorem continuous_settingPropagator (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (ψ : Hilbert V) :
    Continuous (fun t : ℝ => settingPropagator G J U hJ hU β t ψ) :=
  (C143Pool.physicalStone G J U hJ hU β).continuous_schrodinger_orbit ψ

/-- The actual constant-setting evolution satisfies the group law and strong continuity. -/
theorem settingPropagator_group (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) :
    ((∀ ψ, settingPropagator G J U hJ hU β 0 ψ = ψ) ∧
      ∀ s t ψ, settingPropagator G J U hJ hU β (s + t) ψ =
        settingPropagator G J U hJ hU β s (settingPropagator G J U hJ hU β t ψ)) ∧
      ∀ ψ, Continuous (fun t : ℝ => settingPropagator G J U hJ hU β t ψ) :=
  ⟨⟨settingPropagator_zero G J U hJ hU β,
    (C143Pool.physicalStone G J U hJ hU β).schrodinger_add⟩,
    continuous_settingPropagator G J U hJ hU β⟩

/-- The stock group before time reversal has exactly the literal Stone generator and domain. -/
theorem settingPropagator_generator (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) :
    let stone := C143Pool.physicalStone G J U hJ hU β
    stone.group.stoneGenerator stone.isUnitary = drivenHamiltonian G J U hJ hU β := by
  dsimp only
  let stone := C143Pool.physicalStone G J U hJ hU β
  change stone.group.stoneGenerator stone.isUnitary = drivenHamiltonian G J U hJ hU β
  rw [stone.group.stoneGenerator_def, stone.generator_eq, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul]

end AbPhLean.C143DrivenDomain
