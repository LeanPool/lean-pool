/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.CycleReference.OcPulseMemory
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CycleReference.OcHStar
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CycleReference.OcPi
public import Mathlib.Topology.Instances.Matrix

/-! The reference flux `J = 𝐉_m^ν`, the averaged flux of display (1.16) of the paper. -/

@[expose] public section

namespace AVRegularity

/-- `J(t) = ν I + μ H_* ∑_{k odd} p_k(t) M_k(t) Π_k` (display (1.16) of the paper; all sums run
over odd slots). At each `t` at most one odd pulse is active, so the sum is finite. -/
noncomputable def ocRefFlux (α q : ℝ) (Λ : ℕ) (ζ : ℝ → ℝ) (m : ℕ) (ν t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ν • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (ocMu q Λ m ν * ocHStar α q Λ m ν) •
      ∑' k : {k : ℤ // Odd k},
        (ocPulse α q Λ ζ m k.val t * ocPulseMemory α q Λ ζ m ν k.val t) • ocPi k

end AVRegularity
