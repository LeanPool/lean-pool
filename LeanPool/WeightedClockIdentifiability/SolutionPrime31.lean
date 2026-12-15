/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.InterfacePrime31
public import LeanPool.WeightedClockIdentifiability.C109Prime31PhysicalPair

/-! Solution Prime31 for the selected C109 scope. -/

@[expose] public section

noncomputable section

namespace C109VenuePrime31

open CXS6106n.ObservationSeparation
open C109DRE20.Compatible31PhysicalQx C109DRE20.Compatible31NumeratorSources
open C109DRE20.Compatible31JointPairNecessity C109DRE20.Compatible31PhysicalQuadratics
open C109DRE21.Prime31Data C109DRE21.Prime31Rows

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

private def sourceModel (m : Model n E) : CXS6106n.ActualTwoPort29.PhysicalTwoPort n E :=
  ⟨m.src, m.dst, m.f, m.r, m.θ, m.cell, m.w, m.fpos, m.rpos, m.θpos, m.connected,
    m.cell_injective, m.w_injective, m.tails, m.heads⟩

private theorem raw1_source (code : ℕ) :
    C109VenuePrime31.rawLevel1 code = C109DRE21.Prime31Data.rawLevel1 code := by
  rcases code with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | code <;> rfl

private theorem raw2_source (code : ℕ) :
    C109VenuePrime31.rawLevel2 code = C109DRE21.Prime31Data.rawLevel2 code := by
  rcases code with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | code <;> rfl

private theorem sourceCompatible (m : Model n E) (hc : compatiblePRIME31 m) :
    Compatible31 PRIME31 (sourceModel m) :=
  ⟨hc.1, fun F => (hc.2.1 F.val F.property).trans (raw1_source _),
    fun F => (hc.2.2 F.val F.property).trans (raw2_source _)⟩

local notation "acceptedA23" => C109DRE21.Prime31Recovery.A23
local notation "acceptedB23" => C109DRE21.Prime31Recovery.B23

private theorem b23_display : acceptedB23 = literalB23 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C109DRE21.Prime31Recovery.B23, literalB23, rationalMatrix,
      C109DRE21.Prime31Recovery.u0, x0, q0, z0, rootX, rootQ, rootZ,
      y, c0, residualR, residualZ, diag, prod, dataA, dataB]

private theorem a23_display : acceptedA23 = literalA23 := by
  ext i j
  change acceptedB23 i j + gap primeData i *
    C109DRE21.Prime31Recovery.potential23 j / C109DRE21.Prime31Recovery.potential23 i =
      literalA23 i j
  rw [b23_display]
  fin_cases i <;> fin_cases j <;>
    norm_num [literalA23, literalB23, gap, C109DRE21.Prime31Recovery.potential23,
      C109DRE21.Prime31Recovery.r0, C109DRE21.Prime31Recovery.v0]

universe u

/-- C109 v0.4, §7 and Appendix G (Table 2), the conditional literal PRIME31 inverse.
Every compatible physical model has the source-oriented pair. Compatible-model
existence and identification for a different observation table are separate. -/
theorem compatible_PRIME31_unique23
    {n : ℕ} {E : Type u} [Fintype E] [DecidableEq E] (m : Model n E)
    (hc : compatiblePRIME31 m) : responseA m = literalA23 ∧ responseB m = literalB23 := by
  have result := C109DRE21.Prime31Closure.compatible_PRIME31_unique23
    (sourceModel m) (sourceCompatible m hc)
  exact ⟨result.1.trans a23_display, result.2.trans b23_display⟩

end C109VenuePrime31
