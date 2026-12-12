/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkActionWordTable
import Mathlib.Tactic.FinCases

/-! # C173 Native Spring Seven Clock Table -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43

/-- One immediate monomial in one actual vertex slot of the original
eight-times-temperature-scaled quartic action. -/
structure NativeSpringClockTerm where
  /-- The actual endpoint or bulk clock of this monomial. -/
  kind : VertexKind
  /-- The degree of the bright factor in this monomial. -/
  brightDegree : ℕ
  /-- The matrix or identity flags of the original dark legs. -/
  flags : List (Fin 2)
  /-- The scalar coefficient of this original clock monomial. -/
  coefficient : ℝ

/-- The clock-monomial expansion of each of the seven original action rows. -/
def nativeSpringRowClockTerms (α T : ℝ) : Fin 7 → List NativeSpringClockTerm :=
  ![[⟨.endpointZero, 2, [0, 0], 6⟩],
    [⟨.endpointZero, 1, [0, 0, 0], 4⟩],
    [⟨.endpointHorizon, 2, [0, 0], 6⟩],
    [⟨.endpointHorizon, 1, [0, 0, 0], 4⟩],
    [⟨.force, 2, [0, 1], 12⟩, ⟨.force, 2, [0, 0], 12 * α⟩],
    [⟨.force, 1, [0, 0, 1], 12⟩, ⟨.force, 1, [0, 0, 0], 4 * α⟩],
    [⟨.endpointZero, 0, [0, 0, 0, 0], 1⟩, ⟨.endpointHorizon, 0, [0, 0, 0, 0], 1⟩,
     ⟨.force, 0, [0, 0, 0, 1], 4⟩, ⟨.trace, 0, [0, 0], -12 * T⟩]]

/-- The exact physical meaning uses y/16 *inside* the same vertex clock
and the true site-labelled dark flag word. All later scaling is algebra. -/
def nativeSpringClockTermValue {H : ℝ≥0}
    (G : PairGraph) (α k : ℝ) (y : Call34.BrightPath H)
    (v : NativeSpringClockTerm) (z : StatePath Site H) : ℝ :=
  v.coefficient * ∑ i : Site, ∫ t, (y t/16) ^ v.brightDegree*
    nativeSpringDarkFlagWord G α k i v.flags t z ∂vertexTimeMeasure H v.kind

/-- Certified mode of elimination for each actual row. In row 4 both
polynomials are degree-two even force words; row 5 is degree-one odd. -/
theorem native_spring_native_clock_table_member {α T : ℝ} (i : Fin 7)
    (s : NativeSpringClockTerm) (h : s ∈ nativeSpringRowClockTerms α T i) :
    (i.val < 4 → s.kind = .endpointZero ∨ s.kind = .endpointHorizon) ∧
    (i = 6 → s.brightDegree = 0) ∧
    (i = 4 → s.kind = .force ∧ s.brightDegree = 2 ∧ s.flags.length % 2 = 0) ∧
    (i = 5 → s.kind = .force ∧ s.brightDegree = 1 ∧ s.flags.length % 2 = 1) := by
  fin_cases i
  · change s ∈ ([⟨.endpointZero, 2, [0, 0], 6⟩] : List NativeSpringClockTerm) at h
    have e := List.mem_singleton.mp h
    subst s
    decide
  · change s ∈ ([⟨.endpointZero, 1, [0, 0, 0], 4⟩] : List NativeSpringClockTerm) at h
    have e := List.mem_singleton.mp h
    subst s
    decide
  · change s ∈ ([⟨.endpointHorizon, 2, [0, 0], 6⟩] : List NativeSpringClockTerm) at h
    have e := List.mem_singleton.mp h
    subst s
    decide
  · change s ∈ ([⟨.endpointHorizon, 1, [0, 0, 0], 4⟩] : List NativeSpringClockTerm) at h
    have e := List.mem_singleton.mp h
    subst s
    decide
  · change s ∈ ([⟨.force, 2, [0, 1], 12⟩, ⟨.force, 2, [0, 0], 12 * α⟩] : List
    NativeSpringClockTerm) at h
    rcases List.mem_cons.mp h with e | h
    · subst s
      decide
    · have e := List.mem_singleton.mp h
      subst s
      simp
  · change s ∈ ([⟨.force, 1, [0, 0, 1], 12⟩, ⟨.force, 1, [0, 0, 0], 4 * α⟩] : List
    NativeSpringClockTerm) at h
    rcases List.mem_cons.mp h with e | h
    · subst s
      decide
    · have e := List.mem_singleton.mp h
      subst s
      simp
  · change s ∈ ([⟨.endpointZero, 0, [0, 0, 0, 0], 1⟩, ⟨.endpointHorizon, 0, [0, 0, 0, 0],
    1⟩, ⟨.force, 0, [0, 0, 0, 1], 4⟩, ⟨.trace, 0, [0, 0], -12 * T⟩] : List
    NativeSpringClockTerm) at h
    rcases List.mem_cons.mp h with e | h
    · subst s
      decide
    · rcases List.mem_cons.mp h with e | h
      · subst s
        decide
      · rcases List.mem_cons.mp h with e | h
        · subst s
          decide
        · have e := List.mem_singleton.mp h
          subst s
          simp

end C173.SpringBridge
