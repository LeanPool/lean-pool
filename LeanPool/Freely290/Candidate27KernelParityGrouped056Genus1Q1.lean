/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelParityGrouped056Genus1Classes
public import LeanPool.Freely290.Candidate27KernelParityGrouped056Genus1Frames

/-! # Candidate 27 kernel parity grouped 056 genus 1 q1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelParityGrouped056Genus1Q1Supports :
    GroupedCosetSupports (detSeventyFourFamilySources 1)
      candidate27KernelParityGrouped056Genus1Frames 1
      candidate27KernelParityGrouped056Genus1Factor1Classes :=
  by
  intro n x _
  refine ⟨1023, ?_, ?_⟩
  · rw [Nat.mod_one]
    decide +kernel
  · intro i hi
    apply decide_eq_true
    intro a
    exact one_dvd _

end Freely290
