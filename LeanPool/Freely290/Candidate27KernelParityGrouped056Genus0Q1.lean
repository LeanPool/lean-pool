/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelParityGrouped056Genus0Classes
public import LeanPool.Freely290.Candidate27KernelParityGrouped056Genus0Frames

/-! # Candidate 27 kernel parity grouped 056 genus 0 q1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelParityGrouped056Genus0Q1Supports :
    GroupedCosetSupports (detSeventyFourFamilySources 0)
      candidate27KernelParityGrouped056Genus0Frames 1
      candidate27KernelParityGrouped056Genus0Factor1Classes :=
  by
  intro n x _
  refine ⟨65535, ?_, ?_⟩
  · rw [Nat.mod_one]
    decide +kernel
  · intro i hi
    apply decide_eq_true
    intro a
    exact one_dvd _

end Freely290
