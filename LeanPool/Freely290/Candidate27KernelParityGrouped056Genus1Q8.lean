/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelParityGrouped056Genus1Q8Data

/-! # Candidate 27 kernel parity grouped 056 genus 1 q8

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27KernelParityGrouped056Genus1Q8Test (a b c : Fin 8) : Bool :=
  groupedCosetClassCheck (detSeventyFourFamilySources 1)
    candidate27KernelParityGrouped056Genus1Frames
    candidate27KernelParityGrouped056Genus1Factor8Classes
    (candidate27KernelParityGrouped056Genus1Q8Pick ![a, b, c]) ![a, b, c]
private theorem candidate27KernelParityGrouped056Genus1Q8Row0 :
    ∀ b c, candidate27KernelParityGrouped056Genus1Q8Test 0 b c = true := by decide +kernel
private theorem candidate27KernelParityGrouped056Genus1Q8Row1 :
    ∀ b c, candidate27KernelParityGrouped056Genus1Q8Test 1 b c = true := by decide +kernel
private theorem candidate27KernelParityGrouped056Genus1Q8Row2 :
    ∀ b c, candidate27KernelParityGrouped056Genus1Q8Test 2 b c = true := by decide +kernel
private theorem candidate27KernelParityGrouped056Genus1Q8Row3 :
    ∀ b c, candidate27KernelParityGrouped056Genus1Q8Test 3 b c = true := by decide +kernel
private theorem candidate27KernelParityGrouped056Genus1Q8Row4 :
    ∀ b c, candidate27KernelParityGrouped056Genus1Q8Test 4 b c = true := by decide +kernel
private theorem candidate27KernelParityGrouped056Genus1Q8Row5 :
    ∀ b c, candidate27KernelParityGrouped056Genus1Q8Test 5 b c = true := by decide +kernel
private theorem candidate27KernelParityGrouped056Genus1Q8Row6 :
    ∀ b c, candidate27KernelParityGrouped056Genus1Q8Test 6 b c = true := by decide +kernel
private theorem candidate27KernelParityGrouped056Genus1Q8Row7 :
    ∀ b c, candidate27KernelParityGrouped056Genus1Q8Test 7 b c = true := by decide +kernel
theorem candidate27KernelParityGrouped056Genus1Q8Supports :
    GroupedCosetSupports (detSeventyFourFamilySources 1)
      candidate27KernelParityGrouped056Genus1Frames 8
      candidate27KernelParityGrouped056Genus1Factor8Classes :=
  by
  apply
    groupedCosetSupports_of_check (by decide) _ _ _
      candidate27KernelParityGrouped056Genus1Q8Pick
  intro a b c
  fin_cases a
  · exact candidate27KernelParityGrouped056Genus1Q8Row0 b c
  · exact candidate27KernelParityGrouped056Genus1Q8Row1 b c
  · exact candidate27KernelParityGrouped056Genus1Q8Row2 b c
  · exact candidate27KernelParityGrouped056Genus1Q8Row3 b c
  · exact candidate27KernelParityGrouped056Genus1Q8Row4 b c
  · exact candidate27KernelParityGrouped056Genus1Q8Row5 b c
  · exact candidate27KernelParityGrouped056Genus1Q8Row6 b c
  · exact candidate27KernelParityGrouped056Genus1Q8Row7 b c

end Freely290
