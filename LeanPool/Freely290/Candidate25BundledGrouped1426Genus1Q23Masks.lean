/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus1Q23CoverageTileBatch0
public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus1Q23CoverageTileBatch1
public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus1Q23CoverageTileBatch2

/-! # Candidate 25 bundled grouped 1426 genus 1 q23 masks

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25BundledGrouped1426Genus1Q23KernelsCoverageAll (i : Fin 301) :
    candidate25BundledGrouped1426Genus1Q23KernelsCoverageCheck i = true :=
  by
  apply
    forall_fin_of_bool_tiles (p :=
      candidate25BundledGrouped1426Genus1Q23KernelsCoverageCheck) (depth := 4) (count :=
      19) (by decide)
  intro t
  fin_cases t
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile0
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile1
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile2
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile3
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile4
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile5
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile6
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile7
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile8
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile9
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile10
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile11
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile12
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile13
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile14
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile15
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile16
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile17
  · exact candidate25BundledGrouped1426Genus1Q23KernelsCoverageTile18

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels m genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsM :
    GroupedKernelMasks candidate25BundledGrouped1426Genus1Q23KernelsK 301
    where
  mask := candidate25BundledGrouped1426Genus1Q23KernelsVal
  active := candidate25BundledGrouped1426Genus1Q23KernelsActive
  covered i := beq_iff_eq.mp (candidate25BundledGrouped1426Genus1Q23KernelsCoverageAll i)

end Freely290
