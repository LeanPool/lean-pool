/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1FrameData
public import LeanPool.Freely290.TernaryGramSix

/-! # Candidate 27 kernel grouped 2130 genus 1 fast frame checks 000

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped2130Genus1FastGramTile0 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 0 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile1 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 8 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile2 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 16 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile3 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 24 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile4 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 32 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile5 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 40 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile6 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 48 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile7 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 56 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile8 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 64 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile9 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 72 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile10 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 80 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile11 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 88 =
      true :=
  by decide +kernel

end Freely290
