/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1FrameData
public import LeanPool.Freely290.TernaryGramSix

/-! # Candidate 27 kernel grouped 17794 genus 1 fast frame checks 036

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped17794Genus1FastGramTile36 :
    finiteBoolTile
        (fun i : Fin 328 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped17794Genus1Frames i) 17794)
        3 288 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped17794Genus1FastGramTile37 :
    finiteBoolTile
        (fun i : Fin 328 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped17794Genus1Frames i) 17794)
        3 296 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped17794Genus1FastGramTile38 :
    finiteBoolTile
        (fun i : Fin 328 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped17794Genus1Frames i) 17794)
        3 304 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped17794Genus1FastGramTile39 :
    finiteBoolTile
        (fun i : Fin 328 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped17794Genus1Frames i) 17794)
        3 312 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped17794Genus1FastGramTile40 :
    finiteBoolTile
        (fun i : Fin 328 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped17794Genus1Frames i) 17794)
        3 320 =
      true :=
  by decide +kernel

end Freely290
