/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1FrameData
public import LeanPool.Freely290.TernaryGramSix

/-! # Candidate 27 kernel grouped 4510 genus 1 fast frame checks 024

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped4510Genus1FastGramTile24 :
    finiteBoolTile
        (fun i : Fin 226 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped4510Genus1Frames i) 4510)
        3 192 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped4510Genus1FastGramTile25 :
    finiteBoolTile
        (fun i : Fin 226 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped4510Genus1Frames i) 4510)
        3 200 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped4510Genus1FastGramTile26 :
    finiteBoolTile
        (fun i : Fin 226 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped4510Genus1Frames i) 4510)
        3 208 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped4510Genus1FastGramTile27 :
    finiteBoolTile
        (fun i : Fin 226 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped4510Genus1Frames i) 4510)
        3 216 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped4510Genus1FastGramTile28 :
    finiteBoolTile
        (fun i : Fin 226 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped4510Genus1Frames i) 4510)
        3 224 =
      true :=
  by decide +kernel

end Freely290
