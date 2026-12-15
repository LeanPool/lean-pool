/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1ColumnSet1

/-! # Candidate 27 kernel grouped 4510 genus 1 signature 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27KernelGrouped4510Genus1Pruned1A : List ℕ :=
  [0x1b00200000001685250807a8be4373df0f7fffafffe250101002801c0,
    0x802000001d36e73d38c7a8b36831f38f78650fff0ed07031ce82bc0,
    0x7f7fdffda21581a20007b9b09019913f50214ffe12769f1e02d41c0,
    0x466a8b26642dd99e2c73ffff09019913f50214ffe12769f1e02d41c0,
    0x2066289264171583ba0087b9b0bc9db1ffd0215ffe1ffffffffffffc0]
private def candidate27KernelGrouped4510Genus1Pruned1B : List ℕ :=
  [0x3fa26fc7f84d64f01f7fe8577420803e401e0e2fff0020a1808b3603f,
    0x3fb26fd7f8414838fffff8577020803e401e0e2fff2020a1808b3283f,
    0x3f920fd7f80d6cf8fffff8577420803e401e0e2ffe2020a1808b3483f,
    0x3fa26fc7f84140301f7fe85770a3b13e407f6f2fff0020a1808b3223f,
    0x3fa26fc7fac140301f7fe857706c843e5b9e0e7fff0020a1808b3203f,
    0x3fe26fc7f871d2331f7feaf77020803e401e0e2fff4020a1808b3303f,
    0x3f820fc7f80d64f01f7fe85774a3b13e407f6f2ffe0020a1808b3423f,
    0x3f820fc7fa8d64f01f7fe857746c843e5b9e0e7ffe0020a1808b3403f,
    0x3fc20fc7f83df6f31f7feaf77420803e401e0e2ffe4020a1808b3503f,
    0x3f920fd7f8014838fffff85770a3b13e407f6f2ffe2020a1808b30a3f,
    0x3f920fd7fa814838fffff857706c843e5b9e0e7ffe2020a1808b3083f,
    0x3fae6fcffc4141341f7fed5ff020c2fe401e9eafff0020a1808b3243f,
    0x3fd20fd7f831da3bfffffaf77020803e401e0e2ffe6020a1808b3183f,
    0x3f820fc7fa8140301f7fe85770efb53e5bff6f7ffe0020a1808b3023f,
    0x3f8e0fcffc0d65f41f7fed5ff420c2fe401e9eaffe0020a1808b3443f,
    0x3fa37fe7f84140301f7fe8577930803e641e0e2fff1c78a198eb7a03f,
    0x3fc20fc7f831d2331f7feaf770a3b13e407f6f2ffe4020a1808b3123f,
    0x3fc20fc7fab1d2331f7feaf7706c843e5b9e0e7ffe4020a1808b3103f,
    0x3f831fe7f80d64f01f7fe8577d30803e641e0e2ffe1c78a198eb7c03f,
    0x3f9e0fdffc01493cfffffd5ff020c2fe401e9eaffe2020a1808b30c3f,
    0x3f8e0fcffc0141341f7fed5ff0a3f3fe407fffaffe0020a1808b3063f,
    0x3f8e0fcffe8141341f7fed5ff06cc6fe5b9e9efffe0020a1808b3043f,
    0x3f931ff7f8014838fffff8577930803e641e0e2ffe3c78a198eb7883f,
    0x3fce0fcffc31d3371f7feffff020c2fe401e9eaffe4020a1808b3143f,
    0x3f831fe7f80140301f7fe85779b3b13e647f6f2ffe1c78a198eb7823f,
    0x3f831fe7fa8140301f7fe857797c843e7f9e0e7ffe1c78a198eb7803f,
    0x3fa2efc7f94340301f7fe8577220883fc01e0e2fff83a7ffe79fb203f,
    0x3fc31fe7f831d2331f7feaf77930803e641e0e2ffe5c78a198eb7903f,
    0x3f828fc7f90f64f01f7fe8577620883fc01e0e2ffe83a7ffe79fb403f,
    0x3f8f1feffc0141341f7fed5ff930c2fe641e9eaffe1c78a198eb7843f,
    0x3f928fd7f9034838fffff8577220883fc01e0e2ffea3a7ffe79fb083f,
    0x3f828fc7f90340301f7fe85772a3b93fc07f6f2ffe83a7ffe79fb023f,
    0x3f828fc7fb8340301f7fe857726c8c3fdb9e0e7ffe83a7ffe79fb003f,
    0x3fc28fc7f933d2331f7feaf77220883fc01e0e2ffec3a7ffe79fb103f,
    0x3f8e8fcffd0341341f7fed5ff220caffc01e9eaffe83a7ffe79fb043f,
    0x3f839fe7f90340301f7fe8577b30883fe41e0e2ffe9ffffffffff803f]
private def candidate27KernelGrouped4510Genus1Pruned1CA : ℕ :=
  0x200000001481200007a8b00011910f50210ffe0250101002801c0
private def candidate27KernelGrouped4510Genus1Pruned1CB : ℕ :=
  0x3f820fc7f80140301f7fe8577020803e401e0e2ffe0020a1808b3003f
private theorem candidate27KernelGrouped4510Genus1Pruned1Bounded :
    (candidate27KernelGrouped4510Genus1Factor10ClassesGroup 0).all
        (fun a ↦ decide (a < 2 ^ 226)) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned1CommonA :
    (candidate27KernelGrouped4510Genus1Factor10ClassesGroup 0).all
        (fun a ↦
          (candidate27KernelGrouped4510Genus1Pruned1CA &&& a) ==
            candidate27KernelGrouped4510Genus1Pruned1CA) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned1CommonB :
    (candidate27KernelGrouped4510Genus1Factor11ClassesGroup 2).all
        (fun b ↦
          (candidate27KernelGrouped4510Genus1Pruned1CB &&& b) ==
            candidate27KernelGrouped4510Genus1Pruned1CB) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned1FilterA :
    candidate27KernelGrouped4510Genus1Pruned1A =
      (candidate27KernelGrouped4510Genus1Factor10ClassesGroup 0).filter
        (fun a ↦
          (a &&& candidate27KernelGrouped4510Genus1Pruned1CB &&&
              candidate27KernelGrouped4510Genus1ColumnSet1Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned1FilterB :
    candidate27KernelGrouped4510Genus1Pruned1B =
      (candidate27KernelGrouped4510Genus1Factor11ClassesGroup 2).filter
        (fun b ↦
          (candidate27KernelGrouped4510Genus1Pruned1CA &&& b &&&
              candidate27KernelGrouped4510Genus1ColumnSet1Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned1Reduced :
    candidate27KernelGrouped4510Genus1Pruned1A.all
        (fun a ↦
          candidate27KernelGrouped4510Genus1Pruned1B.all
            (fun b ↦
              (a &&& b &&& candidate27KernelGrouped4510Genus1ColumnSet1Base != 0) ||
                decide
                  (groupedMissedColumns candidate27KernelGrouped4510Genus1ColumnSet1Cols
                      (a &&& b) <
                    2))) =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped4510Genus1Key1 :
    groupedCosetKeyValid 226 candidate27KernelGrouped4510Genus1Factor10ClassesGroup
        candidate27KernelGrouped4510Genus1Factor11ClassesGroup
        candidate27KernelGrouped4510Genus1Factor41ClassesGroup (0, 2, 1) =
      true :=
  groupedJointSet_of_pruned_columns (count := 226)
    candidate27KernelGrouped4510Genus1ColumnSet1Base 2
    candidate27KernelGrouped4510Genus1Pruned1CA
    candidate27KernelGrouped4510Genus1Pruned1CB
    candidate27KernelGrouped4510Genus1ColumnSet1Cols
    (candidate27KernelGrouped4510Genus1Factor10ClassesGroup 0)
    (candidate27KernelGrouped4510Genus1Factor11ClassesGroup 2)
    (candidate27KernelGrouped4510Genus1Factor41ClassesGroup 1)
    candidate27KernelGrouped4510Genus1Pruned1A candidate27KernelGrouped4510Genus1Pruned1B
    candidate27KernelGrouped4510Genus1ColumnSet1Common
    candidate27KernelGrouped4510Genus1ColumnSet1Enough
    candidate27KernelGrouped4510Genus1Pruned1Bounded
    candidate27KernelGrouped4510Genus1Pruned1CommonA
    candidate27KernelGrouped4510Genus1Pruned1CommonB
    candidate27KernelGrouped4510Genus1Pruned1FilterA
    candidate27KernelGrouped4510Genus1Pruned1FilterB
    candidate27KernelGrouped4510Genus1Pruned1Reduced

end Freely290
