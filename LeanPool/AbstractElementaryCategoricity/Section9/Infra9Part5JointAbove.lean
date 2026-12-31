/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.MarkLayout
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part5JointOne
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part5TypeClaim
public import LeanPool.AbstractElementaryCategoricity.Section9.JointSucc
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part5BaseIso
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
- result: Lemma 9.5 (Joint diagrams on the boundary)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:309-315
- step: At the levels used for $C_n$, every boundary map between two $n$-axis objects at the same
  level preserves all bounded $C_n$-diagrams on their boundary unions.
- excerpt: This includes joint diagrams of entries from different faces and all equality
  information on their actual overlaps.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal


/-- **Lemma 9.5, joint form.** `C_n` is the output of the iterated construction
(`CubeScheme.IteratedIncrement`), the boundary map consists of compatible strong face maps
preserving the marks at proper vertices (`BoundaryMap.PreservesMarks`, Definition 9.4 with the
Section 9 arrow convention), and a bounded list of tagged boundary elements (entries from
different proper faces, possibly overlapping in a containing vertex) has the same `C_n`-diagram
as its image.

Proof notes:
* `n = 0` is vacuous (`C_0` has no proper faces); `n = 1` is `infra_9_5_joint_one`, via the
  increment's `lower_comparison` and the induced lower arrow `Layer.lowerSystemArrow`, which
  is permitted in `C_0` because the boundary map preserves the marks (`Increment.lower_permitted`).
* `n = 2` is also proved independently by `infra_9_5_joint_two`: the predecessor's boundary
  is retained by its lower projection, so Proposition 9.1 supplies the type claim.
* `n = m + 2` is `infra_9_5_joint_succ` (`JointSucc.lean`): it splits the list into
  lower-layer entries and upper-layer entries, and combines the type claim
  `infra_9_5_type_claim` (text.md:157), base homogeneity with a prescribed partial map
  (`infra_9_5_base_iso`), pointed Lemma 8.2 (`infra_82_pointed_eligible`), and the layer glue
  (`Increment.boundary_diagram_of_markedArrow`, `IncrementGlue.lean`). The level class is the
  intersection of the eligible classes of these four ingredients.
* The type claim is the return-tree / orbit-counting argument. The paper proves it jointly with
  Theorem 9.6 by induction on `n` (the claim at `m + 2` uses completion at `m + 1`, and
  Theorem 9.6 at `m + 2` uses this lemma at `m + 2`); that paired induction on the
  `IteratedIncrement` witness is `infra_9_5_9_6_paired` (`PairedInduction.lean`).
* Without `PreservesMarks` the statement is false: moving the newest mark on its singleton face
  (vector spaces, `b ↦ 2b`) changes the diagram.
* Not used: separate facewise comparisons do not determine equalities on overlaps, and full
  maps from both return-tree children are not retained (only boundary maps are). -/
theorem infra_9_5_joint_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (C : CubeScheme K n) (hC : C.IsMarked) {W : WorkingScheme K oneVertexShape}
    {r : StationaryPrescription K _ W} {p : StationaryPrescription K _ C.W}
    (hIter : CubeScheme.IteratedIncrement W r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), h.PreservesMarks C →
        ∀ {α : Type u} (xs : α → BoundaryElt (C.faces _ J)), #α < μ →
          C.W.DiagramEq (X := J) (Y := Kf)
            (fun i => C.boundaryOcc J (xs i).1.val (xs i).2)
            (fun i => C.boundaryOcc Kf (xs i).1.val (h.onFace (xs i).1.property (xs i).2)) := by
  cases n with
  | zero =>
    refine ⟨C.W.eligible, ⟨fun _ h => h, hC.eligible.2.1⟩, ?_⟩
    intro μ hμ J Kf h hm α xs hα
    exact infra_9_5_zero_boundary_diagram C J Kf xs (fun i => h.mapBoundary (xs i))
  | succ n =>
    cases n with
    | zero =>
      refine ⟨C.W.eligible, ⟨fun _ h => h, hC.eligible.2.1⟩, ?_⟩
      intro μ hμ J Kf h hm α xs hα
      exact infra_9_5_joint_one K C hIter μ hμ J Kf h hm xs hα
    | succ m =>
      cases hIter with
      | succ prev working step lift iso tied =>
        obtain ⟨T, hT, H⟩ := infra_9_5_joint_succ K prev working step lift iso tied hC
          (infra_9_5_type_claim K prev working step lift iso tied hC)
        exact ⟨T, ⟨hT.1, hT.2.1⟩,
          fun μ hμ J Kf h hm α xs hα => H μ (hT.1 hμ) hμ J Kf h hm xs hα⟩

end
end AEC
