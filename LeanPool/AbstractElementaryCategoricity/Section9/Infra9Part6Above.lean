/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part6Zero
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part6One
public import LeanPool.AbstractElementaryCategoricity.Section9.PairedInduction

/-!
- result: Theorem 9.6 (Amalgamated boundary completion)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:329-342
- step: If $J$ and $K$ are $C_n$-objects at the same level and $h \colon \partial J \to \partial K$
  is a boundary map, there are arrows $K \to K^{\ast}$, $J \to K^{\ast}$ in $C_n$ such that the
  second restricts to the composite of $h$ with the first on every proper projection.
- excerpt: If $J$ and $K$ are $C_n$-objects at the same level and $h \colon \partial J \to \partial
  K$ is a boundary map, there are arrows $K \to K^{\ast}$, $J \to K^{\ast}$ in $C_n$ such that the
  second restricts to the composite of $h$ with the first on every proper projection. The extension
  is in the same scheme and at the same level.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 9.6, same-level marked boundary completion.**

Proof:
* Dimension zero is `infra_9_6_zero` (empty boundary, empty diagrams are equal). Dimension one is
  also
  proved directly by `infra_9_6_one`: Proposition 7.5 extends the upper-layer axis mark over the
  lower boundary arrow and `Increment.glue` gives an arrow into the given target.
* In general the theorem is proved together with Lemma 9.5 by induction on the number of axes
  (`infra_9_5_9_6_paired`, text.md:94): only completion in the preceding dimension is used for
  the next diagram assertion, and completion in a dimension follows from the diagram assertion
  in that dimension.
* Completion from boundary diagrams (text.md:161-171) is `CubeScheme.completion_of_joint`. The
  boundary of the source is the family of designated term sorts at the proper vertices of a
  well-ordered chart. `designated_step` extends a bounded assignment satisfying condition (C):
  compact placement in a well-ordered chart of the current extension of the target with the
  previous entries as parameters (`PlacementRel.compact_placement`), then, to check (C) beyond
  the first testing cardinal, the candidate diagrams are pulled back to the source chart,
  compactified there, and compared by uniform testing on designated parts
  (`NatRel.exists_designatedTester`). No natural-layout assumption on the images in the target
  is used. `designated_completion` iterates through `ω` stages along an exhaustion containing
  strong submodel enumerations and applies the exhaustion criterion of the working package. -/
theorem infra_9_6_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (C : CubeScheme K n)
    (hC : C.IsMarked) {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement W r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), h.PreservesMarks C →
        ∃ (Star : C.W.Object μ (Tail.mem hT hμ))
          (toJ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Star))
          (toK : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ Kf) (C.W.asSystem _ Star)),
          C.W.permitted (X := J) (Y := Star) toJ ∧ C.W.permitted (X := Kf) (Y := Star) toK ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x) := by
  cases n with
  | zero =>
    refine ⟨C.W.eligible, ⟨fun _ h => h, hC.eligible.2.1⟩, ?_⟩
    intro μ hμ J Kf h hm
    exact infra_9_6_zero K C hC μ hμ J Kf h
  | succ n =>
    cases n with
    | zero =>
      cases hIter with
      | succ prev working step lift iso tied =>
        cases prev with
        | zero root rootLift rootIso rootTied =>
          obtain ⟨T, hT, H⟩ := infra_9_6_one _ step working rootTied _ working.eligible
          refine ⟨T, ⟨hT.1, hT.2.1⟩, ?_⟩
          intro μ hμ J Kf h hm
          obtain ⟨f, hf, hext⟩ := H μ hμ (hT.1 hμ) J Kf h hm
          exact ⟨Kf, f, SystemArrow.refl _, hf,
            C.W.structural_iso _ _ _ (C.W.isStructIso_refl _), hext⟩
    | succ n =>
      obtain ⟨T, hT, H⟩ := infra_9_5_9_6_paired K hIter hC
      exact ⟨T, ⟨hT.1, hT.2.1⟩, fun μ hμ J Kf h hm => (H μ (hT.1 hμ) hμ).2 J Kf h hm⟩

end
end AEC
