/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.IncrementTransfer
public import LeanPool.AbstractElementaryCategoricity.Section9.BoundaryTypeOne
public import LeanPool.AbstractElementaryCategoricity.Section9.PairedInduction

/-!
- result: Lemma 9.5 (Joint diagrams on the boundary), successor step, the type claim
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:363-370
- step: the type over `X⁻` of a bounded boundary tuple of `Y⁻` together with `b⁻` equals the
  restriction along `e` of the type of its image together with `b⁺`.
- excerpt: "A boundary map gives a full base arrow e: X⁻ → X⁺ and a boundary map h: ∂Y⁻ → ∂Y⁺
  agreeing with e on ∂X⁻; the upper faces also specify h(b⁻) = b⁺. Let v be a bounded tuple from
  ∂Y⁻, enlarged to include b⁻. We first claim that its type over X⁻ in C_m equals the
  restriction along e of the type of h(v)."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The type claim for a two-axis successor. Its predecessor boundary consists entirely of
retained lower-layer sorts, so Proposition 9.1 reflects the projected type equality over the
full predecessor base. This case does not use the admitted higher-dimensional claim. -/
theorem infra_9_5_type_claim_two (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {C : CubeScheme K 1} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K 2}
    (prev : CubeScheme.IteratedIncrement W r 1 C p) (working : C.IsMarked)
    (step : CubeScheme.Increment C D p) (hD : D.IsMarked) :
    ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → ∀ (J Kf : D.W.Object μ hμ)
        (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)) (hm : h.PreservesMarks D)
        {ι : Type u} (v : ι → BoundaryElt (C.faces (step.upper.levels hμ) (step.upper.obj J))),
        #ι < μ →
        SameGaloisType
          (asTuple (step.axis J).pair.incl (step.axis J).pair.incl_arrow
            (Sum.elim (fun i => C.boundaryOcc (step.upper.obj J) (v i).1.val (v i).2)
              (step.axis J).pair.b))
          (markedJointOver (step.axis J).pair (step.axis Kf).pair
            (CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h)
            (step.lower_permitted working h hm)
            ((step.axis J).pair.realEq.trans
              (((p.arity (step.axis J).pair.hμ (step.axis J).pair.X).trans
                (p.arity (step.axis Kf).pair.hμ (step.axis Kf).pair.X).symm).trans
                (step.axis Kf).pair.realEq.symm))
            (fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.val
              ((CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace
                (v i).1.property (v i).2)))
          (Equiv.refl _) (Equiv.refl _) := by
  cases prev with
  | succ prev0 working0 step0 lift0 iso0 tied0 =>
    have it := CubeScheme.IteratedIncrement.succ prev0 working0 step0 lift0 iso0 tied0
    obtain ⟨T, hT, H⟩ := CubeScheme.boundary_type_one step0 working0 working
    have hTD := hT.inter step.levels
    refine ⟨T ∩ D.W.eligible, ⟨fun _ h => h.2, hTD.2⟩, ?_⟩
    intro μ hμ hμT J Kf h hm ι v hι
    let a := (step.axis J).incl
    let e := CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h
    have he := step.lower_permitted working h hm
    let b := e.comp (step.axis Kf).incl
    have hb : C.W.permitted (X := step.lower.obj J) (Y := step.upper.obj Kf) b :=
      C.W.comp _ _ he (step.axis Kf).permitted
    let hU := CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h
    have marks := step.axisMark_upper_boundary_map it hD J Kf h hm (by decide)
    choose hp hmark using marks
    let t := Sum.elim (fun i => C.boundaryOcc (step.upper.obj J) (v i).1.val (v i).2)
      (step.axis J).mark
    have ht : ∀ i, IsProper (t i).1.down := by
      rintro (i | i)
      · exact (v i).1.property
      · exact hp i
    have : Finite (p.assign (step.lower.levels hμ) (step.lower.obj J)).idx :=
      Finite.of_equiv _ (p.arity _ _).symm
    have hlen : #(ι ⊕ (p.assign (step.lower.levels hμ) (step.lower.obj J)).idx) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (C.W.eligible_infinite μ (step.lower.levels hμ)) hι
        ((Cardinal.mk_lt_aleph0 _).trans_le (C.W.eligible_infinite μ (step.lower.levels hμ)))
    have htG := H μ (step.lower.levels hμ) hμT.1
      (step.lower.obj J) (step.upper.obj J) (step.upper.obj Kf)
      a b (step.axis J).permitted hb hU (step.upper_preservesMarks h hm)
      (step.upperBoundaryMap_axis_incl h) t ht hlen
    have hvals :
        (fun i => C.boundaryOcc (step.upper.obj Kf) _ (hU.onFace (ht i) (t i).2)) =
          Sum.elim (fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.val
            (hU.onFace (v i).1.property (v i).2))
            (fun j => (step.axis Kf).mark
              (((p.arity _ (step.lower.obj J)).trans (p.arity _ (step.lower.obj Kf)).symm) j)) := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact hmark j
    obtain ⟨ρ, hρ, top, f, g, hf, hg, comm, vals⟩ := htG
    refine ⟨ρ, hρ, top, f, g, hf, hg, comm, ?_⟩
    intro i
    exact (vals i).trans (congrArg g.mapOcc (congrFun hvals i))

/-- **Lemma 9.5, successor step: the type claim.** Write the source and target of a
mark-preserving boundary map of `D = C^b` as the axis pairs `(X⁻ ≤ Y⁻, b⁻)` and `(X⁺ ≤ Y⁺, b⁺)`
over `C`, with the induced full base arrow `e : X⁻ → X⁺` (`Layer.lowerSystemArrow`) and the
induced upper boundary map `h : ∂Y⁻ → ∂Y⁺` (`Layer.upperBoundaryMap`). At sufficiently closed
levels, for a bounded tuple `v` of upper boundary elements, the type over `X⁻` of `(v, b⁻)`
equals the restriction along `e` of the type of `(h(v), b⁺)`, the marks matched by position
(`Increment.axisMark_boundary_map`: "the upper faces also specify h(b⁻) = b⁺").

Proof:
* The two-axis case is `infra_9_5_type_claim_two`, by type reflection for the predecessor's
  lower projection (its boundary lies in one retained layer).
* With at least three axes the claim is the return-tree argument of text.md:103-155. The paper
  proves Lemma 9.5 and Theorem 9.6 together by induction on the number of axes; that induction is
  `infra_9_5_9_6_paired` (`PairedInduction.lean`), and it supplies boundary completion for `C`
  at sufficiently closed levels. Completion for `C` gives the claim by
  `infra_9_5_type_claim_of_completion`, which applies the return tree
  (`CubeScheme.boundary_type_of_completion`, `ReturnTreeBuild.lean`) to the axis pairs.
* Ingredients of the induction: the return tree (`ReturnTreeSkeleton.lean`, `ReturnTreeNode.lean`,
  `ReturnTreeBuild.lean`; orbit bound `returnTree_orbit_bound_of_splits`, Lemma 6.1); the
  reduction of boundary diagrams to the type claim (`infra_9_5_joint_succ`); completion from
  boundary diagrams by the condition-(C) placement argument of text.md:161-171
  (`designated_step`: compact placement in a chart of the target and uniform testing over the
  designated boundary sorts of a chart of the source; `designated_completion`: the `ω`-chain and
  the exhaustion criterion).
* Variation from the text in the return tree: the accumulator pieces are level-`μ` subobjects of
  one fixed object of a larger level, placed by Corollary 6.7 (`infra_67s_realize_larger`),
  instead of one increasing level-`μ` accumulator. Nodes on different branches then do not
  interact; the splitting tests, the boundary-only maps and the orbit count are as in the text.
  The retained maps are still boundary maps only: no full map of a minus child is kept.
* Downstream: `infra_9_5_base_iso` replaces `e` by an isomorphism agreeing with it on any
  bounded list; pointed Lemma 8.2 (`infra_82_pointed_eligible`) and
  `Increment.boundary_diagram_of_markedArrow` then give the full boundary diagrams. -/
theorem infra_9_5_type_claim (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] {m : ℕ}
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {C : CubeScheme K (m + 1)} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K (m + 1 + 1)} {q : StationaryPrescription K _ D.W}
    (prev : CubeScheme.IteratedIncrement W r (m + 1) C p) (working : C.IsMarked)
    (step : CubeScheme.Increment C D p)
    (lift : step.lower.toSchemeProjection.LiftsPrescription q p)
    (iso : q.CommutesWithIso) (tied : q.TiedAlongGeneral) (hD : D.IsMarked) :
    ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → ∀ (J Kf : D.W.Object μ hμ)
        (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)) (hm : h.PreservesMarks D)
        {ι : Type u} (v : ι → BoundaryElt (C.faces (step.upper.levels hμ) (step.upper.obj J))),
        #ι < μ →
        SameGaloisType
          (asTuple (step.axis J).pair.incl (step.axis J).pair.incl_arrow
            (Sum.elim (fun i => C.boundaryOcc (step.upper.obj J) (v i).1.val (v i).2)
              (step.axis J).pair.b))
          (markedJointOver (step.axis J).pair (step.axis Kf).pair
            (CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h)
            (step.lower_permitted working h hm)
            ((step.axis J).pair.realEq.trans
              (((p.arity (step.axis J).pair.hμ (step.axis J).pair.X).trans
                (p.arity (step.axis Kf).pair.hμ (step.axis Kf).pair.X).symm).trans
                (step.axis Kf).pair.realEq.symm))
            (fun i => C.boundaryOcc (step.upper.obj Kf) (v i).1.val
              ((CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace
                (v i).1.property (v i).2)))
          (Equiv.refl _) (Equiv.refl _) := by
  cases m with
  | zero =>
    exact infra_9_5_type_claim_two K prev working step hD
  | succ m =>
    obtain ⟨TC, hTC, HC⟩ := infra_9_5_9_6_paired K prev working
    obtain ⟨T3, hT3, H3⟩ := infra_9_5_type_claim_of_completion K prev working step hD
    have hTD := (hT3.inter hTC).inter step.levels
    exact ⟨(T3 ∩ TC) ∩ D.W.eligible, ⟨fun _ h => h.2, hTD.2⟩,
      fun μ hμ hμT J Kf h hm ι v hι =>
        H3 μ hμ hμT.1.1 (HC μ (step.lower.levels hμ) hμT.1.2).2 J Kf h hm v hι⟩

end
end AEC
