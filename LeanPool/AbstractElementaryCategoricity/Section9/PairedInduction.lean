/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.JointSucc
public import LeanPool.AbstractElementaryCategoricity.Section9.DesignatedStep
public import LeanPool.AbstractElementaryCategoricity.Section9.DesignatedCompletion
public import LeanPool.AbstractElementaryCategoricity.Section9.ReturnTreeBuild
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part6Zero

/-!
# The paired induction of Lemma 9.5 and Theorem 9.6 (text.md:94-171)

"We prove the two assertions together by induction on n. ... At a positive dimension, after
proving the diagram assertion we shall derive completion by a placement argument. Thus only
lower-dimensional completion will be used in proving the next diagram assertion."

* joint diagrams in dimension `n` give completion in dimension `n` (`completion_of_joint`, with
  the condition-(C) step `designated_step`);
* completion in dimension `n` gives the type claim for `C_{n+1}` (the return tree,
  `boundary_type_of_completion`);
* the type claim gives joint diagrams in dimension `n + 1` (`infra_9_5_joint_succ`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 9.5, successor step: the type claim from completion in the preceding dimension**
(text.md:101-155). At the levels of `D = C^b` lying in a sufficiently closed class of levels of
`C` at which `C` has boundary completion, the type over `X⁻` of a bounded upper boundary list
with `b⁻` equals the restriction along `e` of the type of its image with `b⁺`. -/
theorem infra_9_5_type_claim_of_completion (K : AbstractElementaryClass.{u})
    [CategoricalUnbounded K] {m : ℕ}
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {C : CubeScheme K (m + 1)} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K (m + 1 + 1)}
    (prev : CubeScheme.IteratedIncrement W r (m + 1) C p) (working : C.IsMarked)
    (step : CubeScheme.Increment C D p) (hD : D.IsMarked) :
    ∃ T, EligibleSubclass C.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → C.BoundaryCompletionAt (step.lower.levels hμ) →
        ∀ (J Kf : D.W.Object μ hμ)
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
  obtain ⟨T, hT, H⟩ := C.boundary_type_of_completion working
  refine ⟨T, hT, ?_⟩
  intro μ hμ hμT complete J Kf h hm ι v hι
  let a := (step.axis J).incl
  let e := CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h
  have he := step.lower_permitted working h hm
  let b := e.comp (step.axis Kf).incl
  have hb : C.W.permitted (X := step.lower.obj J) (Y := step.upper.obj Kf) b :=
    C.W.comp _ _ he (step.axis Kf).permitted
  let hU := CubeScheme.Layer.upperBoundaryMap (L := step.upper) J Kf h
  have marks := step.axisMark_upper_boundary_map prev hD J Kf h hm (Nat.succ_pos m)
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
  have htG := H μ (step.lower.levels hμ) hμT complete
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

/-- **Lemma 9.5 in the next dimension from completion in the preceding one.** For `D = C^b`:
dimension one is `infra_9_5_joint_one`; in higher dimensions completion for `C` gives the type
claim (`infra_9_5_type_claim_of_completion`), and the type claim gives the boundary diagrams
(`infra_9_5_joint_succ`). -/
theorem infra_9_5_joint_of_completion (K : AbstractElementaryClass.{u})
    [CategoricalUnbounded K] {n : ℕ}
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {C : CubeScheme K n} {p : StationaryPrescription K _ C.W}
    {D : CubeScheme K (n + 1)} {q : StationaryPrescription K _ D.W}
    (prev : CubeScheme.IteratedIncrement W r n C p) (working : C.IsMarked)
    (step : CubeScheme.Increment C D p)
    (lift : step.lower.toSchemeProjection.LiftsPrescription q p)
    (iso : q.CommutesWithIso) (tied : q.TiedAlongGeneral) (hD : D.IsMarked)
    (hcomp : ∃ T, EligibleSubclass C.W.eligible T ∧
      ∀ μ (hμ : μ ∈ C.W.eligible), μ ∈ T → C.BoundaryCompletionAt hμ) :
    ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → D.BoundaryJointAt hμ := by
  cases n with
  | zero =>
    refine ⟨D.W.eligible, hD.eligible, ?_⟩
    intro μ hμ _ J Kf h hm α xs hα
    exact infra_9_5_joint_one K D (CubeScheme.IteratedIncrement.succ prev working step lift iso
      tied)
      μ hμ J Kf h hm xs hα
  | succ m =>
    obtain ⟨TC, hTC, HC⟩ := hcomp
    obtain ⟨T3, hT3, H3⟩ := infra_9_5_type_claim_of_completion K prev working step hD
    have hTD := (hT3.inter hTC).inter step.levels
    obtain ⟨T, hT, H⟩ := infra_9_5_joint_succ K prev working step lift iso tied hD
      ⟨(T3 ∩ TC) ∩ D.W.eligible, ⟨fun _ h => h.2, hTD.2⟩,
        fun μ hμ hμT J Kf h hm ι v hι =>
          H3 μ hμ hμT.1.1 (HC μ (step.lower.levels hμ) hμT.1.2) J Kf h hm v hι⟩
    exact ⟨T, hT, fun μ hμ hμT J Kf h hm α xs hα => H μ hμ hμT J Kf h hm xs hα⟩

/-- **Lemma 9.5 and Theorem 9.6, proved together by induction on the number of axes**
(text.md:94). At sufficiently closed levels of every stage `C_n` of the iterated construction,
mark-preserving boundary maps preserve bounded boundary diagrams, and extend to arrows into a
same-level extension of the target. -/
theorem infra_9_5_9_6_paired (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {n : ℕ} {C : CubeScheme K n} {p : StationaryPrescription K _ C.W}
    (hIter : CubeScheme.IteratedIncrement W r n C p) (hC : C.IsMarked) :
    ∃ T, EligibleSubclass C.W.eligible T ∧
      ∀ μ (hμ : μ ∈ C.W.eligible), μ ∈ T →
        C.BoundaryJointAt hμ ∧ C.BoundaryCompletionAt hμ := by
  induction hIter with
  | zero root lift iso tied =>
    rename_i C p
    refine ⟨C.W.eligible, hC.eligible, ?_⟩
    intro μ hμ _
    refine ⟨?_, ?_⟩
    · intro J Kf h hm α xs hα
      exact infra_9_5_zero_boundary_diagram C J Kf xs (fun i => h.mapBoundary (xs i))
    · intro J Kf h hm
      exact infra_9_6_zero K C hC μ hμ J Kf h
  | succ prev working step lift iso tied ih =>
    rename_i n C p D q
    obtain ⟨TC, hTC, HC⟩ := ih working
    obtain ⟨TJ, hTJ, HJ⟩ := infra_9_5_joint_of_completion K prev working step lift iso tied hC
      ⟨TC, hTC, fun μ hμ hμT => (HC μ hμ hμT).2⟩
    obtain ⟨TS, hTS, HS⟩ := designated_step D.W hC.package hC.eligible {v | IsProper v.down}
    obtain ⟨TA, hTA, HA⟩ := D.completion_of_joint hC
    refine ⟨(TJ ∩ TS) ∩ TA, (hTJ.inter hTS).inter hTA, ?_⟩
    intro μ hμ hμT
    have hj := HJ μ hμ hμT.1.1
    exact ⟨hj, HA μ hμ hμT.2 (HS μ hμ hμT.1.2) hj⟩

end
end AEC
