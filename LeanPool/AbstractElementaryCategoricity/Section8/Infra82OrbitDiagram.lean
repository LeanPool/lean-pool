/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
For a same-level marked arrow `f : M → N` and a pair automorphism `α` of `M` fixing the
mark positions and carrying `t₁` to `t₂`, the joints of the image mark with `f t₁` and with
`f t₂`, extended by the image of a base list, have the same diagram in `N.Y`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_orbit_diagram {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (hlev : M.μ = N.μ)
    (f : MarkedArrow K S W P M N)
    (α : MarkedArrow K S W P M M) (hαb : α.markMap = Equiv.refl _)
    {ι γ : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (hα : ∀ i, α.onY.mapOcc (t₁ i) = t₂ i)
    (Z : γ → Occurrence K S (W.asSystem M.hμ M.X))
    (hb : #((M.bIdx ⊕ ι) ⊕ γ) < M.μ) :
    W.DiagramEq (X := N.Y) (Y := N.Y)
      (seqJoint (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i)))
        (fun j => N.incl.mapOcc (f.onX.mapOcc (Z j))))
      (seqJoint (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i)))
        (fun j => N.incl.mapOcc (f.onX.mapOcc (α.onX.mapOcc (Z j))))) := by
  have hbN : #((M.bIdx ⊕ ι) ⊕ γ) < N.μ := hlev ▸ hb
  have hcommf : ∀ x : Occurrence K S (W.asSystem M.hμ M.X),
      f.onY.mapOcc (M.incl.mapOcc x) = N.incl.mapOcc (f.onX.mapOcc x) := fun x =>
    congrArg (Sigma.mk x.1) (congrArg (fun g => SystemArrow.onVertex g x.1 x.2) f.comm)
  have hcommα : ∀ x : Occurrence K S (W.asSystem M.hμ M.X),
      α.onY.mapOcc (M.incl.mapOcc x) = M.incl.mapOcc (α.onX.mapOcc x) := fun x =>
    congrArg (Sigma.mk x.1) (congrArg (fun g => SystemArrow.onVertex g x.1 x.2) α.comm)
  have hmarkf : ∀ k, f.onY.mapOcc (M.b k) = N.b (f.markMap k) := fun k => f.preserves_mark k
  have hmarkα : ∀ k, α.onY.mapOcc (M.b k) = M.b k := fun k => by
    have h := α.preserves_mark k
    rw [hαb] at h
    exact h
  let L : (M.bIdx ⊕ ι) ⊕ γ → Occurrence K S (W.asSystem M.hμ M.Y) :=
    seqJoint (seqJoint M.b t₁) (fun j => M.incl.mapOcc (Z j))
  let L' : (M.bIdx ⊕ ι) ⊕ γ → Occurrence K S (W.asSystem M.hμ M.Y) :=
    seqJoint (seqJoint M.b t₂) (fun j => M.incl.mapOcc (α.onX.mapOcc (Z j)))
  have d1 := W.diagram_preserved M.Y N.Y f.onY f.onY_arrow L hb hbN
  have d2 := W.diagram_preserved M.Y M.Y α.onY α.onY_arrow L hb hb
  have d3 := W.diagram_preserved M.Y N.Y f.onY f.onY_arrow L' hb hbN
  have e1 : (fun x => f.onY.mapOcc (L x)) =
      seqJoint (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i)))
        (fun j => N.incl.mapOcc (f.onX.mapOcc (Z j))) := by
    funext x
    rcases x with (j | i) | j
    · exact hmarkf j
    · rfl
    · exact hcommf (Z j)
  have e2 : (fun x => α.onY.mapOcc (L x)) = L' := by
    funext x
    rcases x with (j | i) | j
    · exact hmarkα _
    · exact hα i
    · exact hcommα (Z j)
  have e3 : (fun x => f.onY.mapOcc (L' x)) =
      seqJoint (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i)))
        (fun j => N.incl.mapOcc (f.onX.mapOcc (α.onX.mapOcc (Z j)))) := by
    funext x
    rcases x with (j | i) | j
    · exact hmarkf j
    · rfl
    · exact hcommf _
  have h1 : (fun i => (⟨(L i).1, f.onY.onVertex (L i).1 (L i).2⟩ :
      Occurrence K S (W.asSystem N.hμ N.Y))) = fun x => f.onY.mapOcc (L x) :=
    funext fun _ => rfl
  have h2 : (fun i => (⟨(L i).1, α.onY.onVertex (L i).1 (L i).2⟩ :
      Occurrence K S (W.asSystem M.hμ M.Y))) = fun x => α.onY.mapOcc (L x) :=
    funext fun _ => rfl
  have h3 : (fun i => (⟨(L' i).1, f.onY.onVertex (L' i).1 (L' i).2⟩ :
      Occurrence K S (W.asSystem N.hμ N.Y))) = fun x => f.onY.mapOcc (L' x) :=
    funext fun _ => rfl
  rw [h1, e1] at d1
  rw [h2, e2] at d2
  rw [h3, e3] at d3
  exact W.diagram_trans _ _ _ _ _ _
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d1) d2) d3

end
end AEC
