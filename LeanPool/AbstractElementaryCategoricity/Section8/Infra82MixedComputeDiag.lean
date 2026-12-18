/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitDiagram

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:97-99
- step: "Matched small approximation lists can be matched in the two large bases ... Those lists
  compute the transported types": the joint lists `(b₁, f₁ t₁, f₁ Z)` of `N₁.Y` and
  `(b₂, f₂ t₂, f₂ (α Z))` of `N₂.Y` have the same diagram (both are images of one list of `M₁.Y`
  under arrows).
- note: any-scheme port of `infra_82_orbit_diagram_cross_single` (ComparisonSingle /
  PairOrbitSingle); same-level form `infra_82_orbit_diagram` (proved).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_compute_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M₁ M₂ N₁ N₂ : MarkedPair K S W P}
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (α : MarkedArrow K S W P M₁ M₂)
    {ι γ : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
    (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y))
    (hα : ∀ i, α.onY.mapOcc (t₁ i) = t₂ i)
    (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X))
    (hb₁ : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₁.μ) (hb₂ : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₂.μ)
    (hbN₁ : #((M₁.bIdx ⊕ ι) ⊕ γ) < N₁.μ) (hbN₂ : #((M₁.bIdx ⊕ ι) ⊕ γ) < N₂.μ) :
    W.DiagramEq (X := N₁.Y) (Y := N₂.Y)
      (seqJoint (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i)))
        (fun j => N₁.incl.mapOcc (f₁.onX.mapOcc (Z j))))
      (seqJoint (seqJoint (fun k => N₂.b (f₂.markMap (α.markMap k)))
          (fun i => f₂.onY.mapOcc (t₂ i)))
        (fun j => N₂.incl.mapOcc (f₂.onX.mapOcc (α.onX.mapOcc (Z j))))) := by
  have hcomm : ∀ {A B : MarkedPair K S W P} (g : MarkedArrow K S W P A B)
      (x : Occurrence K S (W.asSystem A.hμ A.X)),
      g.onY.mapOcc (A.incl.mapOcc x) = B.incl.mapOcc (g.onX.mapOcc x) := fun g x =>
    congrArg (Sigma.mk x.1) (congrArg (fun h => SystemArrow.onVertex h x.1 x.2) g.comm)
  let L : (M₁.bIdx ⊕ ι) ⊕ γ → Occurrence K S (W.asSystem M₁.hμ M₁.Y) :=
    seqJoint (seqJoint M₁.b t₁) (fun j => M₁.incl.mapOcc (Z j))
  let L' : (M₁.bIdx ⊕ ι) ⊕ γ → Occurrence K S (W.asSystem M₂.hμ M₂.Y) :=
    seqJoint (seqJoint (fun k => M₂.b (α.markMap k)) t₂)
      (fun j => M₂.incl.mapOcc (α.onX.mapOcc (Z j)))
  have d1 := W.diagram_preserved M₁.Y N₁.Y f₁.onY f₁.onY_arrow L hb₁ hbN₁
  have d2 := W.diagram_preserved M₁.Y M₂.Y α.onY α.onY_arrow L hb₁ hb₂
  have d3 := W.diagram_preserved M₂.Y N₂.Y f₂.onY f₂.onY_arrow L' hb₂ hbN₂
  have e1 : (fun x => (⟨(L x).1, f₁.onY.onVertex (L x).1 (L x).2⟩ :
      Occurrence K S (W.asSystem N₁.hμ N₁.Y))) =
      seqJoint (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i)))
        (fun j => N₁.incl.mapOcc (f₁.onX.mapOcc (Z j))) := by
    funext x
    rcases x with (k | i) | j
    · exact f₁.preserves_mark k
    · rfl
    · exact hcomm f₁ (Z j)
  have e2 : (fun x => (⟨(L x).1, α.onY.onVertex (L x).1 (L x).2⟩ :
      Occurrence K S (W.asSystem M₂.hμ M₂.Y))) = L' := by
    funext x
    rcases x with (k | i) | j
    · exact α.preserves_mark k
    · exact hα i
    · exact hcomm α (Z j)
  have e3 : (fun x => (⟨(L' x).1, f₂.onY.onVertex (L' x).1 (L' x).2⟩ :
      Occurrence K S (W.asSystem N₂.hμ N₂.Y))) =
      seqJoint (seqJoint (fun k => N₂.b (f₂.markMap (α.markMap k)))
          (fun i => f₂.onY.mapOcc (t₂ i)))
        (fun j => N₂.incl.mapOcc (f₂.onX.mapOcc (α.onX.mapOcc (Z j)))) := by
    funext x
    rcases x with (k | i) | j
    · exact f₂.preserves_mark _
    · rfl
    · exact hcomm f₂ _
  rw [e1] at d1
  rw [e2] at d2
  rw [e3] at d3
  exact W.diagram_trans _ _ _ _ _ _
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d1) d2) d3

end
end AEC
