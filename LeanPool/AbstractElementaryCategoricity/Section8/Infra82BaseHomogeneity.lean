/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitDiagram

/-!
At one level, two images of a bounded list under marked arrows have the same diagram, so a
structural automorphism of the target base carries one image to the other.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_base_homogeneity {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (hlev : M.μ = N.μ)
    (f : MarkedArrow K S W P M N) (α : MarkedArrow K S W P M M)
    {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M.hμ M.X))
    (hγ : #γ < M.μ) :
    ∃ e : SystemArrow K S (W.asSystem N.hμ N.X) (W.asSystem N.hμ N.X),
      W.IsStructIso (X := N.X) (Y := N.X) e ∧
      ∀ j, e.mapOcc (f.onX.mapOcc (Z j)) = f.onX.mapOcc (α.onX.mapOcc (Z j)) := by
  have hγN : #γ < N.μ := hlev ▸ hγ
  let Zf : γ → Occurrence K S (W.asSystem N.hμ N.X) := fun j => f.onX.mapOcc (Z j)
  let Zα : γ → Occurrence K S (W.asSystem M.hμ M.X) := fun j => α.onX.mapOcc (Z j)
  let Zfα : γ → Occurrence K S (W.asSystem N.hμ N.X) := fun j => f.onX.mapOcc (Zα j)
  have d1 : W.DiagramEq (X := M.X) (Y := N.X) Z Zf := by
    have h := W.diagram_preserved M.X N.X f.onX f.onX_arrow Z hγ hγN
    have he : (fun i => (⟨(Z i).1, f.onX.onVertex (Z i).1 (Z i).2⟩ :
        Occurrence K S (W.asSystem N.hμ N.X))) = Zf := funext fun _ => rfl
    rw [he] at h
    exact h
  have d2 : W.DiagramEq (X := M.X) (Y := M.X) Z Zα := by
    have h := W.diagram_preserved M.X M.X α.onX α.onX_arrow Z hγ hγ
    have he : (fun i => (⟨(Z i).1, α.onX.onVertex (Z i).1 (Z i).2⟩ :
        Occurrence K S (W.asSystem M.hμ M.X))) = Zα := funext fun _ => rfl
    rw [he] at h
    exact h
  have d3 : W.DiagramEq (X := M.X) (Y := N.X) Zα Zfα := by
    have h := W.diagram_preserved M.X N.X f.onX f.onX_arrow Zα hγ hγN
    have he : (fun i => (⟨(Zα i).1, f.onX.onVertex (Zα i).1 (Zα i).2⟩ :
        Occurrence K S (W.asSystem N.hμ N.X))) = Zfα := funext fun _ => rfl
    rw [he] at h
    exact h
  have d := W.diagram_trans N.X M.X N.X Zf Zα Zfα
    (W.diagram_trans N.X M.X M.X Zf Z Zα (W.diagram_symm M.X N.X Z Zf d1) d2) d3
  obtain ⟨e, he, hmap⟩ := (W.diagram_iso N.X N.X Zf Zfα hγN).mp d
  exact ⟨e, he, fun j => (hmap j).symm⟩

/-- The two image joints, with the second parameter list read along the base automorphism that
carries `f Z` to `f (α Z)`. -/
theorem infra_82_image_param_diagram {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (hlev : M.μ = N.μ)
    (f : MarkedArrow K S W P M N) (α : MarkedArrow K S W P M M)
    (hαb : α.markMap = Equiv.refl _)
    {ι γ : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (hα : ∀ i, α.onY.mapOcc (t₁ i) = t₂ i)
    (Z : γ → Occurrence K S (W.asSystem M.hμ M.X))
    (hb : #((M.bIdx ⊕ ι) ⊕ γ) < M.μ) :
    ∃ e : SystemArrow K S (W.asSystem N.hμ N.X) (W.asSystem N.hμ N.X),
      W.IsStructIso (X := N.X) (Y := N.X) e ∧
      (∀ j, e.mapOcc (f.onX.mapOcc (Z j)) = f.onX.mapOcc (α.onX.mapOcc (Z j))) ∧
      W.DiagramEq (X := N.Y) (Y := N.Y)
        (seqJoint (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i)))
          (fun j => N.incl.mapOcc (f.onX.mapOcc (Z j))))
        (seqJoint (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i)))
          (fun j => N.incl.mapOcc (e.mapOcc (f.onX.mapOcc (Z j))))) := by
  have hγ : #γ < M.μ :=
    lt_of_le_of_lt (Cardinal.mk_le_of_injective (f := Sum.inr) Sum.inr_injective) hb
  obtain ⟨e, he, hmap⟩ := infra_82_base_homogeneity hlev f α Z hγ
  have hD := infra_82_orbit_diagram hlev f α hαb t₁ t₂ hα Z hb
  have hR : (fun j => N.incl.mapOcc (f.onX.mapOcc (α.onX.mapOcc (Z j)))) =
      fun j => N.incl.mapOcc (e.mapOcc (f.onX.mapOcc (Z j))) := by
    funext j
    exact congrArg N.incl.mapOcc (hmap j).symm
  rw [hR] at hD
  exact ⟨e, he, hmap, hD⟩

/-- The parameter diagram is the pair of type-joints of the two image tuples on `f Z`:
the joint carried by `f`, and the joint read back along the base automorphism. -/
theorem infra_82_image_type_diagram {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (hlev : M.μ = N.μ)
    (f : MarkedArrow K S W P M N) (α : MarkedArrow K S W P M M)
    (hαb : α.markMap = Equiv.refl _)
    {ι γ : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (hα : ∀ i, α.onY.mapOcc (t₁ i) = t₂ i)
    (Z : γ → Occurrence K S (W.asSystem M.hμ M.X))
    (hb : #((M.bIdx ⊕ ι) ⊕ γ) < M.μ) :
    ∃ (e : SystemArrow K S (W.asSystem N.hμ N.X) (W.asSystem N.hμ N.X))
      (he : W.IsStructIso (X := N.X) (Y := N.X) e),
      (∀ j, e.mapOcc (f.onX.mapOcc (Z j)) = f.onX.mapOcc (α.onX.mapOcc (Z j))) ∧
      W.DiagramEq (X := N.Y) (Y := N.Y)
        (typeJoint (p := asTuple N.incl N.incl_arrow
            (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
          (fun j => f.onX.mapOcc (Z j)))
        (typeJoint (p := asTuple (SystemArrow.comp e N.incl)
            (W.comp e N.incl (W.structural_iso N.X N.X e he) N.incl_arrow)
            (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i))))
          (fun j => f.onX.mapOcc (Z j))) := by
  obtain ⟨e, he, hmap, hD⟩ := infra_82_image_param_diagram hlev f α hαb t₁ t₂ hα Z hb
  have hψ : W.permitted (X := N.X) (Y := N.X) e := W.structural_iso N.X N.X e he
  let p1 := asTuple N.incl N.incl_arrow
    (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i)))
  let q' := asTuple (SystemArrow.comp e N.incl) (W.comp e N.incl hψ N.incl_arrow)
    (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i)))
  let Zf : γ → Occurrence K S (W.asSystem N.hμ N.X) := fun j => f.onX.mapOcc (Z j)
  have hL : typeJoint (p := p1) Zf =
      seqJoint (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i)))
        (fun j => N.incl.mapOcc (Zf j)) := by
    funext t
    cases t with
    | inl k => cases k <;> rfl
    | inr _ => rfl
  have hR : typeJoint (p := q') Zf =
      seqJoint (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i)))
        (fun j => N.incl.mapOcc (e.mapOcc (Zf j))) := by
    funext t
    cases t with
    | inl k => cases k <;> rfl
    | inr _ => rfl
  rw [← hL, ← hR] at hD
  exact ⟨e, he, hmap, hD⟩

end
end AEC
