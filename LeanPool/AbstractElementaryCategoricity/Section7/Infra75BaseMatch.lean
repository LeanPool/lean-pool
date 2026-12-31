/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75Match

/-!
The two pushforwards of one tuple from the base have the same Galois type, and a Galois match
along a pair of arrows from the base remains a match after those pushforwards are appended.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- `o` lies in the image of `incl`. -/
def InBaseImage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (o : Occurrence K S (W.asSystem hμ Y)) : Prop :=
  ∃ x : ((W.asSystem hμ X).obj o.1).carrier, o.2 = incl.onVertex o.1 x


/-- Appending base images inside the second summand, which is how a forth step extends
`b` and `c`. -/
theorem match_append_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _))
    {κ : Type u} (p : κ → Occurrence K S (W.asSystem hμ X)) :
    SameGaloisType
      (asTuple incl hincl (seqJoint b (seqJoint c
        (fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩))))
      (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂
        (fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩))))
      (Equiv.refl _) (Equiv.refl _) := by
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro j
  cases j with
  | inl i =>
    have hv := hval (Sum.inl i)
    simp only [Equiv.refl_symm] at hv ⊢
    exact hv
  | inr k =>
    cases k with
    | inl i =>
      have hv := hval (Sum.inr i)
      simp only [Equiv.refl_symm] at hv ⊢
      exact hv
    | inr i =>
      have hface :
          f1.onVertex (p i).1 (incl.onVertex (p i).1 (p i).2) =
            f2.onVertex (p i).1 (incl₂.onVertex (p i).1 (p i).2) :=
        congrFun (congrArg DFunLike.coe (hcomm (p i).1)) (p i).2
      unfold asTuple
      simp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply]
      exact congrArg
        (fun z : ((W.asSystem hρ top).obj (p i).1).carrier =>
          (⟨(p i).1, z⟩ : Occurrence K S (W.asSystem hρ top))) hface

/-- Appending an empty list of points leaves a Galois match unchanged. -/
theorem sameGalois_pad_empty {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {ι κ : Type u} [IsEmpty κ]
    (xs : ι → Occurrence K S (W.asSystem hμ Y))
    (xs₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (hmatch : SameGaloisType (asTuple incl hincl xs) (asTuple incl₂ hincl₂ xs₂)
      (Equiv.refl ι) (Equiv.refl ι)) :
    SameGaloisType
      (asTuple incl hincl (seqJoint xs (fun i : κ => IsEmpty.elim ‹IsEmpty κ› i)))
      (asTuple incl₂ hincl₂ (seqJoint xs₂ (fun i : κ => IsEmpty.elim ‹IsEmpty κ› i)))
      (Equiv.refl _) (Equiv.refl _) := by
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro j
  cases j with
  | inl i =>
    have hv := hval i
    simp only [Equiv.refl_symm] at hv ⊢
    exact hv
  | inr i => exact IsEmpty.elim ‹IsEmpty κ› i

/-- The one-step images of a matched list under the specified arrows stay matched.
The amalgam identifies each pair, and both arrows into the amalgam commute with edges. -/
theorem match_append_edges {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    let full := seqJoint b c
    let κ := Σ k : bIdx ⊕ ι, {j : S.Vertex // S.specified (full k).1 j}
    let edgeY : κ → Occurrence K S (W.asSystem hμ Y) :=
      fun p => ⟨p.2.val, (W.asSystem hμ Y).edge p.2.property (full p.1).2⟩
    let full₂ := seqJoint b₂ c₂
    let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
      sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ hmatch
    let edgeY₂ : κ → Occurrence K S (W.asSystem hμ Y₂) :=
      fun p =>
        ⟨p.2.val,
          (W.asSystem hμ Y₂).edge
            (show S.specified (full₂ p.1).1 p.2.val from hvtx p.1 ▸ p.2.property)
            (full₂ p.1).2⟩
    SameGaloisType
      (asTuple incl hincl (seqJoint b (seqJoint c edgeY)))
      (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ edgeY₂)))
      (Equiv.refl _) (Equiv.refl _) := by
  intro full κ edgeY full₂ hvtx edgeY₂
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro j
  cases j with
  | inl i =>
    have hv := hval (Sum.inl i)
    simp only [Equiv.refl_symm] at hv ⊢
    exact hv
  | inr k =>
    cases k with
    | inl i =>
      have hv := hval (Sum.inr i)
      simp only [Equiv.refl_symm] at hv ⊢
      exact hv
    | inr p =>
      have hpt := hval p.1
      dsimp [asTuple] at hpt
      change
        (⟨(seqJoint b c p.1).1,
            f1.onVertex (seqJoint b c p.1).1 (seqJoint b c p.1).2⟩ :
          Occurrence K S (W.asSystem hρ top)) =
        ⟨(seqJoint b₂ c₂ p.1).1,
            f2.onVertex (seqJoint b₂ c₂ p.1).1 (seqJoint b₂ c₂ p.1).2⟩ at hpt
      generalize ho : seqJoint b c p.1 = o at hpt
      generalize ho₂ : seqJoint b₂ c₂ p.1 = o₂ at hpt
      rcases o with ⟨v, x⟩
      rcases o₂ with ⟨v₂, y⟩
      have hvtx : v = v₂ := (Sigma.ext_iff.mp hpt).1
      cases hvtx
      have hcarrier : f1.onVertex v x = f2.onVertex v y :=
        eq_of_heq (Sigma.ext_iff.mp hpt).2
      have hs : S.specified v p.2.val := by
        have hspec := p.2.property
        simpa [full, ho] using hspec
      have hY := DFunLike.congr_fun (f1.comm hs) x
      have hY₂ := DFunLike.congr_fun (f2.comm hs) y
      have hface :
          f1.onVertex p.2.val ((W.asSystem hμ Y).edge hs x) =
            f2.onVertex p.2.val ((W.asSystem hμ Y₂).edge hs y) :=
        hY.trans ((congrArg ((W.asSystem hρ top).edge hs) hcarrier).trans hY₂.symm)
      have edge_of_eq {sys : SystemObject K S}
          {o : Occurrence K S sys} {v0 : S.Vertex} {x0 : (sys.obj v0).carrier}
          (heq : o = ⟨v0, x0⟩) {j : S.Vertex}
          (hs0 : S.specified o.1 j) (hs' : S.specified v0 j) :
          sys.edge hs0 o.2 = sys.edge hs' x0 := by
        rcases o with ⟨v1, x1⟩
        have hv1 : v1 = v0 := congrArg Sigma.fst heq
        cases hv1
        have hx1 : x1 = x0 := eq_of_heq (Sigma.ext_iff.mp heq).2
        subst hx1
        exact congrArg (fun h => sys.edge h x1) (Subsingleton.elim hs0 hs')
      have hYL : (W.asSystem hμ Y).edge p.2.property (full p.1).2 =
          (W.asSystem hμ Y).edge hs x :=
        edge_of_eq (sys := W.asSystem hμ Y) ho p.2.property hs
      have hs₂ : S.specified (full₂ p.1).1 p.2.val := hvtx p.1 ▸ p.2.property
      have hYR : (W.asSystem hμ Y₂).edge hs₂ (full₂ p.1).2 =
          (W.asSystem hμ Y₂).edge hs y :=
        edge_of_eq (sys := W.asSystem hμ Y₂) ho₂ hs₂ hs
      have hpush :
          f1.onVertex p.2.val ((W.asSystem hμ Y).edge p.2.property (full p.1).2) =
            f2.onVertex p.2.val ((W.asSystem hμ Y₂).edge hs₂ (full₂ p.1).2) := by
        rw [hYL, hYR]
        exact hface
      unfold asTuple edgeY edgeY₂
      dsimp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply]
      exact congrArg
        (fun z : ((W.asSystem hρ top).obj p.2.val).carrier =>
          (⟨p.2.val, z⟩ : Occurrence K S (W.asSystem hρ top))) hpush

end
end AEC
