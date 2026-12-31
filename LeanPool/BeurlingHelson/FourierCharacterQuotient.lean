/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCharacterLine
public import LeanPool.BeurlingHelson.FourierCompactPhaseUnique
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Algebra.Group.Basic

/-! # Quotient of a group by the joint kernel of characters -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCharacterQuotient
open UnitAddTorus FourierCharacterRelations FourierCharacterLine
variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup Γ]

/-- The homomorphism sending `g` to the family of all character values `χ γ g`. -/
def evalAll (χ : Γ →+ (G →+ UnitAddCircle)) : G→+(Γ→UnitAddCircle) where
  toFun g γ := χ γ g
  map_zero' := by funext γ;simp
  map_add' := by intro x y;funext γ;simp

/-- The image of the joint evaluation map of the characters `χ`. -/
abbrev Q (χ : Γ →+ (G →+ UnitAddCircle)) := (evalAll χ).range

/-- The joint evaluation map with codomain restricted to its range `Q χ`. -/
def proj (χ : Γ →+ (G →+ UnitAddCircle)) : G→+Q χ where
  toFun g := ⟨evalAll χ g,⟨g,rfl⟩⟩
  map_zero' := by ext γ;simp [evalAll]
  map_add' := by intro x y;ext γ;simp [evalAll]

omit [TopologicalSpace G] [CompactSpace G] in
theorem proj_surjective (χ : Γ →+ (G →+ UnitAddCircle)) : Function.Surjective (proj χ) := by
  intro x
  obtain ⟨g,hg⟩:=x.property
  exact ⟨g,Subtype.ext hg⟩

omit [CompactSpace G] in
theorem proj_continuous (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ)) :
    Continuous (proj χ) := (continuous_pi hc).subtype_mk _

theorem proj_quotient (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ)) :
    Topology.IsQuotientMap (proj χ) :=
  Topology.IsQuotientMap.of_surjective_continuous (proj_surjective χ) (proj_continuous χ hc)

theorem Q_compact (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ)) :
    CompactSpace (Q χ) := Function.Surjective.compactSpace (proj_continuous χ hc)
        (proj_surjective χ)

/-- The homomorphism on `Γ` given by the coordinates of a point of `Q χ`. -/
def qChar (χ : Γ →+ (G →+ UnitAddCircle)) (x : Q χ) : Γ→+UnitAddCircle where
  toFun := x.val
  map_zero' := by obtain ⟨x,hx,h⟩:=x;change x 0=0; obtain ⟨g,rfl⟩:=h;simp [evalAll]
  map_add' := by intro a b;obtain ⟨x,h⟩:=x;obtain ⟨g,rfl⟩:=h; simp [evalAll]

/-- The one-parameter subgroup of `Q χ` given by the characters `lineChar i t` of `Γ`. -/
def qLine (χ : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χ)
    (hc : ∀ γ, Continuous (χ γ)) (i : Γ →+ ℝ) : ℝ→+Q χ where
  toFun t := ⟨lineChar i t,by
    obtain ⟨g,hg⟩ := eval_line_realized χ hi hc i t
    exact ⟨g,funext hg⟩⟩
  map_zero' := by ext γ;simp [lineChar]
  map_add' := by intro t s;ext γ;exact lineChar_add i t s γ

theorem qLine_continuous (χ : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χ)
    (hc : ∀ γ, Continuous (χ γ)) (i : Γ →+ ℝ) : Continuous (qLine χ hi hc i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro γ
  change Continuous (fun t:ℝ=>((t*i γ:ℝ):UnitAddCircle))
  exact (AddCircle.continuous_mk' (p:= (1:ℝ))).comp (continuous_id.mul continuous_const)

theorem qLine_dense (χ : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χ)
    (hc : ∀ γ, Continuous (χ γ)) (i : Γ →+ ℝ) (hI : Function.Injective i) :
    DenseRange (qLine χ hi hc i) := by
  intro x
  rw [closure_subtype,←Set.range_comp]
  exact line_approximates i hI (qChar χ x)

/-- A continuous real function constant on evaluation fibres descends as
an actual continuous real function, using compact-to-Hausdorff quotient. -/
theorem continuous_descent (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ))
    (P : C(G, ℝ)) (hP : ∀ x y, proj χ x = proj χ y → P x = P y) :
    ∃ Pq:C(Q χ,ℝ),∀ g,Pq (proj χ g)=P g := by
  classical
  let p : Q χ→ℝ := fun x=>P ((proj_surjective χ x).choose)
  have he : ∀ g,p (proj χ g)=P g := by
    intro g
    apply hP
    exact (proj_surjective χ (proj χ g)).choose_spec
  have hcont : Continuous p := by
    apply (proj_quotient χ hc).continuous_iff.mpr
    convert P.continuous using 1
    exact funext he
  exact ⟨⟨p,hcont⟩,he⟩

variable [IsTopologicalAddGroup G] [PreconnectedSpace G]

/-- A real lift of a circle-valued signal constant on evaluation fibres
is itself constant on fibres. Connectedness fixes the integer difference;
compactness's maximum and minimum force that difference to vanish. -/
theorem real_lift_fibre_constant (χ : Γ →+ (G →+ UnitAddCircle)) (P : C(G, ℝ))
    (hP : ∀ x y, proj χ x = proj χ y → Circle.exp (P x) = Circle.exp (P y)) :
    ∀ x y,proj χ x=proj χ y→P x=P y := by
  intro x y hxy
  let h := y-x
  have hh : proj χ h=0 := by simp [h,hxy]
  let A : C(G,ℝ) := ⟨fun z=>P (z+h),P.continuous.comp (continuous_id.add continuous_const)⟩
  have he (z:G) : Circle.exp (A z)=Circle.exp (P z) := by
    apply hP
    rw [map_add,hh,add_zero]
  obtain ⟨s,_,hs⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty P.continuous.continuousOn
  obtain ⟨t,_,ht⟩:=isCompact_univ.exists_isMinOn Set.univ_nonempty P.continuous.continuousOn
  have Hs := FourierCompactPhaseUnique.equal_phase_difference_constant A P he s x
  have Ht := FourierCompactPhaseUnique.equal_phase_difference_constant A P he t x
  have hs' : P (s+h)≤P s := hs (Set.mem_univ _)
  have ht' : P t≤P (t+h) := ht (Set.mem_univ _)
  change P (x+h)-P x=P (s+h)-P s at Hs
  change P (x+h)-P x=P (t+h)-P t at Ht
  have hexy : x+h=y := by dsimp [h];abel_nf
  rw [hexy] at Hs Ht
  linarith

theorem real_lift_descent (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ))
    (P : C(G, ℝ)) (hP : ∀ x y, proj χ x = proj χ y → Circle.exp (P x) = Circle.exp (P y)) :
    ∃ Pq:C(Q χ,ℝ),∀ g,Pq (proj χ g)=P g :=
  continuous_descent χ hc P (real_lift_fibre_constant χ P hP)

end FourierCharacterQuotient

end
end FourierBank
