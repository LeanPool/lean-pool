/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.MajorityValue
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary

/-!
The joint of a tuple with its parameters is a majority value of any approximation sequence,
and two sequence-moves of one query are answered by the same diagram.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_72_majority_eq_type {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {p : TupleOver K S W hμ A}
    (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ A)) (hι : #ι ≤ seq.τ) :
    IsMajorityValue seq Z p.hν p.host (typeJoint (p := p) Z) := by
  have hfew := seq.few_exceptions Z hι
  change
    # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := p.host)
          (seqJoint (seq.family i) Z) (typeJoint (p := p) Z)} ≤ #ι + aleph0
  let e : {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := p.host)
          (seqJoint (seq.family i) Z) (typeJoint (p := p) Z)} ≃
      {i : seq.κIndex //
        ¬ W.DiagramEq (X := p.host) (Y := A)
          (typeJoint (p := p) Z) (seqJoint (seq.family i) Z)} :=
    ⟨fun ⟨i, hi⟩ => ⟨i, fun h => hi (W.diagram_symm _ _ _ _ h)⟩,
      fun ⟨i, hi⟩ => ⟨i, fun h => hi (W.diagram_symm _ _ _ _ h)⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr e]
  exact hfew

theorem infra_72_majority_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {p : TupleOver K S W hμ A}
    (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ A))
    {ν₁ ν₂ : Cardinal.{u}} {hν₁ : ν₁ ∈ W.eligible} {hν₂ : ν₂ ∈ W.eligible}
    {repr₁ : W.Object ν₁ hν₁} {repr₂ : W.Object ν₂ hν₂}
    (xs : p.idx ⊕ ι → Occurrence K S (W.asSystem hν₁ repr₁))
    (ys : p.idx ⊕ ι → Occurrence K S (W.asSystem hν₂ repr₂))
    (hx : IsMajorityValue seq Z hν₁ repr₁ xs)
    (hy : IsMajorityValue seq Z hν₂ repr₂ ys)
    (hκ : #ι + aleph0 < #seq.κIndex) :
    W.DiagramEq (X := repr₁) (Y := repr₂) xs ys := by
  classical
  by_contra hne
  let Exc₁ : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := A) (Y := repr₁) (seqJoint (seq.family i) Z) xs}
  let Exc₂ : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := A) (Y := repr₂) (seqJoint (seq.family i) Z) ys}
  have hcover : (Set.univ : Set seq.κIndex) ⊆ Exc₁ ∪ Exc₂ := by
    intro i _
    by_cases hxs : W.DiagramEq (X := A) (Y := repr₁) (seqJoint (seq.family i) Z) xs
    · by_cases hys : W.DiagramEq (X := A) (Y := repr₂) (seqJoint (seq.family i) Z) ys
      · exact False.elim (hne (W.diagram_trans _ _ _ _ _ _
          (W.diagram_symm _ _ _ _ hxs) hys))
      · exact Or.inr hys
    · exact Or.inl hxs
  have hExc₁ : #Exc₁ ≤ #ι + aleph0 := by
    change # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := repr₁) (seqJoint (seq.family i) Z) xs} ≤ _
    exact hx
  have hExc₂ : #Exc₂ ≤ #ι + aleph0 := by
    change # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := repr₂) (seqJoint (seq.family i) Z) ys} ≤ _
    exact hy
  have hle : #seq.κIndex ≤ (#ι + aleph0) + (#ι + aleph0) := by
    have huni : #(Set.univ : Set seq.κIndex) = #seq.κIndex := Cardinal.mk_univ
    rw [← huni]
    exact (Cardinal.mk_le_mk_of_subset hcover).trans
      ((Cardinal.mk_union_le _ _).trans (add_le_add hExc₁ hExc₂))
  have hinfκ : aleph0 ≤ #seq.κIndex :=
    (le_add_self (a := aleph0) (b := #ι)).trans (le_of_lt hκ)
  have hsum : (#ι + aleph0) + (#ι + aleph0) < #seq.κIndex :=
    Cardinal.add_lt_of_lt hinfκ hκ hκ
  exact not_le_of_gt hsum hle

/-- Two sequence-moves of one query are answered by the same diagram in the tuple's host. -/
theorem infra_72_moves_agree_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {q : TupleOver K S W hν A} (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 Z1 : ι → Occurrence K S (W.asSystem hν A))
    (hmove0 : General.infra78IsMoveMixed f seq Z Z0)
    (hmove1 : General.infra78IsMoveMixed f seq Z Z1)
    (hι : #ι ≤ seq.τ) (hκ : #ι + ℵ₀ < #seq.κIndex) :
    W.DiagramEq (X := q.host) (Y := q.host)
      (typeJoint (p := q) Z0) (typeJoint (p := q) Z1) := by
  classical
  let Exc0 : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := A) (Y := q.host)
      (seqJoint (seq.family i) Z0) (typeJoint (p := q) Z0)}
  let Exc1 : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := A) (Y := q.host)
      (seqJoint (seq.family i) Z1) (typeJoint (p := q) Z1)}
  have hExc0 : #Exc0 ≤ #ι + ℵ₀ := by
    change # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := q.host)
          (seqJoint (seq.family i) Z0) (typeJoint (p := q) Z0)} ≤ _
    exact infra_72_majority_eq_type seq Z0 hι
  have hExc1 : #Exc1 ≤ #ι + ℵ₀ := by
    change # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := q.host)
          (seqJoint (seq.family i) Z1) (typeJoint (p := q) Z1)} ≤ _
    exact infra_72_majority_eq_type seq Z1 hι
  have hinf : ℵ₀ ≤ #ι + ℵ₀ := le_add_self
  have ⟨i, hi0, hi1⟩ : ∃ i, i ∉ Exc0 ∧ i ∉ Exc1 := by
    by_contra hno
    push Not at hno
    have hU : Exc0 ∪ Exc1 = Set.univ := Set.eq_univ_of_forall fun k => by
      by_cases hk : k ∈ Exc0
      · exact Or.inl hk
      · exact Or.inr (hno k hk)
    have hle : #seq.κIndex ≤ #ι + ℵ₀ := by
      rw [← Cardinal.mk_univ, ← hU]
      exact (Cardinal.mk_union_le Exc0 Exc1).trans
        ((add_le_add hExc0 hExc1).trans (Cardinal.add_eq_self hinf).le)
    exact absurd hκ (not_lt_of_ge hle)
  have h0 : W.DiagramEq (X := A) (Y := q.host)
      (seqJoint (seq.family i) Z0) (typeJoint (p := q) Z0) := by
    simpa [Exc0] using hi0
  have h1 : W.DiagramEq (X := A) (Y := q.host)
      (seqJoint (seq.family i) Z1) (typeJoint (p := q) Z1) := by
    simpa [Exc1] using hi1
  have hJoint : W.DiagramEq (X := A) (Y := A)
      (seqJoint (seq.family i) Z0) (seqJoint (seq.family i) Z1) :=
    W.diagram_trans A B A _ _ _
      (hmove0 i) (W.diagram_symm A B _ _ (hmove1 i))
  exact W.diagram_trans q.host A q.host _ _ _
    (W.diagram_symm A q.host _ _ h0)
    (W.diagram_trans A A q.host _ _ _ hJoint h1)

end
end AEC
