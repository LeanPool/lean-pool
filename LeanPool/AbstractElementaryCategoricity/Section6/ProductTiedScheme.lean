/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaMove
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
# Proposition 6.12, arbitrary working scheme: vocabulary

`General.IsFiniteProductTiedLevel`: finite tied products with every partial product at the level of
`A`
(the body of the single-model `IsFiniteProductTiedLevel`, `AEC/Section6/ProductTied.lean`, with
`P.scheme ↦ W`). Reading (interpretation, as in the single-model port): the partial products of a
finite
product are types over `A`, i.e. actual `μ`-types (aec.tex 2664, Cor 6.7: "Types of tuples of
length less
than ν over A obtained in a larger object are actual ν-types").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace General

/-- Finite tied products with every partial product at the level of `A`. -/
def IsFiniteProductTiedLevel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ} :
    (n : ℕ) → (b : Fin n → TupleOver K S W hμ A) →
    (joint : TupleOver K S W hμ A) →
    ((Σ i, (b i).idx) ≃ joint.idx) → Prop
  | 0, _, joint, _ => IsEmpty joint.idx
  | n + 1, b, joint, E =>
      ∃ (left : TupleOver K S W hμ A)
        (El : (Σ i : Fin n, (b i.castSucc).idx) ≃ left.idx),
        left.ν = μ ∧
        IsFiniteProductTiedLevel n (fun i => b i.castSucc) left El ∧
        ∃ e : left.idx ⊕ (b (Fin.last n)).idx ≃ joint.idx,
          IsProductTied left (b (Fin.last n)) joint e ∧
          (∀ (i : Fin n) (k : (b i.castSucc).idx), E ⟨i.castSucc, k⟩ = e (Sum.inl (El ⟨i, k⟩))) ∧
          (∀ k : (b (Fin.last n)).idx, E ⟨Fin.last n, k⟩ = e (Sum.inr k))

theorem IsFiniteProductTiedLevel.toPlain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ} :
    ∀ (n : ℕ) (b : Fin n → TupleOver K S W hμ A)
      (joint : TupleOver K S W hμ A) (E : (Σ i, (b i).idx) ≃ joint.idx),
      IsFiniteProductTiedLevel n b joint E → IsFiniteProductTied n b joint E
  | 0, _, _, _, h => h
  | n + 1, b, joint, E, h => by
    obtain ⟨left, El, -, hL, e, hP, h1, h2⟩ := h
    exact ⟨left, El, IsFiniteProductTiedLevel.toPlain n _ left El hL, e, hP, h1, h2⟩

end General

/-- Reindexing both sides of a Galois identification along one equivalence (any scheme). -/
theorem infra_612s_sameGalois_trans_equiv {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ A} {ι ι' : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι} (h : SameGaloisType t1 t2 e1 e2) (g : ι ≃ ι') :
    SameGaloisType t1 t2 (e1.trans g) (e2.trans g) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => hv (g.symm i)⟩

/-- `a ⊕ (b ⊕ c) ≃ b ⊕ (a ⊕ c)`. -/
def infra612sSwap3 (a b c : Type u) : a ⊕ (b ⊕ c) ≃ b ⊕ (a ⊕ c) where
  toFun
    | Sum.inl x => Sum.inr (Sum.inl x)
    | Sum.inr (Sum.inl y) => Sum.inl y
    | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr z)
  invFun
    | Sum.inl y => Sum.inr (Sum.inl y)
    | Sum.inr (Sum.inl x) => Sum.inl x
    | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr z)
  left_inv := by rintro (x | y | z) <;> rfl
  right_inv := by rintro (y | x | z) <;> rfl

/-- `(a ⊕ b) ⊕ c ≃ b ⊕ (a ⊕ c)`. -/
def infra612sSwap3' (a b c : Type u) : (a ⊕ b) ⊕ c ≃ b ⊕ (a ⊕ c) where
  toFun
    | Sum.inl (Sum.inl x) => Sum.inr (Sum.inl x)
    | Sum.inl (Sum.inr y) => Sum.inl y
    | Sum.inr z => Sum.inr (Sum.inr z)
  invFun
    | Sum.inl y => Sum.inl (Sum.inr y)
    | Sum.inr (Sum.inl x) => Sum.inl (Sum.inl x)
    | Sum.inr (Sum.inr z) => Sum.inr z
  left_inv := by rintro ((x | y) | z) <;> rfl
  right_inv := by rintro (y | x | z) <;> rfl

/-- `SameGaloisType` ⇒ `DiagramEq` of aligned type-joints, hosts at any levels (parameters bounded
below the level of `A`; any scheme, port of `infra_612_dEq_of_sameGalois`). -/
theorem infra_612s_dEq_of_sameGalois {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ A} {ι : Type u} {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2) {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ A))
    (hι : #ι < μ) (hβ : #β < μ) :
    W.DiagramEq (X := t1.host) (Y := t2.host)
      (alignJoint e1 (typeJoint (p := t1) Z)) (alignJoint e2 (typeJoint (p := t2) Z)) := by
  have hα : #(ι ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hι hβ
  exact infra_79s_diagramEq_of_sameGalois h Z
    (infra_79s_lt_host t1 (alignJoint e1 (typeJoint (p := t1) Z)) hα)
    (infra_79s_lt_host t2 (alignJoint e2 (typeJoint (p := t2) Z)) hα)

/-- With no vertices every list is empty, and any two equally indexed lists along a permitted
arrow have equal diagrams (`diagram_preserved` on the empty list). -/
theorem infra_612s_dEq_of_noVertex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hv : ¬ Nonempty S.Vertex)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem hν A)) (ys : α → Occurrence K S (W.asSystem hμ B)) :
    W.DiagramEq (X := A) (Y := B) xs ys := by
  have : IsEmpty α := ⟨fun a => hv ⟨(xs a).1⟩⟩
  have h0 : ∀ {c : Cardinal.{u}}, c ∈ W.eligible → #α < c := fun hc => by
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite _ hc)
  exact infra_613s_diagramEq_of_eq (W.diagram_preserved A B f hf xs (h0 hν) (h0 hμ))
    (fun a => isEmptyElim a) (fun a => isEmptyElim a)

/-- **Moves along any permitted arrow (any scheme).** `infra_610s_ta_move` with the level
comparison `ν ≤ μ` read off the arrow (`vertex_card`); with no vertices the move is trivial. -/
theorem infra_612s_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    {p : TupleOver K S W hν A} (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B)) (hι : #ι < ν) :
    ∃ Z0 : ι → Occurrence K S (W.asSystem hν A), General.infra78IsMoveMixed f seq Z Z0 := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have h : Model.card ((W.asSystem hν A).obj v) ≤ Model.card ((W.asSystem hμ B).obj v) :=
      Cardinal.mk_le_of_injective (f.onVertex v).injective
    have h' := h.trans_eq (W.vertex_card hμ B v)
    rw [W.vertex_card hν A v] at h'
    exact infra_610s_ta_move hW f hf h' seq Z hι
  · exact ⟨fun i => (hv ⟨(Z i).1⟩).elim, fun i => infra_612s_dEq_of_noVertex hv f hf _ _⟩


end
end AEC
