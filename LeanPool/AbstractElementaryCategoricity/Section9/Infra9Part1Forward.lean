/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Projection

/-!
- result: Proposition 9.1 (Type correspondence under projection), well-definedness
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:42-53
- step: restriction induces a map $tp_{C}(v/X) \mapsto tp_{D}(v/PX)$ on types of tuples in retained
  sorts
- excerpt: At sufficiently closed levels, restriction induces a bijection on types of bounded
  tuples in any fixed list of retained sorts, given by $ tp_{C} $ (v/X) $\mapsto$$ tp_{D} $ (v/P
  X).

The map is well defined at every level and arity: a `C`-amalgam identifying two retained tuples
over `X` projects, through `P` on objects and arrows, to a `D`-amalgam identifying their
projections over `P X`. The only extra input is that `vmap` is injective, which the diagram
comparison forces.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Every vertex of a scheme object is nonempty: it has cardinality `μ ≥ ℵ₀`. -/
theorem WorkingScheme.carrier_nonempty {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
    (v : S.Vertex) : Nonempty ((W.asSystem hμ X).obj v).carrier := by
  have hμ0 : μ ≠ 0 := (aleph0_pos.trans_le (W.eligible_infinite μ hμ)).ne'
  rw [← Cardinal.mk_ne_zero_iff]
  rw [show #((W.asSystem hμ X).obj v).carrier = Model.card ((W.asSystem hμ X).obj v) from rfl,
    W.vertex_card hμ X v]
  exact hμ0

namespace SchemeProjection

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- Under the diagram comparison, `P` forgets vertices without merging them: two retained
vertices with one image give a one-element list with equal `C`-diagrams whose projections sit at
different vertices, which `D`-homogeneity rules out. -/
theorem vmap_injective (hP : P.Comparison) {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible}
    (X : C.Object μ hμ) : Function.Injective P.vmap := by
  intro v₁ v₂ h
  obtain ⟨x⟩ := C.carrier_nonempty hμ X (P.vmap v₁)
  let xs : P.Retained X PUnit.{u + 1} := fun _ => ⟨v₁, x⟩
  let ys : P.Retained X PUnit.{u + 1} := fun _ =>
    ⟨v₂, cast (congrArg (fun w => ((C.asSystem hμ X).obj w).carrier) h) x⟩
  have hfull : P.full xs = P.full ys := by
    funext i
    exact Sigma.ext h (cast_heq _ _).symm
  have hone : #PUnit.{u + 1} < μ := by
    rw [Cardinal.mk_punit]
    exact one_lt_aleph0.trans_le (C.eligible_infinite μ hμ)
  have hCeq : C.DiagramEq (X := X) (Y := X) (P.full xs) (P.full ys) := by
    rw [hfull]
    exact C.diagram_refl X _
  obtain ⟨f, -, hf⟩ :=
    (D.diagram_iso (hμ := P.levels hμ) (P.obj X) (P.obj X) (P.proj xs) (P.proj ys) hone).mp
      ((hP X X xs ys hone hone).mp hCeq)
  exact (congrArg Sigma.fst (hf PUnit.unit)).symm

/-- Two retained occurrences identified in a common `C`-object stay identified after projection. -/
theorem proj_occ_eq (hinj : Function.Injective P.vmap) {ρ μ₁ μ₂ : Cardinal.{u}}
    {hρ : ρ ∈ C.eligible} {h₁ : μ₁ ∈ C.eligible} {h₂ : μ₂ ∈ C.eligible}
    {top : C.Object ρ hρ} {A : C.Object μ₁ h₁} {B : C.Object μ₂ h₂}
    (f₁ : SystemArrow K S (C.asSystem h₁ A) (C.asSystem hρ top))
    (hf₁ : C.permitted (X := A) (Y := top) f₁)
    (f₂ : SystemArrow K S (C.asSystem h₂ B) (C.asSystem hρ top))
    (hf₂ : C.permitted (X := B) (Y := top) f₂)
    (a : Σ v : S'.Vertex, ((C.asSystem h₁ A).obj (P.vmap v)).carrier)
    (b : Σ v : S'.Vertex, ((C.asSystem h₂ B).obj (P.vmap v)).carrier)
    (h : (⟨P.vmap a.1, f₁.onVertex (P.vmap a.1) a.2⟩ : Occurrence K S (C.asSystem hρ top)) =
      ⟨P.vmap b.1, f₂.onVertex (P.vmap b.1) b.2⟩) :
    (⟨a.1, (P.arr A top f₁ hf₁).onVertex a.1 (P.iso A a.1 a.2)⟩ :
        Occurrence K S' (D.asSystem (P.levels hρ) (P.obj top))) =
      ⟨b.1, (P.arr B top f₂ hf₂).onVertex b.1 (P.iso B b.1 b.2)⟩ := by
  obtain ⟨va, xa⟩ := a
  obtain ⟨vb, xb⟩ := b
  have hv : va = vb := hinj (congrArg Sigma.fst h)
  subst hv
  have hx : f₁.onVertex (P.vmap va) xa = f₂.onVertex (P.vmap va) xb :=
    eq_of_heq (Sigma.mk.inj h).2
  simp only [P.arr_comm, hx]

/-- **Proposition 9.1, well-definedness of `tp_C(v/X) ↦ tp_D(v/PX)`.** If two retained tuples
have the same `C`-type over all of `X` (forgotten components included), their projections have the
same `D`-type over `P X`. This holds at every level and arity: the witnessing `C`-amalgam is
pushed through `P`. -/
theorem sameGaloisType_toProj (hP : P.Comparison) {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible}
    {X : C.Object μ hμ} (p q : P.RetainedOver hμ X) {idx : Type u}
    (e₁ : p.idx ≃ idx) (e₂ : q.idx ≃ idx)
    (h : SameGaloisType p.toFull q.toFull e₁ e₂) :
    SameGaloisType p.toProj q.toProj e₁ e₂ := by
  obtain ⟨ρ, hρ, top, f₁, f₂, hf₁, hf₂, hcomm, hval⟩ := h
  change SystemArrow K S (C.asSystem p.hν p.host) (C.asSystem hρ top) at f₁
  change SystemArrow K S (C.asSystem q.hν q.host) (C.asSystem hρ top) at f₂
  change C.permitted (X := p.host) (Y := top) f₁ at hf₁
  change C.permitted (X := q.host) (Y := top) f₂ at hf₂
  change ∀ v, (f₁.onVertex v).comp (p.incl.onVertex v) =
    (f₂.onVertex v).comp (q.incl.onVertex v) at hcomm
  refine ⟨ρ, P.levels hρ, P.obj top, P.arr p.host top f₁ hf₁, P.arr q.host top f₂ hf₂,
    P.arr_permitted p.host top f₁ hf₁, P.arr_permitted q.host top f₂ hf₂, ?_, ?_⟩
  · intro v
    ext y
    simp only [Language.Embedding.comp_apply]
    change (P.arr p.host top f₁ hf₁).onVertex v
          ((P.arr X p.host p.incl p.incl_arrow).onVertex v y) =
        (P.arr q.host top f₂ hf₂).onVertex v
          ((P.arr X q.host q.incl q.incl_arrow).onVertex v y)
    rw [P.arr_apply X p.host, P.arr_apply X q.host, P.arr_comm, P.arr_comm]
    have hv := DFunLike.congr_fun (hcomm (P.vmap v)) ((P.iso X v).symm y)
    simp only [Language.Embedding.comp_apply] at hv
    exact congrArg (P.iso top v) hv
  · intro i
    exact P.proj_occ_eq (P.vmap_injective hP X) f₁ hf₁ f₂ hf₂
      (p.val (e₁.symm i)) (q.val (e₂.symm i)) (hval i)

end SchemeProjection

/-- **Proposition 9.1, clause (1) forward, at every level.** Equal `C`-types over `X` of bounded
or unbounded retained tuples project to equal `D`-types over `P X`. -/
theorem infra_9_1_forward {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
    {C : WorkingScheme K S} {D : WorkingScheme K S'}
    (P : SchemeProjection C D) (hP : P.Comparison) {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible}
    (X : C.Object μ hμ) (p q : P.RetainedOver hμ X) (e : p.idx ≃ q.idx) :
    SameGaloisType p.toFull q.toFull e (Equiv.refl _) →
      SameGaloisType p.toProj q.toProj e (Equiv.refl _) :=
  P.sameGaloisType_toProj hP p q e (Equiv.refl _)

end
end AEC
