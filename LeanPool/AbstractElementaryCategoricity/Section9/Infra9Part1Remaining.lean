/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part1Above
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part1Forward

/-!
# Hole tip `infra_9_1_remaining`

Proposition 9.1 on the tail of eligible levels above its threshold. The forward half of clause (1)
is `infra_9_1_forward` (every level); the rest is the open hole `infra_9_1_above`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_9_1_remaining {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
          SameGaloisType p.toProj q.toProj e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (q : TupleOver K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
        ∃ (p : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx),
          SameGaloisType p.toProj q e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
        (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
        (hf : C.permitted (X := X) (Y := Y) f)
        (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
        (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull (q.toFull.restrict f hf) e (Equiv.refl _) ↔
          SameGaloisType p.toProj
            (TupleOver.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
            e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
          (hf : C.permitted (X := X) (Y := Y) f)
          (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
          (e : p.idx ≃ q.idx), p.ν = μ → q.ν = ν → #p.idx < μ →
          (General.IsTiedFreeMixed f p.toFull q.toFull e ↔
            General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q joint : P.RetainedOver (Tail.mem hT hμ) X)
        (e : p.idx ⊕ q.idx ≃ joint.idx), p.ν = μ → q.ν = μ → joint.ν = μ →
        #p.idx < μ → #q.idx < μ →
        (General.IsProductTied p.toFull q.toFull joint.toFull e ↔
          General.IsProductTied p.toProj q.toProj joint.toProj e)) := by
  obtain ⟨T, hE, hT, h1, h2, h3, h4⟩ :=
    infra_9_1_above C D hC hD P hP T5 hT5
  have hType :
      ∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
          SameGaloisType p.toProj q.toProj e (Equiv.refl _)) :=
    fun μ hμ X p q e hp hq =>
      ⟨infra_9_1_forward P hP X p q e, h1 μ hμ X p q e hp hq⟩
  have hRestriction :
      ∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
        (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
        (hf : C.permitted (X := X) (Y := Y) f)
        (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
        (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull (q.toFull.restrict f hf) e (Equiv.refl _) ↔
          SameGaloisType p.toProj
            (TupleOver.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
            e (Equiv.refl _)) := by
    intro μ hμ ν hν X Y f hf p q e hp hq
    have hType' :=
      hType μ hμ X p (SchemeProjection.RetainedOver.restrict P f hf q) e hp hq
    have hFull := P.sameGaloisType_toFull_restrict
      (f := f) (hf := hf) (q := q) (t := p.toFull) (idx := q.idx) e (Equiv.refl q.idx)
    have hProj := P.sameGaloisType_toProj_restrict
      (f := f) (hf := hf) (q := q) (t := p.toProj) (idx := q.idx) e (Equiv.refl q.idx)
    exact hFull.symm.trans (hType'.trans hProj)
  exact ⟨T, hE, hT, hType, h2, hRestriction, h3, h4⟩

end
end AEC
