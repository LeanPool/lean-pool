/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledAlignment

/-!
- result: Proposition 11.7, aligned small geometric system (Stage B5)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:410-422
- excerpt: "Given at most a parameters in the large system, the resulting small presentation
  contains them, has size a in every tile and buffer, and computes the support records of all
  its θ-tuples correctly. Its inclusion is an actual arrow by Proposition 11.6."

The cofinal family of small profile ordinals and the large profile ordinal are inputs to this
local alignment step, as in Proposition 3.9. `infra_11_7_common_profile` produces them with a
common system-orbit profile, and `infra_11_7_reversal` carries out the two-union contradiction.
-/

@[expose] public section

namespace AEC
section

universe u
open Cardinal

theorem infra_11_7_aligned {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (T : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))}
    (σ : ActiveLabel L ↪ ℕ) (θ a μ : Cardinal.{u}) (β : Ordinal.{u})
    (hθ : ℵ₀ ≤ θ) (ha : Order.succ θ ≤ a) (hμ : a < μ)
    (hβ : AdditivelyIndecomposable β) (hβcard : β.card = μ) (hcofβ : a < Ordinal.cof β)
    (Deltas : Set Ordinal.{u})
    (hspec : ∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
      θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord)
    (hcofinal : ∀ η : Ordinal.{u}, η < (Order.succ a).ord → ∃ δ ∈ Deltas, η ≤ δ)
    (hpres : Prop116Presents T n L a) (hmaps : Prop116Arrows T n L a μ)
    (d : TiledOrders T.J₀ σ) (hd : d.IsAt μ)
    (eb : ∀ i, HOrder β ≃o d.buffer i) (et : ∀ i, HOrder β ≃o d.tile i)
    {Y : GeometricSystem K n L} {PY : Y.IsPointed D} (pY : TiledPresentation T d PY)
    {χ : Type u} (ys : χ → Σ s, (Y.vertex s).carrier) (hχ : #χ ≤ a) :
    ∃ δ ∈ Deltas, ∃ d' : TiledOrders T.J₀ σ,
      d'.IsAt a ∧
      (∀ i, Nonempty (HOrder δ ≃o d'.buffer i)) ∧
      (∀ i, Nonempty (HOrder δ ≃o d'.tile i)) ∧
      ∃ (X : GeometricSystem K n L) (PX : X.IsPointed D)
        (pX : TiledPresentation T d' PX) (f : PointedSystemMap PX PY),
        X.UniformAt a ∧ (∀ s, Model.card (X.vertex s) = a) ∧
        (∀ j, ∃ x : (X.vertex (ys j).1).carrier, f.onVertex (ys j).1 x = (ys j).2) ∧
        ∀ {ι : Type u}, #ι ≤ θ → ∀ (c : TiledRecordCode T σ ι)
          (xs : ι → Σ s, (X.vertex s).carrier), c.RealizesTuple pX xs →
            c.RealizesTuple pY (fun j => ⟨(xs j).1, f.onVertex (xs j).1 (xs j).2⟩) := by
  classical
  have hinf : ℵ₀ ≤ a := hθ.trans ((Order.le_succ θ).trans ha)
  choose terms hterms using fun j => T.E.realize_surjective (pY.iso (ys j).1 (ys j).2)
  let Args := Σ j : χ, Fin (T.E.arity (terms j).label)
  have hargs : #Args ≤ a := by
    let f : Args → χ × ULift.{u} ℕ := fun p => (p.1, ⟨p.2.val⟩)
    have hf : Function.Injective f := by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have hij : i = j := congrArg Prod.fst h
      subst j
      have hkl : k = l := Fin.ext (congrArg (fun p => p.2.down) h)
      subst l
      rfl
    calc
      #Args ≤ #(χ × ULift.{u} ℕ) := Cardinal.mk_le_of_injective hf
      _ = #χ * ℵ₀ := by simp
      _ ≤ a * a := mul_le_mul' hχ hinf
      _ = a := Cardinal.mul_eq_self hinf
  obtain ⟨δ, hδ, d', e, hd', heb, het, hcover, hocc⟩ :=
    TiledOrders.exists_aligned_embedding θ a μ β hθ ha hμ hβ hβcard hcofβ Deltas hspec
      hcofinal d eb et (fun p : Args => ((terms p.1).pos p.2).val) hargs
  obtain ⟨X, PX, hX, hcard, ⟨pX⟩⟩ := hpres σ d' hd'
  obtain ⟨f, hf⟩ := hmaps σ d' d hd' hd X Y PX PY pX pY e
  refine ⟨δ, hδ, d', hd', heb, het, X, PX, pX, f, hX, hcard, ?_, ?_⟩
  · intro j
    have hpos : ∀ k, (terms j).pos k ∈ Set.range (e.vertexMap (ys j).1) := by
      intro k
      obtain ⟨q, hq⟩ := hcover ⟨j, k⟩
      have hret : d'.Retained (ys j).1 q := by
        intro i hi
        apply ((terms j).pos k).property i
        rw [← hq, e.tileOf_posMap]
        exact hi
      exact ⟨⟨q, hret⟩, Subtype.ext hq⟩
    choose pos hpos using hpos
    have hinc : StrictMono pos := by
      intro k l hkl
      apply (e.vertexMap (ys j).1).lt_iff_lt.mp
      rw [hpos, hpos]
      exact (terms j).increasing hkl
    let t := SupportTerm.mk (terms j).label pos hinc
    refine ⟨(pX.iso (ys j).1).symm (T.E.realize t), ?_⟩
    apply (pY.iso (ys j).1).injective
    rw [hf, FirstOrder.Language.Equiv.apply_symm_apply, T.E.realize_map]
    have ht : SupportTerm.mk t.label ((e.vertexMap (ys j).1) ∘ t.pos)
        ((e.vertexMap (ys j).1).strictMono.comp t.increasing) = terms j :=
      SupportTerm.ext_of_label_eq rfl (fun k => hpos k)
    rw [ht, hterms]
  · intro ι hι c xs hx
    exact hx.map hθ pX pY e hocc f hf hι c xs

end
end AEC
