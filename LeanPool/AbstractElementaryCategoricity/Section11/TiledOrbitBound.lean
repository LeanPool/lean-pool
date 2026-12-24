/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledRecord

/-!
# A level-independent palette for joint system orbits

Codes use the tuple's fixed index type, finite term occurrences, the initial
order, and the finite slot labels. They do not use the receiving cardinal.
-/

@[expose] public section

namespace AEC

universe u
open Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {T : PointedOrderTemplate D} {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d : TiledOrders T.J₀ σ}
  {X : GeometricSystem K n L} {PX : X.IsPointed D} {ι : Type u}

/-- Equivalence of the tuples by an isomorphism preserving the pointed geometric system. -/
def SamePointedSystemOrbit (PX : X.IsPointed D)
    (xs ys : ι → Σ s, (X.vertex s).carrier) : Prop :=
  ∃ (f g : PointedSystemMap PX PX),
    (∀ s x, g.onVertex s (f.onVertex s x) = x) ∧
    (∀ s x, f.onVertex s (g.onVertex s x) = x) ∧
    ∀ j, (⟨(xs j).1, f.onVertex (xs j).1 (xs j).2⟩ : Σ s, (X.vertex s).carrier) = ys j

/-- Whether the given tuple realizes the coded labels, positions, and slot records in the tiled
presentation. -/
def TiledRecordCode.RealizesTuple (c : TiledRecordCode T σ ι)
    (pX : TiledPresentation T d PX) (xs : ι → Σ s, (X.vertex s).carrier) : Prop :=
  ∃ a : c.toRecord.Realization d, ∀ j,
    xs j = ⟨c.vertex j, (pX.iso (c.vertex j)).symm
      (T.E.realize ⟨c.label j, a.pos j, a.increasing j⟩)⟩

theorem TiledRecordCode.exists_realizing (pX : TiledPresentation T d PX)
    (xs : ι → Σ s, (X.vertex s).carrier) :
    ∃ c : TiledRecordCode T σ ι, c.RealizesTuple pX xs := by
  classical
  choose terms hterms using fun j => T.E.realize_surjective (pX.iso (xs j).1 (xs j).2)
  let v : ι → Finset (Fin n) := fun j => (xs j).1
  let lab : ι → T.E.lab := fun j => (terms j).label
  let pos : ∀ j, Fin (T.E.arity (lab j)) → d.Vertex (v j) := fun j => (terms j).pos
  let inc : ∀ j, StrictMono (pos j) := fun j => (terms j).increasing
  refine ⟨TiledRecordOfTerms.code v lab pos, TiledRecordOfTerms.realization v lab pos inc, ?_⟩
  intro j
  change xs j = ⟨(xs j).1, (pX.iso (xs j).1).symm (T.E.realize (terms j))⟩
  rw [hterms j, FirstOrder.Language.Equiv.symm_apply_apply]

theorem TiledRecordCode.same_orbit (c : TiledRecordCode T σ ι)
    (pX : TiledPresentation T d PX) {μ : Cardinal.{u}}
    (ha : Prop116Arrows T n L μ μ) (hd : d.IsAt μ)
    (δ : Ordinal.{u}) (θ : Cardinal.{u})
    (hδ : Order.IsSuccLimit δ) (hθ : ℵ₀ ≤ θ) (hcf : θ < Ordinal.cof δ)
    (hι : #ι ≤ θ)
    (eb : ∀ i, HOrder δ ≃o d.buffer i) (et : ∀ i, HOrder δ ≃o d.tile i)
    (xs ys : ι → Σ s, (X.vertex s).carrier)
    (hx : c.RealizesTuple pX xs) (hy : c.RealizesTuple pX ys) :
    SamePointedSystemOrbit PX xs ys := by
  obtain ⟨a, ha'⟩ := hx
  obtain ⟨b, hb'⟩ := hy
  obtain ⟨hbi, hti⟩ := c.index_bounds T σ hθ hι
  obtain ⟨f, g, hgf, hfg, hmatch⟩ :=
    c.toRecord.exists_matching_arrows pX ha hd δ θ hδ hθ hcf eb et hbi hti a b
  refine ⟨f, g, hgf, hfg, fun j => ?_⟩
  rw [ha' j, hb' j]
  exact congrArg (Sigma.mk (c.vertex j)) (hmatch j)

/-- Distinct actual system orbits inject into one palette independent of the level.
The bound need not be sharp for the repeated-profile argument. -/
theorem tiled_system_orbit_bound (pX : TiledPresentation T d PX) {μ : Cardinal.{u}}
    (ha : Prop116Arrows T n L μ μ) (hd : d.IsAt μ)
    (δ : Ordinal.{u}) (θ : Cardinal.{u})
    (hδ : Order.IsSuccLimit δ) (hθ : ℵ₀ ≤ θ) (hcf : θ < Ordinal.cof δ)
    (hι : #ι ≤ θ)
    (eb : ∀ i, HOrder δ ≃o d.buffer i) (et : ∀ i, HOrder δ ≃o d.tile i)
    {κ : Type u} (xs : κ → ι → Σ s, (X.vertex s).carrier)
    (hsep : ∀ i j, i ≠ j → ¬ SamePointedSystemOrbit PX (xs i) (xs j)) :
    #κ ≤ #(TiledRecordCode T σ ι) := by
  classical
  choose code hc using fun i => TiledRecordCode.exists_realizing pX (xs i)
  apply Cardinal.mk_le_of_injective (f := code)
  intro i j hij
  by_contra hne
  apply hsep i j hne
  apply (code i).same_orbit pX ha hd δ θ hδ hθ hcf hι eb et (xs i) (xs j) (hc i)
  rw [hij]
  exact hc j

end AEC
