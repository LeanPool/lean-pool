/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Glue
public import Aesop
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Cocycles on paths and their gluing

`Coc X K`: a function on the paths of `X` with values in an abelian group `K`, invariant under
homotopy and multiplicative under composition; that is a class in `H¹(X; K)` with a trivialization
on
points. `Coc.glue`: cocycles on the sets of an open cover that agree on paths in the intersections
come from one cocycle on `X` (theorem of Seifert and van Kampen for groupoids, from Tau Ceti).
-/

@[expose] public section

open Set Topology Function CategoryTheory
open scoped unitInterval

noncomputable section
namespace MLC.Sf

/-- a homotopy invariant multiplicative function on paths -/
structure Coc (X : Type) [TopologicalSpace X] (K : Type) [CommGroup K] where
  /-- The group value assigned to a path and invariant under endpoint-preserving homotopy. -/
  c : ∀ {x y : X}, Path x y → K
  trans : ∀ {x y z : X} (γ : Path x y) (δ : Path y z), c (γ.trans δ) = c γ * c δ
  htp : ∀ {x y : X} {γ δ : Path x y}, γ.Homotopic δ → c γ = c δ

namespace Coc
variable {X : Type} [TopologicalSpace X] {K : Type} [CommGroup K] (F : Coc X K)

lemma refl (x : X) : F.c (Path.refl x) = 1 := by
  have h := F.trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact left_eq_mul.1 h

lemma symm {x y : X} (γ : Path x y) : F.c γ.symm = (F.c γ)⁻¹ := by
  have h := F.htp ⟨(Path.Homotopy.reflTransSymm γ)⟩
  rw [F.trans, F.refl] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

/-- the values on loops -/
def hom (x : X) : FundamentalGroup X x →* K
    where
  toFun
    g :=
    Quotient.lift (s := Path.Homotopic.setoid x x) (fun γ => F.c γ) (fun _ _ h => F.htp h)
      g.toPath
  map_one' := F.refl x
  map_mul' g
    h := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective h.toPath
    have e : (g * h).toPath = Path.Homotopic.Quotient.mk (δ.trans γ) := by
      rw [Path.Homotopic.Quotient.mk_trans, hγ, hδ]; rfl
    rw [e, ← hγ, ← hδ, mul_comm]
    exact F.trans δ γ

lemma hom_mk (x : X) (γ : Path x x) :
    F.hom x (.fromPath (Path.Homotopic.Quotient.mk γ)) = F.c γ :=
  rfl

/-- the functor to the group -/
def functor : FundamentalGroupoid X ⥤ SingleObj K
    where
  obj _ := SingleObj.star K
  map {x y}
    g :=
    Quotient.lift (s := Path.Homotopic.setoid x.as y.as) (fun γ => F.c γ)
      (fun _ _ h => F.htp h) g
  map_id x := F.refl x.as
  map_comp := by
    rintro _ _ _ ⟨γ⟩ ⟨δ⟩
    exact (F.trans γ δ).trans (mul_comm _ _)

/-- the cocycle of a functor -/
def ofFunctor (G : FundamentalGroupoid X ⥤ SingleObj K) : Coc X K
    where
  c {x y} γ := G.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk γ)
  trans {x y z} γ
    δ :=
    (G.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) (Path.Homotopic.Quotient.mk γ)
          (Path.Homotopic.Quotient.mk δ)).trans
      (mul_comm _ _)
  htp {x y} γ δ h := by rw [Path.Homotopic.Quotient.eq.2 h]

lemma functor_ext {G H : FundamentalGroupoid X ⥤ SingleObj K}
    (h : ∀ x y (γ : Path x y), (ofFunctor G).c γ = (ofFunctor H).c γ) : G = H :=
  by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y g => ?_
  obtain ⟨γ⟩ := g
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h _ _ γ

/-- the map of paths -/
def comap {Y : Type} [TopologicalSpace Y] (F : Coc Y K) (f : C(X, Y)) : Coc X K where
  c γ := F.c (γ.map f.continuous)
  trans γ δ := by rw [Path.map_trans]; exact F.trans _ _
  htp h := F.htp (h.map f)

/-- **Gluing** -/
theorem glue {ι : Type} {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) (F : ∀ i, Coc (U i) K)
    (hF :
      ∀ i j (x y : ↥(U i ∩ U j)) (γ : Path x y),
        (F i).c (γ.map (continuous_inclusion inter_subset_left)) =
          (F j).c (γ.map (continuous_inclusion inter_subset_right))) :
    ∃ G : Coc X K,
      ∀ i (x y : U i) (γ : Path x y), G.c (γ.map continuous_subtype_val) = (F i).c γ :=
  by
  let G :=
    TauCeti.FundamentalGroupoid.glue hU (fun i => (F i).functor) fun i j =>
      functor_ext fun x y γ => hF i j x y γ
  refine ⟨ofFunctor G, fun i x y γ => ?_⟩
  have h :=
    TauCeti.FundamentalGroupoid.map_subtypeVal_comp_glue hU (fun i => (F i).functor)
      (fun i j => functor_ext fun x y γ => hF i j x y γ) i
  have h2 :
    (ofFunctor (FundamentalGroupoid.map (ContinuousMap.subtypeVal (U i)) ⋙ G)).c γ =
      (ofFunctor (F i).functor).c γ :=
    by rw [h]
  exact h2

/--
the cocycle of a homomorphism of the fundamental group, and of paths from the base point to all
points
-/
def ofHom {a : X} (φ : FundamentalGroup X a →* K) (τ : ∀ y, Path a y) : Coc X K
    where
  c {x y} γ := φ (.fromPath (Path.Homotopic.Quotient.mk (((τ x).trans γ).trans (τ y).symm)))
  trans {x y z} γ
    δ := by
    rw [mul_comm, ← map_mul]
    congr 1
    change
      _ =
        FundamentalGroup.fromPath
          (((Path.Homotopic.Quotient.mk (((τ x).trans γ).trans (τ y).symm))).trans
            (Path.Homotopic.Quotient.mk (((τ y).trans δ).trans (τ z).symm)))
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    congr 3
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (τ y)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  htp {x y} γ δ
    h :=
    by
    have : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk δ :=
      Path.Homotopic.Quotient.eq.2 h
    simp only [Path.Homotopic.Quotient.mk_trans, this]

end Coc

end MLC.Sf
