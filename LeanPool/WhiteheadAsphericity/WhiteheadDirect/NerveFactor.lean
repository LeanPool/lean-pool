/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NervePush
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RefineNerve
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CoverEpi

/-!
# Factoring a map through a nondegenerate simplicial map

Use the path components of the inverse images of open stars. Even when
infinitely many such components occur only finitely many are needed.
The normalized weights have exactly the selected components as their
positive sets. The new map therefore hits every nonempty pairwise overlap.
-/

@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect.Nerve

variable {X Y : Type*} {K J : Type} [Fintype K] [Fintype J]
    {V : K → Set X} {U : J → Set Y} {φ : K → J}

/-- Every nerve point has support of cardinality at most three. -/
def Two (U : J → Set Y) : Prop :=
  ∀ y : Nerve U, {j | 0 < y.val j}.ncard ≤ 3

theorem Coloring.two (C : Coloring V U φ) (h : Two U) : Two V := by
  intro y
  obtain ⟨x,hx⟩ := y.property.2.2
  have inj : InjOn φ {i | 0 < y.val i} := fun i hi k hk =>
    C.distinct i k x (hx i (ne_of_gt hi)) (hx k (ne_of_gt hk))
  have sub : φ '' {i | 0 < y.val i} ⊆ {j | 0 < (C.push y).val j} := by
    rintro _ ⟨i,hi,rfl⟩
    exact (C.push_mem_iff _ _).mpr ⟨i,rfl,hi⟩
  rw [← inj.ncard_image]
  exact (Set.ncard_le_ncard sub).trans (h _)

variable [TopologicalSpace X]

/-- Conditions on an open refinement and a compatible map to its nerve. -/
structure Refinement (V : K → Set X) (g : C(X, Nerve V)) : Prop where
  path : ∀ i, IsPathConnected (V i)
  exactStar : ∀ i, g ⁻¹' star V i = V i

namespace Refinement
variable {g : C(X, Nerve V)} (r : Refinement V g)
include r

theorem ne (i : K) : (V i).Nonempty := (r.path i).nonempty

theorem epi : CoverEpi g (star V) where
  cover := cover V
  opened := opened V
  simple i := by
    let := star_contractible V i (r.ne i)
    infer_instance
  source i := r.exactStar i ▸ r.path i
  overlap i j h := by
    obtain ⟨x,hi,hj⟩ := overlap_witness V i j h
    exact ⟨Nerve.overlap V i j h,x,show x ∈ g ⁻¹' star V i by rwa [r.exactStar],
      show x ∈ g ⁻¹' star V j by rwa [r.exactStar]⟩

theorem connected [PathConnectedSpace X] : PathConnectedSpace (Nerve V) := by
  have meet (y : Nerve V) : ∃ x, Joined y (g x) := by
    obtain ⟨i,hi⟩ := cover V y
    obtain ⟨x,hx⟩ := (r.epi.source i).nonempty
    let := star_contractible V i (r.ne i)
    exact ⟨x, (isPathConnected_iff_pathConnectedSpace.mpr
      (inferInstance : PathConnectedSpace (star V i))).joinedIn y hi (g x) hx |>.joined⟩
  refine ⟨⟨g (Classical.arbitrary X)⟩,fun a b => ?_⟩
  obtain ⟨x,hx⟩ := meet a
  obtain ⟨y,hy⟩ := meet b
  obtain ⟨p⟩ := PathConnectedSpace.joined x y
  exact hx.trans (Joined.trans ⟨p.map g.continuous⟩ hy.symm)

end Refinement

theorem factor [LocallyPathConnectedSpace X] [CompactSpace X] (f : C(X, Nerve U)) :
    ∃ (n : ℕ) (V : Fin n → Set X) (φ : Fin n → J) (g : C(X,Nerve V))
      (C : Coloring V U φ), Refinement V g ∧ f.Homotopic (C.push.comp g) := by
  let W (j : J) := f ⁻¹' star U j
  let b : C(X,J → ℝ) :=
    ⟨fun x => (f x).val,continuous_subtype_val.comp f.continuous⟩
  obtain ⟨n,V,φ,g,_,_,hp,sub,distinct,hs⟩ :=
    refine_nerve W (fun j => (opened U j).preimage f.continuous)
      (fun x => cover U (f x)) b (fun _ _ => Iff.rfl)
  let C : Coloring V U φ := {
    distinct := distinct
    refines := fun x => by
      obtain ⟨y,hy⟩ := (f x).property.2.2
      exact ⟨y,fun i hi => hy _ ((mem_star_iff U _ _).mp (sub i hi))⟩ }
  refine ⟨n,V,φ,g,C,⟨hp,hs⟩,homotopic _ _ ?_⟩
  intro x
  obtain ⟨y,hy⟩ := (f x).property.2.2
  refine ⟨y,fun j h => hy j (h.elim id fun hj => ?_)⟩
  obtain ⟨i,rfl,hi⟩ := (C.push_mem_iff (g x) j).mp ((mem_star_iff U _ _).mpr hj)
  exact (mem_star_iff U _ _).mp (sub i (show x ∈ V i by rw [← hs]; exact hi))

end WhiteheadDirect.Nerve
