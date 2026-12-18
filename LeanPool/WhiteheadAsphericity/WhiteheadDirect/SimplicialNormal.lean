/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialStars
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialReduce
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveNormal
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MeshAmbient
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MeshSmall
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MarkedMinimal

/-!
# Unconditional initial normalization for simplicial subcomplexes

The simplicial ambient complex need not be finite or locally finite.
Compactness is used only for the domain. The statement also applies
to a space dominated up to homotopy by such a subcomplex.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect
universe u

namespace Simplices
variable {K L : Type*} {J T : Type u} {D : Simplices K L} {M : Simplices J T}
    [ContractibleSpace M.Space] {A : Stage.{u}}

theorem Inclusion.refinement (e : D.Inclusion M) (l : L) :
    ∃ y : M.Space, ∀ i, l ∈ D.sets i → y ∈ M.star (e.vertex i) := by
  obtain ⟨t, ht⟩ := e.faces l
  by_cases h : (D.face l).Nonempty
  · obtain ⟨i, hi⟩ := h
    obtain ⟨y, hy⟩ := M.refines t ⟨_, ht i hi⟩
    exact ⟨y, fun i h => hy _ (ht i h)⟩
  exact ⟨Classical.arbitrary _, fun i hi => (h ⟨i, hi⟩).elim⟩

theorem Inclusion.normalize_map (e : D.Inclusion M) (fa : CWComplex.Finite A.carrier)
    (ca : ConnectedSpace A.carrier) (f : C(A.carrier, D.Space)) (hf : ¬ f.Nullhomotopic) :
    ∃ m : Model.{u}, m.Marked ∧ ∃ (p : C(A.carrier, m.src.carrier))
      (r : C(m.tgt.carrier, D.Space)), (∀ x, Function.Surjective (FundamentalGroup.map p x)) ∧
        f.Homotopic (r.comp (m.f.comp p)) := by
  classical
  let : CompactSpace A.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  obtain ⟨_, _, _, _, S, d, p, hp⟩ := D.finite_map f
  let q := d.map.comp ⟨S.nerve.symm, S.nerve.symm.continuous⟩
  have he : q.comp p = f := ContinuousMap.ext hp
  let : LinearOrder J := linearOrderOfSTO WellOrderingRel
  let i := d.trans e
  let := Mesh.order i.vertex i.inj
  have amb := M.stars.presentation S.sets i.vertex (Mesh.strict _ i.inj) i.refinement
  exact Nerve.normalize_map (A := A) S.sets_ne S.two amb fa ca f hf p q
    (by rw [he])

theorem Inclusion.null (e : D.Inclusion M) (coef : Coefficients)
    (fa : CWComplex.Finite A.carrier) (ca : ConnectedSpace A.carrier)
    (x : A.carrier) (hx : ¬ MapsOntoZ (FundamentalGroup A.carrier x))
    (f : C(A.carrier, D.Space)) : f.Nullhomotopic := by
  by_contra hf
  obtain ⟨m, mark, p, r, hp, comm⟩ := e.normalize_map (A := A) fa ca f hf
  have hn : ¬ MapsOntoZ (FundamentalGroup m.src.carrier (p x)) := by
    rintro ⟨χ, hχ⟩
    exact hx ⟨χ.comp (FundamentalGroup.map p x), hχ.comp (hp x)⟩
  exact essential_of_factor p r comm hf (mark.null coef ⟨p x, hn⟩)

end Simplices

/-- A relative simplicial replacement only concerns the target. It need
not give a triangulation of the original CW topology. -/
def SimplicialTarget (B : Stage.{u}) : Prop :=
  ∃ (K L J T : Type u) (D : Simplices K L) (M : Simplices J T),
    ContractibleSpace M.Space ∧ Nonempty (D.Inclusion M) ∧
      ∃ (a : C(B.carrier, D.Space)) (b : C(D.Space, B.carrier)),
        (b.comp a).Homotopic (ContinuousMap.id _)

end WhiteheadDirect
