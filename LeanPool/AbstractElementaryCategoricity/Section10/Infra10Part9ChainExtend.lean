/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9NamedChain
public import LeanPool.AbstractElementaryCategoricity.Section9.FaceRestrict

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:518-523
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ For every s ⊆ {1,..., n} choose an
  isomorphism $ e_{n,s}: J_{|s|} \longrightarrow P_{s} J_{n} $ ... it extends uniquely by
  Theorem 9.8.
- note: the objects and marks of the named chain at `λ`, read in subset coordinates, and
  Theorem 9.8 at `λ` in the form used by the coherent systems (`CubeLevel.extend`). The kind
  conditions give `BoundaryMap.PreservesMarks`; the structural isomorphism of Theorem 9.8 is a
  permitted componentwise bijection, hence a face isomorphism carrying all marks.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

namespace NamedChainAt

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}
  {lam : Cardinal.{u}} (N : NamedChainAt K D lam)

/-- The `C_n` objects at `λ`. -/
abbrev Obj (n : ℕ) : Type u := (N.ch.C n).W.Object lam (N.mem n)

/-- The face family of a `C_n` object at `λ`. -/
abbrev faces {n : ℕ} (X : N.Obj n) : FaceFamily K n := (N.ch.C n).faces (N.mem n) X

/-- The marks of a `C_n` object at `λ`. -/
abbrev idx {n : ℕ} (X : N.Obj n) : Type u := (N.ch.C n).markData.idx X

/-- A mark, read in subset coordinates. -/
abbrev occ {n : ℕ} (X : N.Obj n) (i : N.idx X) : Σ s : Set (Fin n), ((N.faces X).obj s).carrier :=
  CubeScheme.occOf ((N.ch.C n).markData.dat X i)

/-- The kind of a mark: a root name or a component of an axis mark. -/
abbrev kind {n : ℕ} (X : N.Obj n) (i : N.idx X) : N.ch.Kind := N.ch.kind n X i

variable {N}

theorem mark_ext {n : ℕ} (X : N.Obj n) (i j : N.idx X) (hv : (N.occ X i).1 = (N.occ X j).1)
    (hk : N.kind X i = N.kind X j) : i = j :=
  CubeChain.mark_ext X i j (ULift.ext hv) hk

theorem card_top {n : ℕ} (X : N.Obj n) : Model.card ((N.faces X).obj Set.univ) ≤ lam :=
  ((N.ch.C n).W.vertex_card (N.mem n) X ⟨Set.univ⟩).le

/-- **Theorem 9.8 at `λ`, with marks read by kind.** A boundary isomorphism carrying the proper
marks kind by kind extends to a face isomorphism carrying all marks. -/
theorem extend {m : ℕ} (X Y : N.Obj m) (h : BoundaryMap K (N.faces X) (N.faces Y))
    (hiso : IsBoundaryIso h)
    (h1 : ∀ (i : N.idx X) (hi : IsProper (N.occ X i).1), ∃ j : N.idx Y,
      N.kind Y j = N.kind X i ∧ N.occ Y j = ⟨(N.occ X i).1, h.onFace hi (N.occ X i).2⟩)
    (h2 : ∀ j : N.idx Y, IsProper (N.occ Y j).1 →
      ∃ i : N.idx X, N.kind X i = N.kind Y j ∧ (N.occ X i).1 = (N.occ Y j).1) :
    ∃ e : (N.faces X).FaceIso (N.faces Y),
      (∀ (s : Set (Fin m)) (hs : IsProper s) (x : ((N.faces X).obj s).carrier),
        e.on s x = h.onFace hs x) ∧
      (∀ i : N.idx X, ∃ j : N.idx Y, N.kind Y j = N.kind X i ∧
        N.occ Y j = ⟨(N.occ X i).1, e.on _ (N.occ X i).2⟩) ∧
      (∀ j : N.idx Y, ∃ i : N.idx X, N.kind X i = N.kind Y j ∧ (N.occ X i).1 = (N.occ Y j).1) := by
  classical
  choose f hf using h1
  have hv : ∀ (i : N.idx X) (hi : IsProper (N.occ X i).1), (N.occ Y (f i hi)).1 = (N.occ X i).1 :=
    fun i hi => congrArg Sigma.fst (hf i hi).2
  let F : (N.ch.C m).ProperMarkIdx X → (N.ch.C m).ProperMarkIdx Y := fun i =>
    ⟨f i.val i.property,
      show IsProper (N.occ Y (f i.val i.property)).1 from (hv i.val i.property).symm ▸ i.property⟩
  have hinj : Function.Injective F := by
    intro i i' hii
    have he : f i.val i.property = f i'.val i'.property := congrArg Subtype.val hii
    apply Subtype.ext
    apply mark_ext X
    · rw [← hv i.val i.property, ← hv i'.val i'.property, he]
    · rw [← (hf i.val i.property).1, ← (hf i'.val i'.property).1, he]
  have hsurj : Function.Surjective F := by
    intro j
    obtain ⟨i, hk, hvi⟩ := h2 j.val j.property
    have hi : IsProper (N.occ X i).1 := hvi ▸ j.property
    refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
    apply mark_ext Y
    · exact (hv i hi).trans hvi
    · exact (hf i hi).1.trans hk
  let σ := Equiv.ofBijective F ⟨hinj, hsurj⟩
  have hpm : h.PreservesMarks (N.ch.C m) := by
    refine ⟨σ, fun i => ⟨?_, ?_⟩⟩
    · exact CubeChain.lab_eq_of_kind m Y X _ _ (ULift.ext (hv i.val i.property))
        (hf i.val i.property).1
    · apply CubeScheme.occOf_injective
      exact (hf i.val i.property).2.symm
  obtain ⟨e, hse, hagree⟩ := N.exact m X Y h hiso hpm
  obtain ⟨hperm, hbij⟩ := ((N.ch.marked m).componentwiseIso X Y e).1 hse
  obtain ⟨-, σ', hσ'⟩ := ((N.ch.marked m).arrows X Y e).1 hperm
  refine ⟨{ on := fun s => e.onVertex ⟨s⟩
            strong := fun s => e.onVertex_strong ⟨s⟩
            bij := fun s => hbij ⟨s⟩
            comm := fun hst => e.comm (i := ⟨_⟩) (j := ⟨_⟩) hst }, hagree, ?_, ?_⟩
  · intro i
    refine ⟨σ' i, CubeChain.kind_eq_of_lab m Y X _ _ (hσ' i).1, ?_⟩
    change CubeScheme.occOf ((N.ch.C m).markData.dat Y (σ' i)) = _
    rw [← (hσ' i).2]
    rfl
  · intro j
    obtain ⟨i, rfl⟩ := σ'.surjective j
    refine ⟨i, CubeChain.kind_eq_of_lab m X Y _ _ (hσ' i).1.symm, ?_⟩
    change ((N.ch.C m).markData.dat X i).1.down = ((N.ch.C m).markData.dat Y (σ' i)).1.down
    rw [← (hσ' i).2]
    rfl

end NamedChainAt

end
end AEC
