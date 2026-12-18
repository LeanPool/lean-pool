/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9ChainRoot

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:510-516
- step: Hence $ x ∈ A $ and $ x′ = x. $ This contradicts the fact that the two marks are distinct.
  Indeed, in $ C_{2} $ the new mark lies in the root of its upper one-axis layer, whereas the old
  mark is the nonalgebraic mark of that layer and is outside its root.
- note: the axis marks of `C_1` and `C_2` (`axis_mark`, `axis_distinct`). The kind `axisKind` is
  the nonalgebraic component `axisIdx` of the prescription. In a `C_2` object the old mark (vertex
  `{0}`) is a lower mark, so it is the axis mark of the lower one-axis layer, carried by the
  vertical inclusion to the axis mark of the upper one-axis layer (`axis_old_mark`). That mark is
  outside the root of the upper layer (`axis_fresh_top`), whereas the new mark (vertex `{1}`) lies
  in it.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

theorem FaceFamily.exists_top_eq {n : ℕ} (F : FaceFamily K n) (o : Σ s : Set (Fin n),
  (F.obj s).carrier)
    {t : Set (Fin n)} (h : o.1 = t) : ∃ x : (F.obj t).carrier, F.top o = F.top ⟨t, x⟩ := by
  obtain ⟨s, x⟩ := o
  dsimp only at h
  subst h
  exact ⟨x, rfl⟩

namespace NamedChainAt

variable [CategoricalUnbounded K] {D : MinimalData K} {lam : Cardinal.{u}}
  (N : NamedChainAt K D lam)

/-- The kind of the nonalgebraic component of an axis mark. -/
abbrev axisKind : N.ch.Kind := Sum.inr ⟨N.axisIdx.val⟩

/-- **A one-axis object has the axis mark at its top vertex.** -/
theorem axis_mark (X : N.Obj 1) :
    ∃ i : N.idx X, N.kind X i = N.axisKind ∧ (N.occ X i).1 = Set.univ := by
  refine ⟨((N.ch.step 0).markIdx X).symm (.inr (.inr
    (((N.ch.p 0).arity _ ((N.ch.step 0).lower.obj X)).symm N.axisIdx))), ?_, ?_⟩
  · change N.ch.kind 1 X _ = _
    rw [CubeChain.kind_axis, Equiv.apply_symm_apply]
  · change ((N.ch.C 1).markData.dat X _).1.down = _
    rw [CubeChain.dat_axis, (N.ch.step 0).upper.upper_root]
    exact Set.eq_univ_of_forall fun i =>
      Set.mem_singleton_iff.2 (Fin.ext (Nat.lt_one_iff.1 i.isLt))

variable {N}

/-- A mark of a `C_1` object whose kind is a component is an axis mark of that component. -/
theorem axis_of_kind {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C 1).W.eligible}
    (Z : (N.ch.C 1).W.Object μ hμ) (i : (N.ch.C 1).markData.idx Z) {k : ℕ}
    (h : N.ch.kind 1 Z i = Sum.inr ⟨k⟩) :
    ∃ j, i = ((N.ch.step 0).markIdx Z).symm (.inr (.inr j)) ∧
      ((N.ch.p 0).arity _ ((N.ch.step 0).lower.obj Z) j).val = k := by
  obtain ⟨a, rfl⟩ := ((N.ch.step 0).markIdx Z).symm.surjective i
  rcases a with a | a | j
  · rw [CubeChain.kind_lower, CubeChain.kind_zero] at h
    exact (Sum.inl_ne_inr h).elim
  · rw [CubeChain.kind_upper, CubeChain.kind_zero] at h
    exact (Sum.inl_ne_inr h).elim
  · rw [CubeChain.kind_axis] at h
    injection h with h
    injection h with h
    exact ⟨j, rfl, h⟩

/-- **The nonalgebraic mark of a one-axis object is outside its root** (in the top). -/
theorem axis_fresh_top (Z : N.Obj 1)
    (j : ((N.ch.p 0).assign _ ((N.ch.step 0).lower.obj Z)).idx)
    (harity : (N.ch.p 0).arity _ ((N.ch.step 0).lower.obj Z) j = N.axisIdx)
    (x : ((N.faces Z).obj ∅).carrier) :
    (N.faces Z).top (N.occ Z (((N.ch.step 0).markIdx Z).symm (.inr (.inr j)))) ≠
      (N.faces Z).top ⟨∅, x⟩ := by
  intro heq
  have hfresh := fresh_index_of_sameType ((N.ch.step 0).axis Z).realizes j
    (N.fresh ((N.ch.step 0).lower.obj Z) j harity)
  change ((N.ch.step 0).axis Z).mark j ∉ Set.range ((N.ch.step 0).axis Z).incl.mapOcc at hfresh
  obtain ⟨x0, hx0⟩ := FaceFamily.exists_top_eq (N.faces Z) ⟨∅, x⟩
    (N.ch.step 0).lower.lower_root.symm
  have hy : (N.faces Z).top (CubeScheme.occOf ((N.ch.step 0).lower.pullOcc Z
      ⟨⟨∅⟩, (N.ch.step 0).lower.iso Z ⟨∅⟩ x0⟩)) =
      (N.faces Z).top ⟨_, x0⟩ :=
    congrArg ((N.faces Z).incl (Set.subset_univ _))
      (((N.ch.step 0).lower.iso Z ⟨∅⟩).symm_apply_apply x0)
  rw [hx0, ← hy, ((N.ch.step 0).axis Z).top_pullOcc] at heq
  change (N.faces Z).top (CubeScheme.occOf
    ((N.ch.C 1).markData.dat Z (((N.ch.step 0).markIdx Z).symm (.inr (.inr j))))) = _ at heq
  rw [((N.ch.step 0).mark_axis Z j).1] at heq
  generalize ((N.ch.step 0).axis Z).mark j = o at heq hfresh
  obtain ⟨⟨v⟩, m⟩ := o
  obtain rfl : v = ∅ := Set.ext fun i => i.elim0
  apply hfresh
  refine ⟨⟨⟨∅⟩, (N.ch.step 0).lower.iso Z ⟨∅⟩ x0⟩, ?_⟩
  have h2 := ((N.ch.step 0).upper.iso Z ⟨∅⟩).symm.injective
    ((N.faces Z).incl_injective _ heq)
  exact congrArg (Sigma.mk _) h2.symm

/-- **The old mark of a two-axis object, read in its upper one-axis layer.** A lower mark of kind
`axisKind` is the nonalgebraic mark of the lower layer; the vertical inclusion carries it to the
nonalgebraic mark of the upper layer. -/
theorem axis_old_mark (X : N.Obj 2) (i : (N.ch.C 1).markData.idx ((N.ch.step 1).lower.obj X))
    (hi : N.ch.kind 1 ((N.ch.step 1).lower.obj X) i = N.axisKind) :
    ∃ j, (N.ch.p 0).arity _ ((N.ch.step 0).lower.obj ((N.ch.step 1).upper.obj X)) j = N.axisIdx ∧
      (N.faces X).top (N.occ X (((N.ch.step 1).markIdx X).symm (.inl i))) =
        (N.faces X).incl (Set.subset_univ _) (((N.ch.step 1).upper.iso X ⟨Set.univ⟩).symm
          ((N.faces ((N.ch.step 1).upper.obj X)).top
            (N.occ ((N.ch.step 1).upper.obj X)
              (((N.ch.step 0).markIdx ((N.ch.step 1).upper.obj X)).symm (.inr (.inr j)))))) := by
  obtain ⟨-, σ, hσ⟩ := ((N.ch.marked 1).arrows _ _ ((N.ch.step 1).axis X).incl).1
    ((N.ch.step 1).axis X).permitted
  have hk : N.ch.kind 1 ((N.ch.step 1).upper.obj X) (σ i) = Sum.inr ⟨N.axisIdx.val⟩ :=
    (CubeChain.kind_eq_of_lab 1 _ _ _ _ (hσ i).1).trans hi
  obtain ⟨j, hj, harity⟩ := axis_of_kind _ (σ i) hk
  refine ⟨j, Fin.ext harity, ?_⟩
  change (N.faces X).top (CubeScheme.occOf ((N.ch.C 2).markData.dat X _)) = _
  rw [((N.ch.step 1).mark_lower X i).1, ((N.ch.step 1).axis X).top_pullOcc, (hσ i).2, ← hj,
    (N.ch.step 1).upper.top_pullOcc]

/-- **In a two-axis object the axis marks of axes `0` and `1` differ in the top.** -/
theorem axis_distinct (X : N.Obj 2) (i j : N.idx X) (hi : N.kind X i = N.axisKind)
    (_hj : N.kind X j = N.axisKind) (hiv : (N.occ X i).1 = {0}) (hjv : (N.occ X j).1 = {1}) :
    (N.faces X).top (N.occ X i) ≠ (N.faces X).top (N.occ X j) := by
  obtain ⟨a, rfl⟩ := ((N.ch.step 1).markIdx X).symm.surjective i
  rcases a with i' | i' | j'
  · obtain ⟨k, hk, htop⟩ := axis_old_mark X i' (by rw [← CubeChain.kind_lower]; exact hi)
    have hroot : ((N.ch.step 1).upper.vmap ⟨∅⟩).down = {1} := (N.ch.step 1).upper.upper_root
    obtain ⟨x, hx⟩ := FaceFamily.exists_top_eq (N.faces X) (N.occ X j) (hjv.trans hroot.symm)
    have hy : (N.faces X).top (CubeScheme.occOf ((N.ch.step 1).upper.pullOcc X
        ⟨⟨∅⟩, (N.ch.step 1).upper.iso X ⟨∅⟩ x⟩)) = (N.faces X).top ⟨_, x⟩ :=
      congrArg ((N.faces X).incl (Set.subset_univ _))
        (((N.ch.step 1).upper.iso X ⟨∅⟩).symm_apply_apply x)
    rw [htop, hx, ← hy, (N.ch.step 1).upper.top_pullOcc]
    intro heq
    exact axis_fresh_top _ k hk _
      (((N.ch.step 1).upper.iso X ⟨Set.univ⟩).symm.injective ((N.faces X).incl_injective _ heq))
  · exfalso
    change ((N.ch.C 2).markData.dat X _).1.down = _ at hiv
    rw [CubeChain.dat_upper, show ((N.ch.C 1).markData.dat ((N.ch.step 1).upper.obj X) i').1 =
      ⟨((N.ch.C 1).markData.dat ((N.ch.step 1).upper.obj X) i').1.down⟩ from rfl,
      (N.ch.step 1).upper.face] at hiv
    have hmem : Fin.last 1 ∈ CubeScheme.layerFace true
        ((N.ch.C 1).markData.dat ((N.ch.step 1).upper.obj X) i').1.down :=
      Set.mem_insert _ _
    rw [hiv] at hmem
    exact absurd (hmem : (Fin.last 1 : Fin 2) = 0) (by decide)
  · exfalso
    change ((N.ch.C 2).markData.dat X _).1.down = _ at hiv
    rw [CubeChain.dat_axis, (N.ch.step 1).upper.upper_root] at hiv
    have hmem : Fin.last 1 ∈ ({Fin.last 1} : Set (Fin 2)) := rfl
    rw [hiv] at hmem
    exact absurd (hmem : (Fin.last 1 : Fin 2) = 0) (by decide)

end NamedChainAt

end
end AEC
