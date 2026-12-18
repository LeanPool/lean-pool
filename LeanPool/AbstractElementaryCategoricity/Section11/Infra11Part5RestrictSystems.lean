/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split

/-!
- result: Lemma 11.5, restriction of systems and arrows to a subset of the axes
- excerpt: aec.tex 4364 "Restriction to any subset of axes preserves systems and arrows"; proof
  4371 "On restricting to axes B ⊆ A, retain the pieces whose labels are contained in B. They are a
  basis of P(X_B) and satisfy the required span identities. For a retained vertex all its proper
  subsets are still retained; its relative independence test is therefore exactly the old test."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The labels below `t` on the retained axes are the retained labels below `t`. -/
theorem GeometricSystem.restrictAxes_set_eq (X : GeometricSystem K n L) {m : ℕ}
    (ι : Fin m ↪o Fin n) (R : ∀ u, u ∈ L → Set (X.vertex u).carrier) (t : Finset (Fin m)) :
    {y : (X.vertex (t.map ι.toEmbedding)).carrier | ∃ s, ∃ hs : s ∈ restrictFamily ι L,
      ∃ hst : s ⊆ t, ∃ z, z ∈ R (s.map ι.toEmbedding) hs ∧
        X.le (Finset.map_subset_map.2 hst) z = y} =
    {y | ∃ u, ∃ hu : u ∈ L, ∃ hut : u ⊆ t.map ι.toEmbedding, ∃ z, z ∈ R u hu ∧ X.le hut z = y} := by
  ext y
  constructor
  · rintro ⟨s, hs, hst, z, hz, rfl⟩
    exact ⟨_, hs, _, z, hz, rfl⟩
  · rintro ⟨u, hu, hut, z, hz, rfl⟩
    obtain ⟨s, hst, rfl⟩ : ∃ s, s ⊆ t ∧ s.map ι.toEmbedding = u := by
      refine ⟨t.filter (fun i => ι.toEmbedding i ∈ u), Finset.filter_subset _ _, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨-, hi⟩, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 (hut hx)
        exact ⟨i, ⟨hi, hx⟩, rfl⟩
    exact ⟨s, hu, hst, z, hz, rfl⟩

/-- **Restriction to a set of axes** (aec.tex 4371): the vertices, maps and independence on the
retained axes, with the pieces whose labels are contained in them. -/
def GeometricSystem.restrictAxes (X : GeometricSystem K n L) {m : ℕ} (ι : Fin m ↪o Fin n)
    (hA : Admissible m (restrictFamily ι L)) : GeometricSystem K m (restrictFamily ι L) where
  admissible := hA
  level := X.level
  vertex s := X.vertex (s.map ι.toEmbedding)
  inK s := X.inK _
  le h := X.le (Finset.map_subset_map.2 h)
  le_strong h := X.le_strong _
  le_refl s := X.le_refl _
  le_trans h1 h2 := X.le_trans _ _
  indep s := X.indep _
  inP s := X.inP _
  piece s hs := X.piece _ hs
  pieceRank s hs := X.pieceRank _ hs
  piece_card s hs := X.piece_card _ hs
  span t := by
    rw [X.span (t.map ι.toEmbedding)]
    exact congrArg _ (X.restrictAxes_set_eq ι X.piece t).symm

/-- The restriction of a witnessing partition is a witnessing partition of the restriction
(aec.tex 4371 "retain the pieces whose labels are contained in B. They are a basis of P(X_B) and
satisfy the required span identities"). -/
theorem GeometricSystem.restrictAxes_witnessing {D : MinimalData K}
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hcard : ∀ t, D.lam0 ≤ Model.card (X.vertex t)) {m : ℕ} (ι : Fin m ↪o Fin n)
    (hA : Admissible m (restrictFamily ι L)) (R : ∀ u, u ∈ L → Set (X.vertex u).carrier)
    (hR : X.IsWitnessingPartition R) :
    (X.restrictAxes ι hA).IsWitnessingPartition (fun s hs => R (s.map ι.toEmbedding) hs) := by
  set T' := (Finset.univ : Finset (Fin m)).map ι.toEmbedding
  set g := X.le (Finset.subset_univ T')
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht hst
    have hne : s.map ι.toEmbedding ≠ t.map ι.toEmbedding := fun h => hst (Finset.map_injective _ h)
    rw [Set.disjoint_left]
    rintro a ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    refine Set.disjoint_left.1 (hR.1 _ hs _ ht hne) ⟨z, hz, rfl⟩ ⟨z', hz', ?_⟩
    have e1 : g (X.le (Finset.map_subset_map.2 (Finset.subset_univ t)) z') =
        g (X.le (Finset.map_subset_map.2 (Finset.subset_univ s)) z) := congrArg g he
    simp only [g] at e1
    exact (infra_11_5_le_le X _ _ (Finset.subset_univ _)
        (z' : (X.vertex (t.map ι.toEmbedding)).carrier)).symm.trans
      (e1.trans (infra_11_5_le_le X _ _ (Finset.subset_univ _)
        (z : (X.vertex (s.map ι.toEmbedding)).carrier)))
  · intro F hF hsub
    refine (PX.indep_eq T' F).2 ?_
    refine (pointIndep_map_iff K D hD _ _ _ _ g (X.inK _) (X.inK _) (PX.copy_strong _)
      (X.le_strong _) (PX.copy_comm _) (hcard _) hls0 F).2 ?_
    refine (PX.indep_eq _ _).1 ?_
    refine hR.2.1 _ (hF.image g) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨s, hs, z, hz, rfl⟩ := hsub ha
    exact ⟨_, hs, z, hz, (infra_11_5_le_le X _ _ _ z).symm⟩
  · intro t
    change X.inP _ = PointClosureOf (X.indep _) _
    rw [hR.2.2 (t.map ι.toEmbedding)]
    exact congrArg _ (X.restrictAxes_set_eq ι R t).symm

/-- The restriction of a pointed system is pointed. -/
def GeometricSystem.IsPointed.restrictAxes [CategoricalUnbounded K] {D : MinimalData K}
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hcard : ∀ t, D.lam0 ≤ Model.card (X.vertex t)) {m : ℕ} (ι : Fin m ↪o Fin n)
    (hA : Admissible m (restrictFamily ι L)) : (X.restrictAxes ι hA).IsPointed D where
  copy _s := PX.copy _
  copy_strong _s := PX.copy_strong _
  copy_delta _s := PX.copy_delta _
  root_diagram := PX.diagram _
  copy_comm _h := PX.copy_comm _
  inP_eq _s := PX.inP_eq _
  indep_eq _s := PX.indep_eq _
  piece_disjoint := (X.restrictAxes_witnessing hD hls0 PX hcard ι hA X.piece PX.piece_witnessing).1
  piece_indep F hF hsub := (PX.indep_eq _ F).mp
    ((X.restrictAxes_witnessing hD hls0 PX hcard ι hA X.piece PX.piece_witnessing).2.1 F hF hsub)

theorem infra_11_5_restrict_systems (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (_hL : Admissible n L) {m : ℕ} (ι : Fin m ↪o Fin n)
    (hA : Admissible m (restrictFamily ι L)) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ) :
    ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ →
      ∃ (X' : GeometricSystem K m (restrictFamily ι L)) (PX' : X'.IsPointed D),
        X'.UniformAt μ ∧ (∀ s, X'.vertex s = X.vertex (s.map ι.toEmbedding)) ∧
        ∀ (Y : GeometricSystem K n L) (PY : Y.IsPointed D), Y.UniformAt μ →
          ∀ f : PointedSystemMap PX PY,
            ∃ (Y' : GeometricSystem K m (restrictFamily ι L)) (PY' : Y'.IsPointed D)
              (f' : PointedSystemMap PX' PY'), Y'.UniformAt μ ∧
              (∀ s, Y'.vertex s = Y.vertex (s.map ι.toEmbedding)) ∧
              ∀ s, HEq (f'.onVertex s) (f.onVertex (s.map ι.toEmbedding)) := by
  intro X PX hX
  have hcX := fun t => infra_11_5_card_vertex X.admissible hX hμ t
  refine ⟨X.restrictAxes ι hA, PX.restrictAxes hD hls0 hcX ι hA, ⟨hX.1, fun s hs => hX.2 _ _⟩,
    fun s => rfl, fun Y PY hY f => ?_⟩
  have hcY := fun t => infra_11_5_card_vertex Y.admissible hY hμ t
  obtain ⟨R, Q, hR, hQ, hRQ⟩ := f.extends_witness
  refine ⟨Y.restrictAxes ι hA, PY.restrictAxes hD hls0 hcY ι hA,
    { onVertex := fun s => f.onVertex _
      onVertex_strong := fun s => f.onVertex_strong _
      comm := fun h => f.comm _
      pointed := fun s => f.pointed _
      extends_witness := ⟨_, _, X.restrictAxes_witnessing hD hls0 PX hcX ι hA R hR,
        Y.restrictAxes_witnessing hD hls0 PY hcY ι hA Q hQ, fun s hs => hRQ _ hs⟩ },
    ⟨hY.1, fun s hs => hY.2 _ _⟩, fun s => rfl, fun s => HEq.rfl⟩

end
end AEC
