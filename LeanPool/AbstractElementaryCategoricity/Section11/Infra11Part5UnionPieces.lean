/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115Union

/-!
- result: Lemma 11.5, unions of same-level chains in G_L: compatible witnessing partitions along
  the chain
- excerpt: aec.tex 4376 "For a continuous chain, extend witnessing pieces successively using Lemma
  11.4, and take their unions at limit stages. ... For a chain which is not initially continuous,
  insert its earlier unions: the preceding construction applies recursively"
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_5_union_pieces (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (_hL : Admissible n L) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I]
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t)) :
    ∃ R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier, (∀ i, (X i).IsWitnessingPartition (R i)) ∧
      ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L), (f hij).onVertex s '' R i s hs ⊆ R j s hs := by
  -- aec.tex 4376: "extend witnessing pieces successively using Lemma 11.4, and take their unions
  -- at limit stages". At every stage `j` the images of the earlier pieces form a directed union of
  -- relatively independent sets (arrows preserve relative independence, Lemma 11.4); extend it to a
  -- relative basis (4364) and assemble (Lemma 11.4, first assertion).
  classical
  have hLV : ∀ i, (X i).LargeVertices D := fun i => (hX i).largeVertices hμ
  let ext : ∀ j s, s ∈ L → Set ((X j).vertex s).carrier → Set ((X j).vertex s).carrier :=
    fun j s hs S => if h : ∃ B, S ⊆ B ∧ (X j).IsRelBasis s B then h.choose else S
  let Fn : ∀ j : I, (∀ i, i < j → ∀ s, s ∈ L → Set ((X i).vertex s).carrier) →
      ∀ s, s ∈ L → Set ((X j).vertex s).carrier :=
    fun j rec s hs =>
      ext j s hs (⋃ p : {i // i < j}, (f p.property.le).onVertex s '' rec p.val p.property s hs)
  let R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier := (wellFounded_lt (α := I)).fix Fn
  have hReq : ∀ j s (hs : s ∈ L), R j s hs =
      ext j s hs (⋃ p : {i // i < j}, (f p.property.le).onVertex s '' R p.val s hs) :=
    fun j s hs => by
    have := (wellFounded_lt (α := I)).fix_eq Fn j
    exact congrFun (congrFun this s) hs
  -- `f` at `i ≤ i` is the identity
  have hid : ∀ i t (x : ((X i).vertex t).carrier), (f (le_refl i)).onVertex t x = x := by
    intro i t x
    have h := DFunLike.congr_fun (hf (le_refl i) (le_refl i) t) x
    exact ((f (le_refl i)).onVertex t).injective h.symm
  have key : ∀ j, (∀ s (hs : s ∈ L), (X j).IsRelBasis s (R j s hs)) ∧
      ∀ i (hij : i < j) s (hs : s ∈ L), (f hij.le).onVertex s '' R i s hs ⊆ R j s hs := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
    have hS : ∀ s (hs : s ∈ L), (X j).IndepOver s
        (⋃ p : {i // i < j}, (f p.property.le).onVertex s '' R p.val s hs) := by
      intro s hs
      refine GeometricSystem.IndepOver.iUnion ?_ fun p => ?_
      · intro p q
        rcases le_total p.val q.val with hpq | hqp
        · refine ⟨q, ?_, subset_rfl⟩
          rcases hpq.lt_or_eq with hlt | heq
          · rintro _ ⟨x, hx, rfl⟩
            refine ⟨(f hlt.le).onVertex s x,
              (ih q.val q.property).2 p.val hlt s hs ⟨x, hx, rfl⟩, ?_⟩
            exact (DFunLike.congr_fun (hf hlt.le q.property.le s) x).symm
          · have : p = q := Subtype.ext heq
            subst this; exact subset_rfl
        · refine ⟨p, subset_rfl, ?_⟩
          rcases hqp.lt_or_eq with hlt | heq
          · rintro _ ⟨x, hx, rfl⟩
            refine ⟨(f hlt.le).onVertex s x,
              (ih p.val p.property).2 q.val hlt s hs ⟨x, hx, rfl⟩, ?_⟩
            exact (DFunLike.congr_fun (hf hlt.le p.property.le s) x).symm
          · have : q = p := Subtype.ext heq
            subst this; exact subset_rfl
      · exact (PointedSystemMap.preservesRelIndep K D hD hls0 (hLV _) (hLV _)
          (f p.property.le)).image
          ((ih p.val p.property).1 s hs).1
    have hext : ∀ s (hs : s ∈ L),
        (⋃ p : {i // i < j}, (f p.property.le).onVertex s '' R p.val s hs) ⊆ R j s hs ∧
          (X j).IsRelBasis s (R j s hs) := by
      intro s hs
      have hex := infra_11_4_extend_relbasis K D hD hls0 (X j) (P j) (hLV j) s _ (hS s hs)
      rw [hReq j s hs]
      simp only [ext, hex, ↓reduceDIte]
      exact hex.choose_spec
    refine ⟨fun s hs => (hext s hs).2, fun i hij s hs => ?_⟩
    exact (Set.subset_iUnion (fun p : {i // i < j} => (f p.property.le).onVertex s '' R p.val s hs)
      ⟨i, hij⟩).trans (hext s hs).1
  refine ⟨R, fun i => infra_11_4_assemble K D hD hls0 (X i) (P i) (hLV i) (R i)
    (key i).1, fun {i j} hij s hs => ?_⟩
  rcases hij.lt_or_eq with hlt | rfl
  · exact (key j).2 i hlt s hs
  · rintro _ ⟨x, hx, rfl⟩
    rw [hid]; exact hx

end
end AEC
