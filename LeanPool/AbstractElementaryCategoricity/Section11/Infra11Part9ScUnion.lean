/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScDefs
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScReflect
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pres
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:891-896
- step: the union of the coherent isomorphisms of an exhausting chain of stages is a system
  isomorphism over X realizing the prescribed bijections.
- excerpt: aec.tex 4496 "The union of these countably many coherent isomorphisms covers both
  targets, since every list in both exhaustions is eventually included. It is therefore a system
  isomorphism over X. It realizes all prescribed basis bijections: every basis element is
  eventually in the domain, and the invariant determines its image."
- note: Proved (Dec 15): the stages are coherent (each extends the previous; uy is injective), so y
  ↦ uz x for any stage with uy x = y is well defined; finitely many elements lie in one stage, so
  it is an embedding at each vertex, bijective by the two coverings, strong as an isomorphism,
  commuting, pointed, over X, and preserving independence (Theorem 10.5 transfer). A specified
  coordinate y ∈ CY comes from the piece of a stage (sc_reflect), not from X's part (disjointness),
  hence from its C, where the stage's matching gives e. REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_union
    (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hlam : D.lam0 ≤ μ)
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (_hfY : fY.IsPointed (Gd.P X) (Gd.P Y)) (_hfZ : fZ.IsPointed (Gd.P X) (Gd.P Z))
    (hCY : IsPieceExtension fY CY) (hCZ : IsPieceExtension fZ CZ)
    (A : ℕ → Infra119Stage Gd sfY sfZ fY fZ CY CZ e) (hle : ∀ k, (A k).Le (A (k + 1)))
    (hYc : ∀ t (y : ((Gd.G Y).vertex t).carrier), ∃ k x, (A k).uy.onVertex t x = y)
    (hZc : ∀ t (z : ((Gd.G Z).vertex t).carrier), ∃ k x, (A k).uz.onVertex t x = z) :
    ∃ g : GeometricArrow K (Gd.G Y) (Gd.G Z), g.IsPointed (Gd.P Y) (Gd.P Z) ∧
      (∀ t, Function.Bijective (g.onVertex t)) ∧
      (∀ t x, g.onVertex t (fY.onVertex t x) = fZ.onVertex t x) ∧
      ∀ s (hs : s ∈ L) (y : CY s hs), g.onVertex s y.val = (e s hs y).val := by
  classical
  have hLV : ∀ V : W.Object μ hμ, (Gd.G V).LargeVertices D := by
    intro V t
    have h1 := W.vertex_card hμ V ((Gd.F V).vertex.symm t)
    have e1 := (Gd.F V).carrier ((Gd.F V).vertex.symm t)
    rw [Equiv.apply_symm_apply] at e1
    have h2 : Model.card ((Gd.G V).vertex t) = μ := (Cardinal.mk_congr e1).symm.trans h1
    rw [h2]
    exact hlam
  -- the stages' arrows carry pieces into pieces
  have hpieceY : ∀ k s hs, (A k).uy.onVertex s '' (Gd.G (A k).U).piece s hs ⊆
      (Gd.G Y).piece s hs := by
    rintro k s hs _ ⟨y, hy, rfl⟩
    rw [← ((A k).hC s hs).2] at hy
    rcases hy with ⟨x0, hx0, rfl⟩ | hy
    · rw [(A k).geo_y]
      exact fY.extends_piece s hs ⟨x0, hx0, rfl⟩
    · rw [← (hCY s hs).2]
      exact Or.inr ((A k).C_y s hs y hy)
  have hpieceZ : ∀ k s hs, (A k).uz.onVertex s '' (Gd.G (A k).U).piece s hs ⊆
      (Gd.G Z).piece s hs := by
    rintro k s hs _ ⟨y, hy, rfl⟩
    rw [← ((A k).hC s hs).2] at hy
    rcases hy with ⟨x0, hx0, rfl⟩ | hy
    · rw [(A k).geo_z]
      exact fZ.extends_piece s hs ⟨x0, hx0, rfl⟩
    · rw [← (hCZ s hs).2]
      exact Or.inr ((A k).C_z s hs y hy)
  -- the chain is coherent
  have hLeTrans : ∀ j k, j ≤ k → (A j).Le (A k) := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun t a => ⟨a, rfl, rfl⟩
    | succ k _ ih =>
      intro t a
      obtain ⟨b, hb1, hb2⟩ := ih t a
      obtain ⟨c, hc1, hc2⟩ := hle k t b
      exact ⟨c, hc1.trans hb1, hc2.trans hb2⟩
  have hcoh : ∀ j k t a b, (A j).uy.onVertex t a = (A k).uy.onVertex t b →
      (A j).uz.onVertex t a = (A k).uz.onVertex t b := by
    intro j k t a b hab
    rcases le_total j k with hjk | hkj
    · obtain ⟨b', h1, h2⟩ := hLeTrans j k hjk t a
      have : b' = b := ((A k).uy.onVertex t).injective (h1.trans hab)
      rw [← h2, this]
    · obtain ⟨a', h1, h2⟩ := hLeTrans k j hkj t b
      have : a' = a := ((A j).uy.onVertex t).injective (h1.trans hab.symm)
      rw [← h2, this]
  -- the union of the coherent isomorphisms
  choose kY xY hxY using hYc
  let gfun : ∀ t, ((Gd.G Y).vertex t).carrier → ((Gd.G Z).vertex t).carrier :=
    fun t y => (A (kY t y)).uz.onVertex t (xY t y)
  have hg : ∀ k t a, gfun t ((A k).uy.onVertex t a) = (A k).uz.onVertex t a := fun k t a =>
    hcoh _ _ t _ _ (hxY t _)
  have hfin : ∀ t (m : ℕ) (x : Fin m → ((Gd.G Y).vertex t).carrier),
      ∃ k, ∃ a : Fin m → ((Gd.G (A k).U).vertex t).carrier,
        ∀ i, (A k).uy.onVertex t (a i) = x i := by
    intro t m x
    refine ⟨Finset.univ.sup fun i => kY t (x i), ?_⟩
    have : ∀ i, ∃ b, (A (Finset.univ.sup fun i => kY t (x i))).uy.onVertex t b = x i :=
      fun i => by
        obtain ⟨b, hb, -⟩ := hLeTrans _ _
          (Finset.le_sup (f := fun i => kY t (x i)) (Finset.mem_univ i)) t (xY t (x i))
        exact ⟨b, hb.trans (hxY t (x i))⟩
    choose a ha using this
    exact ⟨a, ha⟩
  let gE : ∀ t, Language.Embedding K.τ ((Gd.G Y).vertex t).carrier
      ((Gd.G Z).vertex t).carrier := fun t =>
    { toFun := gfun t
      inj' := fun y y' hyy => by
        obtain ⟨k, a, ha⟩ := hfin t 2 ![y, y']
        have h0 := ha 0
        have h1 := ha 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rw [← h0, ← h1, hg, hg] at hyy
        rw [← h0, ← h1, ((A k).uz.onVertex t).injective hyy]
      map_fun' := fun {m} f x => by
        obtain ⟨k, a, ha⟩ := hfin t m x
        obtain rfl : x = (A k).uy.onVertex t ∘ a := funext fun i => (ha i).symm
        have hc : gfun t ∘ ((A k).uy.onVertex t ∘ a) = (A k).uz.onVertex t ∘ a :=
          funext fun i => hg k t (a i)
        change gfun t _ = _
        rw [hc, ← ((A k).uy.onVertex t).map_fun f a, hg, ((A k).uz.onVertex t).map_fun f a]
      map_rel' := fun {m} r x => by
        obtain ⟨k, a, ha⟩ := hfin t m x
        obtain rfl : x = (A k).uy.onVertex t ∘ a := funext fun i => (ha i).symm
        have hc : gfun t ∘ ((A k).uy.onVertex t ∘ a) = (A k).uz.onVertex t ∘ a :=
          funext fun i => hg k t (a i)
        change Language.Structure.RelMap r (gfun t ∘ _) ↔ _
        rw [hc, ((A k).uz.onVertex t).map_rel r a, ((A k).uy.onVertex t).map_rel r a] }
  have hgE : ∀ t y, gE t y = gfun t y := fun t y => rfl
  have hbij : ∀ t, Function.Bijective (gE t) := fun t =>
    ⟨(gE t).injective, fun z => by
      obtain ⟨k, x, rfl⟩ := hZc t z
      exact ⟨(A k).uy.onVertex t x, hg k t x⟩⟩
  have hstrong : ∀ t, K.Strong (gE t) := fun t => by
    let eq : ((Gd.G Y).vertex t).carrier ≃[K.τ] ((Gd.G Z).vertex t).carrier :=
      { toFun := gE t
        invFun := (Equiv.ofBijective _ (hbij t)).invFun
        left_inv := (Equiv.ofBijective _ (hbij t)).left_inv
        right_inv := (Equiv.ofBijective _ (hbij t)).right_inv
        map_fun' := (gE t).map_fun'
        map_rel' := (gE t).map_rel' }
    have h := strong_of_equiv K eq ((Gd.G Y).inK t)
    have heq : eq.toEmbedding = gE t := by ext; rfl
    rwa [heq] at h
  have hpt : ∀ t a, (Gd.P Y).copy t a =
      (A 0).uy.onVertex t ((Gd.P (A 0).U).copy t a) := fun t a =>
    (DFunLike.congr_fun ((A 0).uy.pointed t) a).symm
  have hptd : ∀ t, (gE t).comp ((Gd.P Y).copy t) = (Gd.P Z).copy t := fun t => by
    ext a
    rw [Language.Embedding.comp_apply, hpt, hgE, hg]
    exact DFunLike.congr_fun ((A 0).uz.pointed t) a
  have hcommk : ∀ {s t : Finset (Fin n)} (h : s ⊆ t) k (x : ((Gd.G (A k).U).vertex s).carrier),
      gE t ((Gd.G Y).le h ((A k).uy.onVertex s x)) =
        (Gd.G Z).le h (gE s ((A k).uy.onVertex s x)) := by
    intro s t h k x
    have h1 := DFunLike.congr_fun ((A k).uy.comm h) x
    have h2 := DFunLike.congr_fun ((A k).uz.comm h) x
    simp only [Language.Embedding.comp_apply] at h1 h2
    rw [← h1]
    simp only [hgE, hg, h2]
  let G : GeometricArrow K (Gd.G Y) (Gd.G Z) :=
    { onVertex := gE
      onVertex_strong := hstrong
      comm := fun {s t} h => by
        ext y
        change gE t ((Gd.G Y).le h y) = (Gd.G Z).le h (gE s y)
        rw [← hxY s y]
        exact hcommk h _ _
      extends_piece := fun s hs => by
        rintro _ ⟨y, hy, rfl⟩
        rw [← hxY s y] at hy ⊢
        have hx := infra_11_9_sc_reflect hD hls0 (A (kY s y)).uy (hLV _) (hpieceY _) hs hy
        rw [hgE, hg]
        exact hpieceZ _ s hs ⟨_, hx, rfl⟩
      indep_image := fun t S => by
        rw [(Gd.P Y).indep_eq, (Gd.P Z).indep_eq]
        exact pointIndep_map_iff K D hD _ _ _ _ (gE t) ((Gd.G Y).inK t) ((Gd.G Z).inK t)
          ((Gd.P Y).copy_strong t) (hstrong t) (hptd t) (hLV Y t) hls0 S }
  refine ⟨G, hptd, hbij, fun t x => ?_, fun s hs y => ?_⟩
  · change gfun t _ = _
    rw [← (A 0).geo_y, hg, (A 0).geo_z]
  · obtain ⟨y, hy⟩ := y
    change gfun s y = _
    have hyp : y ∈ (Gd.G Y).piece s hs := by
      rw [← (hCY s hs).2]
      exact Or.inr hy
    rw [← hxY s y] at hyp
    have hx := infra_11_9_sc_reflect hD hls0 (A (kY s y)).uy (hLV _) (hpieceY _) hs hyp
    rw [← ((A (kY s y)).hC s hs).2] at hx
    rcases hx with ⟨x0, hx0, hx0e⟩ | hx
    · exfalso
      have : y = fY.onVertex s x0 := by rw [← (A (kY s y)).geo_y, hx0e, hxY s y]
      exact Set.disjoint_left.mp (hCY s hs).1 ⟨x0, hx0, this.symm⟩ hy
    · have key : ∀ p : y ∈ CY s hs, (e s hs ⟨y, p⟩).val = gfun s y := by
        intro p
        have h1 : (⟨y, p⟩ : ↥(CY s hs)) = ⟨(A (kY s y)).uy.onVertex s (xY s y),
            (A (kY s y)).C_y s hs _ hx⟩ := Subtype.ext (hxY s y).symm
        rw [h1, (A (kY s y)).C_e s hs _ hx]
      exact (key hy).symm

end
end AEC
