/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledMove
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Order.WellFoundedSet
public import LeanPool.AbstractElementaryCategoricity.Section4.UniformTesting

/-!
- result: Proposition 11.7, term presentations (Stage B3): the tiled orders of an index order
- source: source/openai-tex/build/sections/11-geometric-systems.tex:233-236
- source: source/openai-tex/build/sections/05-working-schemes.tex:60-61

For an index order `I`, every tile and buffer is the lexicographic product `I ×ₗ ℚ`
(`glTiled`). It is dense without endpoints, of size `#I` when `I` is infinite (`glTiled_isAt`),
and an order embedding `I ↪o J` induces an embedding of tiled orders (`glTiledEmb`),
functorially (`glTiledEmb_vertexMap_refl`, `glTiledEmb_vertexMap_trans`). Finitely many positions
of `glTiled I` use finitely many elements of `I`, so they lie in the image of the tiled order of
a finite order (`glTiled_exists_factor`).
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- The universe-`u` copy of the finite linear order `Fin m`. -/
abbrev FinU (m : ℕ) : Type u := ULift.{u} (Fin m)

/-- A strictly increasing list of positions as an order embedding of the finite order. -/
def finUEmb {I : Type u} [LinearOrder I] {m : ℕ} (p : Fin m → I) (hp : StrictMono p) :
    FinU.{u} m ↪o I :=
  OrderEmbedding.ofStrictMono (fun a => p a.down) (fun _ _ h => hp h)


theorem finUEmb_trans {I J : Type u} [LinearOrder I] [LinearOrder J] {m : ℕ} (p : Fin m → I)
    (hp : StrictMono p) (f : I ↪o J) :
    (finUEmb p hp).trans f = finUEmb (f ∘ p) (f.strictMono.comp hp) := by
  ext a
  rfl

/-- The slot embedding `I ×ₗ ℚ ↪o J ×ₗ ℚ` of an order embedding `I ↪o J`. -/
def slotEmb {I J : Type u} [LinearOrder I] [LinearOrder J] (f : I ↪o J) : I ×ₗ ℚ ↪o J ×ₗ ℚ :=
  OrderEmbedding.ofStrictMono (fun x => toLex (f (ofLex x).1, (ofLex x).2)) (by
    intro a b h
    rw [Prod.Lex.lt_iff] at h
    rw [Prod.Lex.toLex_lt_toLex]
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (f.strictMono h)
    · exact Or.inr ⟨congrArg f h1, h2⟩)

@[simp]
theorem slotEmb_apply {I J : Type u} [LinearOrder I] [LinearOrder J] (f : I ↪o J) (i : I)
    (q : ℚ) : slotEmb f (toLex (i, q)) = toLex (f i, q) := rfl


theorem mk_slot {I : Type u} (hI : ℵ₀ ≤ #I) : #(I ×ₗ ℚ) = #I := by
  change #(I × ℚ) = #I
  rw [mk_prod, lift_uzero, Cardinal.mkRat, lift_aleph0, mul_eq_left hI hI aleph0_ne_zero]

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}

/-- **The tiled orders of an index order** (Proposition 11.6; `text.md:108` "one can use
`H × Q`"): every tile and buffer is `I ×ₗ ℚ`. -/
def glTiled (J₀ : Type u) (σ : ActiveLabel L ↪ ℕ) (I : Type u) [LinearOrder I] :
    TiledOrders J₀ σ where
  tile _ := I ×ₗ ℚ
  buffer _ := I ×ₗ ℚ
  tileOrder _ := inferInstance
  bufferOrder _ := inferInstance

omit [LinearOrder J₀] in
/-- Every tile and buffer of `glTiled I` is dense without endpoints, of size `#I`. -/
theorem glTiled_isAt (σ : ActiveLabel L ↪ ℕ) (I : Type u) [LinearOrder I] {μ : Cardinal.{u}}
    (hI : #I = μ) (hμ : ℵ₀ ≤ μ) : (glTiled J₀ σ I).IsAt μ := by
  have h : DenselyOrdered (I ×ₗ ℚ) ∧ NoMinOrder (I ×ₗ ℚ) ∧ NoMaxOrder (I ×ₗ ℚ) ∧
      #(I ×ₗ ℚ) = μ :=
    ⟨inferInstance, inferInstance, inferInstance, (mk_slot (hI ▸ hμ)).trans hI⟩
  exact ⟨fun _ => h, fun _ => h⟩

/-- **Substitution of positions** (Proposition 11.6(2)): an order embedding of index orders
induces an embedding of the tiled orders. -/
def glTiledEmb (J₀ : Type u) (σ : ActiveLabel L ↪ ℕ) {I J : Type u}
    [LinearOrder I] [LinearOrder J] (f : I ↪o J) :
    TiledOrders.Embedding (glTiled J₀ σ I) (glTiled J₀ σ J) where
  onBuffer _ := slotEmb f
  onTile _ := slotEmb f

theorem glTiledEmb_posMap_refl (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    (p : (glTiled J₀ σ I).Pos) :
    (glTiledEmb J₀ σ (OrderIso.refl I).toOrderEmbedding).posMap p = p := by
  rcases TiledOrders.Pos.cases' p with ⟨j, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, x, rfl⟩ <;> rfl

theorem glTiledEmb_posMap_trans (σ : ActiveLabel L ↪ ℕ) {I J P : Type u} [LinearOrder I]
    [LinearOrder J] [LinearOrder P] (f : I ↪o J) (g : J ↪o P) (p : (glTiled J₀ σ I).Pos) :
    (glTiledEmb J₀ σ (f.trans g)).posMap p =
      (glTiledEmb J₀ σ g).posMap ((glTiledEmb J₀ σ f).posMap p) := by
  rcases TiledOrders.Pos.cases' p with ⟨j, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, x, rfl⟩ <;> rfl

theorem glTiledEmb_vertexMap_refl (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    (s : Finset (Fin n)) :
    (glTiledEmb J₀ σ (OrderIso.refl I).toOrderEmbedding).vertexMap s =
      (OrderIso.refl ((glTiled J₀ σ I).Vertex s)).toOrderEmbedding := by
  ext p
  exact Subtype.ext (glTiledEmb_posMap_refl σ p.val)

theorem glTiledEmb_vertexMap_trans (σ : ActiveLabel L ↪ ℕ) {I J P : Type u} [LinearOrder I]
    [LinearOrder J] [LinearOrder P] (f : I ↪o J) (g : J ↪o P) (s : Finset (Fin n)) :
    (glTiledEmb J₀ σ (f.trans g)).vertexMap s =
      ((glTiledEmb J₀ σ f).vertexMap s).trans ((glTiledEmb J₀ σ g).vertexMap s) := by
  ext p
  exact Subtype.ext (glTiledEmb_posMap_trans σ f g p.val)

/-- An element of a slot `I ×ₗ ℚ` lies in the image of every slot embedding whose range contains
its `I`-coordinate. -/
theorem slotEmb_exists_preimage {I' I : Type u} [LinearOrder I'] [LinearOrder I] (g : I' ↪o I)
    (b : I ×ₗ ℚ) (h : (ofLex b).1 ∈ Set.range g) : ∃ b', slotEmb g b' = b := by
  obtain ⟨i', hi'⟩ := h
  refine ⟨toLex (i', (ofLex b).2), ?_⟩
  rw [slotEmb_apply, hi']
  rfl

/-- A position of `glTiled I` uses at most one element of `I`: it lies in the image of every
embedding whose range contains that element. -/
theorem glTiled_exists_support (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    (p : (glTiled J₀ σ I).Pos) :
    ∃ A : Finset I, ∀ {I' : Type u} [LinearOrder I'] (g : I' ↪o I), (↑A : Set I) ⊆ Set.range g →
      ∃ p', (glTiledEmb J₀ σ g).posMap p' = p := by
  classical
  rcases TiledOrders.Pos.cases' p with ⟨j, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, x, rfl⟩
  · exact ⟨∅, fun g _ => ⟨TiledOrders.Pos.init j, rfl⟩⟩
  · let b0 : I ×ₗ ℚ := b
    refine ⟨{(ofLex b0).1}, fun {I'} _ g hA => ?_⟩
    obtain ⟨b', hb'⟩ := slotEmb_exists_preimage g b0
      (hA (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
    exact ⟨TiledOrders.Pos.buf i b', congrArg (TiledOrders.Pos.buf i) hb'⟩
  · let x0 : I ×ₗ ℚ := x
    refine ⟨{(ofLex x0).1}, fun {I'} _ g hA => ?_⟩
    obtain ⟨x', hx'⟩ := slotEmb_exists_preimage g x0
      (hA (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
    exact ⟨TiledOrders.Pos.til i x', congrArg (TiledOrders.Pos.til i) hx'⟩

/-- **Finite supports** (Definition 5.2(2) "labels applied to finite increasing lists from
`I`"). Finitely many positions retained at a vertex of `glTiled I` are the images of positions of
the tiled order of a finite order, under the substitution of a strictly increasing list. -/
theorem glTiled_exists_factor (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    (s : Finset (Fin n)) {k : ℕ} (q : Fin k → (glTiled J₀ σ I).Vertex s) :
    ∃ (m : ℕ) (p : Fin m → I) (hp : StrictMono p)
      (q' : Fin k → (glTiled J₀ σ (FinU.{u} m)).Vertex s),
      ∀ a, (glTiledEmb J₀ σ (finUEmb p hp)).vertexMap s (q' a) = q a := by
  classical
  choose A hA using fun a => glTiled_exists_support σ (q a).val
  let B : Finset I := Finset.univ.biUnion A
  let p : Fin B.card → I := B.orderEmbOfFin rfl
  have hp : StrictMono p := (B.orderEmbOfFin rfl).strictMono
  have hrange : (↑B : Set I) ⊆ Set.range (finUEmb p hp) := by
    intro x hx
    have hx' : x ∈ Set.range (B.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨a, rfl⟩ := hx'
    exact ⟨⟨a⟩, rfl⟩
  have hsub : ∀ a, (↑(A a) : Set I) ⊆ Set.range (finUEmb p hp) := fun a x hx =>
    hrange (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hx⟩))
  choose q0 hq0 using fun a => hA a (finUEmb p hp) (hsub a)
  have hret : ∀ a, (glTiled J₀ σ (FinU.{u} B.card)).Retained s (q0 a) := by
    intro a i hi
    rw [← TiledOrders.Embedding.tileOf_posMap (glTiledEmb J₀ σ (finUEmb p hp)), hq0 a] at hi
    exact (q a).property i hi
  exact ⟨B.card, p, hp, fun a => ⟨q0 a, hret a⟩, fun a => Subtype.ext (hq0 a)⟩

/-- **Amalgamation of well-orders.** Two well-orders extending a common suborder embed into one
well-order, of cardinality the larger of the two, by maps that agree on the suborder
(`text.md:128` "Order embeddings and order amalgamation"). -/
theorem exists_wellOrder_amalgam_card {X I J : Type u} [LinearOrder X] [LinearOrder I]
    [LinearOrder J] [WellFoundedLT I] [WellFoundedLT J] [Nonempty I] (e : X ↪o I) (f : X ↪o J)
    (hI : ℵ₀ ≤ #I) :
    ∃ (Lw : Type u) (_ : LinearOrder Lw) (_ : WellFoundedLT Lw) (_ : Nonempty Lw)
      (F : I ↪o Lw) (H : J ↪o Lw), #Lw = max #I #J ∧ ∀ x, F (e x) = H (f x) := by
  obtain ⟨L0, lin, F0, H0, hFH⟩ := exists_linearOrder_amalgam e f
  let Ls : Set L0 := Set.range F0 ∪ Set.range H0
  have hwf : ∀ {A : Type u} [LinearOrder A] [WellFoundedLT A] (G : A ↪o L0),
      (Set.range G).IsWF := by
    intro A _ _ G
    have h1 : (Set.univ : Set A).IsPWO := (Set.isWF_univ_iff.mpr inferInstance).isPWO
    have h2 := h1.image_of_monotone G.monotone
    rw [Set.image_univ] at h2
    exact h2.isWF
  have hLs : Ls.IsWF := (hwf F0).union (hwf H0)
  let F : I ↪o ↥Ls :=
    OrderEmbedding.ofStrictMono (fun x => ⟨F0 x, Or.inl ⟨x, rfl⟩⟩) (fun _ _ h => F0.strictMono h)
  let H : J ↪o ↥Ls :=
    OrderEmbedding.ofStrictMono (fun x => ⟨H0 x, Or.inr ⟨x, rfl⟩⟩) (fun _ _ h => H0.strictMono h)
  have hwfL : WellFoundedLT ↥Ls := ⟨hLs.apply⟩
  refine ⟨↥Ls, inferInstance, hwfL, ⟨F (Classical.arbitrary I)⟩, F, H, ?_,
    fun x => Subtype.ext (hFH x)⟩
  apply le_antisymm
  · calc #↥Ls ≤ #I + #J := (mk_union_le _ _).trans (add_le_add mk_range_le mk_range_le)
      _ = max #I #J := Cardinal.add_eq_max hI
  · exact max_le (Cardinal.mk_le_of_injective F.injective)
      (Cardinal.mk_le_of_injective H.injective)

end
end AEC
