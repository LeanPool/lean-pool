/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledEmbedding
public import Mathlib.Order.CountableDenseLinearOrder

/-!
# Finite moves of tiled orders (Proposition 11.6(2))

aec.tex 4418: "Fix the finitely many old positions supporting a. Move every other position needed
for the witness into its corresponding old tile or buffer, preserving its order relative to the
fixed positions. Density and absence of endpoints of the old order suffice for each finite
pattern". For an embedding `e : d ↪ d'` of tiled orders and a finite set `P₀` of positions of `d'`,
`exists_zdata` gives a tiled order `dz` with finite blocks, an inclusion `eι : dz ↪ d'` whose
vertex maps hit every position of `P₀`, and an embedding `eφ : dz ↪ d` that undoes `e` on every
position in the range of `e`.
-/

@[expose] public section

namespace AEC
section

universe u

open Order Cardinal

theorem exists_orderEmbedding_extend {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β] [Nonempty β] (S T : Finset α)
    (hST : S ⊆ T) (f : S ↪o β) :
    ∃ g : T ↪o β, g ∘ Set.inclusion (by exact_mod_cast hST : (S : Set α) ⊆ T) = f := by
  classical
  have key : ∀ m : ℕ, ∀ (S : Finset α) (hST : S ⊆ T) (f : S ↪o β), (T \ S).card = m →
      ∃ g : T ↪o β, g ∘ Set.inclusion (by exact_mod_cast hST : (S : Set α) ⊆ T) = f := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hST f hm
      by_cases h : T \ S = ∅
      · have hTS : T = S := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) hST
        subst hTS
        exact ⟨f, rfl⟩
      · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mpr h
        rw [Finset.mem_sdiff] at ha
        obtain ⟨g', hg'⟩ := exists_orderEmbedding_insert S f a
        have hST' : insert a S ⊆ T := Finset.insert_subset ha.1 hST
        have hlt : (T \ insert a S).card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          refine ⟨Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert _ _), ?_⟩
          intro hsub
          have : a ∈ T \ insert a S := hsub (Finset.mem_sdiff.mpr ha)
          simp at this
        obtain ⟨g, hg⟩ := ih _ hlt (insert a S) hST' g' rfl
        refine ⟨g, ?_⟩
        rw [← hg', ← hg]
        rfl
  exact key _ S hST f rfl

/-- Extension of a finite partial section of an order embedding: a finite set `Z` of the larger
order embeds into the dense endpoint-free smaller order, undoing `e` on the range of `e`. -/
theorem exists_block_ext {α β : Type*} [LinearOrder α] [LinearOrder β] [DenselyOrdered β]
    [NoMinOrder β] [NoMaxOrder β] [Nonempty β] (e : β ↪o α) (Z : Finset α) :
    ∃ ψ : Z ↪o β, ∀ (z : Z) (b : β), e b = z.val → ψ z = b := by
  classical
  let S : Finset α := Z.filter (fun z => z ∈ Set.range e)
  let f : S ↪o β :=
    OrderEmbedding.ofStrictMono (fun z => Classical.choose (Finset.mem_filter.mp z.property).2) (by
      intro x y hxy
      have hx := Classical.choose_spec (Finset.mem_filter.mp x.property).2
      have hy := Classical.choose_spec (Finset.mem_filter.mp y.property).2
      rw [← e.lt_iff_lt, hx, hy]
      exact hxy)
  obtain ⟨g, hg⟩ := exists_orderEmbedding_extend S Z (Finset.filter_subset _ _) f
  refine ⟨g, fun z b hb => ?_⟩
  have hzS : z.val ∈ S := Finset.mem_filter.mpr ⟨z.property, ⟨b, hb⟩⟩
  have := congrFun hg ⟨z.val, hzS⟩
  simp only [Function.comp_apply, Set.inclusion] at this
  rw [show z = ⟨z.val, z.property⟩ from rfl]
  refine this.trans ?_
  apply e.injective
  rw [hb]
  exact Classical.choose_spec (Finset.mem_filter.mp hzS).2

namespace TiledOrders

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d d' : TiledOrders J₀ σ}

omit [LinearOrder J₀] in
theorem Pos.cases' (p : d.Pos) :
    (∃ j, p = Pos.init j) ∨ (∃ i b, p = Pos.buf i b) ∨ (∃ i x, p = Pos.til i x) := by
  rcases hp : ofLex p with j | q
  · have : p = toLex (Sum.inl j) := by rw [← hp]; rfl
    exact Or.inl ⟨j, this⟩
  · have : p = toLex (Sum.inr q) := by rw [← hp]; rfl
    subst this
    rcases hq : ofLex q with ⟨i, r⟩
    have : q = toLex ⟨i, r⟩ := by rw [← hq]; rfl
    subst this
    rcases hr : ofLex r with b | x
    · have : r = toLex (Sum.inl b) := by rw [← hr]; rfl
      subst this
      exact Or.inr (Or.inl ⟨i, b, rfl⟩)
    · have : r = toLex (Sum.inr x) := by rw [← hr]; rfl
      subst this
      exact Or.inr (Or.inr ⟨i, x, rfl⟩)

theorem Embedding.posMap_init (e : Embedding d d') (j : J₀) :
    e.posMap (Pos.init j) = Pos.init j := rfl

theorem Embedding.posMap_buf (e : Embedding d d') (i : SlotLabel σ) (b : d.buffer i) :
    e.posMap (Pos.buf i b) = Pos.buf i (e.onBuffer i b) := rfl

theorem Embedding.posMap_til (e : Embedding d d') (i : SlotLabel σ) (x : d.tile i) :
    e.posMap (Pos.til i x) = Pos.til i (e.onTile i x) := rfl

omit [LinearOrder J₀] in
theorem Pos.init_inj {j k : J₀} (h : (Pos.init j : d.Pos) = Pos.init k) : j = k := by
  exact Sum.inl_injective (toLex.injective h)

omit [LinearOrder J₀] in
theorem Pos.init_ne_buf (j : J₀) (i : SlotLabel σ) (b : d.buffer i) :
    (Pos.init j : d.Pos) ≠ Pos.buf i b := fun h =>
  Sum.inl_ne_inr (toLex.injective h)

omit [LinearOrder J₀] in
theorem Pos.init_ne_til (j : J₀) (i : SlotLabel σ) (x : d.tile i) :
    (Pos.init j : d.Pos) ≠ Pos.til i x := fun h =>
  Sum.inl_ne_inr (toLex.injective h)

omit [LinearOrder J₀] in
theorem Pos.buf_ne_til (i i' : SlotLabel σ) (b : d.buffer i) (x : d.tile i') :
    (Pos.buf i b : d.Pos) ≠ Pos.til i' x := by
  intro h
  have h1 := Sum.inr_injective (toLex.injective h)
  have h2 := toLex.injective h1
  obtain ⟨hi, h3⟩ := Sigma.mk.inj h2
  subst hi
  exact Sum.inl_ne_inr (toLex.injective (eq_of_heq h3))

omit [LinearOrder J₀] in
theorem Pos.buf_inj {i i' : SlotLabel σ} {b : d.buffer i} {b' : d.buffer i'}
    (h : (Pos.buf i b : d.Pos) = Pos.buf i' b') : ∃ h : i = i', h ▸ b = b' := by
  have h1 := Sum.inr_injective (toLex.injective h)
  have h2 := toLex.injective h1
  obtain ⟨hi, h3⟩ := Sigma.mk.inj h2
  subst hi
  have h4 := eq_of_heq h3
  exact ⟨rfl, Sum.inl_injective (toLex.injective h4)⟩

omit [LinearOrder J₀] in
theorem Pos.til_inj {i i' : SlotLabel σ} {x : d.tile i} {x' : d.tile i'}
    (h : (Pos.til i x : d.Pos) = Pos.til i' x') : ∃ h : i = i', h ▸ x = x' := by
  have h1 := Sum.inr_injective (toLex.injective h)
  have h2 := toLex.injective h1
  obtain ⟨hi, h3⟩ := Sigma.mk.inj h2
  subst hi
  have h4 := eq_of_heq h3
  exact ⟨rfl, Sum.inr_injective (toLex.injective h4)⟩

omit [LinearOrder J₀] in
theorem Pos.buf_injective (i : SlotLabel σ) : Function.Injective (Pos.buf (d := d) i) := by
  intro b b' h
  obtain ⟨hh, h'⟩ := Pos.buf_inj h
  exact h'

omit [LinearOrder J₀] in
theorem Pos.til_injective (i : SlotLabel σ) : Function.Injective (Pos.til (d := d) i) := by
  intro b b' h
  obtain ⟨hh, h'⟩ := Pos.til_inj h
  exact h'

theorem Embedding.vertexMap_incl (e : Embedding d d') {s t : Finset (Fin n)} (h : s ⊆ t) :
    (d.incl h).trans (e.vertexMap t) = (e.vertexMap s).trans (d'.incl h) := by
  ext p
  rfl

theorem Embedding.vertexMap_initIncl (e : Embedding d d') (s : Finset (Fin n)) :
    (d.initIncl s).trans (e.vertexMap s) = d'.initIncl s := by
  ext j
  rfl

/-- **Finite sub-tiled-orders** (aec.tex 4418). For an embedding `e : d ↪ d'` of tiled orders at
a level `μ ≥ ℵ₀` and a finite set `P₀` of positions of `d'`, there is a tiled order `dz` with
finite buffers and tiles, an inclusion `eι : dz ↪ d'` hitting every position of `P₀` (at every
vertex), and an embedding `eφ : dz ↪ d` with `e ∘ eφ = eι` on the range of `e`. -/
theorem exists_zdata {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ) (e : Embedding d d')
    (P₀ : Finset d'.Pos) :
    ∃ (dz : TiledOrders J₀ σ) (eι : Embedding dz d') (eφ : Embedding dz d),
      (∀ (s : Finset (Fin n)) (q : d'.Vertex s), q.val ∈ P₀ →
        ∃ q' : dz.Vertex s, eι.vertexMap s q' = q) ∧
      (∀ (s : Finset (Fin n)) (q' : dz.Vertex s) (a : d.Vertex s),
        eι.vertexMap s q' = e.vertexMap s a → eφ.vertexMap s q' = a) := by
  classical
  let Bs : ∀ i, Finset (d'.buffer i) := fun i =>
    P₀.preimage (Pos.buf (d := d') i) (Pos.buf_injective i).injOn
  let Ts : ∀ i, Finset (d'.tile i) := fun i =>
    P₀.preimage (Pos.til (d := d') i) (Pos.til_injective i).injOn
  let dz : TiledOrders J₀ σ :=
    ⟨fun i => ↥(Ts i), fun i => ↥(Bs i), fun i => inferInstance, fun i => inferInstance⟩
  have hbuf : ∀ i, ∃ ψ : ↥(Bs i) ↪o d.buffer i,
      ∀ (z : Bs i) (b : d.buffer i), e.onBuffer i b = z.val → ψ z = b := by
    intro i
    have : DenselyOrdered (d.buffer i) := (hd.2 i).1
    have : NoMinOrder (d.buffer i) := (hd.2 i).2.1
    have : NoMaxOrder (d.buffer i) := (hd.2 i).2.2.1
    have : Nonempty (d.buffer i) := by
      rw [← Cardinal.mk_ne_zero_iff, (hd.2 i).2.2.2]
      exact (Cardinal.aleph0_pos.trans_le hμ).ne'
    exact exists_block_ext (e.onBuffer i) (Bs i)
  have htile : ∀ i, ∃ ψ : ↥(Ts i) ↪o d.tile i,
      ∀ (z : Ts i) (b : d.tile i), e.onTile i b = z.val → ψ z = b := by
    intro i
    have : DenselyOrdered (d.tile i) := (hd.1 i).1
    have : NoMinOrder (d.tile i) := (hd.1 i).2.1
    have : NoMaxOrder (d.tile i) := (hd.1 i).2.2.1
    have : Nonempty (d.tile i) := by
      rw [← Cardinal.mk_ne_zero_iff, (hd.1 i).2.2.2]
      exact (Cardinal.aleph0_pos.trans_le hμ).ne'
    exact exists_block_ext (e.onTile i) (Ts i)
  choose ψb hψb using hbuf
  choose ψt hψt using htile
  let eι : Embedding dz d' := ⟨fun i => OrderEmbedding.subtype _, fun i => OrderEmbedding.subtype _⟩
  let eφ : Embedding dz d := ⟨ψb, ψt⟩
  have hret : ∀ (s : Finset (Fin n)) (p : dz.Pos) (q : d'.Pos), eι.posMap p = q →
      d'.Retained s q → dz.Retained s p := by
    intro s p q hq hret i hi
    apply hret i
    rw [← hq, Embedding.tileOf_posMap]
    exact hi
  refine ⟨dz, eι, eφ, ?_, ?_⟩
  · intro s q hq
    obtain ⟨p, hp⟩ : ∃ p : dz.Pos, eι.posMap p = q.val := by
      rcases Pos.cases' q.val with ⟨j, hj⟩ | ⟨i, b, hb⟩ | ⟨i, x, hx⟩
      · exact ⟨Pos.init j, by rw [hj]; rfl⟩
      · have hbB : b ∈ Bs i := by
          rw [Finset.mem_preimage]; rw [hb] at hq; exact hq
        exact ⟨Pos.buf i ⟨b, hbB⟩, by rw [hb]; rfl⟩
      · have hxT : x ∈ Ts i := by
          rw [Finset.mem_preimage]; rw [hx] at hq; exact hq
        exact ⟨Pos.til i ⟨x, hxT⟩, by rw [hx]; rfl⟩
    exact ⟨⟨p, hret s p q.val hp q.property⟩, Subtype.ext hp⟩
  · intro s q' a h
    have h1 : eι.posMap q'.val = e.posMap a.val := congrArg Subtype.val h
    apply Subtype.ext
    change eφ.posMap q'.val = a.val
    rcases Pos.cases' q'.val with ⟨j, hj⟩ | ⟨i, b, hb⟩ | ⟨i, x, hx⟩ <;>
    rcases Pos.cases' a.val with ⟨k, hk⟩ | ⟨i', c, hc⟩ | ⟨i', y, hy⟩
    · rw [hj, hk]
      rw [hj, hk, Embedding.posMap_init, Embedding.posMap_init] at h1
      rw [Embedding.posMap_init, Pos.init_inj h1]
    · rw [hj, hc, Embedding.posMap_init, Embedding.posMap_buf] at h1
      exact absurd h1 (Pos.init_ne_buf _ _ _)
    · rw [hj, hy, Embedding.posMap_init, Embedding.posMap_til] at h1
      exact absurd h1 (Pos.init_ne_til _ _ _)
    · rw [hb, hk, Embedding.posMap_init, Embedding.posMap_buf] at h1
      exact absurd h1.symm (Pos.init_ne_buf _ _ _)
    · rw [hb, hc, Embedding.posMap_buf, Embedding.posMap_buf] at h1
      obtain ⟨hi, h2⟩ := Pos.buf_inj h1
      subst hi
      rw [hb, hc, Embedding.posMap_buf]
      have h3 := hψb i b c h2.symm
      rw [h3]
    · rw [hb, hy, Embedding.posMap_buf, Embedding.posMap_til] at h1
      exact absurd h1 (Pos.buf_ne_til _ _ _ _)
    · rw [hx, hk, Embedding.posMap_init, Embedding.posMap_til] at h1
      exact absurd h1.symm (Pos.init_ne_til _ _ _)
    · rw [hx, hc, Embedding.posMap_til, Embedding.posMap_buf] at h1
      exact absurd h1.symm (Pos.buf_ne_til _ _ _ _)
    · rw [hx, hy, Embedding.posMap_til, Embedding.posMap_til] at h1
      obtain ⟨hi, h2⟩ := Pos.til_inj h1
      subst hi
      rw [hx, hy, Embedding.posMap_til]
      have h3 := hψt i x y h2.symm
      rw [h3]

end TiledOrders

end
end AEC
