/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TopOnlyTile
public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:434-441
- step: (i2) the top order of a rationally tiled datum is Lemma 12.5's order J₀ + Σ_{i<m} (H_i × ℚ)
  (tiles and buffers are the m tile labels), and the vertex orders of the proper faces are exactly
  its designated parts J_A for a finite family 𝒜.
- excerpt: aec.tex 4770 "Choose each tile and buffer as H_i × Q, where H_i is a well-order of
  cardinality µ. ... Every proper face is generated on the fixed point positions, all buffers, and
  its designated tiles, so its chosen representations omit the top-only tile. The finite family of
  these designated parts is exactly a parameter layout covered by Lemma 12.5."; 4726 "For
  well-orders H_i, put J = J_0 + Σ_{i<m} (H_i × Q), with lexicographic order on each product. For A
  ∈ A, let J_A consist of J_0 and the tiles whose labels belong to A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed
  under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally
  tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms
  `infra_12_2_id_query_out`, designated-part terms as boundary occurrences
  `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`,
  transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the
  two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s
  own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace IdBridge

/-- Reindexing a lexicographic sigma along an order isomorphism of the index orders. -/
def reidx {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι'] (e : ι ≃o ι') (C : ι' → Type u)
    (z : Σₗ i, C (e i)) : Σₗ i', C i' :=
  toLex ⟨e (ofLex z).1, (ofLex z).2⟩

theorem reidx_strictMono {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι'] (e : ι ≃o ι')
    (C : ι' → Type u) [∀ i, LinearOrder (C i)] : StrictMono (reidx e C) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact Sigma.Lex.left _ _ (e.lt_iff_lt.mpr h)
  · exact Sigma.Lex.right _ _ h

theorem reidx_surjective {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι'] (e : ι ≃o ι')
    (C : ι' → Type u) : Function.Surjective (reidx e C) := by
  rintro ⟨i', y⟩
  obtain ⟨i, rfl⟩ := e.surjective i'
  exact ⟨toLex ⟨i, y⟩, rfl⟩

/-- The order isomorphism given by a strictly monotone surjection of linear orders. -/
noncomputable def isoOf {α β : Type*} [LinearOrder α] [Preorder β] (f : α → β) (hf : StrictMono f)
    (hs : Function.Surjective f) : α ≃o β :=
  { Equiv.ofBijective f ⟨hf.injective, hs⟩ with map_rel_iff' := hf.le_iff_le }

/-- `A ×ₗ ULift ℚ` read as `A × ℚ` (lexicographic). -/
def fiber {A : Type u} (x : A ×ₗ ULift.{u} ℚ) : Lex (A × ℚ) := toLex ((ofLex x).1, (ofLex x).2.down)

theorem fiber_strictMono {A : Type u} [LinearOrder A] : StrictMono (fiber (A := A)) := by
  intro x y h
  have h' : (ofLex x).1 < (ofLex y).1 ∨ (ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 < (ofLex y).2 :=
    Prod.Lex.lt_iff.mp h
  exact Prod.Lex.toLex_lt_toLex.mpr h'

theorem fiber_surjective {A : Type u} : Function.Surjective (fiber (A := A)) := by
  intro w
  exact ⟨toLex ((ofLex w).1, ULift.up (ofLex w).2), rfl⟩

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ}

/-- The well-order of the buffer (`false`) or of the tile (`true`) of a slot. -/
def HH (HB HT : SlotLabel σ' → Type u) (p : SlotLabel σ' × Bool) : Type u :=
  cond p.2 (HT p.1) (HB p.1)

instance instLinearOrderHH (HB HT : SlotLabel σ' → Type u) [∀ i, LinearOrder (HB i)]
    [∀ i, LinearOrder (HT i)] : ∀ p, LinearOrder (HH HB HT p)
  | (i, false) => inferInstanceAs (LinearOrder (HB i))
  | (i, true) => inferInstanceAs (LinearOrder (HT i))

instance instWellFoundedLTHH (HB HT : SlotLabel σ' → Type u) [∀ i, LinearOrder (HB i)]
    [∀ i, LinearOrder (HT i)] [∀ i, WellFoundedLT (HB i)] [∀ i, WellFoundedLT (HT i)] :
    ∀ p, WellFoundedLT (HH HB HT p)
  | (i, false) => inferInstanceAs (WellFoundedLT (HB i))
  | (i, true) => inferInstanceAs (WellFoundedLT (HT i))

/-- A position of the buffer or of the tile of a slot, from its `H × ℚ` coordinates. -/
def slotAux (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u} [∀ i, LinearOrder (HB i)]
    [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i) :
    (q : SlotLabel σ' × Bool) → HH HB HT q ×ₗ ULift.{u} ℚ → Σₗ i : SlotLabel σ',
      (d.buffer i ⊕ₗ d.tile i)
  | (i, false), x => toLex ⟨i, toLex (Sum.inl (eB i (fiber (A := HB i) x)))⟩
  | (i, true), x => toLex ⟨i, toLex (Sum.inr (eT i (fiber (A := HT i) x)))⟩

/-- The slots `(label, buffer/tile)` in lexicographic order, read as positions. -/
def slotMap (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u} [∀ i, LinearOrder (HB i)]
    [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i)
    (z : Σₗ p : Lex (SlotLabel σ' × Bool), HH HB HT (ofLex p) ×ₗ ULift.{u} ℚ) :
    Σₗ i : SlotLabel σ', (d.buffer i ⊕ₗ d.tile i) :=
  slotAux d eB eT (ofLex (ofLex z).1) (ofLex z).2

omit [LinearOrder J₀] in
theorem slotMap_strictMono (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u}
    [∀ i, LinearOrder (HB i)] [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i) : StrictMono (slotMap d eB eT) := by
  rintro ⟨⟨i, b⟩, x⟩ ⟨⟨i', b'⟩, x'⟩ (⟨_, _, hp⟩ | ⟨_, _, hx⟩)
  · rcases Prod.Lex.toLex_lt_toLex.mp hp with hi | ⟨hii, hb⟩
    · cases b <;> cases b' <;> exact Sigma.Lex.left _ _ hi
    · obtain rfl : i = i' := hii
      cases b <;> cases b'
      · exact absurd hb (lt_irrefl _)
      · exact Sigma.Lex.right _ _ (Sum.Lex.inl_lt_inr _ _)
      · exact absurd (show true < false from hb) (by decide)
      · exact absurd hb (lt_irrefl _)
  · cases b
    · exact Sigma.Lex.right _ _ (Sum.Lex.inl_lt_inl_iff.mpr
        ((eB i).lt_iff_lt.mpr (fiber_strictMono (A := HB i) hx)))
    · exact Sigma.Lex.right _ _ (Sum.Lex.inr_lt_inr_iff.mpr
        ((eT i).lt_iff_lt.mpr (fiber_strictMono (A := HT i) hx)))

omit [LinearOrder J₀] in
theorem slotMap_surjective (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u}
    [∀ i, LinearOrder (HB i)] [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i) : Function.Surjective (slotMap d eB eT) := by
  rintro ⟨i, y | y⟩
  · obtain ⟨w, hw⟩ := fiber_surjective (A := HB i) ((eB i).symm y)
    refine ⟨toLex ⟨toLex (i, false), w⟩, ?_⟩
    change toLex (⟨i, toLex (Sum.inl (eB i (fiber (A := HB i) w)))⟩ :
      Σ i : SlotLabel σ', (d.buffer i ⊕ₗ d.tile i)) = _
    rw [hw, OrderIso.apply_symm_apply]
    rfl
  · obtain ⟨w, hw⟩ := fiber_surjective (A := HT i) ((eT i).symm y)
    refine ⟨toLex ⟨toLex (i, true), w⟩, ?_⟩
    change toLex (⟨i, toLex (Sum.inr (eT i (fiber (A := HT i) w)))⟩ :
      Σ i : SlotLabel σ', (d.buffer i ⊕ₗ d.tile i)) = _
    rw [hw, OrderIso.apply_symm_apply]
    rfl

omit [LinearOrder J₀] in
theorem tileOf_slotAux (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u}
    [∀ i, LinearOrder (HB i)] [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i) (q : SlotLabel σ' × Bool)
    (y : HH HB HT q ×ₗ ULift.{u} ℚ) :
    d.tileOf (toLex (Sum.inr (slotAux d eB eT q y))) = if q.2 then some q.1 else none := by
  rcases q with ⟨i, b⟩
  cases b <;> rfl

end IdBridge

theorem infra_12_2_id_bridge {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
    {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders J₀ σ') (μ : Cardinal.{u})
    (hd : d.IsRationallyTiledAt μ) :
    ∃ (m : ℕ) (𝒜 : Finset (Finset (Fin m))) (H : Fin m → Type u) (_ : ∀ i, LinearOrder (H i))
      (_ : ∀ i, WellFoundedLT (H i)) (φ : d.Vertex Finset.univ ≃o TiledOrder J₀ H),
      (∀ s : Finset (Fin n), s ≠ Finset.univ → ∃ A ∈ 𝒜,
        ∀ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) ∈ TiledOrder.part A) ∧
      (∀ A ∈ 𝒜, ∃ s : Finset (Fin n), s ≠ Finset.univ ∧
        ∀ x ∈ TiledOrder.part A, ∃ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) = x) := by
  classical
  choose HB linB wfB hB using fun i => (hd i).2
  choose HT linT wfT hT using fun i => (hd i).1
  let eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i := fun i => (hB i).2.some.symm
  let eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i := fun i => (hT i).2.some.symm
  have : Finite (SlotLabel σ') := Subtype.finite
  have : Fintype (SlotLabel σ') := Fintype.ofFinite _
  let idx := Fintype.orderIsoFinOfCardEq (Lex (SlotLabel σ' × Bool)) rfl
  let m := Fintype.card (Lex (SlotLabel σ' × Bool))
  let H : Fin m → Type u := fun j => IdBridge.HH HB HT (ofLex (idx j))
  let C : Lex (SlotLabel σ' × Bool) → Type u := fun p => IdBridge.HH HB HT (ofLex p) ×ₗ ULift.{u} ℚ
  let S : (Σₗ j : Fin m, H j ×ₗ ULift.{u} ℚ) ≃o (Σₗ i : SlotLabel σ', (d.buffer i ⊕ₗ d.tile i)) :=
    (IdBridge.isoOf _ (IdBridge.reidx_strictMono idx C)
      (IdBridge.reidx_surjective idx C)).trans
    (IdBridge.isoOf _ (IdBridge.slotMap_strictMono d eB eT)
      (IdBridge.slotMap_surjective d eB eT))
  let Ψ : TiledOrder J₀ H ≃o d.Pos := OrderIso.sumLexCongr (OrderIso.refl J₀) S
  let V : d.Pos ≃o d.Vertex Finset.univ :=
    IdBridge.isoOf (fun p => (⟨p, fun i _ => Finset.subset_univ _⟩ : d.Vertex _))
      (fun a b h => h) (fun q => ⟨q.val, rfl⟩)
  let φ : d.Vertex Finset.univ ≃o TiledOrder J₀ H := (Ψ.trans V).symm
  have hφs : ∀ x, ((φ.symm x : d.Vertex Finset.univ)).val = Ψ x := fun x => rfl
  have htile0 : ∀ j0 : J₀, d.tileOf (Ψ (toLex (Sum.inl j0))) = none := fun j0 => rfl
  have htile1 : ∀ w : Σₗ j : Fin m, H j ×ₗ ULift.{u} ℚ, d.tileOf (Ψ (toLex (Sum.inr w))) =
      if (ofLex (idx (ofLex w).1)).2 then some (ofLex (idx (ofLex w).1)).1 else none := fun w =>
    IdBridge.tileOf_slotAux d eB eT (ofLex (idx (ofLex w).1)) (ofLex w).2
  let A : Finset (Fin n) → Finset (Fin m) := fun s =>
    Finset.univ.filter (fun j : Fin m => (ofLex (idx j)).2 = true → (ofLex (idx j)).1.val ⊆ s)
  have hR : ∀ s x, d.Retained s (Ψ x) ↔ x ∈ TiledOrder.part (J₀ := J₀) (H := H) (A s) := by
    intro s x
    unfold TiledOrders.Retained TiledOrder.part
    simp only [Set.mem_ofPred_eq]
    induction x using Lex.rec with | h x => ?_
    rcases x with j0 | w
    · rw [htile0]
      constructor
      · intro _ p hp
        exact absurd hp Sum.inl_ne_inr
      · intro _ i hi
        cases hi
    · rw [htile1]
      constructor
      · intro hL p hp
        obtain rfl : w = p := Sum.inr_injective hp
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hc => hL _ ?_⟩
        rw [ite_eq_left hc]
      · intro hR i hi
        have hm := (Finset.mem_filter.1 (hR w rfl)).2
        by_cases hc : (ofLex (idx (ofLex w).1)).2 = true
        · rw [ite_eq_left hc] at hi
          obtain rfl := Option.some_injective _ hi
          exact hm hc
        · rw [ite_eq_right hc] at hi
          cases hi
  refine ⟨m, (Finset.univ.filter (fun s : Finset (Fin n) => s ≠ Finset.univ)).image A, H,
    fun j => IdBridge.instLinearOrderHH HB HT _, fun j => IdBridge.instWellFoundedLTHH HB HT _, φ,
    ?_, ?_⟩
  · intro s hs
    refine ⟨A s, Finset.mem_image_of_mem _ (by simpa using hs), fun p => ?_⟩
    have e : Ψ (φ (d.incl (Finset.subset_univ s) p)) = p.val := by
      rw [← hφs, OrderIso.symm_apply_apply]
      rfl
    exact (hR s _).1 (e ▸ p.property)
  · intro A' hA'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hA'
    refine ⟨s, by simpa using hs, fun x hx => ⟨⟨Ψ x, (hR s x).2 hx⟩, ?_⟩⟩
    have e : d.incl (Finset.subset_univ s) ⟨Ψ x, (hR s x).2 hx⟩ = φ.symm x :=
      Subtype.ext (hφs x).symm
    rw [e, OrderIso.apply_symm_apply]

end
end AEC
