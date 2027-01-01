/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TopOnlyTile
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Rat
public import Mathlib.Order.Prod.Lex.Basic

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:435-436
- step: (f3) unoccupied strip: in the top-only tile (order type µ·µ times ℚ) some convex substrip
  of cardinality µ avoids any given set of fewer than µ positions.
- excerpt: aec.tex 4770 "its µ consecutive intervals of order type µ give pairwise disjoint convex
  substrips of cardinality µ"; 4784 "All boundary supports avoid the top-only tile, and the old
  matched tuple has boundedly many supporting positions. Some convex substrip of cardinality µ in
  that tile avoids those positions as well."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum
  `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with
  `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility
  `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at
  the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`,
  and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier
  steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal Ordinal

theorem infra_12_2_fw_strip {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
    {σ : ActiveLabel L ↪ ℕ} (d : TiledOrders J₀ σ) (htop : (Finset.univ : Finset (Fin n)) ∈ L)
    (μ : Cardinal.{u}) (hμ : aleph0 ≤ μ) (hd : d.HasTopOnlyTile htop μ)
    (P : Set (d.Vertex Finset.univ)) (hP : #P < μ) :
    ∃ V : Set (d.Vertex Finset.univ), V.OrdConnected ∧ #V = μ ∧ Disjoint V P ∧
      ∀ p ∈ V, d.tileOf p.val = some (topSlot σ htop) := by
  classical
  obtain ⟨H, _, _, hty, ⟨φ⟩⟩ := hd
  -- the µ consecutive intervals of order type µ: H ≃ A ×ₗ A with A of order type µ (aec.tex 4770)
  let A : Type u := μ.ord.ToType
  have hA : #A = μ := Cardinal.mk_ord_toType μ
  have hAA : typeLT H = typeLT (A ×ₗ A) := by
    rw [hty, Ordinal.type_lt_prod_lex, Ordinal.type_toType]
  let θ : H ≃o A ×ₗ A := OrderIso.ofRelIsoLT (Ordinal.type_eq.1 hAA).some
  let i := topSlot σ htop
  let k : d.tile i → A := fun x => (ofLex (θ (ofLex (φ x)).1)).1
  have hk : Monotone k := by
    intro x y hxy
    have h1 : (ofLex (φ x)).1 ≤ (ofLex (φ y)).1 := Prod.Lex.monotone_fst _ _ (φ.monotone hxy)
    exact Prod.Lex.monotone_fst _ _ (θ.monotone h1)
  -- tile positions inside the whole order
  let g : d.tile i → d.Vertex Finset.univ :=
    fun x => ⟨TiledOrders.Pos.til i x, fun _ _ => Finset.subset_univ _⟩
  have hgle : ∀ x y, g x ≤ g y ↔ x ≤ y := by
    intro x y
    change @LE.le (J₀ ⊕ₗ Σₗ (j : SlotLabel σ), d.buffer j ⊕ₗ d.tile j) _
      (toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr x)⟩)))
      (toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr y)⟩))) ↔ x ≤ y
    rw [Sum.Lex.inr_le_inr_iff, Sigma.Lex.le_def]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · exact Sum.Lex.inr_le_inr_iff.1 h
    · intro h
      exact Or.inr ⟨rfl, Sum.Lex.inr_le_inr_iff.2 h⟩
  have hginj : Function.Injective g := fun x y h =>
    le_antisymm ((hgle x y).1 h.le) ((hgle y x).1 h.ge)
  have hbet : ∀ (x y : d.tile i) (p : J₀ ⊕ₗ Σₗ (j : SlotLabel σ), d.buffer j ⊕ₗ d.tile j),
      toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr x)⟩)) ≤ p →
      p ≤ toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr y)⟩)) →
      ∃ z, p = toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr z)⟩)) := by
    intro x y p hxp hpy
    obtain ⟨p, rfl⟩ := toLex.surjective p
    rcases p with j | q
    · exact absurd hxp Sum.Lex.not_inr_le_inl
    rw [Sum.Lex.inr_le_inr_iff] at hxp hpy
    obtain ⟨q, rfl⟩ := toLex.surjective q
    obtain ⟨j, s⟩ := q
    rw [Sigma.Lex.le_def] at hxp hpy
    have hji : j = i := by
      rcases hxp with h1 | ⟨h1, -⟩
      · rcases hpy with h2 | ⟨h2, -⟩
        · exact absurd (h1.trans h2) (lt_irrefl _)
        · exact h2
      · exact h1.symm
    subst hji
    rcases hxp with h1 | ⟨_, h1⟩
    · exact absurd h1 (lt_irrefl _)
    obtain ⟨s, rfl⟩ := toLex.surjective s
    rcases s with b | z
    · exact absurd h1 Sum.Lex.not_inr_le_inl
    · exact ⟨z, rfl⟩
  have hbetween : ∀ x y (r : d.Vertex Finset.univ), g x ≤ r → r ≤ g y → ∃ z, r = g z := by
    intro x y r hxr hry
    obtain ⟨z, hz⟩ := hbet x y r.val hxr hry
    exact ⟨z, Subtype.ext hz⟩
  -- fewer than µ intervals are hit by the given positions
  let hit : Set A := k '' (g ⁻¹' P)
  have hhit : #hit < μ :=
    (Cardinal.mk_image_le.trans (Cardinal.mk_preimage_of_injective g P hginj)).trans_lt hP
  obtain ⟨a, ha⟩ : ∃ a, a ∉ hit := by
    by_contra hall
    have : hit = Set.univ := Set.eq_univ_of_forall fun x => not_not.1 fun h => hall ⟨x, h⟩
    rw [this, Cardinal.mk_univ, hA] at hhit
    exact lt_irrefl _ hhit
  let B : Set (d.tile i) := {x | k x = a}
  refine ⟨g '' B, ⟨?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r ⟨hxr, hry⟩
    obtain ⟨z, rfl⟩ := hbetween x y r hxr hry
    refine ⟨z, ?_, rfl⟩
    have hx' : k x = a := hx
    have hy' : k y = a := hy
    have h1 := hk ((hgle z y).1 hry)
    have h2 := hk ((hgle x z).1 hxr)
    rw [hy'] at h1
    rw [hx'] at h2
    exact le_antisymm h1 h2
  · rw [Cardinal.mk_image_eq hginj]
    refine le_antisymm ?_ ?_
    · have hT : #(d.tile i) = μ := by
        rw [Cardinal.mk_congr φ.toEquiv]
        change #(H × ℚ) = μ
        rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mkRat, Cardinal.lift_aleph0]
        have hH : #H = μ := by
          have := congrArg Ordinal.card hty
          rw [Ordinal.card_type, Ordinal.card_mul, Cardinal.card_ord] at this
          rw [this]; exact Cardinal.mul_eq_self hμ
        rw [hH]; exact Cardinal.mul_aleph0_eq hμ
      exact hT ▸ Cardinal.mk_set_le B
    · rw [← hA]
      refine Cardinal.mk_le_of_injective (f := fun b : A => (⟨φ.symm (toLex (θ.symm (toLex (a,
        b)), 0)), ?_⟩ : B)) ?_
      · change k _ = a
        simp [k]
      · intro b b' hbb
        have := congrArg (fun x : B => (ofLex (θ (ofLex (φ x.val)).1)).2) hbb
        simpa using this
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxP
    exact ha ⟨x, hxP, hx⟩
  · rintro _ ⟨x, -, rfl⟩
    rfl

end
end AEC
