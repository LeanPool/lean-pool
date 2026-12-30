/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5FrozenIff
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5ExcCut

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:281-284
- step: for each strict cut u of F and colour, the nonfrozen old positions in u of that colour form
  (horizontal positions of nonexceptional fibres of the tile in u, a well-ordered set of ordinal
  length α_{i,u}) × ℚ.
- excerpt: aec.tex 4742 "For each tile label i and strict cut u of F, record the ordinal length
  α_{i,u} of the horizontal positions of nonexceptional fibers of tile i lying in that cut. These
  positions form an interval of the well-order H_i."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses
  `infra_12_5_frozen_iff`, `infra_12_5_exc_cut`; the interval property is not needed, only
  well-ordering.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_slot {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m →
  Type u}
    [∀ i, LinearOrder (H i)] [∀ i, WellFoundedLT (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L)
    {T : Type u} [LinearOrder T] (ιT : T ↪o L) (hT : Set.range ιT = TiledTesting.frozenSet e S)
    (c : LowerSet T) (col : Fin (m + 1)) :
    ∃ o : Ordinal.{u}, Nonempty ({x : TiledOrder J₀ H // e x ∉ Set.range ιT ∧
      OrderAmalgam.cut ιT (e x) = c ∧ TiledTesting.tileCol x =
        col} ≃o (o.ToType ×ₗ ULift.{u} ℚ)) := by
  have fib_lt : ∀ (i : Fin m) (h : H i) (q q' : ℚ), q < q' →
      TiledTesting.fib (J₀ := J₀) i h q < TiledTesting.fib i h q' := by
    intro i h q q' hq
    simp only [TiledTesting.fib, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr]
    exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr
      (Or.inr ⟨rfl, (show (ULift.up.{u} q : ULift.{u} ℚ) < ULift.up q' from hq)⟩)⟩)
  have lt_of : ∀ (i i' : Fin m) (h : H i) (h' : H i') (q q' : ℚ),
      (i < i' ∨ ∃ hi : i = i', hi ▸ h < h') →
      TiledTesting.fib (J₀ := J₀) i h q < TiledTesting.fib i' h' q' := by
    intro i i' h h' q q' hlt
    simp only [TiledTesting.fib, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr]
    rcases hlt with hi | ⟨rfl, hh⟩
    · exact Sigma.Lex.lt_def.mpr (Or.inl hi)
    · exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inl hh)⟩)
  have sep : ∀ p p' : Σ i, H i, p ≠ p' →
      (∀ q q', TiledTesting.fib (J₀ := J₀) p.1 p.2 q < TiledTesting.fib p'.1 p'.2 q') ∨
      (∀ q q', TiledTesting.fib (J₀ := J₀) p'.1 p'.2 q' < TiledTesting.fib p.1 p.2 q) := by
    rintro ⟨i, h⟩ ⟨i', h'⟩ hne
    rcases lt_trichotomy i i' with hi | rfl | hi
    · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
    · have hh : h ≠ h' := fun e => hne (by rw [e])
      rcases lt_or_gt_of_ne hh with hh | hh
      · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
      · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
    · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
  have hfr : ∀ x, e x ∈ Set.range ιT ↔ TiledTesting.InFrozen e S x := fun x => by
    rw [hT]
    exact infra_12_5_frozen_iff e S x
  have hcut : ∀ (i : Fin m) (h : H i), ¬ TiledTesting.Exc e S ⟨i, h⟩ → ∀ q q' : ℚ,
      OrderAmalgam.cut ιT (e (TiledTesting.fib i h q)) =
        OrderAmalgam.cut ιT (e (TiledTesting.fib i h q')) := by
    intro i h hp q q'
    ext t
    simp only [SetLike.mem_coe, OrderAmalgam.mem_cut]
    have ht : ιT t ∈ TiledTesting.frozenSet e S := hT ▸ Set.mem_range_self t
    exact infra_12_5_exc_cut e S ⟨i, h⟩ hp q q' (ιT t) ht
  rcases Fin.eq_zero_or_eq_succ col with rfl | ⟨i, rfl⟩
  · have : IsEmpty {x : TiledOrder J₀ H // e x ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e x) = c ∧
        TiledTesting.tileCol x = 0} := by
      refine ⟨fun x => ?_⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := x
      rcases hxx : ofLex x with a | p
      · have ex : x = toLex (Sum.inl a) := by rw [← hxx]; rfl
        subst ex
        exact hx1 ((hfr _).mpr fun p hp => by cases hp)
      · have ex : x = toLex (Sum.inr p) := by rw [← hxx]; rfl
        subst ex
        simp [TiledTesting.tileCol] at hx3
    have : IsEmpty (Lex ((0 : Ordinal.{u}).ToType × ULift.{u} ℚ)) :=
      ⟨fun x => isEmptyElim (ofLex x).1⟩
    exact ⟨0, ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} => isEmptyElim a⟩⟩⟩
  · let Sc := {h : H i // ¬ TiledTesting.Exc e S ⟨i, h⟩ ∧
      OrderAmalgam.cut ιT (e (TiledTesting.fib i h 0)) = c}
    obtain ⟨φ⟩ := nonempty_orderIso_toType Sc
    refine ⟨Ordinal.type (α := Sc) (· < ·), ⟨?_⟩⟩
    have hmem : ∀ (h : Sc) (q : ℚ), e (TiledTesting.fib i h.val q) ∉ Set.range ιT ∧
        OrderAmalgam.cut ιT (e (TiledTesting.fib i h.val q)) = c ∧
        TiledTesting.tileCol (TiledTesting.fib (J₀ := J₀) i h.val q) = i.succ := by
      intro h q
      refine ⟨fun hx => h.property.1 ((hfr _).mp hx _ rfl),
        (hcut i h.val h.property.1 q 0).trans h.property.2, rfl⟩
    let g : Lex ((Ordinal.type (α := Sc) (· < ·)).ToType × ULift.{u} ℚ) →
        {x : TiledOrder J₀ H // e x ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e x) = c ∧
          TiledTesting.tileCol x = i.succ} :=
      fun a => ⟨TiledTesting.fib i (φ.symm (ofLex a).1).val (ofLex a).2.down,
        hmem (φ.symm (ofLex a).1) (ofLex a).2.down⟩
    have hg : StrictMono g := by
      intro a b hab
      refine Subtype.coe_lt_coe.mp ?_
      change TiledTesting.fib i (φ.symm (ofLex a).1).val (ofLex a).2.down <
        TiledTesting.fib i (φ.symm (ofLex b).1).val (ofLex b).2.down
      rcases Prod.Lex.lt_iff.mp hab with h1 | ⟨h1, h2⟩
      · exact lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, (φ.symm.lt_iff_lt.mpr h1)⟩)
      · rw [h1]
        exact fib_lt _ _ _ _ h2
    have hgs : Function.Surjective g := by
      rintro ⟨x, hx1, hx2, hx3⟩
      rcases hxx : ofLex x with a | p
      · have ex : x = toLex (Sum.inl a) := by rw [← hxx]; rfl
        subst ex
        exact absurd hx3 (Fin.succ_ne_zero i).symm
      · have ex : x = toLex (Sum.inr p) := by rw [← hxx]; rfl
        subst ex
        rcases hp : ofLex p with ⟨i', b⟩
        have ex2 : p = toLex ⟨i', b⟩ := by rw [← hp]; rfl
        subst ex2
        rcases hb : ofLex b with ⟨h, ⟨q⟩⟩
        have ex3 : b = toLex (h, ULift.up q) := by rw [← hb]; rfl
        subst ex3
        have hi : i' = i := Fin.succ_injective _ hx3
        subst hi
        have hE : ¬ TiledTesting.Exc e S ⟨i', h⟩ := fun hE => hx1 ((hfr _).mpr fun p hp => by
          cases hp
          exact hE)
        have hx : toLex (Sum.inr (toLex ⟨i', toLex (h, ULift.up q)⟩)) =
            TiledTesting.fib (J₀ := J₀) i' h q := rfl
        refine ⟨toLex (φ ⟨h, hE, (hcut i' h hE 0 q).trans (hx ▸ hx2)⟩, ULift.up q), ?_⟩
        apply Subtype.ext
        change TiledTesting.fib i' (φ.symm (φ _)).val q = _
        rw [OrderIso.symm_apply_apply]
        rfl
    exact (StrictMono.orderIsoOfSurjective g hg hgs).symm

end
end AEC
