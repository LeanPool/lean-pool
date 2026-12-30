/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded

/-!
- result: Claim 11.12, second assertion, in `G_L`: the transfinite recursion
- source: source/openai-tex/build/sections/11-geometric-systems.tex:802-807
- step: "For a bounded list of cardinality τ, include its entries successively by this finite
  construction, with the preceding subextension as base, and take unions at limit stages. There are
  finitely many labels. At most τ finite increments therefore add at most κ = max(τ, ℵ₀) < µ
  coordinates in total."
- Recursion along a well-order of the entries: before each entry take the union of the earlier
  stages (`BoundedLimitStep`), then add the entry (`BoundedSuccStep`); the final stage is the union
  of all stages. Each piece stays of size at most κ, and there are finitely many labels.
-/

@[expose] public section

namespace AEC
section

universe u v


open FirstOrder Cardinal

/-- Transfinite recursion along a well-order `J`: a base stage, a successor step for each index and
upper bounds of well-ordered chains (of length at most `#J`) give one stage good for every index.
Before each index take an upper bound of the earlier stages, then apply the successor step; the
final stage bounds all of them. -/
theorem chain_recursion {J : Type u} [LinearOrder J] [WellFoundedLT J] {σ : Type v}
    (R : σ → σ → Prop) (hrefl : ∀ a, R a a) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (P : σ → Prop) (base : σ) (hbase : P base) (good : J → σ → Prop)
    (hgood : ∀ {i a b}, good i a → R a b → good i b)
    (hsucc : ∀ i a, P a → ∃ b, R a b ∧ P b ∧ good i b)
    (hlim : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I], #I ≤ #J →
      ∀ c : I → σ, (∀ a b, a ≤ b → R (c a) (c b)) → (∀ a, P (c a)) →
        ∃ b, (∀ a, R (c a) b) ∧ P b) :
    ∃ b, P b ∧ ∀ i, good i b := by
  classical
  have hlim' : ∀ (i : J) (c : {j // j < i} → {a // P a}), ∃ b : {a // P a},
      (∀ x y, x ≤ y → R (c x).val (c y).val) → ∀ x, R (c x).val b.val := by
    intro i c
    by_cases hne : Nonempty {j // j < i}
    · by_cases hch : ∀ x y, x ≤ y → R (c x).val (c y).val
      · obtain ⟨b, hb, hPb⟩ := hlim {j // j < i} (Cardinal.mk_subtype_le _) (fun x => (c x).val)
          hch (fun x => (c x).property)
        exact ⟨⟨b, hPb⟩, fun _ => hb⟩
      · exact ⟨⟨base, hbase⟩, fun h => (hch h).elim⟩
    · exact ⟨⟨base, hbase⟩, fun _ x => (hne ⟨x⟩).elim⟩
  choose lim hlimspec using hlim'
  have hsucc' : ∀ (i : J) (a : {a // P a}), ∃ b : {a // P a}, R a.val b.val ∧ good i b.val := by
    intro i a
    obtain ⟨b, h1, h2, h3⟩ := hsucc i a.val a.property
    exact ⟨⟨b, h2⟩, h1, h3⟩
  choose nxt hnxt using hsucc'
  let F : J → {a // P a} := fun i =>
    (wellFounded_lt (α := J)).fix (C := fun _ => {a // P a})
      (fun i rec => nxt i (lim i (fun j => rec j.val j.property))) i
  have hF : ∀ i, F i = nxt i (lim i (fun j => F j.val)) := fun i =>
    WellFounded.fix_eq _ _ i
  have key : ∀ i, ∀ j, j < i → R (F j).val (F i).val := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have hc : ∀ x y : {j // j < i}, x ≤ y → R (F x.val).val (F y.val).val := by
        intro x y hxy
        rcases hxy.lt_or_eq with h | h
        · exact ih y.val y.property x.val h
        · rw [h]; exact hrefl _
      intro j hj
      rw [hF i]
      exact htrans (hlimspec i (fun j => F j.val) hc ⟨j, hj⟩) (hnxt i _).1
  have hgoodF : ∀ i, good i (F i).val := by
    intro i; rw [hF i]; exact (hnxt i _).2
  have hcF : ∀ x y : J, x ≤ y → R (F x).val (F y).val := by
    intro x y hxy
    rcases hxy.lt_or_eq with h | h
    · exact key y x h
    · rw [h]; exact hrefl _
  by_cases hne : Nonempty J
  · obtain ⟨b, hb, hPb⟩ := hlim J le_rfl (fun i => (F i).val) hcF (fun i => (F i).property)
    exact ⟨b, hPb, fun i => hgood (hgoodF i) (hb i)⟩
  · exact ⟨base, hbase, fun i => (hne ⟨i⟩).elim⟩

/-- The bounded assertion from the successor and limit steps. -/
theorem infra_11_12_bd_recursion (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hsucc : BoundedSuccStep K S W Gd T hT) (hlim : BoundedLimitStep K S W Gd T hT) :
    BoundedRankCost K S W Gd T hT := by
  classical
  intro μ hμ X Y sf hsf f hfa ι d hι
  have hκ : ℵ₀ ≤ max #ι ℵ₀ := le_max_right _ _
  have hικ : #ι ≤ max #ι ℵ₀ := le_max_left _ _
  obtain ⟨e⟩ : Nonempty ((#ι).ord.ToType ≃ ι) := Cardinal.eq.1 (Cardinal.mk_ord_toType #ι)
  obtain ⟨b, hPb, hgood⟩ := chain_recursion (J := (#ι).ord.ToType) (σ := GLSubext Gd sf f)
    GLSubext.Le GLSubext.Le.refl (fun h1 h2 => h1.trans h2)
    (fun a => complementTotal a.extra ≤ max #ι ℵ₀) (GLSubext.base sf hsf f hfa)
    (complementTotal_le_of_forall _ hκ (fun s hs => by simp [GLSubext.base_extra]))
    (fun j a => ∃ x, a.h.onVertex (d (e j)).1 x = (d (e j)).2)
    (by
      rintro i a b ⟨x, hx⟩ ⟨k, hk, -⟩
      refine ⟨k.onVertex _ x, ?_⟩
      rw [← hx, ← hk]
      rfl)
    (by
      intro i a hPa
      obtain ⟨b, k, hk, himg, hfin, hcov⟩ := hsucc μ hμ X Y sf hsf f hfa a (d (e i)).1 (d (e i)).2
      refine ⟨b, ⟨k, hk, himg⟩, complementTotal_le_of_forall _ hκ (fun s hs => ?_), hcov⟩
      calc #(b.extra s hs)
          ≤ #(↥(k.onVertex s '' a.extra s hs ∪ (b.extra s hs \ k.onVertex s '' a.extra s hs))) :=
            Cardinal.mk_le_mk_of_subset (fun z hz => by
              by_cases h : z ∈ k.onVertex s '' a.extra s hs
              · exact Or.inl h
              · exact Or.inr ⟨hz, h⟩)
        _ ≤ #(k.onVertex s '' a.extra s hs) + #(↥(b.extra s hs \ k.onVertex s '' a.extra s hs)) :=
            Cardinal.mk_union_le _ _
        _ ≤ max #ι ℵ₀ := Cardinal.add_le_of_le hκ
            (Cardinal.mk_image_le.trans ((mk_le_complementTotal _ s hs).trans hPa))
            ((Cardinal.mk_lt_aleph0_iff.2 (hfin s hs)).le.trans hκ))
    (by
      intro I _ _ _ hI c hc hPc
      have hIμ : #I < μ := hI.trans_lt (by rw [Cardinal.mk_ord_toType]; exact hι)
      obtain ⟨b, hb, hcover⟩ := hlim μ hμ X Y sf hsf f hfa I hIμ.le c hc
      refine ⟨b, hb, complementTotal_le_of_forall _ hκ (fun s hs => ?_)⟩
      choose kk hkk using hb
      have hsub : b.extra s hs ⊆ ⋃ j, (kk j).onVertex s '' (c j).extra s hs := by
        intro y hy
        obtain ⟨j, k, hk, x, hx, rfl⟩ := hcover s hs y hy
        refine Set.mem_iUnion.2 ⟨j, x, hx, ?_⟩
        apply (b.h.onVertex s).injective
        have h1 := DFunLike.congr_fun ((hkk j).1 s) x
        have h2 := DFunLike.congr_fun (hk s) x
        simp only [Language.Embedding.comp_apply] at h1 h2
        rw [h1, h2]
      have hIκ : #I ≤ max #ι ℵ₀ := hI.trans (by rw [Cardinal.mk_ord_toType]; exact hικ)
      calc #(b.extra s hs) ≤ #(↥(⋃ j, (kk j).onVertex s '' (c j).extra s hs)) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ ≤ Cardinal.sum (fun j => #((kk j).onVertex s '' (c j).extra s hs)) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : I => max #ι ℵ₀) := Cardinal.sum_le_sum _ _ (fun j =>
            Cardinal.mk_image_le.trans ((mk_le_complementTotal _ s hs).trans (hPc j)))
        _ = #I * max #ι ℵ₀ := by simp [Cardinal.sum_const]
        _ ≤ max #ι ℵ₀ * max #ι ℵ₀ := mul_le_mul_left hIκ _
        _ = max #ι ℵ₀ := Cardinal.mul_eq_self hκ)
  refine ⟨b.U, b.sg, b.hsg, b.sh, b.hsh, b.g, b.h, b.extra, b.sub, fun i => ?_, hPb⟩
  have := hgood (e.symm i)
  rw [e.apply_symm_apply] at this
  exact this

end
end AEC
