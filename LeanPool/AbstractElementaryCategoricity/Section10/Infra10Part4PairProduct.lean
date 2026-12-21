/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
# Hole tip `infra_10_4_pair_product`

Definition 10.3 (aec.tex 4008): "A finite ordered list of distinct points in P(M) is independent
if its type over M₀, computed in such a section, is the product of the corresponding copies of
p₀", and (4012) "Products are permutation invariant, so independence is a property of the
underlying finite set." If `S ∪ {x}` is independent with `x ∉ S`, then in any section `N`
containing `M₀`, `S` and `x`, the list `S, x` is a product of copies of `p₀`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private noncomputable def pullBack {α β : Type u} (g : α → β) :
    (l : List β) → (∀ a ∈ l, ∃ c, g c = a) → List α
  | [], _ => []
  | a :: as, h =>
    Classical.choose (h a (List.mem_cons.mpr (Or.inl rfl))) ::
      pullBack g as (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem pullBack_map {α β : Type u} (g : α → β) (l : List β)
    (h : ∀ a ∈ l, ∃ c, g c = a) : (pullBack g l h).map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [pullBack, ih, Classical.choose_spec (h a (List.mem_cons.mpr (Or.inl rfl)))]

private theorem mem_of_map_inj {α β : Type u} {g : α → β} (hg : Function.Injective g)
    {l : List α} {a : α} : a ∈ l ↔ g a ∈ l.map g := by
  constructor
  · exact List.mem_map_of_mem
  · intro h
    obtain ⟨a', ha', he⟩ := List.mem_map.mp h
    exact hg he ▸ ha'

theorem infra_10_4_pair_product (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs})
    (N : Model K.τ) (g : Language.Embedding K.τ N.carrier M.carrier)
    (f0 : Language.Embedding K.τ D.M0.carrier N.carrier) (b : N.carrier)
    (hN : K.Mem N) (hg : K.Strong g) (hf0 : K.Strong f0) (hcardN : Model.card N = D.lam0)
    (hcomp : g.comp f0 = incl) (hb : g b = x) (hcov : ∀ a ∈ xs, ∃ c, g c = a) :
    ∃ ys : List N.carrier, ys.map g = xs ∧ D.productCopies N f0 (ys ++ [b]) := by
  classical
  obtain ⟨hxS, zs, hzs, hmemz⟩ := hindep
  have hzcov : ∀ a ∈ zs, ∃ c, g c = a := by
    intro a ha
    rcases (hmemz a).mpr ha with rfl | ha'
    · exact ⟨b, hb⟩
    · exact hcov a ha'
  let ws := pullBack (⇑g) zs hzcov
  have hws : ws.map g = zs := pullBack_map (⇑g) zs hzcov
  have hprodW : D.productCopies N f0 ws := hzs.product N f0 g ws hN hf0 hg hcardN hcomp hws
  let ys := pullBack (⇑g) xs hcov
  have hys : ys.map g = xs := pullBack_map (⇑g) xs hcov
  refine ⟨ys, hys, hD.perm N f0 ws (ys ++ [b]) ?_ hprodW⟩
  have hLmap : (ys ++ [b]).map g = xs ++ [x] := by simp [hys, hb]
  have hndW : ws.Nodup := List.Nodup.of_map g (hws ▸ hzs.nodup)
  have hndL : (ys ++ [b]).Nodup := by
    apply List.Nodup.of_map g
    rw [hLmap, List.nodup_append]
    refine ⟨hI.nodup, List.nodup_singleton x, ?_⟩
    intro a ha c hc hac
    rw [List.mem_singleton] at hc
    exact hxS (by rw [← hc, ← hac]; exact ha)
  refine (List.perm_ext_iff_of_nodup hndW hndL).mpr ?_
  intro a
  rw [mem_of_map_inj g.injective, hws, mem_of_map_inj (l := ys ++ [b]) g.injective, hLmap,
    ← hmemz]
  simp [or_comm]

end
end AEC
