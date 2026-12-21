/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.FiberPinnedGraphCores.Defs
public import Mathlib.Data.Set.Card

/-!
# Low-Degree Direct Indecomposability and Finite Graph Cores

This module formalizes the degree-based direct indecomposability criterion (Section 2, Lemma 3),
core extraction for finite simple graphs, and the admissibility of the triangle `K₃`:

* `exists_core`: every finite simple graph admits an endomorphism whose image induces a core.
* `indecomposable_of_core_deg_le_three` (Lemma 3): every finite, connected, non-2-colourable
  simple graph that is a core and contains a vertex of degree at most `3` is directly
  indecomposable.
* `K3_connected`, `K3_isCore`, `K3_not_two_colorable`, `K3_indecomposable`: the complete graph
  `K₃` (`⊤ : SimpleGraph (Fin 3)`) is a connected, directly indecomposable core.
-/

@[expose] public section

namespace OkrasaRzazewski1906

/-! ## Core Extraction for Finite Simple Graphs -/

/-- Every finite simple graph `G` admits an endomorphism `φ : G →g G` whose image induces a core
`G.induce (Set.range φ)` (obtained by minimizing `|(Set.range φ)|`). -/
theorem exists_core {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ φ : G →g G, IsCore (G.induce (Set.range φ)) := by
  classical
  have hex : ∃ n : ℕ, ∃ φ : G →g G, (Set.range φ).ncard = n :=
    ⟨(Set.range (SimpleGraph.Hom.id : G →g G)).ncard, SimpleGraph.Hom.id, rfl⟩
  obtain ⟨φ, hφ⟩ := Nat.find_spec hex
  refine ⟨φ, fun g => ?_⟩
  have hsurj : Function.Surjective g := by
    by_contra hns
    obtain ⟨b, hb⟩ := not_forall.mp hns
    let ψ : G →g G :=
      { toFun := fun v => (g ⟨φ v, v, rfl⟩).val
        map_rel' := fun {_ _} hac => g.map_rel (φ.map_rel hac) }
    have hsub : Set.range ψ ⊂ Set.range φ := by
      rw [Set.ssubset_def]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, rfl⟩
        exact (g ⟨φ v, v, rfl⟩).property
      · intro hsup
        obtain ⟨v, hv⟩ := hsup b.property
        exact hb ⟨⟨φ v, v, rfl⟩, Subtype.ext hv⟩
    have hlt : (Set.range ψ).ncard < (Set.range φ).ncard :=
      Set.ncard_lt_ncard hsub (Set.toFinite _)
    have hmin : Nat.find hex ≤ (Set.range ψ).ncard := Nat.find_min' hex ⟨ψ, rfl⟩
    omega
  exact Finite.surjective_iff_bijective.mp hsurj

/-! ## Low-Degree Direct Indecomposability (Lemma 3) -/

private lemma eq_of_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {z : V}
    (hiso : ∀ y : V, ¬ G.Adj z y) {v : V} (hr : G.Reachable z v) : v = z := by
  obtain ⟨w⟩ := hr
  cases w with
  | nil => rfl
  | cons hadj _ => exact (hiso _ hadj).elim

private lemma exists_adj_of_connected_not_two_colorable {V : Type}
    {G : SimpleGraph V} (hConn : G.Connected)
    (hNot2 : ¬ Nonempty (G →g (⊤ : SimpleGraph (Fin 2)))) (z : V) :
    ∃ y : V, G.Adj z y := by
  by_contra hno
  push Not at hno
  have hall : ∀ v : V, v = z := fun v => eq_of_reachable_of_isolated hno (hConn z v)
  refine hNot2 ⟨{ toFun := fun _ => (0 : Fin 2), map_rel' := ?_ }⟩
  intro u v huv
  rw [hall u, hall v] at huv
  exact (G.loopless.irrefl z huv).elim

private lemma transport_injective_of_isCore {V α β : Type}
    {G : SimpleGraph V} (hCore : IsCore G)
    {r : α → α → Prop} {s : β → β → Prop}
    (Φ : G.Adj ≃r relProd r s)
    (T : α × β → α × β)
    (hT : ∀ p q : α × β, relProd r s p q → relProd r s (T p) (T q)) :
    Function.Injective T := by
  let f : G →g G :=
    { toFun := fun w => Φ.symm (T (Φ w))
      map_rel' := fun {a b} hab => by
        have h1 : relProd r s (Φ a) (Φ b) := Φ.map_rel_iff.mpr hab
        have h2 : relProd r s (T (Φ a)) (T (Φ b)) := hT _ _ h1
        have h3 : relProd r s (Φ (Φ.symm (T (Φ a)))) (Φ (Φ.symm (T (Φ b)))) := by
          simpa [Φ.apply_symm_apply] using h2
        exact Φ.map_rel_iff.mp h3 }
  have hf : Function.Injective f := (hCore f).1
  intro p q hpq
  have hfg : f (Φ.symm p) = f (Φ.symm q) := by
    change Φ.symm (T (Φ (Φ.symm p))) = Φ.symm (T (Φ (Φ.symm q)))
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply, hpq]
  exact Φ.symm.injective (hf hfg)

private lemma walk_mem_pair_of_closed {V α β : Type}
    {G : SimpleGraph V} {r : α → α → Prop} {s : β → β → Prop}
    (Φ : G.Adj ≃r relProd r s) {a₀ a₁ : α}
    (h0 : ∀ a, r a₀ a → a = a₁) (h1 : ∀ a, r a₁ a → a = a₀) :
    ∀ {u v : V}, G.Walk u v →
      ((Φ u).1 = a₀ ∨ (Φ u).1 = a₁) → ((Φ v).1 = a₀ ∨ (Φ v).1 = a₁)
  | _, _, .nil, hu => hu
  | u, _, @SimpleGraph.Walk.cons _ _ _ x _ hadj p, hu => by
      have hrux : r (Φ u).1 (Φ x).1 := (Φ.map_rel_iff.mpr hadj).1
      have hx : (Φ x).1 = a₀ ∨ (Φ x).1 = a₁ := by
        rcases hu with h | h
        · rw [h] at hrux
          exact Or.inr (h0 _ hrux)
        · rw [h] at hrux
          exact Or.inl (h1 _ hrux)
      exact walk_mem_pair_of_closed Φ h0 h1 p hx

private lemma false_of_unique_fst_neighbor {V α β : Type}
    {G : SimpleGraph V} (hConn : G.Connected)
    (hNot2 : ¬ Nonempty (G →g (⊤ : SimpleGraph (Fin 2))))
    {r : α → α → Prop} {s : β → β → Prop}
    (hr : ∀ x y, r x y → r y x) (hr_irrefl : ∀ x, ¬ r x x)
    (Φ : G.Adj ≃r relProd r s)
    (hinj : ∀ T : α × β → α × β,
      (∀ p q : α × β, relProd r s p q → relProd r s (T p) (T q)) → Function.Injective T)
    (z : V) (a₁ : α) (ha01 : r (Φ z).1 a₁)
    (huniq : ∀ a, r (Φ z).1 a → a = a₁) : False := by
  classical
  set a₀ : α := (Φ z).1
  set b₀ : β := (Φ z).2
  have ha10 : a₁ ≠ a₀ := fun h => hr_irrefl a₀ (h ▸ ha01)
  by_cases hex : ∃ a₂ : α, r a₁ a₂ ∧ a₂ ≠ a₀
  · -- Fold `a₀` onto `a₂` in the first factor, contradicting injectivity of `T`.
    obtain ⟨a₂, ha12, ha20⟩ := hex
    let T : α × β → α × β := fun p => if p.1 = a₀ then (a₂, p.2) else p
    have hT : ∀ p q : α × β, relProd r s p q → relProd r s (T p) (T q) := by
      intro p q ⟨hpq1, hpq2⟩
      by_cases hp : p.1 = a₀
      · have hq1 : q.1 = a₁ := huniq q.1 (hp ▸ hpq1)
        have hq0 : q.1 ≠ a₀ := hq1 ▸ ha10
        simp only [T, hp, hq0, ↓reduceIte]
        exact ⟨hq1 ▸ hr a₁ a₂ ha12, hpq2⟩
      · by_cases hq : q.1 = a₀
        · have hp1 : p.1 = a₁ := huniq p.1 (hr _ _ (hq ▸ hpq1))
          simp only [T, hp, hq, ↓reduceIte]
          exact ⟨hp1 ▸ ha12, hpq2⟩
        · simp only [T, hp, hq, ↓reduceIte]
          exact ⟨hpq1, hpq2⟩
    have hTeq : T (a₀, b₀) = T (a₂, b₀) := by simp [T]
    exact ha20 (congrArg Prod.fst (hinj T hT hTeq)).symm
  · -- `{a₀, a₁}` is closed under `r`-adjacency, inducing a proper 2-colouring of `G`.
    have huniq1 : ∀ a₂ : α, r a₁ a₂ → a₂ = a₀ := by
      intro a₂ ha12
      by_contra hne
      exact hex ⟨a₂, ha12, hne⟩
    have hall : ∀ v : V, (Φ v).1 = a₀ ∨ (Φ v).1 = a₁ := fun v => by
      obtain ⟨w⟩ := hConn z v
      exact walk_mem_pair_of_closed Φ huniq huniq1 w (Or.inl rfl)
    refine hNot2 ⟨{ toFun := fun v => if (Φ v).1 = a₀ then (0 : Fin 2) else 1, map_rel' := ?_ }⟩
    intro u v huv
    have hruv : r (Φ u).1 (Φ v).1 := (Φ.map_rel_iff.mpr huv).1
    by_cases hu : (Φ u).1 = a₀
    · have hv1 : (Φ v).1 = a₁ := huniq _ (hu ▸ hruv)
      have hv0 : (Φ v).1 ≠ a₀ := hv1 ▸ ha10
      simp only [SimpleGraph.top_adj, hu, hv0, ↓reduceIte]
      decide
    · have hu1 : (Φ u).1 = a₁ := (hall u).resolve_left hu
      have hv0 : (Φ v).1 = a₀ := huniq1 _ (hu1 ▸ hruv)
      simp only [SimpleGraph.top_adj, hu, hv0, ↓reduceIte]
      decide

private def swapRelIso {α β : Type} (r : α → α → Prop) (s : β → β → Prop) :
    relProd r s ≃r relProd s r where
  toEquiv := Equiv.prodComm α β
  map_rel_iff' := by
    intro p q
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- **Lemma 3 (Low-degree indecomposability).** Every finite, connected, non-2-colourable simple
graph `G` that is a core and contains a vertex `z` of degree at most `3` is directly
indecomposable. -/
theorem indecomposable_of_core_deg_le_three {V : Type} [Finite V] (G : SimpleGraph V)
    (hConn : G.Connected) (hNot2 : ¬ Nonempty (G →g (⊤ : SimpleGraph (Fin 2))))
    (hCore : IsCore G) (z : V) (hDeg : (G.neighborSet z).ncard ≤ 3) :
    Indecomposable G := by
  classical
  intro α β _ _ r s hr hs ⟨Φ⟩
  have hinj := transport_injective_of_isCore hCore Φ
  by_cases hrloop : ∃ a : α, r a a
  · -- A loop in `r` collapses `α` to a single looped vertex `K₁*`.
    left
    obtain ⟨a, ha⟩ := hrloop
    have hT := hinj (fun p => (a, p.2)) (fun _ _ hpq => ⟨ha, hpq.2⟩)
    refine ⟨a, fun x => ?_, ha⟩
    have hEq : (a, (Φ z).2) = (a, (Φ z).2) := rfl
    exact congrArg Prod.fst (hT (a₁ := (x, (Φ z).2)) (a₂ := (a, (Φ z).2)) hEq)
  · by_cases hsloop : ∃ b : β, s b b
    · -- Symmetrically, a loop in `s` collapses `β` to `K₁*`.
      right
      obtain ⟨b, hb⟩ := hsloop
      have hT := hinj (fun p => (p.1, b)) (fun _ _ hpq => ⟨hpq.1, hb⟩)
      refine ⟨b, fun y => ?_, hb⟩
      have hEq : ((Φ z).1, b) = ((Φ z).1, b) := rfl
      exact congrArg Prod.snd (hT (a₁ := ((Φ z).1, y)) (a₂ := ((Φ z).1, b)) hEq)
    · -- Both factors are irreflexive; degree `≤ 3` forces one coordinate of `Φ z` to have a
      -- unique neighbor, which is impossible by `false_of_unique_fst_neighbor`.
      exfalso
      push Not at hrloop hsloop
      obtain ⟨y, hy⟩ := exists_adj_of_connected_not_two_colorable hConn hNot2 z
      have hzy : relProd r s (Φ z) (Φ y) := Φ.map_rel_iff.mpr hy
      by_cases hA : ∀ a' : α, r (Φ z).1 a' → a' = (Φ y).1
      · exact false_of_unique_fst_neighbor hConn hNot2 hr hrloop Φ hinj z (Φ y).1 hzy.1 hA
      · by_cases hB : ∀ b' : β, s (Φ z).2 b' → b' = (Φ y).2
        · let Φ' : G.Adj ≃r relProd s r := Φ.trans (swapRelIso r s)
          have hinj' := transport_injective_of_isCore hCore Φ'
          exact false_of_unique_fst_neighbor hConn hNot2 hs hsloop Φ' hinj' z (Φ y).2 hzy.2 hB
        · push Not at hA hB
          obtain ⟨a', ha', hane⟩ := hA
          obtain ⟨b', hb', hbne⟩ := hB
          let w₁ := Φ.symm ((Φ y).1, (Φ y).2)
          let w₂ := Φ.symm ((Φ y).1, b')
          let w₃ := Φ.symm (a', (Φ y).2)
          let w₄ := Φ.symm (a', b')
          have hmem : ∀ a b, r (Φ z).1 a → s (Φ z).2 b → Φ.symm (a, b) ∈ G.neighborSet z := by
            intro a b ha hb
            change G.Adj z (Φ.symm (a, b))
            refine Φ.map_rel_iff.mp ?_
            rw [Φ.apply_symm_apply]
            exact ⟨ha, hb⟩
          have hsub : ({w₁, w₂, w₃, w₄} : Set V) ⊆ G.neighborSet z := by
            intro x hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hmem _ _ hzy.1 hzy.2
            · exact hmem _ _ hzy.1 hb'
            · exact hmem _ _ ha' hzy.2
            · exact hmem _ _ ha' hb'
          have h12 : w₁ ≠ w₂ := fun h => hbne (congrArg Prod.snd (Φ.symm.injective h)).symm
          have h13 : w₁ ≠ w₃ := fun h => hane (congrArg Prod.fst (Φ.symm.injective h)).symm
          have h14 : w₁ ≠ w₄ := fun h => hane (congrArg Prod.fst (Φ.symm.injective h)).symm
          have h23 : w₂ ≠ w₃ := fun h => hane (congrArg Prod.fst (Φ.symm.injective h)).symm
          have h24 : w₂ ≠ w₄ := fun h => hane (congrArg Prod.fst (Φ.symm.injective h)).symm
          have h34 : w₃ ≠ w₄ := fun h => hbne (congrArg Prod.snd (Φ.symm.injective h)).symm
          have hcard4 : ({w₁, w₂, w₃, w₄} : Set V).ncard = 4 := by
            rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
              Set.ncard_insert_of_notMem (by simp [h23, h24]),
              Set.ncard_insert_of_notMem (by simp [h34]),
              Set.ncard_singleton]
          have hle : 4 ≤ (G.neighborSet z).ncard := by
            rw [← hcard4]
            exact Set.ncard_le_ncard hsub (Set.toFinite _)
          omega

/-! ## Properties of the Triangle `K₃` -/

/-- `K₃` is connected. -/
theorem K3_connected : (⊤ : SimpleGraph (Fin 3)).Connected :=
  SimpleGraph.connected_top

/-- `K₃` is a core: every endomorphism of a finite complete graph is injective, hence bijective. -/
theorem K3_isCore : IsCore (⊤ : SimpleGraph (Fin 3)) := by
  intro f
  apply Finite.injective_iff_bijective.mp
  intro a b hab
  by_contra hne
  exact (f.map_rel hne) hab

/-- `K₃` is not 2-colourable. -/
theorem K3_not_two_colorable :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) →g (⊤ : SimpleGraph (Fin 2))) := by
  rintro ⟨f⟩
  have h01 : f 0 ≠ f 1 := f.map_rel (by decide)
  have h12 : f 1 ≠ f 2 := f.map_rel (by decide)
  have h02 : f 0 ≠ f 2 := f.map_rel (by decide)
  have hfin2 : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False := by decide
  exact hfin2 (f 0) (f 1) (f 2) h01 h12 h02

/-- `K₃` is directly indecomposable (by Lemma 3, since every vertex has degree `2 ≤ 3`). -/
theorem K3_indecomposable : Indecomposable (⊤ : SimpleGraph (Fin 3)) := by
  refine indecomposable_of_core_deg_le_three (⊤ : SimpleGraph (Fin 3))
    K3_connected K3_not_two_colorable K3_isCore 0 ?_
  calc
    ((⊤ : SimpleGraph (Fin 3)).neighborSet 0).ncard
      ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = 3 := by simp

end OkrasaRzazewski1906

end
