/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified for Lean Pool's toolchain and module layout.
module

public import LeanPool.TreeBootstrapPercolation.Definitions
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Push

/-! # Stabilization, graph equivalences, and leaf attachments -/

@[expose] public section

namespace FMS2311C83

lemma bootstrapStep_le {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) : G ≤ bootstrapStep H G :=
  le_sup_left

lemma bootstrapIter_succ_le {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (i : ℕ) :
    bootstrapIter H G i ≤ bootstrapIter H G (i + 1) :=
  bootstrapStep_le H _

lemma bootstrapIter_eq_of_eq {W V : Type*} [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {i : ℕ}
    (hi : bootstrapIter H G i = bootstrapIter H G (i + 1)) :
    ∀ j : ℕ, i ≤ j → bootstrapIter H G j = bootstrapIter H G (j + 1)
  | 0, hij => by
      have h0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst h0
      exact hi
  | j + 1, hij => by
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact hi
      · have hj : bootstrapIter H G j = bootstrapIter H G (j + 1) :=
          bootstrapIter_eq_of_eq hi j (Nat.lt_succ_iff.mp hlt)
        exact congrArg (bootstrapStep H) hj

lemma exists_bootstrapIter_stabilises {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    ∃ i ≤ Fintype.card (Sym2 V), bootstrapIter H G i = bootstrapIter H G (i + 1) := by
  classical
  by_contra hnone
  push Not at hnone
  have hcard : ∀ m : ℕ, m ≤ Fintype.card (Sym2 V) + 1 →
      m ≤ (bootstrapIter H G m).edgeFinset.card := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hk_le : k ≤ Fintype.card (Sym2 V) := by omega
        have hk_ih : k ≤ (bootstrapIter H G k).edgeFinset.card := ih (by omega)
        have hlt : (bootstrapIter H G k).edgeFinset.card <
            (bootstrapIter H G (k + 1)).edgeFinset.card :=
          Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono
            (lt_of_le_of_ne (bootstrapIter_succ_le H G k) (hnone k hk_le)))
        omega
  have htop := hcard (Fintype.card (Sym2 V) + 1) le_rfl
  have hub : (bootstrapIter H G (Fintype.card (Sym2 V) + 1)).edgeFinset.card ≤
      Fintype.card (Sym2 V) :=
    Finset.card_le_univ _
  omega

lemma runningTime_mem {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    bootstrapIter H G (runningTime H G) = bootstrapIter H G (runningTime H G + 1) := by
  obtain ⟨i, _, hi⟩ := exists_bootstrapIter_stabilises H G
  exact Nat.sInf_mem (s := {m : ℕ | bootstrapIter H G m = bootstrapIter H G (m + 1)}) ⟨i, hi⟩

lemma runningTime_le_card_sym2 {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    runningTime H G ≤ Fintype.card (Sym2 V) := by
  obtain ⟨i, hi_le, hi⟩ := exists_bootstrapIter_stabilises H G
  exact le_trans (Nat.sInf_le hi) hi_le

lemma runningTime_le_iff {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (k : ℕ) :
    runningTime H G ≤ k ↔ bootstrapIter H G k = bootstrapIter H G (k + 1) :=
  ⟨fun hle => bootstrapIter_eq_of_eq (runningTime_mem H G) k hle, fun hk => Nat.sInf_le hk⟩

lemma runningTime_eq_of_ne_of_eq {W V : Type*} [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hne : bootstrapIter H G (k - 1) ≠ bootstrapIter H G k)
    (heq : bootstrapIter H G k = bootstrapIter H G (k + 1)) :
    runningTime H G = k := by
  apply le_antisymm ((runningTime_le_iff H G k).mpr heq)
  by_contra hlt
  have hle : runningTime H G ≤ k - 1 := by omega
  have hprev := (runningTime_le_iff H G (k - 1)).mp hle
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at hprev
  exact hne hprev

lemma maxRuntime_le_iff {W : Type*} (H : SimpleGraph W) (n k : ℕ) :
    maxRuntime H n ≤ k ↔ ∀ G : SimpleGraph (Fin n), runningTime H G ≤ k := by
  let R : Set ℕ := Set.range (fun G : SimpleGraph (Fin n) => runningTime H G)
  have hR_ne : R.Nonempty := ⟨runningTime H (⊥ : SimpleGraph (Fin n)), ⊥, rfl⟩
  have hR_bdd : BddAbove R := ⟨Fintype.card (Sym2 (Fin n)), by
    rintro _ ⟨G, rfl⟩
    exact runningTime_le_card_sym2 H G⟩
  constructor
  · intro hle G
    exact le_trans (le_csSup hR_bdd ⟨G, rfl⟩) hle
  · intro hall
    refine csSup_le hR_ne ?_
    rintro _ ⟨G, rfl⟩
    exact hall G

lemma le_maxRuntime {W : Type*} (H : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runningTime H G ≤ maxRuntime H n :=
  (maxRuntime_le_iff H n (maxRuntime H n)).mp le_rfl G

private def liftSubgraph {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G')
    (S : G.Subgraph) : G'.Subgraph where
  verts := S.verts
  Adj := S.Adj
  adj_sub h := hle (S.adj_sub h)
  edge_vert h := S.edge_vert h
  symm := S.symm

private lemma liftSubgraph_injective {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G') :
    Function.Injective (liftSubgraph hle) := by
  intro S₁ S₂ h
  have hv : S₁.verts = S₂.verts := congrArg (fun z : G'.Subgraph => z.verts) h
  have ha : S₁.Adj = S₂.Adj := congrArg (fun z : G'.Subgraph => z.Adj) h
  exact SimpleGraph.Subgraph.ext hv ha

private lemma copyCount_eq_card_subtype {W V : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H =
      @Fintype.card {S : G.Subgraph // Nonempty (H ≃g S.coe)} (by classical infer_instance) := by
  classical
  rw [SimpleGraph.copyCount]
  exact (Fintype.card_subtype (fun S : G.Subgraph => Nonempty (H ≃g S.coe))).symm

private lemma card_lt_iff_not_surjective {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β) :
    Fintype.card α < Fintype.card β ↔ ∃ b : β, ∀ a : α, e a ≠ b := by
  classical
  constructor
  · intro hlt
    by_contra hsurj
    push Not at hsurj
    have heq : Fintype.card α = Fintype.card β :=
      Fintype.card_congr (Equiv.ofBijective e ⟨e.injective, hsurj⟩)
    omega
  · rintro ⟨b, hb⟩
    have hcard_img : ((Finset.univ : Finset α).image e).card = Fintype.card α := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ]
    rw [← hcard_img, ← Finset.card_univ]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have hmem : b ∈ (Finset.univ : Finset α).image e := by
      rw [heq]
      exact Finset.mem_univ b
    rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
    exact hb a ha

private lemma copyCount_lt_of_le_iff {W V : Type*} [Fintype V]
    (H : SimpleGraph W) {G G' : SimpleGraph V} (hle : G ≤ G') :
    G.copyCount H < G'.copyCount H ↔
      ∃ S' : G'.Subgraph, Nonempty (H ≃g S'.coe) ∧ ∃ x y : V, S'.Adj x y ∧ ¬ G.Adj x y := by
  classical
  let emb : {S : G.Subgraph // Nonempty (H ≃g S.coe)} ↪
      {S' : G'.Subgraph // Nonempty (H ≃g S'.coe)} :=
    ⟨fun x => ⟨liftSubgraph hle x.1, x.2⟩, fun x₁ x₂ h => by
      apply Subtype.ext
      exact liftSubgraph_injective hle (congrArg Subtype.val h)⟩
  rw [copyCount_eq_card_subtype G H, copyCount_eq_card_subtype G' H,
    card_lt_iff_not_surjective emb]
  constructor
  · rintro ⟨⟨S', hS'⟩, hnot⟩
    refine ⟨S', hS', ?_⟩
    by_contra hall
    push Not at hall
    let S₀ : G.Subgraph :=
      { verts := S'.verts
        Adj := S'.Adj
        adj_sub := fun h => hall _ _ h
        edge_vert := S'.edge_vert
        symm := S'.symm }
    refine hnot ⟨S₀, hS'⟩ ?_
    apply Subtype.ext
    exact SimpleGraph.Subgraph.ext rfl rfl
  · rintro ⟨S', hS', x, y, hSxy, hnGxy⟩
    refine ⟨⟨S', hS'⟩, ?_⟩
    intro ⟨S₀, _⟩ heq
    have hAdj_eq : S₀.Adj = S'.Adj := congrArg (fun z => z.1.Adj) heq
    have hS₀xy : S₀.Adj x y := by rwa [hAdj_eq]
    exact hnGxy (S₀.adj_sub hS₀xy)

lemma bootstrapStep_adj_iff_completes {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (u v : V) :
    (bootstrapStep H G).Adj u v ↔
      G.Adj u v ∨
        (u ≠ v ∧ ¬ G.Adj u v ∧
          ∃ f : W → V, Function.Injective f ∧
            (∃ a b : W, H.Adj a b ∧ f a = u ∧ f b = v) ∧
            ∀ x y : W, H.Adj x y →
              (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj (f x) (f y)) := by
  by_cases hGuv : G.Adj u v
  · exact ⟨fun _ => Or.inl hGuv, fun _ => Or.inl hGuv⟩
  have hstep_unfold : (bootstrapStep H G).Adj u v ↔
      u ≠ v ∧ G.copyCount H < (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).copyCount H := by
    simp only [bootstrapStep, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, hGuv, false_or]
    rw [Sym2.eq_swap (a := v) (b := u), or_self]
  rw [hstep_unfold,
    copyCount_lt_of_le_iff H (le_sup_left : G ≤ G ⊔ SimpleGraph.fromEdgeSet {s(u, v)})]
  simp only [hGuv, false_or, not_false_eq_true, true_and]
  let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  constructor
  · rintro ⟨hu_ne_v, S', ⟨φ⟩, x, y, hSxy, hnGxy⟩
    have hG'xy : G'.Adj x y := S'.adj_sub hSxy
    rcases hG'xy with hGxy | hnew
    · exact (hnGxy hGxy).elim
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
    rcases hnew with ⟨hsym, _⟩
    have hSuv : S'.Adj u v := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hSxy
      · exact S'.adj_symm hSxy
    have hu_mem : u ∈ S'.verts := S'.edge_vert hSuv
    have hv_mem : v ∈ S'.verts := S'.edge_vert (S'.adj_symm hSuv)
    refine ⟨hu_ne_v, fun w => (φ w).1, Subtype.val_injective.comp φ.injective, ?_, ?_⟩
    · refine ⟨φ.symm ⟨u, hu_mem⟩, φ.symm ⟨v, hv_mem⟩, ?_, ?_, ?_⟩
      · exact (φ.symm.map_rel_iff).mpr hSuv
      · simp
      · simp
    · intro x' y' hHx'y'
      have hS_im : S'.coe.Adj (φ x') (φ y') := (φ.map_rel_iff).mpr hHx'y'
      exact S'.adj_sub hS_im
  · rintro ⟨hu_ne_v, f, hf, ⟨a, b, hab, hfa, hfb⟩, hm⟩
    let S' : G'.Subgraph :=
      { verts := Set.range f
        Adj := fun x y => ∃ x' y' : W, H.Adj x' y' ∧ f x' = x ∧ f y' = y
        adj_sub {x y} := by
          rintro ⟨x', y', hxy, rfl, rfl⟩
          exact hm x' y' hxy
        edge_vert {x y} := by
          rintro ⟨x', _, _, rfl, _⟩
          exact ⟨x', rfl⟩
        symm := ⟨by
          rintro x y ⟨x', y', hxy, rfl, rfl⟩
          exact ⟨y', x', hxy.symm, rfl, rfl⟩⟩ }
    let eV : W ≃ S'.verts := Equiv.ofInjective f hf
    let φ : H ≃g S'.coe :=
      { toEquiv := eV
        map_rel_iff' := by
          intro x y
          change (∃ x' y' : W, H.Adj x' y' ∧ f x' = f x ∧ f y' = f y) ↔ H.Adj x y
          constructor
          · rintro ⟨x', y', hxy, hx, hy⟩
            rcases hf hx with rfl
            rcases hf hy with rfl
            exact hxy
          · intro hxy
            exact ⟨x, y, hxy, rfl, rfl⟩ }
    exact ⟨hu_ne_v, S', ⟨φ⟩, u, v, ⟨a, b, hab, hfa, hfb⟩, hGuv⟩

/-! ### Transport of `IsTree`, `bootstrapStep`, `bootstrapIter`, and `runningTime` across `Equiv` -/

lemma isTree_comap_symm {W₁ W₂ : Type*} (eW : W₁ ≃ W₂) (H : SimpleGraph W₁) (hH : H.IsTree) :
    (H.comap eW.symm).IsTree := by
  let iso : H ≃g H.comap eW.symm :=
    { toEquiv := eW
      map_rel_iff' := by
        intro a b
        change H.Adj (eW.symm (eW a)) (eW.symm (eW b)) ↔ H.Adj a b
        simp }
  exact iso.isTree_iff.mp hH

lemma bootstrapStep_comap_symm {W₁ W₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (eW : W₁ ≃ W₂) (eV : V₁ ≃ V₂) (H : SimpleGraph W₁) (G : SimpleGraph V₁) :
    bootstrapStep (H.comap eW.symm) (G.comap eV.symm) = (bootstrapStep H G).comap eV.symm := by
  ext u₂ v₂
  change (bootstrapStep (H.comap eW.symm) (G.comap eV.symm)).Adj u₂ v₂ ↔
    (bootstrapStep H G).Adj (eV.symm u₂) (eV.symm v₂)
  rw [bootstrapStep_adj_iff_completes, bootstrapStep_adj_iff_completes]
  have hG_iff : (G.comap eV.symm).Adj u₂ v₂ ↔ G.Adj (eV.symm u₂) (eV.symm v₂) := Iff.rfl
  by_cases hG : G.Adj (eV.symm u₂) (eV.symm v₂)
  · simp [hG]
  simp only [hG_iff, hG, false_or, not_false_eq_true, true_and]
  have hne_iff : u₂ ≠ v₂ ↔ eV.symm u₂ ≠ eV.symm v₂ :=
    ⟨fun h heq => h (eV.symm.injective heq), fun h heq => h (congrArg eV.symm heq)⟩
  have hadd_iff : ∀ p₁ q₁ : V₁,
      (G.comap eV.symm ⊔ SimpleGraph.fromEdgeSet {s(u₂, v₂)}).Adj (eV p₁) (eV q₁) ↔
        (G ⊔ SimpleGraph.fromEdgeSet {s(eV.symm u₂, eV.symm v₂)}).Adj p₁ q₁ := by
    intro p₁ q₁
    simp only [SimpleGraph.sup_adj, SimpleGraph.comap_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, eV.symm_apply_apply]
    constructor
    · rintro (h | ⟨(⟨hp, hq⟩ | ⟨hp, hq⟩), hne⟩)
      · exact Or.inl h
      · refine Or.inr ⟨Or.inl ⟨?_, ?_⟩, fun h => hne (congrArg eV h)⟩
        · simpa using congrArg eV.symm hp
        · simpa using congrArg eV.symm hq
      · refine Or.inr ⟨Or.inr ⟨?_, ?_⟩, fun h => hne (congrArg eV h)⟩
        · simpa using congrArg eV.symm hp
        · simpa using congrArg eV.symm hq
    · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hne⟩)
      · exact Or.inl h
      · refine Or.inr ⟨Or.inl ⟨eV.apply_symm_apply u₂, eV.apply_symm_apply v₂⟩, ?_⟩
        intro heq
        exact hne (eV.injective heq)
      · refine Or.inr ⟨Or.inr ⟨eV.apply_symm_apply v₂, eV.apply_symm_apply u₂⟩, ?_⟩
        intro heq
        exact hne (eV.injective heq)
  constructor
  · rintro ⟨hne, f₂, hf₂, ⟨a₂, b₂, hab₂, hfa₂, hfb₂⟩, hm₂⟩
    refine ⟨hne_iff.mp hne, fun w₁ => eV.symm (f₂ (eW w₁)),
      eV.symm.injective.comp (hf₂.comp eW.injective), ?_, ?_⟩
    · refine ⟨eW.symm a₂, eW.symm b₂, hab₂, ?_, ?_⟩
      · simp [hfa₂]
      · simp [hfb₂]
    · intro x₁ y₁ hxy₁
      apply (hadd_iff _ _).mp
      simpa using hm₂ (eW x₁) (eW y₁) (by simpa using hxy₁)
  · rintro ⟨hne, f₁, hf₁, ⟨a₁, b₁, hab₁, hfa₁, hfb₁⟩, hm₁⟩
    refine ⟨hne_iff.mpr hne, fun w₂ => eV (f₁ (eW.symm w₂)),
      eV.injective.comp (hf₁.comp eW.symm.injective), ?_, ?_⟩
    · refine ⟨eW a₁, eW b₁, by simpa using hab₁, ?_, ?_⟩
      · simp [hfa₁]
      · simp [hfb₁]
    · intro x₂ y₂ hxy₂
      exact (hadd_iff _ _).mpr (hm₁ (eW.symm x₂) (eW.symm y₂) hxy₂)

lemma bootstrapIter_comap_symm {W₁ W₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (eW : W₁ ≃ W₂) (eV : V₁ ≃ V₂) (H : SimpleGraph W₁) (G : SimpleGraph V₁) :
    ∀ i : ℕ, bootstrapIter (H.comap eW.symm) (G.comap eV.symm) i =
      (bootstrapIter H G i).comap eV.symm
  | 0 => rfl
  | i + 1 => by
      change bootstrapStep (H.comap eW.symm)
          (bootstrapIter (H.comap eW.symm) (G.comap eV.symm) i) =
        (bootstrapStep H (bootstrapIter H G i)).comap eV.symm
      rw [bootstrapIter_comap_symm eW eV H G i, bootstrapStep_comap_symm]

lemma comap_symm_inj {V₁ V₂ : Type*} (eV : V₁ ≃ V₂) {G₁ G₂ : SimpleGraph V₁} :
    G₁.comap eV.symm = G₂.comap eV.symm ↔ G₁ = G₂ := by
  constructor
  · intro h
    ext x y
    have h' : (G₁.comap eV.symm).Adj (eV x) (eV y) ↔ (G₂.comap eV.symm).Adj (eV x) (eV y) := by
      rw [h]
    simpa using h'
  · intro h
    rw [h]

lemma runningTime_comap_symm {W₁ W₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (eW : W₁ ≃ W₂) (eV : V₁ ≃ V₂) (H : SimpleGraph W₁) (G : SimpleGraph V₁) :
    runningTime (H.comap eW.symm) (G.comap eV.symm) = runningTime H G := by
  unfold runningTime
  congr 1
  ext i
  simp only [bootstrapIter_comap_symm, comap_symm_inj]

/-! ### Rooted-parent tree criterion & pendant-leaf attachment -/

lemma isTree_of_parent {V : Type*} (T : SimpleGraph V) (r₀ : V) (rk : V → ℕ) (par : V → V)
    (hpar_r₀ : par r₀ = r₀)
    (hpar_rk : ∀ x : V, x ≠ r₀ → rk (par x) < rk x)
    (hadj : ∀ x y : V, T.Adj x y ↔ (x ≠ r₀ ∧ par x = y) ∨ (y ≠ r₀ ∧ par y = x)) :
    T.IsTree := by
  have hpar_le : ∀ x : V, rk (par x) ≤ rk x := by
    intro x
    by_cases hx : x = r₀
    · rw [hx, hpar_r₀]
    · exact Nat.le_of_lt (hpar_rk x hx)
  have hiter_le : ∀ (n : ℕ) (x : V), rk (par^[n] x) ≤ rk x := by
    intro n
    induction n with
    | zero => intro x; exact le_rfl
    | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply]
        exact le_trans (ih (par x)) (hpar_le x)
  have hreach_r₀ : ∀ (k : ℕ) (x : V), rk x ≤ k → T.Reachable x r₀ := by
    intro k
    induction k with
    | zero =>
        intro x hx0
        by_cases hx : x = r₀
        · subst hx; exact SimpleGraph.Reachable.refl _
        · have := hpar_rk x hx
          omega
    | succ m ih =>
        intro x hxm
        by_cases hx : x = r₀
        · subst hx; exact SimpleGraph.Reachable.refl _
        · have hlt := hpar_rk x hx
          have hadjx : T.Adj x (par x) := (hadj x (par x)).mpr (Or.inl ⟨hx, rfl⟩)
          exact hadjx.reachable.trans (ih (par x) (by omega))
  have hconn : T.Connected :=
    { preconnected := fun x y =>
        (hreach_r₀ (rk x) x le_rfl).trans (hreach_r₀ (rk y) y le_rfl).symm
      nonempty := ⟨r₀⟩ }
  have hbridge_dir : ∀ u v : V, u ≠ r₀ → par u = v → T.IsBridge s(u, v) := by
    intro u v hu hparu
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨w⟩
    let S : Set V := {z : V | ∃ n : ℕ, par^[n] z = u}
    have huS : u ∈ S := ⟨0, rfl⟩
    have hvS : v ∉ S := by
      rintro ⟨n, hn⟩
      have hle := hiter_le n v
      rw [hn, ← hparu] at hle
      exact Nat.lt_irrefl _ (lt_of_le_of_lt hle (hpar_rk u hu))
    obtain ⟨d, _, hd1, hd2⟩ := w.exists_boundary_dart S huS hvS
    have hd_del := d.adj
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hd_del
    rcases hd_del with ⟨hd_adj, hd_ne⟩
    rcases (hadj d.fst d.snd).mp hd_adj with ⟨_, hfst_par⟩ | ⟨_, hsnd_par⟩
    · rcases hd1 with ⟨n, hn⟩
      cases n with
      | zero =>
          have hfst : d.fst = u := hn
          have hsnd : d.snd = v := by rw [← hfst_par, hfst, hparu]
          exact hd_ne (by rw [hfst, hsnd])
      | succ m =>
          apply hd2
          refine ⟨m, ?_⟩
          rw [← hfst_par, ← Function.iterate_succ_apply par m d.fst]
          exact hn
    · rcases hd1 with ⟨n, hn⟩
      apply hd2
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, hsnd_par]
      exact hn
  refine ⟨hconn, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro x y hxy
  rcases (hadj x y).mp hxy with ⟨hx, hparx⟩ | ⟨hy, hpary⟩
  · exact hbridge_dir x y hx hparx
  · rw [Sym2.eq_swap]
    exact hbridge_dir y x hy hpary

/-- Vertex type obtained by attaching `L v` new pendant leaf vertices to each `v : V`. -/
abbrev AttachVert (V : Type*) (L : V → ℕ) : Type _ :=
  V ⊕ (Σ v : V, Fin (L v))

/-- Graph obtained from `G : SimpleGraph V` by attaching `L v` pendant leaves to each `v : V`. -/
def attachLeaves {V : Type*} (L : V → ℕ) (G : SimpleGraph V) :
    SimpleGraph (AttachVert V L) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl v, .inr p => v = p.1
    | .inr p, .inl v => v = p.1
    | .inr _, .inr _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact G.loopless.irrefl _ h
    · exact h⟩

lemma isTree_attachLeaves {V : Type*} (L : V → ℕ) {G : SimpleGraph V} (hG : G.IsTree) :
    (attachLeaves L G).IsTree := by
  let G' := attachLeaves L G
  let π : AttachVert V L → V
    | .inl v => v
    | .inr p => p.1
  have hreach_inl : ∀ x : AttachVert V L, G'.Reachable x (.inl (π x)) := by
    intro x
    cases x with
    | inl v => exact SimpleGraph.Reachable.refl _
    | inr p =>
        have hadj : G'.Adj (.inr p) (.inl p.1) := rfl
        exact hadj.reachable
  let hom_inl : G →g G' := ⟨Sum.inl, fun h => h⟩
  have hconn : G'.Connected :=
    { preconnected := fun x y =>
        (hreach_inl x).trans
          (((hG.connected (π x) (π y)).map hom_inl).trans (hreach_inl y).symm)
      nonempty := ⟨.inl hG.connected.nonempty.some⟩ }
  have hbridge_leaf : ∀ p : Σ v : V, Fin (L v), G'.IsBridge s(.inr p, .inl p.1) := by
    intro p
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨w⟩
    let S : Set (AttachVert V L) := {.inr p}
    obtain ⟨d, _, hd1, hd2⟩ := w.exists_boundary_dart S rfl (by simp [S])
    have hd_fst : d.fst = .inr p := hd1
    have hd_del := d.adj
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hd_del
    rcases hd_del with ⟨hd_adj, hd_ne⟩
    rw [hd_fst] at hd_adj hd_ne
    cases hsnd : d.snd with
    | inl v =>
        rw [hsnd] at hd_adj hd_ne
        change v = p.1 at hd_adj
        subst hd_adj
        exact hd_ne rfl
    | inr q =>
        rw [hsnd] at hd_adj
        exact False.elim hd_adj
  have hwalk_proj : ∀ {u v : V} {x y : AttachVert V L},
      (G'.deleteEdges {s(.inl u, .inl v)}).Walk x y →
        (G.deleteEdges {s(u, v)}).Reachable (π x) (π y) := by
    intro u v x y w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
        rcases hab with ⟨hab_adj, hab_ne⟩
        have hstep : (G.deleteEdges {s(u, v)}).Reachable (π a) (π b) := by
          cases a with
          | inl va =>
              cases b with
              | inl vb =>
                  refine SimpleGraph.Adj.reachable ?_
                  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
                  refine ⟨hab_adj, ?_⟩
                  intro heq
                  apply hab_ne
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact Sym2.eq_swap
              | inr pb =>
                  change va = pb.1 at hab_adj
                  subst hab_adj
                  exact SimpleGraph.Reachable.refl _
          | inr pa =>
              cases b with
              | inl vb =>
                  change vb = pa.1 at hab_adj
                  subst hab_adj
                  exact SimpleGraph.Reachable.refl _
              | inr pb =>
                  exact False.elim hab_adj
        exact hstep.trans ih
  refine ⟨hconn, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro x y hxy
  cases x with
  | inl va =>
      cases y with
      | inl vb =>
          change G.Adj va vb at hxy
          have hbrG : G.IsBridge s(va, vb) :=
            SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hxy
          rw [SimpleGraph.isBridge_iff] at hbrG ⊢
          rintro ⟨w⟩
          exact hbrG (hwalk_proj w)
      | inr pb =>
          change va = pb.1 at hxy
          subst hxy
          rw [Sym2.eq_swap]
          exact hbridge_leaf pb
  | inr pa =>
      cases y with
      | inl vb =>
          change vb = pa.1 at hxy
          subst hxy
          exact hbridge_leaf pa
      | inr pb =>
          exact False.elim hxy

end FMS2311C83
