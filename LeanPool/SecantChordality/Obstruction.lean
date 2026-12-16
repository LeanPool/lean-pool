/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.SecantChordality.Definitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.EquivFin

/-! # Minimal clique-cover obstructions -/

@[expose] public section

namespace ChoeJung2502

/-! ### 1. Basic Clique, Independent Set, and Clique-Cover Lemmas -/

private theorem mem_biUnion_univ {α β : Type} [Fintype α] [DecidableEq β]
    {f : α → Finset β} {x : β} (h : x ∈ Finset.biUnion Finset.univ f) :
    ∃ i : α, x ∈ f i := by
  rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

private theorem isClique_empty {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsClique G ∅ :=
  fun u _ hu _ ↦ False.elim (Finset.notMem_empty u hu)

private theorem isClique_singleton {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    IsClique G {v} := by
  intro a b ha hb hab
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
  exact False.elim (hab rfl)

private theorem isClique_pair {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hadj : G.Adj u v) : IsClique G {u, v} := by
  intro a b ha hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hab rfl)
  · exact hadj
  · exact G.adj_symm hadj
  · exact False.elim (hab rfl)

private theorem isClique_mono {n : ℕ} {G : SimpleGraph (Fin n)} {C' C : Finset (Fin n)}
    (hsub : C' ⊆ C) (hC : IsClique G C) : IsClique G C' :=
  fun _ _ hu hv huv ↦ hC (hsub hu) (hsub hv) huv

private theorem isIndepSet_mono {n : ℕ} {G : SimpleGraph (Fin n)} {I' I : Finset (Fin n)}
    (hsub : I' ⊆ I) (hI : IsIndepSet G I) : IsIndepSet G I' :=
  fun _ _ hu hv ↦ hI (hsub hu) (hsub hv)

private theorem cliqueCoverable_mono {n k : ℕ} {G : SimpleGraph (Fin n)}
    {W' W : Finset (Fin n)} (hsub : W' ⊆ W) (hcov : IsCliqueCoverable G k W) :
    IsCliqueCoverable G k W' := by
  rcases hcov with ⟨f, hf, hW⟩
  refine ⟨fun i ↦ W' ∩ f i, fun i ↦ isClique_mono Finset.inter_subset_right (hf i), ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · intro hx
    rcases mem_biUnion_univ (hW ▸ hsub hx) with ⟨i, hi⟩
    exact ⟨i, hx, hi⟩
  · rintro ⟨_, hx, _⟩
    exact hx

private theorem cliqueCoverable_mono_num {n k₁ k₂ : ℕ} {G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)} (hle : k₁ ≤ k₂) (hcov : IsCliqueCoverable G k₁ W) :
    IsCliqueCoverable G k₂ W := by
  rcases hcov with ⟨f, hf, hW⟩
  let g : Fin k₂ → Finset (Fin n) := fun i ↦
    if h : i.val < k₁ then f ⟨i.val, h⟩ else ∅
  refine ⟨g, ?_, ?_⟩
  · intro i
    dsimp only [g]
    split_ifs with h
    · exact hf ⟨i.val, h⟩
    · exact isClique_empty G
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rcases mem_biUnion_univ (hW ▸ hx) with ⟨i, hi⟩
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩, ?_⟩
      dsimp only [g]
      simp [i.isLt, hi]
    · rintro ⟨i, hi⟩
      dsimp only [g] at hi
      by_cases h : i.val < k₁
      · simp only [h, ↓reduceDIte] at hi
        rw [hW]
        exact Finset.mem_biUnion.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, hi⟩
      · simp only [h, ↓reduceDIte] at hi
        exact False.elim (Finset.notMem_empty x hi)

private theorem cliqueCoverable_insert_clique {n k : ℕ} {G : SimpleGraph (Fin n)}
    {W C : Finset (Fin n)} (hcov : IsCliqueCoverable G k W) (hC : IsClique G C) :
    IsCliqueCoverable G (k + 1) (W ∪ C) := by
  rcases hcov with ⟨f, hf, hW⟩
  let g : Fin (k + 1) → Finset (Fin n) := fun i ↦
    if h : i.val < k then f ⟨i.val, h⟩ else C
  refine ⟨g, ?_, ?_⟩
  · intro i
    dsimp only [g]
    split_ifs with h
    · exact hf ⟨i.val, h⟩
    · exact hC
  · ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (hxW | hxC)
      · rcases mem_biUnion_univ (hW ▸ hxW) with ⟨i, hi⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
        dsimp only [g]
        simp [i.isLt, hi]
      · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
        dsimp only [g]
        simp [hxC]
    · rintro ⟨i, hi⟩
      dsimp only [g] at hi
      by_cases h : i.val < k
      · simp only [h, ↓reduceDIte] at hi
        left
        rw [hW]
        exact Finset.mem_biUnion.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, hi⟩
      · simp only [h, ↓reduceDIte] at hi
        exact Or.inr hi

private theorem cliqueCoverable_union_add {n k₁ k₂ : ℕ} {G : SimpleGraph (Fin n)}
    {W₁ W₂ : Finset (Fin n)}
    (h₁ : IsCliqueCoverable G k₁ W₁) (h₂ : IsCliqueCoverable G k₂ W₂) :
    IsCliqueCoverable G (k₁ + k₂) (W₁ ∪ W₂) := by
  rcases h₁ with ⟨f₁, hf₁, hW₁⟩
  rcases h₂ with ⟨f₂, hf₂, hW₂⟩
  let g : Fin (k₁ + k₂) → Finset (Fin n) := fun i ↦
    if h : i.val < k₁ then f₁ ⟨i.val, h⟩ else f₂ ⟨i.val - k₁, by omega⟩
  refine ⟨g, ?_, ?_⟩
  · intro i
    dsimp only [g]
    split_ifs with h
    · exact hf₁ ⟨i.val, h⟩
    · exact hf₂ ⟨i.val - k₁, by omega⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (hx₁ | hx₂)
      · rcases mem_biUnion_univ (hW₁ ▸ hx₁) with ⟨i, hi⟩
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        dsimp only [g]
        simp [i.isLt, hi]
      · rcases mem_biUnion_univ (hW₂ ▸ hx₂) with ⟨j, hj⟩
        refine ⟨⟨k₁ + j.val, by omega⟩, ?_⟩
        dsimp only [g]
        have hnot : ¬ k₁ + j.val < k₁ := by omega
        have hsub : k₁ + j.val - k₁ = j.val := by omega
        simp only [hnot, ↓reduceDIte]
        convert hj using 2
        exact Fin.ext hsub
    · rintro ⟨i, hi⟩
      dsimp only [g] at hi
      by_cases h : i.val < k₁
      · simp only [h, ↓reduceDIte] at hi
        left
        rw [hW₁]
        exact Finset.mem_biUnion.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, hi⟩
      · simp only [h, ↓reduceDIte] at hi
        right
        rw [hW₂]
        exact Finset.mem_biUnion.mpr ⟨⟨i.val - k₁, by omega⟩, Finset.mem_univ _, hi⟩

private theorem cliqueCoverable_of_card_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ {q : ℕ} (W : Finset (Fin n)), W.card ≤ q → IsCliqueCoverable G q W
  | 0, W, hle => by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    ext y
    simp [hW0]
  | q + 1, W, hle => by
    by_cases hne : W.Nonempty
    · rcases hne with ⟨x, hx⟩
      let W' : Finset (Fin n) := W.erase x
      have hle' : W'.card ≤ q := by
        have hc := Finset.card_erase_of_mem hx
        dsimp only [W']
        omega
      have hcov' := cliqueCoverable_of_card_le G W' hle'
      have hunion : W' ∪ {x} = W := by
        ext y
        simp only [W', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hy⟩ | rfl)
          · exact hy
          · exact hx
        · intro hy
          by_cases hyx : y = x
          · exact Or.inr hyx
          · exact Or.inl ⟨hyx, hy⟩
      rw [← hunion]
      exact cliqueCoverable_insert_clique hcov' (isClique_singleton G x)
    · have hW0 : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨fun _ ↦ ∅, fun _ ↦ isClique_empty G, ?_⟩
      ext y
      simp [hW0]

private theorem cliqueCoverable_of_card_eq_succ_not_indep {n q : ℕ} (hq : 1 ≤ q)
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (hcard : W.card = q + 1) (hni : ¬ IsIndepSet G W) :
    IsCliqueCoverable G q W := by
  by_contra hncov
  apply hni
  intro u v hu hv hadj
  apply hncov
  have huv : u ≠ v := G.ne_of_adj hadj
  let W' : Finset (Fin n) := (W.erase u).erase v
  have hv_er : v ∈ W.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hcard' : W'.card ≤ q - 1 := by
    have c1 := Finset.card_erase_of_mem hu
    have c2 := Finset.card_erase_of_mem hv_er
    dsimp only [W']
    omega
  have hcov' : IsCliqueCoverable G (q - 1) W' := cliqueCoverable_of_card_le G W' hcard'
  have hcov'' : IsCliqueCoverable G (q - 1 + 1) (W' ∪ {u, v}) :=
    cliqueCoverable_insert_clique hcov' (isClique_pair G hadj)
  have hq_eq : q - 1 + 1 = q := by omega
  have hW_eq : W' ∪ {u, v} = W := by
    ext y
    simp only [W', Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨_, _, hy⟩ | rfl | rfl) <;> assumption
    · intro hy
      by_cases hyu : y = u
      · exact Or.inr (Or.inl hyu)
      · by_cases hyv : y = v
        · exact Or.inr (Or.inr hyv)
        · exact Or.inl ⟨hyv, hyu, hy⟩
  rw [hq_eq, hW_eq] at hcov''
  exact hcov''

private theorem card_le_of_indep_cliqueCoverable {n q : ℕ}
    (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hi : IsIndepSet G I) (hcov : IsCliqueCoverable G q I) :
    I.card ≤ q := by
  rcases hcov with ⟨f, hf, hI⟩
  have hle1 : ∀ i : Fin q, (f i).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    by_contra hab
    have haI : a ∈ I := by
      rw [hI]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩
    have hbI : b ∈ I := by
      rw [hI]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hb⟩
    exact hi haI hbI (hf i ha hb hab)
  calc
    I.card = (Finset.biUnion Finset.univ f).card := by rw [← hI]
    _ ≤ Finset.sum Finset.univ (fun i : Fin q ↦ (f i).card) := Finset.card_biUnion_le
    _ ≤ Finset.sum Finset.univ (fun _ : Fin q ↦ 1) := Finset.sum_le_sum (fun i _ ↦ hle1 i)
    _ = q := by simp

private theorem fq1_card_and_no_indepSet {n q : ℕ} (hq : 1 ≤ q)
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (hW : InducesFq1 G q W) :
    q + 2 ≤ W.card ∧
      ¬ ∃ I : Finset (Fin n), I ⊆ W ∧ I.card = q + 1 ∧ IsIndepSet G I := by
  rcases hW with ⟨hnotK, hncov, hprop⟩
  have hge : q + 2 ≤ W.card := by
    by_contra hlt
    have hle : W.card ≤ q + 1 := by omega
    by_cases heq : W.card = q + 1
    · have hni : ¬ IsIndepSet G W := fun hi ↦ hnotK ⟨heq, hi⟩
      exact hncov (cliqueCoverable_of_card_eq_succ_not_indep hq G W heq hni)
    · have hle_q : W.card ≤ q := by omega
      exact hncov (cliqueCoverable_of_card_le G W hle_q)
  refine ⟨hge, ?_⟩
  rintro ⟨I, hIW, hIcard, hIind⟩
  have hss : I ⊂ W := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hIW, ?_⟩
    intro heq
    rw [heq] at hIcard
    omega
  have hcovI : IsCliqueCoverable G q I := hprop hss
  have hle_q : I.card ≤ q := card_le_of_indep_cliqueCoverable G I hIind hcovI
  omega

/-- No `(q + 2)`-independent set exists when `Finset.univ` induces
a member of `\mathcal F_{q+1,1}`. -/
theorem crit_no_indep {n q : ℕ} (G : SimpleGraph (Fin n))
    (hcrit : InducesFq1 G (q + 1) Finset.univ) :
    ¬ ∃ K : Finset (Fin n), K.card = q + 2 ∧ IsIndepSet G K := by
  have h := (fq1_card_and_no_indepSet (by omega : 1 ≤ q + 1) G Finset.univ hcrit).2
  rintro ⟨K, hKcard, hKind⟩
  exact h ⟨K, Finset.subset_univ K, hKcard, hKind⟩

private theorem crit_card_ge_q_add_three {n q : ℕ} (G : SimpleGraph (Fin n))
    (hcrit : InducesFq1 G (q + 1) Finset.univ) :
    q + 3 ≤ n := by
  have h := (fq1_card_and_no_indepSet (by omega : 1 ≤ q + 1) G Finset.univ hcrit).1
  have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
  omega

/-! ### 2. Section 3: Heredity Reduction to `W = Finset.univ` -/

/-- Pullback reduction from an arbitrary `W₀ : Finset (Fin n₀)` with `InducesFq1 G₀
(q + 1) W₀` to a
graph `G : SimpleGraph (Fin m)` where `Finset.univ` induces `\mathcal F_{q+1,1}` while preserving
`IsFq1Free · q`, `IsFq2Free · q`, and `¬ HasInducedCycle · (2 * q + 3)`. -/
theorem heredity_to_univ {n₀ q : ℕ} (G₀ : SimpleGraph (Fin n₀)) (W₀ : Finset (Fin n₀))
    (hfq1 : IsFq1Free G₀ q) (hfq2 : IsFq2Free G₀ q)
    (hnoC : ¬ HasInducedCycle G₀ (2 * q + 3))
    (hW₀ : InducesFq1 G₀ (q + 1) W₀) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      IsFq1Free G q ∧
      IsFq2Free G q ∧
      ¬ HasInducedCycle G (2 * q + 3) ∧
      InducesFq1 G (q + 1) Finset.univ := by
  let m : ℕ := W₀.card
  let e : Fin m ≃ ↥W₀ := W₀.equivFin.symm
  let emb : Fin m ↪ Fin n₀ := ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij)⟩
  let G : SimpleGraph (Fin m) := {
    Adj := fun i j ↦ G₀.Adj (emb i) (emb j)
    symm := ⟨fun _ _ h ↦ G₀.adj_symm h⟩
    loopless := ⟨fun i h ↦ G₀.loopless.irrefl (emb i) h⟩
  }
  let pull : Finset (Fin n₀) → Finset (Fin m) :=
    fun S' ↦ Finset.univ.filter (fun i ↦ emb i ∈ S')
  have hmem_pull : ∀ (S' : Finset (Fin n₀)) (i : Fin m), i ∈ pull S' ↔ emb i ∈ S' := by
    intro S' i
    simp [pull]
  have hmap_sub : ∀ S : Finset (Fin m), S.map emb ⊆ W₀ := by
    intro S y hy
    rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩
    exact (e i).2
  have huniv_map : (Finset.univ : Finset (Fin m)).map emb = W₀ := by
    ext y
    constructor
    · intro hy
      exact hmap_sub Finset.univ hy
    · intro hy
      refine Finset.mem_map.mpr ⟨e.symm ⟨y, hy⟩, Finset.mem_univ _, ?_⟩
      change (e (e.symm ⟨y, hy⟩)).1 = y
      rw [e.apply_symm_apply]
  have hmap_pull : ∀ {S' : Finset (Fin n₀)}, S' ⊆ W₀ → (pull S').map emb = S' := by
    intro S' hsub
    ext y
    constructor
    · intro hy
      rcases Finset.mem_map.mp hy with ⟨i, hi, rfl⟩
      exact (hmem_pull S' i).mp hi
    · intro hy
      have hyW : y ∈ W₀ := hsub hy
      let i : Fin m := e.symm ⟨y, hyW⟩
      have hemb_i : emb i = y := by
        change (e (e.symm ⟨y, hyW⟩)).1 = y
        rw [e.apply_symm_apply]
      refine Finset.mem_map.mpr ⟨i, (hmem_pull S' i).mpr ?_, hemb_i⟩
      rw [hemb_i]
      exact hy
  have hclique_iff : ∀ C : Finset (Fin m), IsClique G C ↔ IsClique G₀ (C.map emb) := by
    intro C
    constructor
    · intro hC x y hx hy hxy
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hxy (congrArg emb h)
      exact hC hu hv huv
    · intro hC u v hu hv huv
      exact hC (Finset.mem_map_of_mem emb hu) (Finset.mem_map_of_mem emb hv)
        (fun h ↦ huv (emb.injective h))
  have hindep_iff : ∀ I : Finset (Fin m), IsIndepSet G I ↔ IsIndepSet G₀ (I.map emb) := by
    intro I
    constructor
    · intro hI x y hx hy
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
      exact hI hu hv
    · intro hI u v hu hv
      exact hI (Finset.mem_map_of_mem emb hu) (Finset.mem_map_of_mem emb hv)
  have hcov_iff : ∀ (k : ℕ) (S : Finset (Fin m)),
      IsCliqueCoverable G k S ↔ IsCliqueCoverable G₀ k (S.map emb) := by
    intro k S
    constructor
    · rintro ⟨f, hf, hS⟩
      refine ⟨fun r ↦ (f r).map emb, fun r ↦ (hclique_iff (f r)).mp (hf r), ?_⟩
      ext y
      simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hiS, rfl⟩
        rcases mem_biUnion_univ (hS ▸ hiS) with ⟨r, hir⟩
        exact ⟨r, i, hir, rfl⟩
      · rintro ⟨r, i, hir, rfl⟩
        refine ⟨i, ?_, rfl⟩
        rw [hS]
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hir⟩
    · rintro ⟨f₀, hf₀, hS₀⟩
      refine ⟨fun r ↦ pull (f₀ r), ?_, ?_⟩
      · intro r u v hu hv huv
        exact hf₀ r ((hmem_pull (f₀ r) u).mp hu) ((hmem_pull (f₀ r) v).mp hv)
          (fun h ↦ huv (emb.injective h))
      · ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hmem_pull]
        constructor
        · intro hiS
          have hembS : emb i ∈ S.map emb := Finset.mem_map_of_mem emb hiS
          exact mem_biUnion_univ (hS₀ ▸ hembS)
        · rintro ⟨r, hir⟩
          have hembS : emb i ∈ S.map emb := by
            rw [hS₀]
            exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hir⟩
          exact (Finset.mem_map' emb).mp hembS
  have hfq1_iff : ∀ (k : ℕ) (S : Finset (Fin m)),
      InducesFq1 G k S ↔ InducesFq1 G₀ k (S.map emb) := by
    intro k S
    unfold InducesFq1
    rw [Finset.card_map, ← hindep_iff S, ← hcov_iff k S]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro hprop W₀' hss₀
      have hsubW : W₀' ⊆ W₀ := Finset.Subset.trans hss₀.1 (hmap_sub S)
      have hpull_eq : (pull W₀').map emb = W₀' := hmap_pull hsubW
      have hss : pull W₀' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro i hi
          have hemb : emb i ∈ W₀' := (hmem_pull W₀' i).mp hi
          exact (Finset.mem_map' emb).mp (hss₀.1 hemb)
        · intro heq
          apply hss₀.2
          rw [← hpull_eq, heq]
      rw [← hpull_eq]
      exact (hcov_iff k (pull W₀')).mp (hprop hss)
    · intro hprop W' hss
      have hss₀ : W'.map emb ⊂ S.map emb := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.map_subset_map.mpr hss.1, ?_⟩
        intro heq
        apply hss.2
        intro i hi
        exact (Finset.mem_map' emb).mp (heq ▸ Finset.mem_map_of_mem emb hi)
      exact (hcov_iff k W').mpr (hprop hss₀)
  refine ⟨m, G, ?_, ?_, ?_, ?_⟩
  · intro S hS
    exact hfq1 (S.map emb) ((hfq1_iff q S).mp hS)
  · intro T ⟨j, S, I, hj1, hjq, hdisjSI, hSIT, ⟨U, W, hUWS, heb⟩, hIcard, hIind, hnoSI⟩
    rcases heb with ⟨hdisjUW, hUcard, hWcard, hUind, hWind, hhall⟩
    apply hfq2 (T.map emb)
    refine ⟨j, S.map emb, I.map emb, hj1, hjq, ?_, ?_, ?_, ?_,
      (hindep_iff I).mp hIind, ?_⟩
    · rw [Finset.disjoint_left]
      intro y hyS hyI
      rcases Finset.mem_map.mp hyS with ⟨s, hs, rfl⟩
      have hsI : s ∈ I := (Finset.mem_map' emb).mp hyI
      exact Finset.disjoint_left.mp hdisjSI hs hsI
    · rw [← Finset.map_union, hSIT]
    · refine ⟨U.map emb, W.map emb, by rw [← Finset.map_union, hUWS], ?_⟩
      refine ⟨?_, by rw [Finset.card_map, hUcard], by rw [Finset.card_map, hWcard],
        (hindep_iff U).mp hUind, (hindep_iff W).mp hWind, ?_⟩
      · rw [Finset.disjoint_left]
        intro y hyU hyW
        rcases Finset.mem_map.mp hyU with ⟨u, hu, rfl⟩
        exact Finset.disjoint_left.mp hdisjUW hu ((Finset.mem_map' emb).mp hyW)
      · intro U₀' hne₀ hss₀
        have hsubW₀ : U₀' ⊆ W₀ := Finset.Subset.trans hss₀.1 (hmap_sub U)
        have hpull_eq : (pull U₀').map emb = U₀' := hmap_pull hsubW₀
        have hne : (pull U₀').Nonempty := by
          rcases hne₀ with ⟨y, hy⟩
          have hy' : y ∈ (pull U₀').map emb := hpull_eq.symm ▸ hy
          rcases Finset.mem_map.mp hy' with ⟨u, hu, _⟩
          exact ⟨u, hu⟩
        have hss : pull U₀' ⊂ U := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro u hu
            exact (Finset.mem_map' emb).mp (hss₀.1 ((hmem_pull U₀' u).mp hu))
          · intro heq
            apply hss₀.2
            rw [← hpull_eq, heq]
        rcases hhall hne hss with ⟨N, hNW, hNadj, hNgt⟩
        refine ⟨N.map emb, Finset.map_subset_map.mpr hNW, ?_, ?_⟩
        · intro y hyN
          rcases Finset.mem_map.mp hyN with ⟨w, hwN, rfl⟩
          rcases hNadj w hwN with ⟨u, huU', hadj⟩
          exact ⟨emb u, (hmem_pull U₀' u).mp huU', hadj⟩
        · have hcU : U₀'.card = (pull U₀').card := by
            have hc := congrArg Finset.card hpull_eq
            rw [Finset.card_map] at hc
            exact hc.symm
          rw [hcU, Finset.card_map]
          exact hNgt
    · rw [Finset.card_map, hIcard]
    · intro y z hyS hzI
      rcases Finset.mem_map.mp hyS with ⟨s, hs, rfl⟩
      rcases Finset.mem_map.mp hzI with ⟨x, hx, rfl⟩
      exact hnoSI hs hx
  · rintro ⟨h3, v, hvinj, hvadj⟩
    exact hnoC ⟨h3, emb ∘ v, emb.injective.comp hvinj, hvadj⟩
  · rw [hfq1_iff (q + 1) Finset.univ, huniv_map]
    exact hW₀

/-! ### 3. Lemma 1: Complement Characterization of `IsFq1Free G q` -/

private theorem cliqueCoverable_of_fq1Free_aux {n q : ℕ} (G : SimpleGraph (Fin n))
    (hfq1 : IsFq1Free G q) :
    ∀ (c : ℕ) (S : Finset (Fin n)), S.card = c →
      (∀ K : Finset (Fin n), K ⊆ S → K.card = q + 1 → ¬ IsIndepSet G K) →
      IsCliqueCoverable G q S := by
  intro c
  refine Nat.strongRecOn c ?_
  intro c ih S hcard hno
  by_contra hncov
  apply hfq1 S
  refine ⟨?_, hncov, ?_⟩
  · rintro ⟨hScard, hSind⟩
    exact hno S (Finset.Subset.refl S) hScard hSind
  · intro W' hss
    have hlt : W'.card < c := by
      rw [← hcard]
      exact Finset.card_lt_card hss
    exact ih W'.card hlt W' rfl (fun K hKW' ↦ hno K (Finset.Subset.trans hKW' hss.1))

/-- **Lemma 1:** If `G` is `\mathcal F_{q,1}`-free and `S` contains no `(q + 1)`-independent set of
`G`, then `S` is covered by `q` cliques of `G`. -/
theorem cliqueCoverable_of_fq1Free_no_indep {n q : ℕ} (G : SimpleGraph (Fin n))
    (hfq1 : IsFq1Free G q) (S : Finset (Fin n))
    (hno : ∀ K : Finset (Fin n), K ⊆ S → K.card = q + 1 → ¬ IsIndepSet G K) :
    IsCliqueCoverable G q S :=
  cliqueCoverable_of_fq1Free_aux G hfq1 S.card S rfl hno

/-! ### 4. Lemma 4(a)–(e): Critical Structure, Vertex Lower Bound `2q + 3`, and Connectedness -/

/-- **Lemma 4(a):** Minimum degree of `G` is at least `1`. -/
theorem crit_min_deg_pos {n q : ℕ} (_hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq1 : IsFq1Free G q) (hcrit : InducesFq1 G (q + 1) Finset.univ) :
    ∀ v : Fin n, ∃ u : Fin n, G.Adj v u := by
  intro v
  by_contra hnone
  have hno_adj : ∀ u : Fin n, ¬ G.Adj v u := fun u hadj ↦ hnone ⟨u, hadj⟩
  let S : Finset (Fin n) := Finset.univ.erase v
  have hnoK_S : ∀ K : Finset (Fin n), K ⊆ S → K.card = q + 1 → ¬ IsIndepSet G K := by
    intro K hKS hKcard hKind
    have hv_not : v ∉ K := fun hvK ↦ (Finset.mem_erase.mp (hKS hvK)).1 rfl
    apply crit_no_indep G hcrit
    refine ⟨insert v K, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hv_not, hKcard]
    · intro a b ha hb hadj
      rcases Finset.mem_insert.mp ha with rfl | haK
      · exact hno_adj b hadj
      · rcases Finset.mem_insert.mp hb with rfl | hbK
        · exact hno_adj a (G.adj_symm hadj)
        · exact hKind haK hbK hadj
  have hcovS : IsCliqueCoverable G q S := cliqueCoverable_of_fq1Free_no_indep G hfq1 S hnoK_S
  have hcovU : IsCliqueCoverable G (q + 1) (S ∪ {v}) :=
    cliqueCoverable_insert_clique hcovS (isClique_singleton G v)
  have huniv : S ∪ {v} = Finset.univ := by
    ext x
    simp only [S, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_univ,
      and_true, iff_true]
    exact ne_or_eq x v
  rw [huniv] at hcovU
  exact hcrit.2.1 hcovU

/-- **Lemma 4(b):** Every clique `C` of `G` is disjoint from at least one `(q + 1)`-independent set
of `G`. -/
theorem crit_clique_misses_indep {n q : ℕ} (_hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq1 : IsFq1Free G q) (hcrit : InducesFq1 G (q + 1) Finset.univ) :
    ∀ C : Finset (Fin n), IsClique G C →
      ∃ K : Finset (Fin n), Disjoint K C ∧ K.card = q + 1 ∧ IsIndepSet G K := by
  intro C hC
  by_contra hnone
  let S : Finset (Fin n) := Finset.univ \ C
  have hnoK_S : ∀ K : Finset (Fin n), K ⊆ S → K.card = q + 1 → ¬ IsIndepSet G K := by
    intro K hKS hKcard hKind
    have hdisj : Disjoint K C := by
      rw [Finset.disjoint_left]
      intro x hxK hxC
      exact (Finset.mem_sdiff.mp (hKS hxK)).2 hxC
    exact hnone ⟨K, hdisj, hKcard, hKind⟩
  have hcovS : IsCliqueCoverable G q S := cliqueCoverable_of_fq1Free_no_indep G hfq1 S hnoK_S
  have hcovU : IsCliqueCoverable G (q + 1) (S ∪ C) := cliqueCoverable_insert_clique hcovS hC
  have huniv : S ∪ C = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ C)
  rw [huniv] at hcovU
  exact hcrit.2.1 hcovU

private theorem cliqueCoverable_avoid_one {n q : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin (q + 1) → Finset (Fin n)) (hf : ∀ i, IsClique G (f i))
    (r : Fin (q + 1)) (K : Finset (Fin n))
    (hK : ∀ y ∈ K, ∃ i : Fin (q + 1), i ≠ r ∧ y ∈ f i) :
    IsCliqueCoverable G q K := by
  let g : Fin q → Finset (Fin n) := fun s ↦ K ∩ f (r.succAbove s)
  refine ⟨g, fun s ↦ isClique_mono Finset.inter_subset_right (hf (r.succAbove s)), ?_⟩
  ext y
  simp only [g, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · intro hyK
    rcases hK y hyK with ⟨i, hir, hyi⟩
    rcases Fin.exists_succAbove_eq hir with ⟨s, rfl⟩
    exact ⟨s, hyK, hyi⟩
  · rintro ⟨_, hyK, _⟩
    exact hyK

private theorem cliqueCoverable_replace_one {n q : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (f : Fin (q + 1) → Finset (Fin n)) (hf : ∀ i, IsClique G (f i))
    (hcov : Finset.univ.erase v ⊆ Finset.biUnion Finset.univ f)
    (r : Fin (q + 1)) (C' : Finset (Fin n))
    (hC' : IsClique G C') (hv : v ∈ C') (hsub : f r ⊆ C') :
    IsCliqueCoverable G (q + 1) Finset.univ := by
  let g : Fin (q + 1) → Finset (Fin n) := fun i ↦ if i = r then C' else f i
  refine ⟨g, ?_, ?_⟩
  · intro i
    dsimp only [g]
    split_ifs with hir
    · exact hC'
    · exact hf i
  · ext y
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    by_cases hyv : y = v
    · refine ⟨r, ?_⟩
      dsimp only [g]
      simp [hyv, hv]
    · have hy_er : y ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩
      rcases mem_biUnion_univ (hcov hy_er) with ⟨i, hyi⟩
      by_cases hir : i = r
      · refine ⟨r, ?_⟩
        dsimp only [g]
        simp only [↓reduceIte]
        exact hsub (hir ▸ hyi)
      · refine ⟨i, ?_⟩
        dsimp only [g]
        simp [hir, hyi]

open Classical in
private theorem exists_disjoint_clique_partition {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (hcov : IsCliqueCoverable G k W) :
    ∃ J : Fin k → Finset (Fin n),
      (∀ i, J i ⊆ W) ∧
      (∀ i, IsClique G (J i)) ∧
      Finset.biUnion Finset.univ J = W ∧
      Finset.sum Finset.univ (fun i ↦ (J i).card) = W.card := by
  rcases hcov with ⟨f, hf, hW⟩
  have hex : ∀ x : Fin n, x ∈ W → ∃ i : Fin k, x ∈ f i :=
    fun x hx ↦ mem_biUnion_univ (hW ▸ hx)
  let c : Fin n → Fin k :=
    fun x ↦ if hx : x ∈ W then Classical.choose (hex x hx) else ⟨0, hk⟩
  let J : Fin k → Finset (Fin n) := fun i ↦ W.filter (fun x ↦ c x = i)
  have hbiU : Finset.biUnion Finset.univ J = W := by
    ext x
    simp only [J, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hxW, _⟩
      exact hxW
    · intro hxW
      exact ⟨c x, hxW, rfl⟩
  have hpdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint J := by
    intro i _ j _ hij
    change Disjoint (J i) (J j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
  refine ⟨J, fun i ↦ Finset.filter_subset _ W, ?_, hbiU, ?_⟩
  · intro i a b ha hb hab
    have haW : a ∈ W := (Finset.mem_filter.mp ha).1
    have hbW : b ∈ W := (Finset.mem_filter.mp hb).1
    have hca : c a = i := (Finset.mem_filter.mp ha).2
    have hcb : c b = i := (Finset.mem_filter.mp hb).2
    have hca' : Classical.choose (hex a haW) = i := by
      dsimp only [c] at hca
      simp only [haW, ↓reduceDIte] at hca
      exact hca
    have hcb' : Classical.choose (hex b hbW) = i := by
      dsimp only [c] at hcb
      simp only [hbW, ↓reduceDIte] at hcb
      exact hcb
    have haf : a ∈ f i := hca' ▸ Classical.choose_spec (hex a haW)
    have hbf : b ∈ f i := hcb' ▸ Classical.choose_spec (hex b hbW)
    exact hf i haf hbf hab
  · rw [← hbiU, Finset.card_biUnion hpdisj]

/-- **Lemma 4(c):** For any distinct vertices `x ≠ v`, there exists a `(q + 1)`-independent set of
`G` containing `x` and avoiding `v`. -/
theorem crit_sep_indep {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq1 : IsFq1Free G q) (hcrit : InducesFq1 G (q + 1) Finset.univ) :
    ∀ x v : Fin n, x ≠ v →
      ∃ K : Finset (Fin n), x ∈ K ∧ v ∉ K ∧ K.card = q + 1 ∧ IsIndepSet G K := by
  intro x v hxv
  by_contra hnone
  let W : Finset (Fin n) := Finset.univ.erase x
  have hWss : W ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ W, ?_⟩
    intro heq
    have hxW : x ∈ W := heq ▸ Finset.mem_univ x
    exact (Finset.mem_erase.mp hxW).1 rfl
  rcases hcrit.2.2 hWss with ⟨f, hf, hW⟩
  have hvW : v ∈ W := Finset.mem_erase.mpr ⟨hxv.symm, Finset.mem_univ v⟩
  rcases mem_biUnion_univ (hW ▸ hvW) with ⟨r, hvr⟩
  rcases crit_clique_misses_indep hq G hfq1 hcrit (f r) (hf r) with ⟨K, hdisj, hKcard, hKind⟩
  have hx_not_K : x ∉ K := by
    intro hxK
    have hv_not_K : v ∉ K := Finset.disjoint_right.mp hdisj hvr
    exact hnone ⟨K, hxK, hv_not_K, hKcard, hKind⟩
  have hK_avoid : ∀ y ∈ K, ∃ i : Fin (q + 1), i ≠ r ∧ y ∈ f i := by
    intro y hyK
    have hyx : y ≠ x := fun h ↦ hx_not_K (h ▸ hyK)
    have hyW : y ∈ W := Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
    rcases mem_biUnion_univ (hW ▸ hyW) with ⟨i, hyi⟩
    refine ⟨i, ?_, hyi⟩
    intro hir
    exact Finset.disjoint_left.mp hdisj hyK (hir ▸ hyi)
  have hcovK : IsCliqueCoverable G q K := cliqueCoverable_avoid_one G f hf r K hK_avoid
  have hle : K.card ≤ q := card_le_of_indep_cliqueCoverable G K hKind hcovK
  omega

/-- Every vertex of `G` belongs to at least one `(q + 1)`-independent set of `G`. -/
theorem crit_mem_indep {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq1 : IsFq1Free G q) (hcrit : InducesFq1 G (q + 1) Finset.univ) :
    ∀ x : Fin n, ∃ K : Finset (Fin n), x ∈ K ∧ K.card = q + 1 ∧ IsIndepSet G K := by
  intro x
  have hn : q + 3 ≤ n := crit_card_ge_q_add_three G hcrit
  let v : Fin n := if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hxv : x ≠ v := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [v] at hval
    split_ifs at hval with hx0
    · simp only at hval; omega
    · simp only at hval; exact hx0 hval
  rcases crit_sep_indep hq G hfq1 hcrit x v hxv with ⟨K, hxK, _, hKcard, hKind⟩
  exact ⟨K, hxK, hKcard, hKind⟩

/-- **Lemma 4(d):** `G` has at least `2 * q + 3` vertices. -/
theorem crit_card_ge {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq1 : IsFq1Free G q) (hcrit : InducesFq1 G (q + 1) Finset.univ) :
    2 * q + 3 ≤ n := by
  have hn : q + 3 ≤ n := crit_card_ge_q_add_three G hcrit
  let v : Fin n := ⟨0, by omega⟩
  let W : Finset (Fin n) := Finset.univ.erase v
  have hWss : W ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ W, ?_⟩
    intro heq
    have hvW : v ∈ W := heq ▸ Finset.mem_univ v
    exact (Finset.mem_erase.mp hvW).1 rfl
  rcases exists_disjoint_clique_partition (by omega : 1 ≤ q + 1) G W (hcrit.2.2 hWss) with
    ⟨J, hJW, hJcl, hJbiU, hJsum⟩
  have hWsub : Finset.univ.erase v ⊆ Finset.biUnion Finset.univ J := by
    rw [hJbiU]
  have hge2 : ∀ r : Fin (q + 1), 2 ≤ (J r).card := by
    intro r
    by_contra hlt2
    by_cases hc0 : (J r).card = 0
    · have hJ0 : J r = ∅ := Finset.card_eq_zero.mp hc0
      have hcovU := cliqueCoverable_replace_one G v J hJcl hWsub r {v}
        (isClique_singleton G v) (Finset.mem_singleton_self v)
        (by rw [hJ0]; exact Finset.empty_subset _)
      exact hcrit.2.1 hcovU
    · have hc1 : (J r).card = 1 := by omega
      rcases Finset.card_eq_one.mp hc1 with ⟨x, hJr⟩
      have hxW : x ∈ W := hJW r (hJr ▸ Finset.mem_singleton_self x)
      have hxv : x ≠ v := (Finset.mem_erase.mp hxW).1
      by_cases hadj_vx : G.Adj v x
      · have hsub_vx : J r ⊆ {v, x} := by
          rw [hJr]
          intro z hz
          rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
        have hcovU := cliqueCoverable_replace_one G v J hJcl hWsub r {v, x}
          (isClique_pair G hadj_vx) (Finset.mem_insert_self v {x}) hsub_vx
        exact hcrit.2.1 hcovU
      · rcases crit_min_deg_pos hq G hfq1 hcrit x with ⟨y, hadj_xy⟩
        have hyv : y ≠ v := fun h ↦ hadj_vx (G.adj_symm (h ▸ hadj_xy))
        rcases crit_sep_indep hq G hfq1 hcrit y v hyv with ⟨K, hyK, hv_not_K, hKcard, hKind⟩
        have hx_not_K : x ∉ K := fun hxK ↦ hKind hxK hyK hadj_xy
        have hK_avoid : ∀ z ∈ K, ∃ i : Fin (q + 1), i ≠ r ∧ z ∈ J i := by
          intro z hzK
          have hzv : z ≠ v := fun h ↦ hv_not_K (h ▸ hzK)
          have hzW : z ∈ W := Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩
          rcases mem_biUnion_univ (hJbiU.symm ▸ hzW) with ⟨i, hzi⟩
          refine ⟨i, ?_, hzi⟩
          intro hir
          have hzx : z = x := Finset.mem_singleton.mp (hJr ▸ hir ▸ hzi)
          exact hx_not_K (hzx ▸ hzK)
        have hcovK : IsCliqueCoverable G q K := cliqueCoverable_avoid_one G J hJcl r K hK_avoid
        have hle : K.card ≤ q := card_le_of_indep_cliqueCoverable G K hKind hcovK
        omega
  have hsum_ge : 2 * (q + 1) ≤ W.card := by
    calc
      2 * (q + 1) = Finset.sum Finset.univ (fun _ : Fin (q + 1) ↦ 2) := by simp [Nat.mul_comm]
      _ ≤ Finset.sum Finset.univ (fun r : Fin (q + 1) ↦ (J r).card) :=
        Finset.sum_le_sum (fun r _ ↦ hge2 r)
      _ = W.card := hJsum
  have hWcard : W.card = n - 1 := by
    dsimp only [W]
    rw [Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  omega

private theorem cliqueCoverable_split_no_edges {n : ℕ} (G : SimpleGraph (Fin n))
    {V₁ V₂ : Finset (Fin n)} (hdisj : Disjoint V₁ V₂)
    (hno_edge : ∀ a ∈ V₁, ∀ b ∈ V₂, ¬ G.Adj a b) :
    ∀ {k : ℕ} {A₁ A₂ : Finset (Fin n)}, A₁ ⊆ V₁ → A₂ ⊆ V₂ →
      IsCliqueCoverable G k (A₁ ∪ A₂) →
      ∃ k₁ k₂ : ℕ, k₁ + k₂ ≤ k ∧ IsCliqueCoverable G k₁ A₁ ∧ IsCliqueCoverable G k₂ A₂
  | 0, A₁, A₂, _, _, ⟨f, _, hU⟩ => by
    have hemp : Finset.biUnion (Finset.univ : Finset (Fin 0)) f = ∅ := by simp
    rw [hemp] at hU
    have hA₁ : A₁ = ∅ := Finset.subset_empty.mp (hU ▸ Finset.subset_union_left)
    have hA₂ : A₂ = ∅ := Finset.subset_empty.mp (hU ▸ Finset.subset_union_right)
    refine ⟨0, 0, le_refl 0, ?_, ?_⟩
    · rw [hA₁]; exact cliqueCoverable_of_card_le G ∅ (le_refl 0)
    · rw [hA₂]; exact cliqueCoverable_of_card_le G ∅ (le_refl 0)
  | k + 1, A₁, A₂, hA₁, hA₂, ⟨f, hf, hU⟩ => by
    let C : Finset (Fin n) := f (Fin.last k)
    let f' : Fin k → Finset (Fin n) := fun i ↦ f i.castSucc
    let R : Finset (Fin n) := Finset.biUnion Finset.univ f'
    have hRcov : IsCliqueCoverable G k R := ⟨f', fun i ↦ hf i.castSucc, rfl⟩
    have hU_eq : A₁ ∪ A₂ = R ∪ C := by
      rw [hU]
      ext x
      simp only [R, C, f', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Fin.exists_fin_succ'
    have hC_side : Disjoint C A₂ ∨ Disjoint C A₁ := by
      by_cases hd : Disjoint C A₂
      · exact Or.inl hd
      · right
        rcases Finset.not_disjoint_iff.mp hd with ⟨b, hbC, hbA₂⟩
        rw [Finset.disjoint_left]
        intro a haC haA₁
        have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj (hA₁ haA₁) (h ▸ hA₂ hbA₂)
        exact hno_edge a (hA₁ haA₁) b (hA₂ hbA₂) (hf (Fin.last k) haC hbC hab)
    rcases hC_side with hd₂ | hd₁
    · have hsubR : (A₁ ∩ R) ∪ A₂ ⊆ R := by
        refine Finset.union_subset Finset.inter_subset_right ?_
        intro y hyA₂
        have hyRC : y ∈ R ∪ C := hU_eq ▸ Finset.mem_union_right A₁ hyA₂
        rcases Finset.mem_union.mp hyRC with hyR | hyC
        · exact hyR
        · exact False.elim (Finset.disjoint_left.mp hd₂ hyC hyA₂)
      have hcov_sub : IsCliqueCoverable G k ((A₁ ∩ R) ∪ A₂) :=
        cliqueCoverable_mono hsubR hRcov
      rcases cliqueCoverable_split_no_edges G hdisj hno_edge
          (Finset.Subset.trans Finset.inter_subset_left hA₁) hA₂ hcov_sub with
        ⟨k₁, k₂, hsum, hcov₁, hcov₂⟩
      have hA₁_eq : (A₁ ∩ R) ∪ (A₁ ∩ C) = A₁ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hxRC : x ∈ R ∪ C := hU_eq ▸ Finset.mem_union_left A₂ hx
          rcases Finset.mem_union.mp hxRC with hxR | hxC
          · exact Or.inl ⟨hx, hxR⟩
          · exact Or.inr ⟨hx, hxC⟩
      have hcov₁' : IsCliqueCoverable G (k₁ + 1) A₁ := by
        rw [← hA₁_eq]
        exact cliqueCoverable_insert_clique hcov₁
          (isClique_mono Finset.inter_subset_right (hf (Fin.last k)))
      exact ⟨k₁ + 1, k₂, by omega, hcov₁', hcov₂⟩
    · have hsubR : A₁ ∪ (A₂ ∩ R) ⊆ R := by
        refine Finset.union_subset ?_ Finset.inter_subset_right
        intro y hyA₁
        have hyRC : y ∈ R ∪ C := hU_eq ▸ Finset.mem_union_left A₂ hyA₁
        rcases Finset.mem_union.mp hyRC with hyR | hyC
        · exact hyR
        · exact False.elim (Finset.disjoint_left.mp hd₁ hyC hyA₁)
      have hcov_sub : IsCliqueCoverable G k (A₁ ∪ (A₂ ∩ R)) :=
        cliqueCoverable_mono hsubR hRcov
      rcases cliqueCoverable_split_no_edges G hdisj hno_edge
          hA₁ (Finset.Subset.trans Finset.inter_subset_left hA₂) hcov_sub with
        ⟨k₁, k₂, hsum, hcov₁, hcov₂⟩
      have hA₂_eq : (A₂ ∩ R) ∪ (A₂ ∩ C) = A₂ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hxRC : x ∈ R ∪ C := hU_eq ▸ Finset.mem_union_right A₁ hx
          rcases Finset.mem_union.mp hxRC with hxR | hxC
          · exact Or.inl ⟨hx, hxR⟩
          · exact Or.inr ⟨hx, hxC⟩
      have hcov₂' : IsCliqueCoverable G (k₂ + 1) A₂ := by
        rw [← hA₂_eq]
        exact cliqueCoverable_insert_clique hcov₂
          (isClique_mono Finset.inter_subset_right (hf (Fin.last k)))
      exact ⟨k₁, k₂ + 1, by omega, hcov₁, hcov₂'⟩

private theorem critical_partition_false {n q k₁ k₂ : ℕ} (G : SimpleGraph (Fin n))
    (hq : 1 ≤ q) (hfq1 : IsFq1Free G q) (hcrit : InducesFq1 G (q + 1) Finset.univ)
    {V₁ V₂ : Finset (Fin n)} (hV₁ne : V₁.Nonempty) (hV₂ne : V₂.Nonempty)
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hno_edge : ∀ a ∈ V₁, ∀ b ∈ V₂, ¬ G.Adj a b) (hsum_eq : k₁ + k₂ = q + 2)
    (hk₁_pos : 1 ≤ k₁) (hk₂_pos : 1 ≤ k₂)
    (hind₁_tight : ∀ A ⊆ V₁, IsIndepSet G A → A.card ≤ k₁ ∧ (A.card = k₁ → A = V₁))
    (hind₂_tight : ∀ A ⊆ V₂, IsIndepSet G A → A.card ≤ k₂ ∧ (A.card = k₂ → A = V₂)) :
    False := by
  have hind_union : ∀ (A₁ A₂ : Finset (Fin n)),
      A₁ ⊆ V₁ → A₂ ⊆ V₂ → IsIndepSet G A₁ → IsIndepSet G A₂ → IsIndepSet G (A₁ ∪ A₂) := by
    intro A₁ A₂ hA₁ hA₂ hi₁ hi₂ a b ha hb hadj
    rcases Finset.mem_union.mp ha with ha₁ | ha₂ <;>
      rcases Finset.mem_union.mp hb with hb₁ | hb₂
    · exact hi₁ ha₁ hb₁ hadj
    · exact hno_edge a (hA₁ ha₁) b (hA₂ hb₂) hadj
    · exact hno_edge b (hA₁ hb₁) a (hA₂ ha₂) (G.adj_symm hadj)
    · exact hi₂ ha₂ hb₂ hadj
  by_cases hexA₁ : ∃ A₁ : Finset (Fin n), A₁ ⊆ V₁ ∧ A₁.card = k₁ ∧ IsIndepSet G A₁
  · rcases hexA₁ with ⟨A₁, hA₁sub, hA₁card, hA₁ind⟩
    have hA₁eq : A₁ = V₁ := (hind₁_tight A₁ hA₁sub hA₁ind).2 hA₁card
    subst hA₁eq
    have hnoA₂ : ∀ B₂ : Finset (Fin n), B₂ ⊆ V₂ → IsIndepSet G B₂ → B₂.card ≤ k₂ - 1 := by
      intro B₂ hB₂sub hB₂ind
      have ⟨hle₂, _⟩ := hind₂_tight B₂ hB₂sub hB₂ind
      by_contra hgt
      have heq₂ : B₂.card = k₂ := by omega
      apply crit_no_indep G hcrit
      refine ⟨A₁ ∪ B₂, ?_, hind_union A₁ B₂ (Finset.Subset.refl A₁) hB₂sub hA₁ind hB₂ind⟩
      rw [Finset.card_union_of_disjoint (Disjoint.mono_right hB₂sub hdisj)]
      omega
    rcases hV₁ne with ⟨u, hu⟩
    let S' : Finset (Fin n) := Finset.univ.erase u
    have hnoK_S' : ∀ K : Finset (Fin n), K ⊆ S' → K.card = q + 1 → ¬ IsIndepSet G K := by
      intro K hKS' hKcard hKind
      let K₁ : Finset (Fin n) := K ∩ A₁
      let K₂ : Finset (Fin n) := K ∩ V₂
      have hK_eq : K₁ ∪ K₂ = K := by
        ext x
        simp only [K₁, K₂, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hxU : x ∈ A₁ ∪ V₂ := huniv ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp hxU with hx₁ | hx₂
          · exact Or.inl ⟨hx, hx₁⟩
          · exact Or.inr ⟨hx, hx₂⟩
      have hK₁sub : K₁ ⊆ A₁.erase u := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxK, hx₁⟩
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hKS' hxK)).1, hx₁⟩
      have hK₁le : K₁.card ≤ k₁ - 1 := by
        have hle := Finset.card_le_card hK₁sub
        rw [Finset.card_erase_of_mem hu, hA₁card] at hle
        exact hle
      have hK₂le : K₂.card ≤ k₂ - 1 :=
        hnoA₂ K₂ Finset.inter_subset_right (isIndepSet_mono Finset.inter_subset_left hKind)
      have hKsum : K.card = K₁.card + K₂.card := by
        rw [← hK_eq, Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)]
      omega
    have hcovS' : IsCliqueCoverable G q S' := cliqueCoverable_of_fq1Free_no_indep G hfq1 S' hnoK_S'
    have hcovU : IsCliqueCoverable G (q + 1) (S' ∪ {u}) :=
      cliqueCoverable_insert_clique hcovS' (isClique_singleton G u)
    have hS'U : S' ∪ {u} = Finset.univ := by
      ext x
      simp only [S', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_univ,
        and_true, iff_true]
      exact ne_or_eq x u
    rw [hS'U] at hcovU
    exact hcrit.2.1 hcovU
  · have hnoA₁ : ∀ B₁ : Finset (Fin n), B₁ ⊆ V₁ → IsIndepSet G B₁ → B₁.card ≤ k₁ - 1 := by
      intro B₁ hB₁sub hB₁ind
      have ⟨hle₁, _⟩ := hind₁_tight B₁ hB₁sub hB₁ind
      by_contra hgt
      have heq₁ : B₁.card = k₁ := by omega
      exact hexA₁ ⟨B₁, hB₁sub, heq₁, hB₁ind⟩
    by_cases hexA₂ : ∃ A₂ : Finset (Fin n), A₂ ⊆ V₂ ∧ A₂.card = k₂ ∧ IsIndepSet G A₂
    · rcases hexA₂ with ⟨A₂, hA₂sub, hA₂card, hA₂ind⟩
      have hA₂eq : A₂ = V₂ := (hind₂_tight A₂ hA₂sub hA₂ind).2 hA₂card
      have hV₂card : V₂.card = k₂ := hA₂eq ▸ hA₂card
      rcases hV₂ne with ⟨w, hw⟩
      let S' : Finset (Fin n) := Finset.univ.erase w
      have hnoK_S' : ∀ K : Finset (Fin n), K ⊆ S' → K.card = q + 1 → ¬ IsIndepSet G K := by
        intro K hKS' hKcard hKind
        let K₁ : Finset (Fin n) := K ∩ V₁
        let K₂ : Finset (Fin n) := K ∩ V₂
        have hK_eq : K₁ ∪ K₂ = K := by
          ext x
          simp only [K₁, K₂, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have hxU : x ∈ V₁ ∪ V₂ := huniv ▸ Finset.mem_univ x
            rcases Finset.mem_union.mp hxU with hx₁ | hx₂
            · exact Or.inl ⟨hx, hx₁⟩
            · exact Or.inr ⟨hx, hx₂⟩
        have hK₁le : K₁.card ≤ k₁ - 1 :=
          hnoA₁ K₁ Finset.inter_subset_right (isIndepSet_mono Finset.inter_subset_left hKind)
        have hK₂sub : K₂ ⊆ V₂.erase w := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxK, hx₂⟩
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hKS' hxK)).1, hx₂⟩
        have hK₂le : K₂.card ≤ k₂ - 1 := by
          have hle := Finset.card_le_card hK₂sub
          rw [Finset.card_erase_of_mem hw, hV₂card] at hle
          exact hle
        have hKsum : K.card = K₁.card + K₂.card := by
          rw [← hK_eq, Finset.card_union_of_disjoint
            (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)]
        omega
      have hcovS' : IsCliqueCoverable G q S' :=
        cliqueCoverable_of_fq1Free_no_indep G hfq1 S' hnoK_S'
      have hcovU : IsCliqueCoverable G (q + 1) (S' ∪ {w}) :=
        cliqueCoverable_insert_clique hcovS' (isClique_singleton G w)
      have hS'U : S' ∪ {w} = Finset.univ := by
        ext x
        simp only [S', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_univ,
          and_true, iff_true]
        exact ne_or_eq x w
      rw [hS'U] at hcovU
      exact hcrit.2.1 hcovU
    · have hnoA₂ : ∀ B₂ : Finset (Fin n), B₂ ⊆ V₂ → IsIndepSet G B₂ → B₂.card ≤ k₂ - 1 := by
        intro B₂ hB₂sub hB₂ind
        have ⟨hle₂, _⟩ := hind₂_tight B₂ hB₂sub hB₂ind
        by_contra hgt
        have heq₂ : B₂.card = k₂ := by omega
        exact hexA₂ ⟨B₂, hB₂sub, heq₂, hB₂ind⟩
      rcases crit_clique_misses_indep hq G hfq1 hcrit ∅ (isClique_empty G) with
        ⟨K, _, hKcard, hKind⟩
      let K₁ : Finset (Fin n) := K ∩ V₁
      let K₂ : Finset (Fin n) := K ∩ V₂
      have hK_eq : K₁ ∪ K₂ = K := by
        ext x
        simp only [K₁, K₂, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hxU : x ∈ V₁ ∪ V₂ := huniv ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp hxU with hx₁ | hx₂
          · exact Or.inl ⟨hx, hx₁⟩
          · exact Or.inr ⟨hx, hx₂⟩
      have hK₁le : K₁.card ≤ k₁ - 1 :=
        hnoA₁ K₁ Finset.inter_subset_right (isIndepSet_mono Finset.inter_subset_left hKind)
      have hK₂le : K₂.card ≤ k₂ - 1 :=
        hnoA₂ K₂ Finset.inter_subset_right (isIndepSet_mono Finset.inter_subset_left hKind)
      have hKsum : K.card = K₁.card + K₂.card := by
        rw [← hK_eq, Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)]
      omega
/-- **Lemma 4(e):** `G` is connected (every nonempty proper subset `S ⊂ Finset.univ`
has at least one
edge crossing to `Finset.univ \ S`). -/
theorem crit_connected {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hfq1 : IsFq1Free G q) (hcrit : InducesFq1 G (q + 1) Finset.univ) :
    ∀ S : Finset (Fin n), S.Nonempty → S ⊂ Finset.univ →
      ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  intro V₁ hV₁ne hV₁ss
  by_contra hnone
  let V₂ : Finset (Fin n) := Finset.univ \ V₁
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_sdiff
  have huniv : V₁ ∪ V₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ V₁)
  have hno_edge : ∀ a ∈ V₁, ∀ b ∈ V₂, ¬ G.Adj a b := by
    intro a ha b hb hadj
    exact hnone ⟨a, ha, b, (Finset.mem_sdiff.mp hb).2, hadj⟩
  have hV₂ne : V₂.Nonempty := by
    rcases Finset.exists_of_ssubset hV₁ss with ⟨y, hyU, hy_not⟩
    exact ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hy_not⟩⟩
  have hV₂ss : V₂ ⊂ Finset.univ := by
    rcases hV₁ne with ⟨x, hx₁⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ V₂, ?_⟩
    intro heq
    have hx₂ : x ∈ V₂ := heq ▸ Finset.mem_univ x
    exact (Finset.mem_sdiff.mp hx₂).2 hx₁
  let P₁ : ℕ → Prop := fun k ↦ IsCliqueCoverable G k V₁
  let P₂ : ℕ → Prop := fun k ↦ IsCliqueCoverable G k V₂
  have hex₁ : ∃ k : ℕ, P₁ k := ⟨q + 1, hcrit.2.2 hV₁ss⟩
  have hex₂ : ∃ k : ℕ, P₂ k := ⟨q + 1, hcrit.2.2 hV₂ss⟩
  let k₁ : ℕ := @Nat.find P₁ (Classical.decPred P₁) hex₁
  let k₂ : ℕ := @Nat.find P₂ (Classical.decPred P₂) hex₂
  have hk₁_cov : IsCliqueCoverable G k₁ V₁ := @Nat.find_spec P₁ (Classical.decPred P₁) hex₁
  have hk₂_cov : IsCliqueCoverable G k₂ V₂ := @Nat.find_spec P₂ (Classical.decPred P₂) hex₂
  have hk₁_min : ∀ m : ℕ, IsCliqueCoverable G m V₁ → k₁ ≤ m :=
    fun m hm ↦ @Nat.find_min' P₁ (Classical.decPred P₁) hex₁ m hm
  have hk₂_min : ∀ m : ℕ, IsCliqueCoverable G m V₂ → k₂ ≤ m :=
    fun m hm ↦ @Nat.find_min' P₂ (Classical.decPred P₂) hex₂ m hm
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h0
    have hk₁0 : k₁ = 0 := by omega
    rw [hk₁0] at hk₁_cov
    rcases hk₁_cov with ⟨f, _, hV₁eq⟩
    have hemp : Finset.biUnion (Finset.univ : Finset (Fin 0)) f = ∅ := by simp
    rw [hemp] at hV₁eq
    rcases hV₁ne with ⟨x, hx⟩
    rw [hV₁eq] at hx
    exact Finset.notMem_empty x hx
  have hk₂_pos : 1 ≤ k₂ := by
    by_contra h0
    have hk₂0 : k₂ = 0 := by omega
    rw [hk₂0] at hk₂_cov
    rcases hk₂_cov with ⟨f, _, hV₂eq⟩
    have hemp : Finset.biUnion (Finset.univ : Finset (Fin 0)) f = ∅ := by simp
    rw [hemp] at hV₂eq
    rcases hV₂ne with ⟨x, hx⟩
    rw [hV₂eq] at hx
    exact Finset.notMem_empty x hx
  have hsum_ge : q + 2 ≤ k₁ + k₂ := by
    by_contra hlt
    have hle : k₁ + k₂ ≤ q + 1 := by omega
    have hcovU : IsCliqueCoverable G (q + 1) (V₁ ∪ V₂) :=
      cliqueCoverable_mono_num hle (cliqueCoverable_union_add hk₁_cov hk₂_cov)
    rw [huniv] at hcovU
    exact hcrit.2.1 hcovU
  have herase₁ : ∀ u ∈ V₁, IsCliqueCoverable G (k₁ - 1) (V₁.erase u) ∧ k₁ + k₂ ≤ q + 2 := by
    intro u hu
    have hss : (V₁.erase u) ∪ V₂ ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro heq
      have hu_mem : u ∈ (V₁.erase u) ∪ V₂ := heq ▸ Finset.mem_univ u
      rcases Finset.mem_union.mp hu_mem with hu_er | hu₂
      · exact (Finset.mem_erase.mp hu_er).1 rfl
      · exact (Finset.mem_sdiff.mp hu₂).2 hu
    rcases cliqueCoverable_split_no_edges G hdisj hno_edge
        (Finset.erase_subset u V₁) (Finset.Subset.refl V₂) (hcrit.2.2 hss) with
      ⟨a, b, hab_le, ha_cov, hb_cov⟩
    have hk₂_le_b : k₂ ≤ b := hk₂_min b hb_cov
    have hV₁_eq : (V₁.erase u) ∪ {u} = V₁ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (⟨_, hy⟩ | rfl) <;> assumption
      · intro hy
        by_cases hyu : y = u
        · exact Or.inr hyu
        · exact Or.inl ⟨hyu, hy⟩
    have ha1_cov : IsCliqueCoverable G (a + 1) V₁ := by
      rw [← hV₁_eq]
      exact cliqueCoverable_insert_clique ha_cov (isClique_singleton G u)
    have hk₁_le : k₁ ≤ a + 1 := hk₁_min (a + 1) ha1_cov
    have hsum_le : k₁ + k₂ ≤ q + 2 := by omega
    have ha_le : a ≤ k₁ - 1 := by omega
    exact ⟨cliqueCoverable_mono_num ha_le ha_cov, hsum_le⟩
  have hsum_eq : k₁ + k₂ = q + 2 := by
    rcases hV₁ne with ⟨x₁, hx₁⟩
    have hle := (herase₁ x₁ hx₁).2
    omega
  have herase₂ : ∀ w ∈ V₂, IsCliqueCoverable G (k₂ - 1) (V₂.erase w) := by
    intro w hw
    have hss : V₁ ∪ (V₂.erase w) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro heq
      have hw_mem : w ∈ V₁ ∪ (V₂.erase w) := heq ▸ Finset.mem_univ w
      rcases Finset.mem_union.mp hw_mem with hw₁ | hw_er
      · exact (Finset.mem_sdiff.mp hw).2 hw₁
      · exact (Finset.mem_erase.mp hw_er).1 rfl
    rcases cliqueCoverable_split_no_edges G hdisj hno_edge
        (Finset.Subset.refl V₁) (Finset.erase_subset w V₂) (hcrit.2.2 hss) with
      ⟨a, b, hab_le, ha_cov, hb_cov⟩
    have hk₁_le_a : k₁ ≤ a := hk₁_min a ha_cov
    have hb_le : b ≤ k₂ - 1 := by omega
    exact cliqueCoverable_mono_num hb_le hb_cov
  have hind₁_tight : ∀ A₁ : Finset (Fin n), A₁ ⊆ V₁ → IsIndepSet G A₁ →
      A₁.card ≤ k₁ ∧ (A₁.card = k₁ → A₁ = V₁) := by
    intro A₁ hA₁ hA₁ind
    have hle : A₁.card ≤ k₁ :=
      card_le_of_indep_cliqueCoverable G A₁ hA₁ind (cliqueCoverable_mono hA₁ hk₁_cov)
    refine ⟨hle, fun heq ↦ ?_⟩
    apply Finset.Subset.antisymm hA₁
    intro u huV₁
    by_contra hu_not
    have hsub : A₁ ⊆ V₁.erase u :=
      fun z hz ↦ Finset.mem_erase.mpr ⟨fun hzu ↦ hu_not (hzu ▸ hz), hA₁ hz⟩
    have hle' : A₁.card ≤ k₁ - 1 :=
      card_le_of_indep_cliqueCoverable G A₁ hA₁ind
        (cliqueCoverable_mono hsub (herase₁ u huV₁).1)
    omega
  have hind₂_tight : ∀ A₂ : Finset (Fin n), A₂ ⊆ V₂ → IsIndepSet G A₂ →
      A₂.card ≤ k₂ ∧ (A₂.card = k₂ → A₂ = V₂) := by
    intro A₂ hA₂ hA₂ind
    have hle : A₂.card ≤ k₂ :=
      card_le_of_indep_cliqueCoverable G A₂ hA₂ind (cliqueCoverable_mono hA₂ hk₂_cov)
    refine ⟨hle, fun heq ↦ ?_⟩
    apply Finset.Subset.antisymm hA₂
    intro w hwV₂
    by_contra hw_not
    have hsub : A₂ ⊆ V₂.erase w :=
      fun z hz ↦ Finset.mem_erase.mpr ⟨fun hzw ↦ hw_not (hzw ▸ hz), hA₂ hz⟩
    have hle' : A₂.card ≤ k₂ - 1 :=
      card_le_of_indep_cliqueCoverable G A₂ hA₂ind
        (cliqueCoverable_mono hsub (herase₂ w hwV₂))
    omega
  exact critical_partition_false G hq hfq1 hcrit hV₁ne hV₂ne hdisj huniv hno_edge hsum_eq
    hk₁_pos hk₂_pos hind₁_tight hind₂_tight

end ChoeJung2502

end
