/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import LeanPool.CompleteMultipartiteListPacking.Defs
public import LeanPool.CompleteMultipartiteListPacking.MultipartitePacking
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.FinCases

/-! # Choosability of complete multipartite graphs with two- and three-vertex parts -/

@[expose] public section

namespace CambieBatenburgDaviesKang230301246

/-! ### General Helpers for Choosability on Complete Multipartite Graphs -/

/-- `G` admits a proper list-coloring from a specific list assignment `L`. -/
def ChoosableFrom {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) : Prop :=
  ∃ c : V → ℕ, IsProperListColoring G L c

lemma choosableFrom_perm {V P : Type*} {partOf : V → P} (σ : V ≃ V)
    (hσ : ∀ v, partOf (σ v) = partOf v) {L : V → Finset ℕ}
    (hc : ChoosableFrom (completeMultipartite partOf) (fun v ↦ L (σ v))) :
    ChoosableFrom (completeMultipartite partOf) L := by
  obtain ⟨c', hmem', hadj'⟩ := hc
  refine ⟨fun v ↦ c' (σ.symm v), fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · simpa using hmem' (σ.symm v)
  · apply hadj'
    change partOf (σ.symm u) ≠ partOf (σ.symm v)
    intro heq
    have h1 := hσ (σ.symm u)
    have h2 := hσ (σ.symm v)
    simp only [Equiv.apply_symm_apply] at h1 h2
    exact huv (h1.trans (heq.trans h2.symm))

lemma elim_part {V V' P : Type*} (partOf : V → P) (p₀ : P) (c₀ : ℕ)
    (f : V' → V) (g : ∀ v : V, partOf v ≠ p₀ → V')
    (hfg : ∀ (v : V) (hv : partOf v ≠ p₀), f (g v hv) = v)
    {L : V → Finset ℕ}
    (hc₀ : ∀ v : V, partOf v = p₀ → c₀ ∈ L v)
    (hrem : ChoosableFrom (completeMultipartite (fun w : V' ↦ partOf (f w)))
      (fun w ↦ (L (f w)).erase c₀)) :
    ChoosableFrom (completeMultipartite partOf) L := by
  classical
  obtain ⟨c', hmem', hadj'⟩ := hrem
  let c : V → ℕ := fun v ↦ if hv : partOf v = p₀ then c₀ else c' (g v hv)
  refine ⟨c, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · dsimp only [c]
    split_ifs with hv
    · exact hc₀ v hv
    · have hm := hmem' (g v hv)
      dsimp only at hm
      rw [hfg v hv] at hm
      exact Finset.erase_subset _ _ hm
  · dsimp only [c]
    by_cases hu : partOf u = p₀ <;> by_cases hv : partOf v = p₀
    · exfalso; exact huv (hu.trans hv.symm)
    · simp only [hu, hv, ↓reduceDIte]
      exact Ne.symm (Finset.mem_erase.mp (hmem' (g v hv))).1
    · simp only [hu, hv, ↓reduceDIte]
      exact (Finset.mem_erase.mp (hmem' (g u hu))).1
    · simp only [hu, hv, ↓reduceDIte]
      apply hadj'
      change partOf (f (g u hu)) ≠ partOf (f (g v hv))
      rw [hfg u hu, hfg v hv]
      exact huv

/-- Index the left summand first and the right summand after it. -/
def sumFinEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨a + j.val, by omega⟩
  invFun k := if hk : k.val < a then .inl ⟨k.val, hk⟩ else .inr ⟨k.val - a, by omega⟩
  left_inv := by
    rintro (i | j)
    · dsimp only
      have hi : i.val < a := i.isLt
      simp only [hi, ↓reduceDIte]
    · dsimp only
      have hj : ¬ (a + j.val < a) := by omega
      simp only [hj, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
  right_inv := by
    intro k
    dsimp only
    split_ifs with hk
    · ext; rfl
    · ext; dsimp only; omega

/-- Include an index in `Fin (k + 1)` by skipping the position `i`. -/
def finInsert {k : ℕ} (i : Fin (k + 1)) (y : Fin k) : Fin (k + 1) :=
  if y.val < i.val then ⟨y.val, by omega⟩ else ⟨y.val + 1, by omega⟩

/-- Reindex the complement of `i` in `Fin (k + 1)` as `Fin k`. -/
def finRemove {k : ℕ} (i : Fin (k + 1)) (x : Fin (k + 1)) (hx : x ≠ i) : Fin k :=
  if h : x.val < i.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have := x.isLt
    have : x.val ≠ i.val := fun heq ↦ hx (Fin.ext heq)
    omega⟩

lemma finInsert_finRemove {k : ℕ} (i x : Fin (k + 1)) (hx : x ≠ i) :
    finInsert i (finRemove i x hx) = x := by
  have hne : x.val ≠ i.val := fun heq ↦ hx (Fin.ext heq)
  have hrem_val : (finRemove i x hx).val = if x.val < i.val then x.val else x.val - 1 := by
    dsimp only [finRemove]
    split_ifs <;> rfl
  ext
  dsimp only [finInsert]
  split_ifs with h1 <;> simp only <;> rw [hrem_val] at h1 ⊢ <;> split_ifs at h1 ⊢ <;> omega

lemma finInsert_injective {k : ℕ} (i : Fin (k + 1)) : Function.Injective (finInsert i) := by
  intro y₁ y₂ heq
  have hval := congrArg Fin.val heq
  dsimp only [finInsert] at hval
  split_ifs at hval <;> simp only at hval <;> ext <;> omega

lemma finRemove_injective {k : ℕ} (i x₁ x₂ : Fin (k + 1)) (hx₁ : x₁ ≠ i) (hx₂ : x₂ ≠ i)
    (heq : finRemove i x₁ hx₁ = finRemove i x₂ hx₂) : x₁ = x₂ := by
  rw [← finInsert_finRemove i x₁ hx₁, ← finInsert_finRemove i x₂ hx₂, heq]

lemma card_le_card_erase_add_one (S : Finset ℕ) (c : ℕ) : S.card ≤ (S.erase c).card + 1 := by
  by_cases hc : c ∈ S
  · rw [Finset.card_erase_of_mem hc]
    omega
  · have hsub : S ⊆ S.erase c := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hc (heq ▸ hx), hx⟩
    have hle := Finset.card_le_card hsub
    omega

lemma card_erase_eq_of_not_mem {S : Finset ℕ} {c : ℕ} (hc : c ∉ S) :
    (S.erase c).card = S.card := by
  apply le_antisymm (Finset.card_le_card (Finset.erase_subset c S))
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_erase.mpr ⟨fun heq ↦ hc (heq ▸ hx), hx⟩

lemma card_union3_add_inter {A B C : Finset ℕ} (hdisj3 : ∀ x, ¬ (x ∈ A ∧ x ∈ B ∧ x ∈ C)) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) C
  have hd : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h0 : ((A ∩ C) ∩ (B ∩ C)).card = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    simp only [Finset.mem_inter] at hx
    exact hdisj3 x ⟨hx.1.1, hx.2.1, hx.1.2⟩
  rw [hd] at h2
  rw [h0] at h3
  omega

/-! ### Choosability of complete multipartite graphs with two-vertex parts

This is the Erdős–Rubin–Taylor choosability result as restated in Lemma 2.1 of the initial
release note linked in `formalization.yaml`.
-/

theorem choosable_k2n :
    ∀ (n : ℕ) {L : Fin n × Fin 2 → Finset ℕ},
      (∀ v, n ≤ (L v).card) →
      ChoosableFrom (completeMultipartite Prod.fst) L := by
  intro n
  induction n with
  | zero =>
    intro L _
    exact ⟨fun v ↦ Fin.elim0 v.1, fun v ↦ Fin.elim0 v.1, fun u _ _ ↦ Fin.elim0 u.1⟩
  | succ n ih =>
    intro L hL
    by_cases hex : ∃ i : Fin (n + 1), (L (i, 0) ∩ L (i, 1)).Nonempty
    · obtain ⟨i, c₀, hc₀⟩ := hex
      rw [Finset.mem_inter] at hc₀
      refine elim_part Prod.fst i c₀
        (fun w : Fin n × Fin 2 ↦ (finInsert i w.1, w.2))
        (fun v hv ↦ (finRemove i v.1 hv, v.2))
        (fun v hv ↦ Prod.ext (finInsert_finRemove i v.1 hv) rfl)
        ?_ ?_
      · rintro ⟨x, b⟩ rfl
        have hb := b.isLt
        by_cases hb0 : b.val = 0
        · have hbe : b = 0 := Fin.ext hb0
          subst hbe; exact hc₀.1
        · have hbe : b = 1 := Fin.ext (by omega)
          subst hbe; exact hc₀.2
      · have hL' : ∀ w : Fin n × Fin 2, n ≤ ((L (finInsert i w.1, w.2)).erase c₀).card := by
          intro w
          have h1 := hL (finInsert i w.1, w.2)
          have h2 := card_le_card_erase_add_one (L (finInsert i w.1, w.2)) c₀
          omega
        obtain ⟨c', hmem', hadj'⟩ := ih hL'
        refine ⟨c', hmem', fun u v huv ↦ hadj' ?_⟩
        change u.1 ≠ v.1
        intro heq
        exact huv (congrArg (finInsert i) heq)
    · classical
      have hdisj : ∀ i : Fin (n + 1), Disjoint (L (i, 0)) (L (i, 1)) := by
        intro i
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        exact hex ⟨i, x, Finset.mem_inter.mpr ⟨hx0, hx1⟩⟩
      have hHall : ∀ s : Finset (Fin (n + 1) × Fin 2), s.card ≤ (s.biUnion L).card := by
        intro s
        by_cases hs0 : s.card = 0
        · omega
        · by_cases hle : s.card ≤ n + 1
          · obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
            calc s.card ≤ n + 1 := hle
              _ ≤ (L w).card := hL w
              _ ≤ (s.biUnion L).card := Finset.card_le_card (Finset.subset_biUnion_of_mem L hw)
          · have hex_both : ∃ i : Fin (n + 1), (i, 0) ∈ s ∧ (i, 1) ∈ s := by
              by_contra hnb
              have hinj : Function.Injective (fun u : s ↦ u.1.1) := by
                rintro ⟨⟨i₁, b₁⟩, h₁⟩ ⟨⟨i₂, b₂⟩, h₂⟩ heq
                dsimp only at heq
                subst heq
                by_cases hb : b₁ = b₂
                · subst hb; rfl
                · exfalso
                  have hb1 := b₁.isLt
                  have hb2 := b₂.isLt
                  have hne_val : b₁.val ≠ b₂.val := fun h ↦ hb (Fin.ext h)
                  by_cases hb10 : b₁.val = 0
                  · have e1 : b₁ = 0 := Fin.ext hb10
                    have e2 : b₂ = 1 := Fin.ext (by omega)
                    subst e1; subst e2
                    exact hnb ⟨i₁, h₁, h₂⟩
                  · have e1 : b₁ = 1 := Fin.ext (by omega)
                    have e2 : b₂ = 0 := Fin.ext (by omega)
                    subst e1; subst e2
                    exact hnb ⟨i₁, h₂, h₁⟩
              have hcard := Fintype.card_le_of_injective _ hinj
              simp only [Fintype.card_coe, Fintype.card_fin] at hcard
              omega
            obtain ⟨i, hi0, hi1⟩ := hex_both
            have hsub : L (i, 0) ∪ L (i, 1) ⊆ s.biUnion L := by
              intro x hx
              rcases Finset.mem_union.mp hx with hx0 | hx1
              · exact Finset.mem_biUnion.mpr ⟨(i, 0), hi0, hx0⟩
              · exact Finset.mem_biUnion.mpr ⟨(i, 1), hi1, hx1⟩
            have hs_max : s.card ≤ 2 * (n + 1) := by
              have hc := s.card_le_univ
              simp only [Fintype.card_prod, Fintype.card_fin] at hc
              omega
            have hunion : 2 * (n + 1) ≤ (L (i, 0) ∪ L (i, 1)).card := by
              rw [Finset.card_union_of_disjoint (hdisj i)]
              have h0 := hL (i, 0)
              have h1 := hL (i, 1)
              omega
            exact (hs_max.trans hunion).trans (Finset.card_le_card hsub)
      obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hHall
      refine ⟨f, hfmem, fun u v huv ↦ hfinj.ne (fun heq ↦ huv (congrArg Prod.fst heq))⟩

/-! ### Phase 3 Case 1 (`m' + 2 ≤ d'`): Coloring via `K_{2*(m'+d')}` + Greedy Extension -/

lemma phase3_case1 {M m' d' : ℕ} (h10 : 10 * d' ≤ M + 16) (hm' : m' + 2 ≤ d')
    {L : GmdVert m' d' → Finset ℕ}
    (hL : ∀ v, m' + d' ≤ (L v).card)
    (hsum3 : ∀ j : Fin d',
      M + 2 * m' + 3 * d' ≤
        (L (.inr (j, 0))).card + (L (.inr (j, 1))).card + (L (.inr (j, 2))).card) :
    ChoosableFrom (gmdGraph m' d') L := by
  -- Permute each 3-part so vertex (j, 2) has the largest list
  let maxIdx : Fin d' → Fin 3 := fun j ↦
    if (L (.inr (j, 1))).card ≤ (L (.inr (j, 0))).card ∧
        (L (.inr (j, 2))).card ≤ (L (.inr (j, 0))).card then 0
    else if (L (.inr (j, 2))).card ≤ (L (.inr (j, 1))).card then 1
    else 2
  have hmax3 : ∀ j : Fin d', 2 * m' + 3 * d' ≤ (L (.inr (j, maxIdx j))).card + 2 := by
    intro j
    have hs := hsum3 j
    have h3 : (L (.inr (j, 0))).card + (L (.inr (j, 1))).card + (L (.inr (j, 2))).card ≤
        3 * (L (.inr (j, maxIdx j))).card := by
      dsimp only [maxIdx]
      split_ifs <;> omega
    omega
  let σ : GmdVert m' d' ≃ GmdVert m' d' :=
    Equiv.sumCongr (Equiv.refl _)
      { toFun := fun ⟨j, b⟩ ↦ (j, Equiv.swap (maxIdx j) 2 b)
        invFun := fun ⟨j, b⟩ ↦ (j, Equiv.swap (maxIdx j) 2 b)
        left_inv := fun ⟨j, b⟩ ↦ by simp
        right_inv := fun ⟨j, b⟩ ↦ by simp }
  refine choosableFrom_perm σ (fun v ↦ by rcases v with ⟨i, b⟩ | ⟨j, b⟩ <;> rfl) ?_
  let L' : GmdVert m' d' → Finset ℕ := fun v ↦ L (σ v)
  have hL' : ∀ v, m' + d' ≤ (L' v).card := fun v ↦ hL (σ v)
  have hz_card : ∀ j : Fin d', 2 * m' + 3 * d' ≤ (L' (.inr (j, 2))).card + 2 := by
    intro j
    dsimp only [L', σ, Equiv.sumCongr_apply, Sum.map_inr]
    change 2 * m' + 3 * d' ≤ (L (.inr (j, Equiv.swap (maxIdx j) 2 2))).card + 2
    rw [Equiv.swap_apply_right]
    exact hmax3 j
  -- Color the K_{2*(m' + d')} subgraph excluding {.inr (j, 2)}
  let eSum := sumFinEquiv m' d'
  let emb2 : Fin (m' + d') × Fin 2 → GmdVert m' d' := fun ⟨k, b⟩ ↦
    match eSum.symm k with
    | .inl i => .inl (i, b)
    | .inr j => .inr (j, ⟨b.val, by omega⟩)
  obtain ⟨cBase, hcBase_mem, hcBase_adj⟩ :=
    choosable_k2n (m' + d') (L := fun w ↦ L' (emb2 w)) (fun w ↦ hL' (emb2 w))
  let φ : GmdVert m' d' → ℕ
    | .inl (i, b) => cBase (eSum (.inl i), b)
    | .inr (j, b) => if hb : b.val < 2 then cBase (eSum (.inr j), ⟨b.val, hb⟩) else 0
  have hφ_emb : ∀ u : GmdVert m' d', (∀ j : Fin d', u ≠ .inr (j, 2)) →
      ∃ w : Fin (m' + d') × Fin 2, emb2 w = u ∧ φ u = cBase w ∧ w.1 = eSum (gmdPart u) := by
    rintro (⟨i, b⟩ | ⟨j, b⟩) hu
    · refine ⟨(eSum (.inl i), b), ?_, rfl, rfl⟩
      dsimp only [emb2]
      rw [Equiv.symm_apply_apply]
    · have hb2 : b.val < 2 := by
        have := b.isLt
        have : b.val ≠ 2 := fun heq ↦ hu j (congrArg (fun x ↦ Sum.inr (j, x)) (Fin.ext heq))
        omega
      refine ⟨(eSum (.inr j), ⟨b.val, hb2⟩), ?_, ?_, rfl⟩
      · dsimp only [emb2]
        rw [Equiv.symm_apply_apply]
      · dsimp only [φ]
        simp only [hb2, ↓reduceDIte]
  -- Greedily extend to .inr (j, 2) for j = 0, ..., d' - 1
  have hgreedy : ∀ t ≤ d', ∃ ψ : Fin d' → ℕ,
      (∀ j : Fin d', j.val < t → ψ j ∈ L' (.inr (j, 2))) ∧
      (∀ j : Fin d', j.val < t → ∀ u : GmdVert m' d',
        (∀ j' : Fin d', u ≠ .inr (j', 2)) → gmdPart u ≠ .inr j → ψ j ≠ φ u) ∧
      (∀ j₁ j₂ : Fin d', j₁.val < t → j₂.val < t → j₁ ≠ j₂ → ψ j₁ ≠ ψ j₂) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨fun _ ↦ 0, fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ _ h ↦ by omega⟩
    | succ t ih =>
      obtain ⟨ψ, hψ_mem, hψ_φ, hψ_disj⟩ := ih (by omega)
      let j₀ : Fin d' := ⟨t, ht⟩
      let cur : GmdVert m' d' → ℕ
        | .inl p => φ (.inl p)
        | .inr (j, b) => if b = 2 then ψ j else φ (.inr (j, b))
      let N₀ : Finset (GmdVert m' d') := Finset.univ.filter (fun v ↦ gmdPart v ≠ .inr j₀)
      have hN₀_card : N₀.card + 3 ≤ 2 * m' + 3 * d' := by
        let T₀ : Finset (GmdVert m' d') :=
          (Finset.univ : Finset (Fin 3)).image (fun b ↦ (Sum.inr (j₀, b) : GmdVert m' d'))
        have hT₀_inj : Function.Injective (fun b : Fin 3 ↦ (Sum.inr (j₀, b) : GmdVert m' d')) := by
          intro b₁ b₂ heq
          injection heq with hp
          exact (Prod.mk.inj hp).2
        have hT₀_card : T₀.card = 3 := by
          dsimp only [T₀]
          rw [Finset.card_image_of_injective _ hT₀_inj, Finset.card_univ, Fintype.card_fin]
        have hdisj_NT : Disjoint N₀ T₀ := by
          rw [Finset.disjoint_left]
          intro v hvN hvT
          have hneq := (Finset.mem_filter.mp hvN).2
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hvT
          exact hneq rfl
        have hub := (N₀ ∪ T₀).card_le_univ
        rw [Finset.card_union_of_disjoint hdisj_NT, hT₀_card] at hub
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hub
        omega
      have hlt_card : (N₀.image cur).card < (L' (.inr (j₀, 2))).card := by
        have h1 : (N₀.image cur).card ≤ N₀.card := Finset.card_image_le
        have h2 := hz_card j₀
        omega
      have hpos : 0 < (L' (.inr (j₀, 2)) \ N₀.image cur).card := by
        rw [Finset.card_sdiff]
        have hcap : (N₀.image cur ∩ L' (.inr (j₀, 2))).card ≤ (N₀.image cur).card :=
          Finset.card_le_card Finset.inter_subset_left
        omega
      obtain ⟨c_new, hc_new⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff] at hc_new
      let ψ' : Fin d' → ℕ := fun j ↦ if j = j₀ then c_new else ψ j
      refine ⟨ψ', ?_, ?_, ?_⟩
      · intro j hj
        dsimp only [ψ']
        split_ifs with hjj
        · subst hjj; exact hc_new.1
        · have : j.val ≠ t := fun h ↦ hjj (Fin.ext h)
          exact hψ_mem j (by omega)
      · intro j hj u hu_not2 hu_part
        dsimp only [ψ']
        split_ifs with hjj
        · subst hjj
          intro heq
          have hu_N : u ∈ N₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_part⟩
          have hcur_u : cur u = φ u := by
            rcases u with ⟨i, b⟩ | ⟨j', b⟩
            · rfl
            · dsimp only [cur]
              have hb2 : b ≠ 2 := fun hb ↦ hu_not2 j' (congrArg (fun x ↦ Sum.inr (j', x)) hb)
              simp only [hb2, ↓reduceIte]
          exact hc_new.2 (Finset.mem_image.mpr ⟨u, hu_N, hcur_u.trans heq.symm⟩)
        · have : j.val ≠ t := fun h ↦ hjj (Fin.ext h)
          exact hψ_φ j (by omega) u hu_not2 hu_part
      · intro j₁ j₂ hj₁ hj₂ hne
        dsimp only [ψ']
        by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀
        · exfalso; exact hne (h1.trans h2.symm)
        · simp only [h1, h2, ↓reduceIte]
          intro heq
          have hv_N : (Sum.inr (j₂, 2) : GmdVert m' d') ∈ N₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ h2 (Sum.inr.inj h)⟩
          have hcur_v : cur (.inr (j₂, 2)) = ψ j₂ := by simp [cur]
          exact hc_new.2 (Finset.mem_image.mpr ⟨.inr (j₂, 2), hv_N, hcur_v.trans heq.symm⟩)
        · simp only [h1, h2, ↓reduceIte]
          intro heq
          have hv_N : (Sum.inr (j₁, 2) : GmdVert m' d') ∈ N₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ h1 (Sum.inr.inj h)⟩
          have hcur_v : cur (.inr (j₁, 2)) = ψ j₁ := by simp [cur]
          exact hc_new.2 (Finset.mem_image.mpr ⟨.inr (j₁, 2), hv_N, hcur_v.trans heq⟩)
        · simp only [h1, h2, ↓reduceIte]
          have h1t : j₁.val ≠ t := fun h ↦ h1 (Fin.ext h)
          have h2t : j₂.val ≠ t := fun h ↦ h2 (Fin.ext h)
          exact hψ_disj j₁ j₂ (by omega) (by omega) hne
  obtain ⟨ψ, hψ_mem, hψ_φ, hψ_disj⟩ := hgreedy d' (le_refl d')
  let cFinal : GmdVert m' d' → ℕ
    | .inl p => φ (.inl p)
    | .inr (j, b) => if b = 2 then ψ j else φ (.inr (j, b))
  have hcFinal_eq : ∀ v : GmdVert m' d',
      (∃ j : Fin d', v = .inr (j, 2) ∧ cFinal v = ψ j) ∨
      ((∀ j : Fin d', v ≠ .inr (j, 2)) ∧ cFinal v = φ v) := by
    rintro (⟨i, b⟩ | ⟨j, b⟩)
    · right
      refine ⟨?_, rfl⟩
      intro _ h
      nomatch h
    · by_cases hb : b = 2
      · subst hb
        left
        exact ⟨j, rfl, by simp [cFinal]⟩
      · right
        refine ⟨fun j' h ↦ ?_, by simp [cFinal, hb]⟩
        injection h with h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact hb rfl
  refine ⟨cFinal, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases hcFinal_eq v with ⟨j, rfl, hcv⟩ | ⟨hv_not2, hcv⟩
    · rw [hcv]
      exact hψ_mem j j.isLt
    · obtain ⟨w, hw_emb, hw_φ, _⟩ := hφ_emb v hv_not2
      rw [hcv, hw_φ, ← hw_emb]
      exact hcBase_mem w
  · rcases hcFinal_eq u with ⟨j₁, rfl, hcu⟩ | ⟨hu_not2, hcu⟩ <;>
      rcases hcFinal_eq v with ⟨j₂, rfl, hcv⟩ | ⟨hv_not2, hcv⟩
    · rw [hcu, hcv]
      have hne_j : j₁ ≠ j₂ := fun h ↦ huv (by subst h; rfl)
      exact hψ_disj j₁ j₂ j₁.isLt j₂.isLt hne_j
    · rw [hcu, hcv]
      exact hψ_φ j₁ j₁.isLt v hv_not2 huv.symm
    · rw [hcu, hcv]
      exact Ne.symm (hψ_φ j₂ j₂.isLt u hu_not2 huv)
    · obtain ⟨w₁, _, hw₁_φ, hw₁_k⟩ := hφ_emb u hu_not2
      obtain ⟨w₂, _, hw₂_φ, hw₂_k⟩ := hφ_emb v hv_not2
      rw [hcu, hcv, hw₁_φ, hw₂_φ]
      apply hcBase_adj
      change w₁.1 ≠ w₂.1
      rw [hw₁_k, hw₂_k]
      exact fun heq ↦ huv (eSum.injective heq)

private def active {m' d' : ℕ} (isMerged : Fin d' → Bool) : GmdVert m' d' → Bool
  | .inl _ => true
  | .inr (j, b) => !(isMerged j && decide (b = 1))

private def mergedList {m' d' : ℕ} (isMerged : Fin d' → Bool)
    (L' : GmdVert m' d' → Finset ℕ) : GmdVert m' d' → Finset ℕ
  | .inl p => L' (.inl p)
  | .inr (j, b) =>
      if isMerged j && decide (b = 0) then L' (.inr (j, 0)) ∩ L' (.inr (j, 1))
      else L' (.inr (j, b))

private lemma hall_of_sparse_two_parts
    {m' d' : ℕ} {L' : GmdVert m' d' → Finset ℕ} {isMerged : Fin d' → Bool}
    (hL' : ∀ v, m' + d' ≤ (L' v).card)
    (hdisj3' : ∀ (j : Fin d') (x : ℕ),
      ¬ (x ∈ L' (.inr (j, 0)) ∧ x ∈ L' (.inr (j, 1)) ∧ x ∈ L' (.inr (j, 2))))
    (hmerged_ge : ∀ {j : Fin d'}, isMerged j = true →
      d' ≤ (L' (.inr (j, 0)) ∩ L' (.inr (j, 1))).card)
    (hunmerged_lt : ∀ {j : Fin d'}, isMerged j = false →
      ∀ (a b : Fin 3), a ≠ b → (L' (.inr (j, a)) ∩ L' (.inr (j, b))).card < d')
    (hm' : d' ≤ m' + 1)
    (s' : Finset (GmdVert m' d')) (hs0 : s'.card ≠ 0)
    (hs'_act : ∀ v ∈ s', active isMerged v = true)
    (miss3 : Fin d' → Fin 3) (hmiss3 : ∀ j, .inr (j, miss3 j) ∉ s')
    (hsub2 : ¬ ∃ i : Fin m', .inl (i, 0) ∈ s' ∧ .inl (i, 1) ∈ s') :
    s'.card ≤ (s'.biUnion (mergedList isMerged L')).card := by
  classical
  let LStarRaw := mergedList isMerged L'
  have hle1_2 : ∀ (i : Fin m') (b₁ b₂ : Fin 2),
      .inl (i, b₁) ∈ s' → .inl (i, b₂) ∈ s' → b₁ = b₂ := by
    intro i b₁ b₂ h₁ h₂
    by_contra hne
    have hb1 := b₁.isLt
    have hb2 := b₂.isLt
    have hne_val : b₁.val ≠ b₂.val := fun h ↦ hne (Fin.ext h)
    by_cases hb10 : b₁.val = 0
    · have e1 : b₁ = 0 := Fin.ext hb10
      have e2 : b₂ = 1 := Fin.ext (by omega)
      subst e1; subst e2
      exact hsub2 ⟨i, h₁, h₂⟩
    · have e1 : b₁ = 1 := Fin.ext (by omega)
      have e2 : b₂ = 0 := Fin.ext (by omega)
      subst e1; subst e2
      exact hsub2 ⟨i, h₂, h₁⟩
  have hs'_le_m2d : s'.card ≤ m' + 2 * d' := by
    let f34 : s' → Fin m' ⊕ (Fin d' × Fin 2) := fun u ↦
      match hv : u.1 with
      | .inl (i, _) => .inl i
      | .inr (j, b) =>
          .inr (j, finRemove (miss3 j) b
            (fun heq ↦ hmiss3 j (heq ▸ hv ▸ u.2)))
    have hf34_inj : Function.Injective f34 := by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      rcases v₁ with ⟨i₁, b₁⟩ | ⟨j₁, b₁⟩ <;> rcases v₂ with ⟨i₂, b₂⟩ | ⟨j₂, b₂⟩
      · dsimp only [f34] at heq
        injection heq with hi
        subst hi
        have hb := hle1_2 i₁ b₁ b₂ hv₁ hv₂
        subst hb
        rfl
      · dsimp only [f34] at heq; nomatch heq
      · dsimp only [f34] at heq; nomatch heq
      · dsimp only [f34] at heq
        injection heq with hp
        obtain ⟨rfl, hrem⟩ := Prod.mk.inj hp
        have hb_eq := finRemove_injective (miss3 j₁) b₁ b₂ _ _ hrem
        subst hb_eq
        rfl
    have hc := Fintype.card_le_of_injective f34 hf34_inj
    simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
    omega
  -- Subcases 3 & 4: s' contains 2 distinct elements of some 3-part j
  by_cases hsub34 : ∃ (j : Fin d') (a b : Fin 3),
      a ≠ b ∧ .inr (j, a) ∈ s' ∧ .inr (j, b) ∈ s'
  · obtain ⟨j, a, b, hab, ha, hb⟩ := hsub34
    cases hm_bool : isMerged j
    · -- Subcase 3: unmerged 3-part j
      have hraw_a : LStarRaw (.inr (j, a)) = L' (.inr (j, a)) := by
        simp [LStarRaw, mergedList, hm_bool]
      have hraw_b : LStarRaw (.inr (j, b)) = L' (.inr (j, b)) := by
        simp [LStarRaw, mergedList, hm_bool]
      have hsub_u : L' (.inr (j, a)) ∪ L' (.inr (j, b)) ⊆ s'.biUnion LStarRaw := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxa | hxb
        · exact Finset.mem_biUnion.mpr ⟨.inr (j, a), ha, by rwa [hraw_a]⟩
        · exact Finset.mem_biUnion.mpr ⟨.inr (j, b), hb, by rwa [hraw_b]⟩
      have hu_inter := Finset.card_union_add_card_inter (L' (.inr (j, a))) (L' (.inr (j, b)))
      have hinter_lt := hunmerged_lt hm_bool a b hab
      have hca := hL' (.inr (j, a))
      have hcb := hL' (.inr (j, b))
      have hu_ge : m' + 2 * d' ≤ (L' (.inr (j, a)) ∪ L' (.inr (j, b))).card := by omega
      exact (hs'_le_m2d.trans hu_ge).trans (Finset.card_le_card hsub_u)
    · -- Subcase 4: merged 3-part j (active elements are 0 and 2)
      have ha_act := hs'_act (.inr (j, a)) ha
      have hb_act := hs'_act (.inr (j, b)) hb
      dsimp only [active] at ha_act hb_act
      rw [hm_bool] at ha_act hb_act
      have ha_ne1 : a ≠ 1 := by
        intro he1; subst he1; revert ha_act; decide
      have hb_ne1 : b ≠ 1 := by
        intro he1; subst he1; revert hb_act; decide
      have h02 : .inr (j, 0) ∈ s' ∧ .inr (j, 2) ∈ s' := by
        fin_cases a <;> fin_cases b
        · exfalso; exact hab rfl
        · exfalso; exact hb_ne1 rfl
        · exact ⟨ha, hb⟩
        · exfalso; exact ha_ne1 rfl
        · exfalso; exact ha_ne1 rfl
        · exfalso; exact ha_ne1 rfl
        · exact ⟨hb, ha⟩
        · exfalso; exact hb_ne1 rfl
        · exfalso; exact hab rfl
      let A := LStarRaw (.inr (j, 0))
      let B := LStarRaw (.inr (j, 2))
      have hA_eq : A = L' (.inr (j, 0)) ∩ L' (.inr (j, 1)) := by
        dsimp only [A, LStarRaw, mergedList]
        rw [hm_bool]
        rfl
      have hB_eq : B = L' (.inr (j, 2)) := by
        dsimp only [B, LStarRaw, mergedList]
        have hd20 : decide ((2 : Fin 3) = 0) = false := by decide
        rw [hd20, Bool.and_false]
        rfl
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left, hA_eq, hB_eq]
        intro x hx01 hx2
        rw [Finset.mem_inter] at hx01
        exact hdisj3' j x ⟨hx01.1, hx01.2, hx2⟩
      have hsub_u : A ∪ B ⊆ s'.biUnion LStarRaw := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxA | hxB
        · exact Finset.mem_biUnion.mpr ⟨.inr (j, 0), h02.1, hxA⟩
        · exact Finset.mem_biUnion.mpr ⟨.inr (j, 2), h02.2, hxB⟩
      have hA_card : d' ≤ A.card := by rw [hA_eq]; exact hmerged_ge hm_bool
      have hB_card : m' + d' ≤ B.card := by rw [hB_eq]; exact hL' (.inr (j, 2))
      have hu_ge : m' + 2 * d' ≤ (A ∪ B).card := by
        rw [Finset.card_union_of_disjoint hAB_disj]
        omega
      exact (hs'_le_m2d.trans hu_ge).trans (Finset.card_le_card hsub_u)
  · -- Subcases 5 & 6: at most 1 element per part across all m' + d' parts
    have hs'_le_md : s'.card ≤ m' + d' := by
      have hinj_part : Function.Injective (fun u : s' ↦ gmdPart u.1) := by
        rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
        rcases v₁ with ⟨i₁, b₁⟩ | ⟨j₁, b₁⟩ <;> rcases v₂ with ⟨i₂, b₂⟩ | ⟨j₂, b₂⟩
        · dsimp only [gmdPart] at heq
          injection heq with hi
          subst hi
          have hb := hle1_2 i₁ b₁ b₂ hv₁ hv₂
          subst hb
          rfl
        · dsimp only [gmdPart] at heq; nomatch heq
        · dsimp only [gmdPart] at heq; nomatch heq
        · dsimp only [gmdPart] at heq
          injection heq with hj
          subst hj
          by_cases hb : b₁ = b₂
          · subst hb; rfl
          · exfalso; exact hsub34 ⟨j₁, b₁, b₂, hb, hv₁, hv₂⟩
      have hc := Fintype.card_le_of_injective _ hinj_part
      simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin] at hc
      omega
    by_cases hsub5 : ∃ v ∈ s', m' + d' ≤ (LStarRaw v).card
    · -- Subcase 5
      obtain ⟨v, hv, hvc⟩ := hsub5
      exact (hs'_le_md.trans hvc).trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem LStarRaw hv))
    · -- Subcase 6: every element of s' is a merged super-vertex .inr (j, 0)
      have hall_merged : ∀ v ∈ s', ∃ j : Fin d', isMerged j = true ∧ v = .inr (j, 0) := by
        intro v hv
        have hnot : ¬ (m' + d' ≤ (LStarRaw v).card) := fun h ↦ hsub5 ⟨v, hv, h⟩
        rcases v with ⟨i, b⟩ | ⟨j, b⟩
        · exfalso; exact hnot (hL' (.inl (i, b)))
        · dsimp only [LStarRaw, mergedList] at hnot
          cases hmj : isMerged j
          · exfalso
            simp only [hmj, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnot
            exact hnot (hL' (.inr (j, b)))
          · by_cases hb0 : b = 0
            · exact ⟨j, hmj, congrArg (fun x ↦ Sum.inr (j, x)) hb0⟩
            · exfalso
              simp only [hmj, hb0, decide_false, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte] at hnot
              exact hnot (hL' (.inr (j, b)))
      choose jOf hj_merged hj_eq using hall_merged
      have hs'_le_d : s'.card ≤ d' := by
        have hinj_d : Function.Injective (fun u : s' ↦ jOf u.1 u.2) := by
          rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
          dsimp only at heq
          have e1 := hj_eq v₁ hv₁
          have e2 := hj_eq v₂ hv₂
          rw [heq] at e1
          exact Subtype.ext (e1.trans e2.symm)
        have hc := Fintype.card_le_of_injective _ hinj_d
        simpa [Fintype.card_coe, Fintype.card_fin] using hc
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
      have hm₀ := hj_merged v₀ hv₀
      have he₀ := hj_eq v₀ hv₀
      have hv₀_card : d' ≤ (LStarRaw v₀).card := by
        rw [he₀]
        dsimp only [LStarRaw, mergedList]
        rw [hm₀]
        exact hmerged_ge hm₀
      exact (hs'_le_d.trans hv₀_card).trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem LStarRaw hv₀))

private lemma hall_for_merged_lists {M : ℕ}
    {m' d' : ℕ} {L' : GmdVert m' d' → Finset ℕ} {isMerged : Fin d' → Bool}
    (hL' : ∀ v, m' + d' ≤ (L' v).card)
    (hdisj3' : ∀ (j : Fin d') (x : ℕ),
      ¬ (x ∈ L' (.inr (j, 0)) ∧ x ∈ L' (.inr (j, 1)) ∧ x ∈ L' (.inr (j, 2))))
    (hmerged_ge : ∀ {j : Fin d'}, isMerged j = true →
      d' ≤ (L' (.inr (j, 0)) ∩ L' (.inr (j, 1))).card)
    (hunmerged_lt : ∀ {j : Fin d'}, isMerged j = false →
      ∀ (a b : Fin 3), a ≠ b → (L' (.inr (j, a)) ∩ L' (.inr (j, b))).card < d')
    (h10 : 10 * d' ≤ M + 16) (hm' : d' ≤ m' + 1)
    (hsum3' : ∀ j : Fin d',
      M + 2 * m' + 3 * d' ≤
        (L' (.inr (j, 0))).card + (L' (.inr (j, 1))).card + (L' (.inr (j, 2))).card)
    (hdisj2' : ∀ i : Fin m', Disjoint (L' (.inl (i, 0))) (L' (.inl (i, 1))))
    (s : Finset {v : GmdVert m' d' // active isMerged v = true}) :
    s.card ≤ (s.biUnion fun w ↦ mergedList isMerged L' w.1).card := by
  classical
  let VStar := {v : GmdVert m' d' // active isMerged v = true}
  let LStarRaw := mergedList isMerged L'
  let LStar : VStar → Finset ℕ := fun w ↦ LStarRaw w.1
  change s.card ≤ (s.biUnion LStar).card
  let s' : Finset (GmdVert m' d') := s.image Subtype.val
  have hs'_card : s'.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
  have hs'_biUnion : s.biUnion LStar = s'.biUnion LStarRaw := by
    ext x
    simp only [s', LStar, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hx⟩
      exact ⟨w.1, ⟨w, hw, rfl⟩, hx⟩
    · rintro ⟨v, ⟨w, hw, rfl⟩, hx⟩
      exact ⟨w, hw, hx⟩
  have hs'_act : ∀ v ∈ s', active isMerged v = true := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    exact w.2
  rw [← hs'_card, hs'_biUnion]
  by_cases hs0 : s'.card = 0
  · omega
  · -- Subcase 1: s' contains all 3 vertices of some 3-part j
    by_cases hsub1 : ∃ j : Fin d',
        .inr (j, 0) ∈ s' ∧ .inr (j, 1) ∈ s' ∧ .inr (j, 2) ∈ s'
    · obtain ⟨j, h0, h1, h2⟩ := hsub1
      have hm_false : isMerged j = false := by
        have ha := hs'_act (.inr (j, 1)) h1
        dsimp only [active] at ha
        cases hM_bool : isMerged j
        · rfl
        · rw [hM_bool] at ha
          exfalso
          revert ha; decide
      have hraw : ∀ b : Fin 3, LStarRaw (.inr (j, b)) = L' (.inr (j, b)) := by
        intro b; simp [LStarRaw, mergedList, hm_false]
      have hsub_u : L' (.inr (j, 0)) ∪ L' (.inr (j, 1)) ∪ L' (.inr (j, 2)) ⊆
          s'.biUnion LStarRaw := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx01 | hx2
        · rcases Finset.mem_union.mp hx01 with hx0 | hx1
          · exact Finset.mem_biUnion.mpr ⟨.inr (j, 0), h0, by rwa [hraw 0]⟩
          · exact Finset.mem_biUnion.mpr ⟨.inr (j, 1), h1, by rwa [hraw 1]⟩
        · exact Finset.mem_biUnion.mpr ⟨.inr (j, 2), h2, by rwa [hraw 2]⟩
      have hie := card_union3_add_inter (hdisj3' j)
      have hi01 := hunmerged_lt hm_false 0 1 (by decide)
      have hi02 := hunmerged_lt hm_false 0 2 (by decide)
      have hi12 := hunmerged_lt hm_false 1 2 (by decide)
      have hs3 := hsum3' j
      have hs'_max : s'.card ≤ 2 * m' + 3 * d' := by
        have hc := s'.card_le_univ
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
        omega
      have hM_bound : 3 * d' ≤ M + 3 := by omega
      have hu_ge : 2 * m' + 3 * d' ≤
          (L' (.inr (j, 0)) ∪ L' (.inr (j, 1)) ∪ L' (.inr (j, 2))).card := by
        omega
      exact (hs'_max.trans hu_ge).trans (Finset.card_le_card hsub_u)
    · have hex_miss3 : ∀ j : Fin d', ∃ b₀ : Fin 3, .inr (j, b₀) ∉ s' := by
        intro j
        by_contra hall
        push Not at hall
        exact hsub1 ⟨j, hall 0, hall 1, hall 2⟩
      choose miss3 hmiss3 using hex_miss3
      -- Subcase 2: s' contains both vertices of some 2-part i
      by_cases hsub2 : ∃ i : Fin m', .inl (i, 0) ∈ s' ∧ .inl (i, 1) ∈ s'
      · obtain ⟨i, hi0, hi1⟩ := hsub2
        have hsub_u : L' (.inl (i, 0)) ∪ L' (.inl (i, 1)) ⊆ s'.biUnion LStarRaw := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx0 | hx1
          · exact Finset.mem_biUnion.mpr ⟨.inl (i, 0), hi0, hx0⟩
          · exact Finset.mem_biUnion.mpr ⟨.inl (i, 1), hi1, hx1⟩
        have hs'_le : s'.card ≤ 2 * m' + 2 * d' := by
          let f2 : s' → (Fin m' × Fin 2) ⊕ (Fin d' × Fin 2) := fun u ↦
            match hv : u.1 with
            | .inl p => .inl p
            | .inr (j, b) =>
                .inr (j, finRemove (miss3 j) b
                  (fun heq ↦ hmiss3 j (heq ▸ hv ▸ u.2)))
          have hf2_inj : Function.Injective f2 := by
            rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
            rcases v₁ with ⟨i₁, b₁⟩ | ⟨j₁, b₁⟩ <;> rcases v₂ with ⟨i₂, b₂⟩ | ⟨j₂, b₂⟩
            · dsimp only [f2] at heq
              injection heq with hp
              exact Subtype.ext (congrArg Sum.inl hp)
            · dsimp only [f2] at heq
              nomatch heq
            · dsimp only [f2] at heq
              nomatch heq
            · dsimp only [f2] at heq
              injection heq with hp
              obtain ⟨rfl, hrem⟩ := Prod.mk.inj hp
              have hb_eq := finRemove_injective (miss3 j₁) b₁ b₂ _ _ hrem
              subst hb_eq
              rfl
          have hc := Fintype.card_le_of_injective f2 hf2_inj
          simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
          omega
        have hu_ge : 2 * m' + 2 * d' ≤ (L' (.inl (i, 0)) ∪ L' (.inl (i, 1))).card := by
          rw [Finset.card_union_of_disjoint (hdisj2' i)]
          have c0 := hL' (.inl (i, 0))
          have c1 := hL' (.inl (i, 1))
          omega
        exact (hs'_le.trans hu_ge).trans (Finset.card_le_card hsub_u)
      · exact hall_of_sparse_two_parts hL' hdisj3' hmerged_ge hunmerged_lt
          hm' s' hs0 hs'_act miss3 hmiss3 hsub2

/-! ### Phase 3 Case 2 (`d' ≤ m' + 1`): Pair-Merging and 6-Subcase Hall SDR -/

lemma phase3_case2 {M m' d' : ℕ} (_hd' : 1 ≤ d') (_hM : 1 ≤ M) (h10 : 10 * d' ≤ M + 16)
    (hm' : d' ≤ m' + 1)
    {L : GmdVert m' d' → Finset ℕ}
    (hL : ∀ v, m' + d' ≤ (L v).card)
    (hdisj3 : ∀ (j : Fin d') (x : ℕ),
      ¬ (x ∈ L (.inr (j, 0)) ∧ x ∈ L (.inr (j, 1)) ∧ x ∈ L (.inr (j, 2))))
    (hsum3 : ∀ j : Fin d',
      M + 2 * m' + 3 * d' ≤
        (L (.inr (j, 0))).card + (L (.inr (j, 1))).card + (L (.inr (j, 2))).card)
    (hdisj2 : ∀ i : Fin m', Disjoint (L (.inl (i, 0))) (L (.inl (i, 1)))) :
    ChoosableFrom (gmdGraph m' d') L := by
  classical
  -- Normalize each 3-part so that if any pair has intersection ≥ d', the pair (0, 1) does
  let perm3 : Fin d' → Fin 3 ≃ Fin 3 := fun j ↦
    if d' ≤ (L (.inr (j, 0)) ∩ L (.inr (j, 1))).card then Equiv.refl (Fin 3)
    else if d' ≤ (L (.inr (j, 0)) ∩ L (.inr (j, 2))).card then Equiv.swap 1 2
    else if d' ≤ (L (.inr (j, 1)) ∩ L (.inr (j, 2))).card then Equiv.swap 0 2
    else Equiv.refl (Fin 3)
  let σ : GmdVert m' d' ≃ GmdVert m' d' :=
    Equiv.sumCongr (Equiv.refl _)
      { toFun := fun ⟨j, b⟩ ↦ (j, perm3 j b)
        invFun := fun ⟨j, b⟩ ↦ (j, (perm3 j).symm b)
        left_inv := fun ⟨j, b⟩ ↦ by simp
        right_inv := fun ⟨j, b⟩ ↦ by simp }
  refine choosableFrom_perm σ (fun v ↦ by rcases v with ⟨i, b⟩ | ⟨j, b⟩ <;> rfl) ?_
  let L' : GmdVert m' d' → Finset ℕ := fun v ↦ L (σ v)
  have hL' : ∀ v, m' + d' ≤ (L' v).card := fun v ↦ hL (σ v)
  have hdisj2' : ∀ i : Fin m', Disjoint (L' (.inl (i, 0))) (L' (.inl (i, 1))) := hdisj2
  have hperm_vals : ∀ j : Fin d',
      (perm3 j 0 = 0 ∧ perm3 j 1 = 1 ∧ perm3 j 2 = 2) ∨
      (perm3 j 0 = 0 ∧ perm3 j 1 = 2 ∧ perm3 j 2 = 1) ∨
      (perm3 j 0 = 2 ∧ perm3 j 1 = 1 ∧ perm3 j 2 = 0) := by
    intro j
    dsimp only [perm3]
    split_ifs
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; left; decide
    · right; right; decide
    · left; exact ⟨rfl, rfl, rfl⟩
  have hdisj3' : ∀ (j : Fin d') (x : ℕ),
      ¬ (x ∈ L' (.inr (j, 0)) ∧ x ∈ L' (.inr (j, 1)) ∧ x ∈ L' (.inr (j, 2))) := by
    intro j x hmem
    change x ∈ L (.inr (j, perm3 j 0)) ∧ x ∈ L (.inr (j, perm3 j 1)) ∧
      x ∈ L (.inr (j, perm3 j 2)) at hmem
    rcases hperm_vals j with ⟨hzero, hone, htwo⟩ | ⟨hzero, hone, htwo⟩ | ⟨hzero, hone, htwo⟩
    · rw [hzero, hone, htwo] at hmem
      exact hdisj3 j x hmem
    · rw [hzero, hone, htwo] at hmem
      exact hdisj3 j x ⟨hmem.1, hmem.2.2, hmem.2.1⟩
    · rw [hzero, hone, htwo] at hmem
      exact hdisj3 j x ⟨hmem.2.2, hmem.2.1, hmem.1⟩
  have hsum3' : ∀ j : Fin d',
      M + 2 * m' + 3 * d' ≤
        (L' (.inr (j, 0))).card + (L' (.inr (j, 1))).card + (L' (.inr (j, 2))).card := by
    intro j
    have hs := hsum3 j
    change M + 2 * m' + 3 * d' ≤
      (L (.inr (j, perm3 j 0))).card + (L (.inr (j, perm3 j 1))).card +
        (L (.inr (j, perm3 j 2))).card
    rcases hperm_vals j with ⟨hzero, hone, htwo⟩ | ⟨hzero, hone, htwo⟩ | ⟨hzero, hone, htwo⟩
    · simpa only [hzero, hone, htwo] using hs
    · simpa only [hzero, hone, htwo, add_right_comm] using hs
    · simpa only [hzero, hone, htwo, add_assoc, add_left_comm, add_comm] using hs
  let isMerged : Fin d' → Bool := fun j ↦
    decide (d' ≤ (L' (.inr (j, 0)) ∩ L' (.inr (j, 1))).card)
  have hmerged_ge : ∀ {j : Fin d'}, isMerged j = true →
      d' ≤ (L' (.inr (j, 0)) ∩ L' (.inr (j, 1))).card :=
    fun h ↦ of_decide_eq_true h
  have hunmerged_lt : ∀ {j : Fin d'}, isMerged j = false →
      ∀ (a b : Fin 3), a ≠ b → (L' (.inr (j, a)) ∩ L' (.inr (j, b))).card < d' := by
    intro j hfalse
    have hnot01 : ¬ (d' ≤ (L' (.inr (j, 0)) ∩ L' (.inr (j, 1))).card) :=
      of_decide_eq_false hfalse
    change ¬ (d' ≤ (L (.inr (j, perm3 j 0)) ∩ L (.inr (j, perm3 j 1))).card) at hnot01
    have hall_orig :
        (L (.inr (j, 0)) ∩ L (.inr (j, 1))).card < d' ∧
        (L (.inr (j, 0)) ∩ L (.inr (j, 2))).card < d' ∧
        (L (.inr (j, 1)) ∩ L (.inr (j, 2))).card < d' ∧
        perm3 j = Equiv.refl (Fin 3) := by
      dsimp only [perm3] at hnot01 ⊢
      split_ifs at hnot01 ⊢ with c1 c2 c3
      · exfalso; exact hnot01 c1
      · exfalso
        have e0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
        have e1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
        rw [e0, e1] at hnot01
        exact hnot01 c2
      · exfalso
        have e0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
        have e1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
        rw [e0, e1, Finset.inter_comm] at hnot01
        exact hnot01 c3
      · exact ⟨by omega, by omega, by omega, rfl⟩
    obtain ⟨lt01, lt02, lt12, hrefl⟩ := hall_orig
    intro a b hab
    change (L (.inr (j, perm3 j a)) ∩ L (.inr (j, perm3 j b))).card < d'
    rw [hrefl]
    simp only [Equiv.refl_apply]
    fin_cases a <;> fin_cases b
    · exfalso; exact hab rfl
    · exact lt01
    · exact lt02
    · rw [Finset.inter_comm]; exact lt01
    · exfalso; exact hab rfl
    · exact lt12
    · rw [Finset.inter_comm]; exact lt02
    · rw [Finset.inter_comm]; exact lt12
    · exfalso; exact hab rfl
  let LStarRaw := mergedList isMerged L'
  let VStar := {v : GmdVert m' d' // active isMerged v = true}
  let LStar : VStar → Finset ℕ := fun w ↦ LStarRaw w.1
  have hHall : ∀ s : Finset VStar, s.card ≤ (s.biUnion LStar).card :=
    hall_for_merged_lists hL' hdisj3' hmerged_ge hunmerged_lt h10 hm' hsum3' hdisj2'
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' LStar).mp hHall
  -- Induce proper coloring of G_{m', d'} from injective SDR f on VStar
  let rep : GmdVert m' d' → VStar
    | .inl p => ⟨.inl p, rfl⟩
    | .inr (j, b) =>
        if hb : isMerged j = true ∧ b = 1 then
          ⟨.inr (j, 0), by
            dsimp only [active]
            have : decide ((0 : Fin 3) = 1) = false := by decide
            rw [this, Bool.and_false]; rfl⟩
        else
          ⟨.inr (j, b), by
            dsimp only [active]
            cases hm : isMerged j
            · rfl
            · have hne1 : b ≠ 1 := fun he1 ↦ hb ⟨hm, he1⟩
              simp [hne1]⟩
  have hrep_part : ∀ v : GmdVert m' d', gmdPart (rep v).1 = gmdPart v := by
    rintro (⟨i, b⟩ | ⟨j, b⟩)
    · rfl
    · dsimp only [rep]
      split_ifs <;> rfl
  refine ⟨fun v ↦ f (rep v), fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · change f (rep v) ∈ L' v
    have hmem : f (rep v) ∈ LStarRaw (rep v).1 := hfmem (rep v)
    rcases v with ⟨i, b⟩ | ⟨j, b⟩
    · exact hmem
    · by_cases hb1 : isMerged j = true ∧ b = 1
      · have hrep1 : (rep (.inr (j, b))).1 = .inr (j, 0) := by
          dsimp only [rep]
          split_ifs
          rfl
        rw [hrep1] at hmem
        obtain ⟨hmj, rfl⟩ := hb1
        dsimp only [LStarRaw, mergedList] at hmem
        have h00 : (isMerged j && decide ((0 : Fin 3) = 0)) = true := by
          rw [hmj]; rfl
        rw [h00] at hmem
        simp only [↓reduceIte] at hmem
        exact (Finset.mem_inter.mp hmem).2
      · have hrep1 : (rep (.inr (j, b))).1 = .inr (j, b) := by
          dsimp only [rep]
          split_ifs
          rfl
        rw [hrep1] at hmem
        dsimp only [LStarRaw, mergedList] at hmem
        by_cases hcond : (isMerged j && decide (b = 0)) = true
        · rw [hcond] at hmem
          simp only [↓reduceIte] at hmem
          have hb0 : b = 0 := by
            revert hcond
            cases isMerged j <;> simp
          subst hb0
          exact (Finset.mem_inter.mp hmem).1
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hmem
          exact hmem
  · apply hfinj.ne
    intro heq
    have hp := congrArg (fun w : VStar ↦ gmdPart w.1) heq
    rw [hrep_part u, hrep_part v] at hp
    exact huv hp

/-! ### Induction for the three-phase list-coloring proof -/

lemma phase2_and_3 {M d' : ℕ} (hd' : 1 ≤ d') (hM : 1 ≤ M) (h10 : 10 * d' ≤ M + 16) :
    ∀ (m' : ℕ) {L : GmdVert m' d' → Finset ℕ},
      (∀ v, m' + d' ≤ (L v).card) →
      (∀ (j : Fin d') (x : ℕ),
        ¬ (x ∈ L (.inr (j, 0)) ∧ x ∈ L (.inr (j, 1)) ∧ x ∈ L (.inr (j, 2)))) →
      (∀ j : Fin d',
        M + 2 * m' + 3 * d' ≤
          (L (.inr (j, 0))).card + (L (.inr (j, 1))).card + (L (.inr (j, 2))).card) →
      ChoosableFrom (gmdGraph m' d') L := by
  intro m'
  induction m' with
  | zero =>
    intro L hL hdisj3 hsum3
    by_cases hcase1 : 0 + 2 ≤ d'
    · exact phase3_case1 h10 hcase1 hL hsum3
    · exact phase3_case2 hd' hM h10 (by omega) hL hdisj3 hsum3 (fun i ↦ Fin.elim0 i)
  | succ k ih =>
    intro L hL hdisj3 hsum3
    by_cases hex : ∃ i : Fin (k + 1), (L (.inl (i, 0)) ∩ L (.inl (i, 1))).Nonempty
    · obtain ⟨i, c₀, hc₀⟩ := hex
      rw [Finset.mem_inter] at hc₀
      let f : GmdVert k d' → GmdVert (k + 1) d'
        | .inl (y, b) => .inl (finInsert i y, b)
        | .inr jb => .inr jb
      let g : ∀ v : GmdVert (k + 1) d', gmdPart v ≠ .inl i → GmdVert k d'
        | .inl (x, b), hv =>
            .inl (finRemove i x (fun heq ↦ hv (congrArg Sum.inl heq)), b)
        | .inr jb, _ => .inr jb
      have hfg : ∀ v hv, f (g v hv) = v := by
        rintro (⟨x, b⟩ | ⟨j, b⟩) hv
        · dsimp only [f, g]
          exact congrArg Sum.inl (Prod.ext (finInsert_finRemove i x _) rfl)
        · rfl
      refine elim_part gmdPart (.inl i) c₀ f g hfg ?_ ?_
      · rintro (⟨x, b⟩ | ⟨j, b⟩) hp
        · injection hp with hxi
          subst hxi
          have hb := b.isLt
          by_cases hb0 : b.val = 0
          · have e0 : b = 0 := Fin.ext hb0
            subst e0; exact hc₀.1
          · have e1 : b = 1 := Fin.ext (by omega)
            subst e1; exact hc₀.2
        · nomatch hp
      · let L_next : GmdVert k d' → Finset ℕ := fun w ↦ (L (f w)).erase c₀
        have hL_next : ∀ w, k + d' ≤ (L_next w).card := by
          intro w
          have h1 := hL (f w)
          have h2 := card_le_card_erase_add_one (L (f w)) c₀
          dsimp only [L_next]
          omega
        have hdisj3_next : ∀ (j : Fin d') (x : ℕ),
            ¬ (x ∈ L_next (.inr (j, 0)) ∧ x ∈ L_next (.inr (j, 1)) ∧ x ∈ L_next (.inr (j, 2))) := by
          intro j x ⟨h0, h1, h2⟩
          exact hdisj3 j x ⟨Finset.erase_subset _ _ h0, Finset.erase_subset _ _ h1,
            Finset.erase_subset _ _ h2⟩
        have hsum3_next : ∀ j : Fin d',
            M + 2 * k + 3 * d' ≤
              (L_next (.inr (j, 0))).card + (L_next (.inr (j, 1))).card +
                (L_next (.inr (j, 2))).card := by
          intro j
          have hs := hsum3 j
          have hd0 := card_le_card_erase_add_one (L (.inr (j, 0))) c₀
          have hd1 := card_le_card_erase_add_one (L (.inr (j, 1))) c₀
          have hd2 := card_le_card_erase_add_one (L (.inr (j, 2))) c₀
          have hnot3 := hdisj3 j c₀
          dsimp only [L_next, f]
          by_cases hc0_0 : c₀ ∈ L (.inr (j, 0))
          · by_cases hc0_1 : c₀ ∈ L (.inr (j, 1))
            · have hc0_2 : c₀ ∉ L (.inr (j, 2)) := fun h2 ↦ hnot3 ⟨hc0_0, hc0_1, h2⟩
              rw [card_erase_eq_of_not_mem hc0_2]
              omega
            · rw [card_erase_eq_of_not_mem hc0_1]
              omega
          · rw [card_erase_eq_of_not_mem hc0_0]
            omega
        obtain ⟨c', hmem', hadj'⟩ := ih hL_next hdisj3_next hsum3_next
        refine ⟨c', hmem', fun u v huv ↦ hadj' ?_⟩
        change gmdPart u ≠ gmdPart v
        intro heq
        apply huv
        rcases u with ⟨y₁, b₁⟩ | ⟨j₁, b₁⟩ <;> rcases v with ⟨y₂, b₂⟩ | ⟨j₂, b₂⟩
        · dsimp only [gmdPart] at heq
          injection heq with hy
          subst hy; rfl
        · nomatch heq
        · nomatch heq
        · dsimp only [gmdPart] at heq
          injection heq with hj
          subst hj; rfl
    · have hdisj2 : ∀ i : Fin (k + 1), Disjoint (L (.inl (i, 0))) (L (.inl (i, 1))) := by
        intro i
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        exact hex ⟨i, x, Finset.mem_inter.mpr ⟨hx0, hx1⟩⟩
      by_cases hcase1 : (k + 1) + 2 ≤ d'
      · exact phase3_case1 h10 hcase1 hL hsum3
      · exact phase3_case2 hd' hM h10 (by omega) hL hdisj3 hsum3 hdisj2

lemma choosableFrom_gmd {m : ℕ} (hm : 1 ≤ m) :
    ∀ (d : ℕ), 10 * d ≤ m + 16 → ∀ {L : GmdVert m d → Finset ℕ},
      (∀ v, m + d ≤ (L v).card) →
      ChoosableFrom (gmdGraph m d) L := by
  intro d
  induction d with
  | zero =>
    intro _ L hL
    obtain ⟨c₂, hmem₂, hadj₂⟩ :=
      choosable_k2n m (L := fun p ↦ L (.inl p)) (fun p ↦ by simpa using hL (.inl p))
    refine ⟨fun v ↦ match v with | .inl p => c₂ p | .inr x => Fin.elim0 x.1,
      fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · rcases v with p | x
      · exact hmem₂ p
      · exact Fin.elim0 x.1
    · rcases u with p₁ | x₁
      · rcases v with p₂ | x₂
        · apply hadj₂
          change p₁.1 ≠ p₂.1
          exact fun heq ↦ huv (congrArg Sum.inl heq)
        · exact Fin.elim0 x₂.1
      · exact Fin.elim0 x₁.1
  | succ d₀ ih =>
    intro h10 L hL
    by_cases hex : ∃ j : Fin (d₀ + 1),
        (L (.inr (j, 0)) ∩ L (.inr (j, 1)) ∩ L (.inr (j, 2))).Nonempty
    · obtain ⟨j, c₀, hc₀⟩ := hex
      simp only [Finset.mem_inter] at hc₀
      let f : GmdVert m d₀ → GmdVert m (d₀ + 1)
        | .inl ib => .inl ib
        | .inr (y, b) => .inr (finInsert j y, b)
      let g : ∀ v : GmdVert m (d₀ + 1), gmdPart v ≠ .inr j → GmdVert m d₀
        | .inl ib, _ => .inl ib
        | .inr (x, b), hv =>
            .inr (finRemove j x (fun heq ↦ hv (congrArg Sum.inr heq)), b)
      have hfg : ∀ v hv, f (g v hv) = v := by
        rintro (⟨i, b⟩ | ⟨x, b⟩) hv
        · rfl
        · dsimp only [f, g]
          exact congrArg Sum.inr (Prod.ext (finInsert_finRemove j x _) rfl)
      refine elim_part gmdPart (.inr j) c₀ f g hfg ?_ ?_
      · rintro (⟨i, b⟩ | ⟨x, b⟩) hp
        · nomatch hp
        · injection hp with hxj
          subst hxj
          fin_cases b
          · exact hc₀.1.1
          · exact hc₀.1.2
          · exact hc₀.2
      · let L_next : GmdVert m d₀ → Finset ℕ := fun w ↦ (L (f w)).erase c₀
        have hL_next : ∀ w, m + d₀ ≤ (L_next w).card := by
          intro w
          have h1 := hL (f w)
          have h2 := card_le_card_erase_add_one (L (f w)) c₀
          dsimp only [L_next]
          omega
        obtain ⟨c', hmem', hadj'⟩ := ih (by omega) hL_next
        refine ⟨c', hmem', fun u v huv ↦ hadj' ?_⟩
        change gmdPart u ≠ gmdPart v
        intro heq
        apply huv
        rcases u with ⟨i₁, b₁⟩ | ⟨y₁, b₁⟩ <;> rcases v with ⟨i₂, b₂⟩ | ⟨y₂, b₂⟩
        · dsimp only [gmdPart] at heq
          injection heq with hi
          subst hi; rfl
        · nomatch heq
        · nomatch heq
        · dsimp only [gmdPart] at heq
          injection heq with hy
          subst hy; rfl
    · have hdisj3 : ∀ (j : Fin (d₀ + 1)) (x : ℕ),
          ¬ (x ∈ L (.inr (j, 0)) ∧ x ∈ L (.inr (j, 1)) ∧ x ∈ L (.inr (j, 2))) := by
        intro j x ⟨hx0, hx1, hx2⟩
        exact hex ⟨j, x, by simp [Finset.mem_inter, hx0, hx1, hx2]⟩
      have hsum3 : ∀ j : Fin (d₀ + 1),
          m + 2 * m + 3 * (d₀ + 1) ≤
            (L (.inr (j, 0))).card + (L (.inr (j, 1))).card + (L (.inr (j, 2))).card := by
        intro j
        have c0 := hL (.inr (j, 0))
        have c1 := hL (.inr (j, 1))
        have c2 := hL (.inr (j, 2))
        omega
      exact phase2_and_3 (by omega) hm h10 m hL hdisj3 hsum3

/-- The graph `G_{m, d}` is `(m + d)`-choosable when `1 ≤ m` and `10 * d ≤ m + 16`.
This is `isChoosable_gmd` in the upstream Lean file linked in `formalization.yaml`. -/
theorem isChoosable_gmd (m d : ℕ) (hm : 1 ≤ m) (h10 : 10 * d ≤ m + 16) :
    IsChoosable (gmdGraph m d) (m + d) := by
  intro L hL
  exact choosableFrom_gmd hm d h10 (fun v ↦ le_of_eq (hL v).symm)

end CambieBatenburgDaviesKang230301246
