/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module
public import LeanPool.DDegreeErdosKoRado.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Intersecting families built from two auxiliary set systems -/

@[expose] public section

namespace HuangZhang240714091

/-! ### Superset counting in `powersetCard` -/

lemma setDegree_powersetCard_univ {n k : ℕ} (S : Finset (Fin n)) (hSk : S.card ≤ k) :
    setDegree ((Finset.univ : Finset (Fin n)).powersetCard k) S =
      Nat.choose (n - S.card) (k - S.card) := by
  rw [setDegree, Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) hSk,
    Finset.card_fin]

/-! ### Embeddings and layers of the composite family `F(𝒟, 𝒢)` -/

/-- Embed a pair of finite sets into the finite sets of the disjoint sum. -/
def disjSumEmb {α β : Type*} : Finset α × Finset β ↪ Finset (α ⊕ β) :=
  Finset.sumEquiv.symm.toEquiv.toEmbedding

@[simp]
lemma disjSumEmb_apply {α β : Type*} (p : Finset α × Finset β) :
    disjSumEmb p = p.1.disjSum p.2 := rfl

/-- Transport a subset of the disjoint ground sets to the combined ground set. -/
def liftSet {m : ℕ} : Finset (Fin (2 * m) ⊕ Fin 3) ↪ Finset (Fin (2 * m + 3)) :=
  (finSumFinEquiv.finsetCongr).toEmbedding

@[simp]
lemma liftSet_apply {m : ℕ} (A : Finset (Fin (2 * m) ⊕ Fin 3)) :
    liftSet A = A.map finSumFinEquiv.toEmbedding := rfl

/-- Form a layer by adjoining each r-element subset of the three added points. -/
def compLayer {m : ℕ} (H : Finset (Finset (Fin (2 * m)))) (r : ℕ) :
    Finset (Finset (Fin (2 * m + 3))) :=
  ((H ×ˢ (Finset.univ : Finset (Fin 3)).powersetCard r).map disjSumEmb).map liftSet

/-- Unite the three layers of the intersecting-family construction. -/
def compositeFamily {m : ℕ} (D G : Finset (Finset (Fin (2 * m)))) :
    Finset (Finset (Fin (2 * m + 3))) :=
  compLayer D 1 ∪
    (compLayer G 2 ∪ compLayer ((Finset.univ : Finset (Fin (2 * m))).powersetCard (m - 2)) 3)

lemma mem_compLayer {m : ℕ} {H : Finset (Finset (Fin (2 * m)))} {r : ℕ}
    {A : Finset (Fin (2 * m + 3))} :
    A ∈ compLayer H r ↔
      ∃ E ∈ H, ∃ B ∈ (Finset.univ : Finset (Fin 3)).powersetCard r,
        A = liftSet (E.disjSum B) := by
  unfold compLayer
  simp only [Finset.mem_map, Finset.mem_product, Prod.exists, disjSumEmb_apply]
  constructor
  · rintro ⟨_, ⟨E, B, ⟨hE, hB⟩, rfl⟩, rfl⟩
    exact ⟨E, hE, B, hB, rfl⟩
  · rintro ⟨E, hE, B, hB, rfl⟩
    exact ⟨E.disjSum B, ⟨E, B, ⟨hE, hB⟩, rfl⟩, rfl⟩

lemma isUniform_union {n k : ℕ} {F₁ F₂ : Finset (Finset (Fin n))}
    (h₁ : IsUniform k F₁) (h₂ : IsUniform k F₂) : IsUniform k (F₁ ∪ F₂) := by
  intro A hA
  rcases Finset.mem_union.mp hA with h | h
  · exact h₁ h
  · exact h₂ h

lemma isUniform_compLayer {m s r k : ℕ} {H : Finset (Finset (Fin (2 * m)))}
    (hH : IsUniform s H) (hsum : s + r = k) : IsUniform k (compLayer H r) := by
  intro A hA
  rcases mem_compLayer.mp hA with ⟨E, hE, B, hB, rfl⟩
  rw [Finset.mem_powersetCard] at hB
  rw [liftSet_apply, Finset.card_map, Finset.card_disjSum, hH hE, hB.2, hsum]

lemma disjoint_compLayer {m r₁ r₂ : ℕ} (H₁ H₂ : Finset (Finset (Fin (2 * m)))) (hne : r₁ ≠ r₂) :
    Disjoint (compLayer H₁ r₁) (compLayer H₂ r₂) := by
  rw [Finset.disjoint_left]
  intro A h₁ h₂
  rcases mem_compLayer.mp h₁ with ⟨E₁, _, B₁, hB₁, rfl⟩
  rcases mem_compLayer.mp h₂ with ⟨E₂, _, B₂, hB₂, heq⟩
  have hdisj_eq := liftSet.inj' heq
  have hB_eq : B₁ = B₂ := by
    have hr := congrArg Finset.toRight hdisj_eq
    rwa [Finset.toRight_disjSum, Finset.toRight_disjSum] at hr
  rw [Finset.mem_powersetCard] at hB₁ hB₂
  exact hne (hB₁.2.symm.trans (hB_eq ▸ hB₂.2))

lemma setDegree_union_of_disjoint {n : ℕ} {F₁ F₂ : Finset (Finset (Fin n))}
    (hdisj : Disjoint F₁ F₂) (S : Finset (Fin n)) :
    setDegree (F₁ ∪ F₂) S = setDegree F₁ S + setDegree F₂ S := by
  unfold setDegree
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)

lemma disjSum_subset_disjSum_iff {α β : Type*} {s₁ s₂ : Finset α} {t₁ t₂ : Finset β} :
    s₁.disjSum t₁ ⊆ s₂.disjSum t₂ ↔ s₁ ⊆ s₂ ∧ t₁ ⊆ t₂ := by
  rw [Finset.subset_disjSum, Finset.toLeft_disjSum, Finset.toRight_disjSum]

lemma map_symm_liftSet {m : ℕ} (U : Finset (Fin (2 * m) ⊕ Fin 3)) :
    (liftSet U).map finSumFinEquiv.symm.toEmbedding = U :=
  finSumFinEquiv.finsetCongr.symm_apply_apply U

lemma liftSet_map_symm {m : ℕ} (S : Finset (Fin (2 * m + 3))) :
    liftSet (S.map finSumFinEquiv.symm.toEmbedding) = S :=
  finSumFinEquiv.finsetCongr.apply_symm_apply S

lemma setDegree_compLayer {m : ℕ} (H : Finset (Finset (Fin (2 * m)))) (r : ℕ)
    (S : Finset (Fin (2 * m + 3))) :
    let S₀ := S.map finSumFinEquiv.symm.toEmbedding
    setDegree (compLayer H r) S =
      setDegree H S₀.toLeft *
        setDegree ((Finset.univ : Finset (Fin 3)).powersetCard r) S₀.toRight := by
  intro S₀
  unfold setDegree compLayer
  rw [Finset.filter_map, Finset.card_map, Finset.filter_map, Finset.card_map,
    ← Finset.card_product, ← Finset.filter_product]
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [Function.comp_apply, Function.comp_apply, disjSumEmb_apply, ← liftSet_map_symm S]
  exact Finset.map_subset_map.trans Finset.subset_disjSum

/-! ### Finite `Fin 3` degree and intersection facts -/

lemma fin3_inter_card_two :
    ∀ B₁ B₂ : Finset (Fin 3), B₁.card = 2 → B₂.card = 2 → (B₁ ∩ B₂).Nonempty := by
  decide

lemma fin3_inter_card_three :
    ∀ B₁ B₂ : Finset (Fin 3), 1 ≤ B₁.card → B₂.card = 3 → (B₁ ∩ B₂).Nonempty := by
  decide

lemma fin3_deg_zero :
    ∀ T : Finset (Fin 3), T.card = 0 →
      setDegree ((Finset.univ : Finset (Fin 3)).powersetCard 1) T = 3 := by
  decide

lemma fin3_deg_one :
    ∀ T : Finset (Fin 3), T.card = 1 →
      setDegree ((Finset.univ : Finset (Fin 3)).powersetCard 1) T = 1 ∧
        setDegree ((Finset.univ : Finset (Fin 3)).powersetCard 3) T = 1 := by
  decide

lemma fin3_deg_two :
    ∀ T : Finset (Fin 3), T.card = 2 →
      setDegree ((Finset.univ : Finset (Fin 3)).powersetCard 2) T = 1 ∧
        setDegree ((Finset.univ : Finset (Fin 3)).powersetCard 3) T = 1 := by
  decide

lemma fin3_deg_three :
    ∀ T : Finset (Fin 3), T.card = 3 →
      setDegree ((Finset.univ : Finset (Fin 3)).powersetCard 3) T = 1 := by
  decide

lemma fin3_card_le_three : ∀ T : Finset (Fin 3), T.card ≤ 3 := by
  decide

/-! ### Lemma A: Intersecting criterion for `compositeFamily` -/

lemma liftSet_inter_nonempty {m : ℕ} {A₁ A₂ : Finset (Fin (2 * m))} {B₁ B₂ : Finset (Fin 3)}
    (h : (A₁ ∩ A₂).Nonempty ∨ (B₁ ∩ B₂).Nonempty) :
    (liftSet (A₁.disjSum B₁) ∩ liftSet (A₂.disjSum B₂)).Nonempty := by
  rcases h with ⟨x, hx⟩ | ⟨y, hy⟩
  · rw [Finset.mem_inter] at hx
    refine ⟨finSumFinEquiv (Sum.inl x), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [liftSet_apply]
      exact Finset.mem_map_of_mem _ (Finset.inl_mem_disjSum.mpr hx.1)
    · rw [liftSet_apply]
      exact Finset.mem_map_of_mem _ (Finset.inl_mem_disjSum.mpr hx.2)
  · rw [Finset.mem_inter] at hy
    refine ⟨finSumFinEquiv (Sum.inr y), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [liftSet_apply]
      exact Finset.mem_map_of_mem _ (Finset.inr_mem_disjSum.mpr hy.1)
    · rw [liftSet_apply]
      exact Finset.mem_map_of_mem _ (Finset.inr_mem_disjSum.mpr hy.2)

lemma inter_nonempty_of_complement_free {m : ℕ}
    {D : Finset (Finset (Fin (2 * m)))} (hD_unif : IsUniform m D)
    (hC2 : ∀ A ∈ D, Aᶜ ∉ D) {A₁ A₂ : Finset (Fin (2 * m))} (h₁ : A₁ ∈ D) (h₂ : A₂ ∈ D) :
    (A₁ ∩ A₂).Nonempty := by
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_iff_inter_eq_empty.mpr h_empty
  have hsub : A₂ ⊆ A₁ᶜ := by
    intro x hx₂
    rw [Finset.mem_compl]
    exact fun hx₁ ↦ Finset.disjoint_left.mp hdisj hx₁ hx₂
  have hc₁ : A₁.card = m := hD_unif h₁
  have hc₂ : A₂.card = m := hD_unif h₂
  have hc_compl : A₁ᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, hc₁]
    omega
  have heq : A₂ = A₁ᶜ := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hC2 A₁ h₁ (heq ▸ h₂)

lemma isIntersecting_compositeFamily {m : ℕ}
    {D G : Finset (Finset (Fin (2 * m)))}
    (hD_unif : IsUniform m D)
    (hC1 : ∀ E ∈ G, ∀ A ∈ D, (E ∩ A).Nonempty)
    (hC2 : ∀ A ∈ D, Aᶜ ∉ D) :
    IsIntersecting (compositeFamily D G) := by
  let H₃ := (Finset.univ : Finset (Fin (2 * m))).powersetCard (m - 2)
  have layer {H : Finset (Finset (Fin (2 * m)))} {r : ℕ} {A : Finset (Fin (2 * m + 3))}
      (hr : 1 ≤ r) (hA : A ∈ compLayer H r) :
      ∃ (E : Finset (Fin (2 * m))) (B : Finset (Fin 3)),
        1 ≤ B.card ∧ A = liftSet (E.disjSum B) := by
    obtain ⟨E, _, B, hB, rfl⟩ := mem_compLayer.mp hA
    exact ⟨E, B, (Finset.mem_powersetCard.mp hB).2.symm ▸ hr, rfl⟩
  have inter_top {A B : Finset (Fin (2 * m + 3))} (hA : A ∈ compositeFamily D G)
      (hB : B ∈ compLayer H₃ 3) : (A ∩ B).Nonempty := by
    obtain ⟨E₁, B₁, hB₁, rfl⟩ : ∃ (E : Finset (Fin (2 * m))) (T : Finset (Fin 3)),
        1 ≤ T.card ∧ A = liftSet (E.disjSum T) := by
      simp only [compositeFamily, Finset.mem_union] at hA
      rcases hA with hA | hA | hA
      · exact layer (by decide) hA
      · exact layer (by decide) hA
      · exact layer (by decide) hA
    obtain ⟨E₂, _, B₂, hB₂, rfl⟩ := mem_compLayer.mp hB
    exact liftSet_inter_nonempty
      (Or.inr (fin3_inter_card_three B₁ B₂ hB₁ (Finset.mem_powersetCard.mp hB₂).2))
  have inter_mixed {A B : Finset (Fin (2 * m + 3))}
      (hA : A ∈ compLayer G 2) (hB : B ∈ compLayer D 1) : (A ∩ B).Nonempty := by
    obtain ⟨E₁, hE₁, _, _, rfl⟩ := mem_compLayer.mp hA
    obtain ⟨E₂, hE₂, _, _, rfl⟩ := mem_compLayer.mp hB
    exact liftSet_inter_nonempty (Or.inl (hC1 E₁ hE₁ E₂ hE₂))
  intro A B hA hB
  by_cases hTopA : A ∈ compLayer H₃ 3
  · rw [Finset.inter_comm]
    exact inter_top hB hTopA
  by_cases hTopB : B ∈ compLayer H₃ 3
  · exact inter_top hA hTopB
  change A ∈ compLayer D 1 ∪ (compLayer G 2 ∪ compLayer H₃ 3) at hA
  change B ∈ compLayer D 1 ∪ (compLayer G 2 ∪ compLayer H₃ 3) at hB
  simp only [Finset.mem_union, hTopA, hTopB, or_false] at hA hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · obtain ⟨E₁, hE₁, _, _, rfl⟩ := mem_compLayer.mp hA
    obtain ⟨E₂, hE₂, _, _, rfl⟩ := mem_compLayer.mp hB
    exact liftSet_inter_nonempty (Or.inl (inter_nonempty_of_complement_free hD_unif hC2 hE₁ hE₂))
  · rw [Finset.inter_comm]
    exact inter_mixed hB hA
  · exact inter_mixed hA hB
  · obtain ⟨_, _, B₁, hB₁, rfl⟩ := mem_compLayer.mp hA
    obtain ⟨_, _, B₂, hB₂, rfl⟩ := mem_compLayer.mp hB
    exact liftSet_inter_nonempty (Or.inr (fin3_inter_card_two B₁ B₂
      (Finset.mem_powersetCard.mp hB₁).2 (Finset.mem_powersetCard.mp hB₂).2))

/-! ### Double-counting step for `j = 1` and Proposition 1 -/

lemma two_mul_setDegree_ge {m t₀ : ℕ} (hm : 4 ≤ m)
    {D : Finset (Finset (Fin (2 * m)))} (hD_unif : IsUniform m D)
    (hD0 : ∀ E : Finset (Fin (2 * m)), E.card = m - 1 → t₀ ≤ setDegree D E)
    (E : Finset (Fin (2 * m))) (hE : E.card = m - 2) :
    (m + 2) * t₀ ≤ 2 * setDegree D E := by
  let U : Finset (Fin (2 * m)) := Finset.univ \ E
  have hU_card : U.card = m + 2 := by
    dsimp only [U]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hE]
    omega
  have hlow : (m + 2) * t₀ ≤ ∑ x ∈ U, setDegree D (insert x E) := by
    have hconst : ∑ _x ∈ U, t₀ = (m + 2) * t₀ := by
      rw [Finset.sum_const, nsmul_eq_mul, hU_card, Nat.cast_id]
    rw [← hconst]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hxE : x ∉ E := (Finset.mem_sdiff.mp hx).2
    have hcard : (insert x E).card = m - 1 := by
      rw [Finset.card_insert_of_notMem hxE, hE]
      omega
    exact hD0 (insert x E) hcard
  have hsum_eq : ∑ x ∈ U, setDegree D (insert x E) = 2 * setDegree D E := by
    let F' := D.filter (fun A ↦ E ⊆ A)
    have hpt : ∀ x ∈ U, setDegree D (insert x E) = ∑ A ∈ F', (if x ∈ A then 1 else 0) := by
      intro x _
      unfold setDegree
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun A _ ↦ ?_
      rw [Finset.insert_subset_iff, and_comm]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    have hinner : ∀ A ∈ F', (∑ x ∈ U, if x ∈ A then (1 : ℕ) else 0) = 2 := by
      intro A hA
      rw [Finset.mem_filter] at hA
      rw [Finset.sum_boole, Nat.cast_id]
      have hflt : U.filter (fun x ↦ x ∈ A) = A \ E := by
        ext x
        simp only [U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact and_comm
      rw [hflt, Finset.card_sdiff, Finset.inter_eq_left.mpr hA.2, hD_unif hA.1, hE]
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  omega

theorem compositeFamily_counterexample {m t₀ : ℕ} (hm : 4 ≤ m)
    (ht0_a : m + 4 ≤ 3 * t₀) (ht0_b : 2 * (m + 3) ≤ (m + 2) * t₀)
    {D G : Finset (Finset (Fin (2 * m)))}
    (hD_unif : IsUniform m D)
    (hG_unif : IsUniform (m - 1) G)
    (hC1 : ∀ E ∈ G, ∀ A ∈ D, (E ∩ A).Nonempty)
    (hC2 : ∀ A ∈ D, Aᶜ ∉ D)
    (hD0 : ∀ E : Finset (Fin (2 * m)), E.card = m - 1 → t₀ ≤ setDegree D E)
    (hD2 : ∀ E : Finset (Fin (2 * m)), E.card = m - 3 → ∃ A ∈ G, E ⊆ A) :
    let F := compositeFamily D G
    IsUniform (m + 1) F ∧
      IsIntersecting F ∧
        Nat.choose ((2 * m + 3) - (m - 1) - 1) ((m + 1) - (m - 1) - 1) <
          minDegree (m - 1) F := by
  intro F
  have htop_unif :
      IsUniform (m - 2) ((Finset.univ : Finset (Fin (2 * m))).powersetCard (m - 2)) := by
    intro A hA
    exact (Finset.mem_powersetCard.mp hA).2
  refine ⟨?_, isIntersecting_compositeFamily hD_unif hC1 hC2, ?_⟩
  · exact isUniform_union (isUniform_compLayer hD_unif (by omega))
      (isUniform_union (isUniform_compLayer hG_unif (by omega))
        (isUniform_compLayer htop_unif (by omega)))
  · have hchoose_bound :
        Nat.choose ((2 * m + 3) - (m - 1) - 1) ((m + 1) - (m - 1) - 1) = m + 3 := by
      have h1 : (2 * m + 3) - (m - 1) - 1 = m + 3 := by omega
      have h2 : (m + 1) - (m - 1) - 1 = 1 := by omega
      rw [h1, h2, Nat.choose_one_right]
    rw [hchoose_bound]
    have hne : ((Finset.univ : Finset (Fin (2 * m + 3))).powersetCard (m - 1)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_fin]
      exact Nat.choose_pos (by omega)
    unfold minDegree
    simp only [hne, ↓reduceDIte]
    suffices hge : m + 4 ≤
        ((Finset.univ : Finset (Fin (2 * m + 3))).powersetCard (m - 1)).inf' hne (setDegree F) by
      omega
    rw [Finset.le_inf'_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hScard : S.card = m - 1 := hS.2
    let H₃ := (Finset.univ : Finset (Fin (2 * m))).powersetCard (m - 2)
    have hdisj₂₃ : Disjoint (compLayer G 2) (compLayer H₃ 3) :=
      disjoint_compLayer G H₃ (by decide)
    have hdisj₁ : Disjoint (compLayer D 1) (compLayer G 2 ∪ compLayer H₃ 3) :=
      Finset.disjoint_union_right.mpr
        ⟨disjoint_compLayer D G (by decide), disjoint_compLayer D H₃ (by decide)⟩
    have hdeg_split : setDegree F S =
        setDegree (compLayer D 1) S +
          (setDegree (compLayer G 2) S + setDegree (compLayer H₃ 3) S) := by
      dsimp only [F, compositeFamily, H₃]
      rw [setDegree_union_of_disjoint hdisj₁, setDegree_union_of_disjoint hdisj₂₃]
    let S₀ := S.map finSumFinEquiv.symm.toEmbedding
    let E := S₀.toLeft
    let T := S₀.toRight
    have hET_card : E.card + T.card = m - 1 := by
      dsimp only [E, T, S₀]
      rw [Finset.card_toLeft_add_card_toRight, Finset.card_map, hScard]
    have hT_le : T.card ≤ 3 := fin3_card_le_three T
    rw [hdeg_split, setDegree_compLayer D 1 S, setDegree_compLayer G 2 S,
      setDegree_compLayer H₃ 3 S]
    change m + 4 ≤
      setDegree D E * setDegree ((Finset.univ : Finset (Fin 3)).powersetCard 1) T +
        (setDegree G E * setDegree ((Finset.univ : Finset (Fin 3)).powersetCard 2) T +
          setDegree H₃ E * setDegree ((Finset.univ : Finset (Fin 3)).powersetCard 3) T)
    have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
    rcases hcases with hT0 | hT1 | hT2 | hT3
    · have hEcard : E.card = m - 1 := by omega
      have hdegD := hD0 E hEcard
      rw [fin3_deg_zero T hT0]
      omega
    · have hEcard : E.card = m - 2 := by omega
      have hdegD := two_mul_setDegree_ge hm hD_unif hD0 E hEcard
      rcases fin3_deg_one T hT1 with ⟨hd1, hd3⟩
      have hdH₃ : setDegree H₃ E = 1 := by
        dsimp only [H₃]
        rw [setDegree_powersetCard_univ E (by omega), hEcard, Nat.sub_self, Nat.choose_zero_right]
      rw [hd1, hd3, hdH₃]
      omega
    · have hEcard : E.card = m - 3 := by omega
      obtain ⟨A, hAG, hEA⟩ := hD2 E hEcard
      have hdegG : 1 ≤ setDegree G E := by
        unfold setDegree
        exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAG, hEA⟩⟩
      rcases fin3_deg_two T hT2 with ⟨hd2, hd3⟩
      have hdH₃ : setDegree H₃ E = m + 3 := by
        dsimp only [H₃]
        rw [setDegree_powersetCard_univ E (by omega), hEcard]
        have h1 : 2 * m - (m - 3) = m + 3 := by omega
        have h2 : m - 2 - (m - 3) = 1 := by omega
        rw [h1, h2, Nat.choose_one_right]
      rw [hd2, hd3, hdH₃]
      omega
    · have hEcard : E.card = m - 4 := by omega
      have hd3 := fin3_deg_three T hT3
      have hdH₃ : m + 4 ≤ setDegree H₃ E := by
        dsimp only [H₃]
        rw [setDegree_powersetCard_univ E (by omega), hEcard]
        have h1 : 2 * m - (m - 4) = m + 4 := by omega
        have h2 : m - 2 - (m - 4) = 2 := by omega
        have hsub : m + 4 - 1 = m + 3 := by omega
        rw [h1, h2, Nat.choose_two_right, hsub]
        have hmul : (m + 4) * 2 ≤ (m + 4) * (m + 3) :=
          Nat.mul_le_mul_left (m + 4) (by omega)
        omega
      rw [hd3]
      omega

end HuangZhang240714091
