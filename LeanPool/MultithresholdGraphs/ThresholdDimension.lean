/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MultithresholdGraphs.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Boundedness of `Θ(G)` When `t(Gᶜ) = 2` (Puleo 2020, Open Question 4)

Source: Gregory J. Puleo, "Some Results on Multithreshold Graphs",
*Graphs and Combinatorics* 36(3) (2020), 913–919 (`doi:10.1007/s00373-020-02168-7`,
published version of `arXiv:1905.00099v1`), Section 4, Open Question 4 (lines 396–398):

> **Open Question 4.** Is `Θ(G)` bounded on the class of graphs `G` with `t(\overline{G}) = 2`?

## Verbatim Definitions & Machine-Checked Equivalences
- Every graph in Jamison–Sprague (2020) and Puleo (2020) is a finite simple undirected graph,
  canonically represented up to isomorphism on `Fin n` (`SimpleGraph (Fin n)`).
- `IsMultithresholdRep θ G r` and `IsMultithresholdWith θ G` formalize Puleo's Section 1
  `(θ_1, ..., θ_k)`-threshold representation (`θ` strictly increasing, `G.Adj v w` iff
  `#{i | θ_i ≤ r v + r w}` is odd for `v ≠ w`).
- `IsKThreshold G k` formalizes "`G` is a `k`-threshold graph", and `thresholdNumber G` (`Θ(G)`)
  is the smallest nonnegative integer `k` such that `IsKThreshold G k`.
- `IsThresholdGraph G` (`IsKThreshold G 1`) formalizes classical threshold graphs,
  `HasThresholdCover H m` formalizes "`H` is the union of `m` threshold graphs on `V`", and
  `thresholdDim H` (`t(H)`, Cozzens–Leibowitz 1984) is the smallest nonnegative integer `m`
  such that `HasThresholdCover H m`.
- `OpenQuestion4` formalizes the literal statement of Open Question 4:
  `∃ B : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), thresholdDim Gᶜ = 2 → thresholdNumber G ≤ B`.
- Below the core definitions, we include preliminary equivalence theorems verifying:
  1. Existence and monotonicity of `k`-threshold representations on `Fin n`
     (`exists_isKThreshold`, `IsKThreshold.mono`, `thresholdNumber_le_iff`).
  2. Existence of threshold covers, complement invariance of `IsThresholdGraph` on `Fin n`, and
     the exact characterization `thresholdDim_compl_eq_two_iff`:
     `thresholdDim Gᶜ = 2 ↔ ¬ IsThresholdGraph G and is the intersection of two threshold graphs.
  3. Equivalence `openQuestion4_iff_threshold_inter`: `OpenQuestion4` holds iff `Θ(T₁ ⊓ T₂)` is
     uniformly bounded over all pairs of finite threshold graphs `T₁, T₂`.
-/

@[expose] public section

namespace MultithresholdGraphs

/-! ### Preliminary Equivalence Theorems -/

theorem isThresholdGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsThresholdGraph G ↔
      ∃ (θ : ℝ) (r : V → ℝ), ∀ v w : V, v ≠ w → (G.Adj v w ↔ θ ≤ r v + r w) := by
  constructor
  · rintro ⟨θ, _, r, hr⟩
    refine ⟨θ 0, r, fun v w hvw ↦ (hr v w hvw).trans ?_⟩
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [huniv, Finset.filter_singleton]
    by_cases h : θ 0 ≤ r v + r w <;> simp [h]
  · rintro ⟨θ, r, hr⟩
    refine ⟨fun _ ↦ θ, Subsingleton.strictMono _, r, fun v w hvw ↦ (hr v w hvw).trans ?_⟩
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [huniv, Finset.filter_singleton]
    by_cases h : θ ≤ r v + r w <;> simp [h]

theorem isThresholdGraph_bot {V : Type*} : IsThresholdGraph (⊥ : SimpleGraph V) := by
  rw [isThresholdGraph_iff]
  exact ⟨1, fun _ ↦ 0, fun _ _ _ ↦ by simp⟩

theorem isThresholdGraph_top {V : Type*} : IsThresholdGraph (⊤ : SimpleGraph V) := by
  rw [isThresholdGraph_iff]
  exact ⟨0, fun _ ↦ 1, fun v w hvw ↦ by simp [hvw]⟩

theorem isThresholdGraph_compl {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsThresholdGraph G) : IsThresholdGraph Gᶜ := by
  classical
  let _ := Fintype.ofFinite V
  rw [isThresholdGraph_iff] at hG ⊢
  rcases hG with ⟨θ, r, hr⟩
  let sums : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image fun p : V × V ↦ r p.1 + r p.2
  let S : Finset ℝ := sums.filter (· < θ)
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm_lt : m < θ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    refine ⟨-m, fun v ↦ -r v, fun v w hvw ↦ ?_⟩
    rw [SimpleGraph.compl_adj, hr v w hvw, not_le]
    simp only [ne_eq, hvw, not_false_eq_true, true_and]
    constructor
    · intro hlt
      have hmem : r v + r w ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(v, w), by simp, rfl⟩, hlt⟩
      have hle : r v + r w ≤ m := Finset.le_max' S (r v + r w) hmem
      linarith
    · intro hle
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, fun _ ↦ 0, fun v w hvw ↦ ?_⟩
    rw [SimpleGraph.compl_adj, hr v w hvw, not_le]
    simp only [ne_eq, hvw, not_false_eq_true, true_and]
    have hge : ¬ r v + r w < θ := by
      intro hlt
      have hmem : r v + r w ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(v, w), by simp, rfl⟩, hlt⟩
      rw [hS] at hmem
      exact Finset.notMem_empty _ hmem
    simp [hge]

theorem isThresholdGraph_compl_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsThresholdGraph Gᶜ ↔ IsThresholdGraph G :=
  ⟨fun h ↦ compl_compl G ▸ isThresholdGraph_compl h, isThresholdGraph_compl⟩

theorem IsKThreshold.succ {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsKThreshold G k) : IsKThreshold G (k + 1) := by
  classical
  let _ := Fintype.ofFinite V
  rcases h with ⟨θ, hmono, r, hr⟩
  let θTop : ℝ := (∑ i : Fin k, |θ i|) + 2 * (∑ u : V, |r u|) + 1
  let θ' : Fin (k + 1) → ℝ := fun i ↦ if hi : i.val < k then θ ⟨i.val, hi⟩ else θTop
  have hsum_r_nonneg : 0 ≤ ∑ u : V, |r u| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlt_top : ∀ j : Fin k, θ j < θTop := by
    intro j
    have hj : θ j ≤ ∑ i : Fin k, |θ i| :=
      le_trans (le_abs_self (θ j))
        (Finset.single_le_sum (fun i _ ↦ abs_nonneg (θ i)) (Finset.mem_univ j))
    linarith
  have hmono' : StrictMono θ' := by
    intro a b hab
    change a.val < b.val at hab
    by_cases hb : b.val < k
    · have ha : a.val < k := lt_trans hab hb
      simp only [θ', ha, hb, ↓reduceDIte]
      exact hmono (show (⟨a.val, ha⟩ : Fin k) < ⟨b.val, hb⟩ from hab)
    · have ha : a.val < k := by omega
      simp only [θ', ha, hb, ↓reduceDIte]
      exact hlt_top ⟨a.val, ha⟩
  refine ⟨θ', hmono', r, fun v w hvw ↦ (hr v w hvw).trans ?_⟩
  have hr_lt : r v + r w < θTop := by
    have hv : r v ≤ ∑ u : V, |r u| :=
      le_trans (le_abs_self (r v))
        (Finset.single_le_sum (fun u _ ↦ abs_nonneg (r u)) (Finset.mem_univ v))
    have hw : r w ≤ ∑ u : V, |r u| :=
      le_trans (le_abs_self (r w))
        (Finset.single_le_sum (fun u _ ↦ abs_nonneg (r u)) (Finset.mem_univ w))
    have hsum_θ_nonneg : 0 ≤ ∑ i : Fin k, |θ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hcard :
      (Finset.univ.filter fun i : Fin (k + 1) ↦ θ' i ≤ r v + r w) =
        (Finset.univ.filter fun j : Fin k ↦ θ j ≤ r v + r w).map
          ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      by_cases hik : i.val < k
      · refine ⟨⟨i.val, hik⟩, ?_, ?_⟩
        · simpa [θ', hik] using hi
        · ext; rfl
      · simp only [θ', hik, ↓reduceDIte] at hi
        linarith
    · rintro ⟨j, hj, rfl⟩
      simpa [θ', j.isLt] using hj
  rw [hcard, Finset.card_map]

theorem IsKThreshold.mono {V : Type*} [Finite V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsKThreshold G k₁) : IsKThreshold G k₂ := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.succ

private lemma pow_three_pair_inj {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : 3 ^ a + 3 ^ b = 3 ^ c + 3 ^ d) : a = c ∧ b = d := by
  have ha0 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hc0 : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by norm_num)
  have hbd : b = d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 3 ^ a < 3 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
      have h2 : 3 ^ (b + 1) ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at h2
      omega
    · have h1 : 3 ^ c < 3 ^ d := Nat.pow_lt_pow_right (by norm_num) hcd
      have h2 : 3 ^ (d + 1) ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hgt
      rw [pow_succ] at h2
      omega
  subst hbd
  have hac_pow : (3 : ℕ) ^ a = 3 ^ c := by omega
  exact ⟨Nat.pow_right_injective (by norm_num) hac_pow, rfl⟩

private lemma pow_three_sym_inj {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (heq : 3 ^ a + 3 ^ b = 3 ^ c + 3 ^ d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases lt_or_gt_of_ne hab with hab_lt | hab_gt <;>
    rcases lt_or_gt_of_ne hcd with hcd_lt | hcd_gt
  · exact Or.inl (pow_three_pair_inj hab_lt hcd_lt heq)
  · rw [add_comm (3 ^ c)] at heq
    rcases pow_three_pair_inj hab_lt hcd_gt heq with ⟨rfl, rfl⟩
    exact Or.inr ⟨rfl, rfl⟩
  · rw [add_comm (3 ^ a)] at heq
    rcases pow_three_pair_inj hab_gt hcd_lt heq with ⟨rfl, rfl⟩
    exact Or.inr ⟨rfl, rfl⟩
  · rw [add_comm (3 ^ a), add_comm (3 ^ c)] at heq
    rcases pow_three_pair_inj hab_gt hcd_gt heq with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩

theorem exists_isKThreshold {n : ℕ} (G : SimpleGraph (Fin n)) : ∃ k : ℕ, IsKThreshold G k := by
  classical
  let M : ℕ := 2 * 3 ^ n
  let active : ℕ → Prop := fun m ↦ ∃ u v : Fin n, G.Adj u v ∧ 3 ^ (u : ℕ) + 3 ^ (v : ℕ) = m
  let a : ℕ → ℝ := fun m ↦ if active m then (m : ℝ) - 1 / 4 else (m : ℝ) + 1 / 4
  let b : ℕ → ℝ := fun m ↦ (m : ℝ) + 1 / 2
  let θ : Fin (2 * M) → ℝ := fun i ↦ if i.val % 2 = 0 then a (i.val / 2) else b (i.val / 2)
  have ha_lo : ∀ m : ℕ, (m : ℝ) - 1 / 4 ≤ a m := by
    intro m; simp only [a]; split_ifs <;> linarith
  have ha_hi : ∀ m : ℕ, a m ≤ (m : ℝ) + 1 / 4 := by
    intro m; simp only [a]; split_ifs <;> linarith
  have hmono : StrictMono θ := by
    intro i j hij
    change i.val < j.val at hij
    by_cases hdiv : i.val / 2 < j.val / 2
    · have h1 : θ i ≤ (↑(i.val / 2) : ℝ) + 1 / 2 := by
        simp only [θ]; split_ifs
        · exact le_trans (ha_hi _) (by linarith)
        · simp [b]
      have h2 : (↑(j.val / 2) : ℝ) - 1 / 4 ≤ θ j := by
        simp only [θ]; split_ifs
        · exact ha_lo _
        · simp [b]; linarith
      have h3 : (↑(i.val / 2) : ℝ) + 1 ≤ (↑(j.val / 2) : ℝ) := by exact_mod_cast hdiv
      linarith
    · have heq : i.val / 2 = j.val / 2 := by omega
      have hi0 : i.val % 2 = 0 := by omega
      have hj1 : j.val % 2 = 1 := by omega
      simp only [θ, hi0, hj1, ↓reduceIte, one_ne_zero, heq]
      exact lt_of_le_of_lt (ha_hi _) (by simp [b]; linarith)
  refine ⟨2 * M, θ, hmono, fun v ↦ (3 : ℝ) ^ (v : ℕ), fun v w hvw ↦ ?_⟩
  let s : ℕ := 3 ^ (v : ℕ) + 3 ^ (w : ℕ)
  have hs_lt : s < M := by
    have hv : 3 ^ (v : ℕ) < 3 ^ n := Nat.pow_lt_pow_right (by norm_num) v.isLt
    have hw : 3 ^ (w : ℕ) < 3 ^ n := Nat.pow_lt_pow_right (by norm_num) w.isLt
    omega
  have hr_sum : ((3 : ℝ) ^ (v : ℕ) + (3 : ℝ) ^ (w : ℕ)) = (s : ℝ) := by
    simp [s, Nat.cast_add, Nat.cast_pow]
  rw [hr_sum]
  let below : Finset (Fin (2 * M)) := Finset.univ.filter fun i : Fin (2 * M) ↦ i.val < 2 * s
  let idx0 : Fin (2 * M) := ⟨2 * s, by omega⟩
  have hbelow_card : below.card = 2 * s := by
    have hmap : below.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range (2 * s) := by
      ext x
      simp only [below, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    simpa using congrArg Finset.card hmap
  have hfilter :
      (Finset.univ.filter fun i : Fin (2 * M) ↦ θ i ≤ (s : ℝ)) =
        if active s then insert idx0 below else below := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : i.val < 2 * s
    · have hmem_below : i ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      have hdiv : i.val / 2 < s := by omega
      have hdiv_le : (↑(i.val / 2) : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hdiv
      have hθ_le : θ i ≤ (s : ℝ) := by
        simp only [θ]; split_ifs
        · exact le_trans (ha_hi _) (by linarith)
        · simp only [b]; linarith
      split_ifs <;> simp [hθ_le, hmem_below]
    · by_cases heq2 : i.val = 2 * s
      · have hi_eq : i = idx0 := Fin.ext heq2
        subst hi_eq
        have hnot_below : idx0 ∉ below := by simp [below, idx0]
        have hθ0 : θ idx0 = a s := by
          have hmod : (2 * s) % 2 = 0 := by omega
          have hq : (2 * s) / 2 = s := by omega
          simp [θ, idx0, hmod, hq]
        rw [hθ0]
        by_cases hact : active s
        · have ha_le : a s ≤ (s : ℝ) := by simp only [a, hact, ↓reduceIte]; linarith
          simp [hact, ha_le]
        · have ha_gt : ¬ a s ≤ (s : ℝ) := by simp only [a, hact, ↓reduceIte]; linarith
          simp [hact, ha_gt, hnot_below]
      · have hgt : 2 * s < i.val := by omega
        have hnot_below : i ∉ below := by simp [below]; omega
        have hne_idx0 : i ≠ idx0 := fun h ↦ heq2 (congrArg Fin.val h)
        have hθ_gt : ¬ θ i ≤ (s : ℝ) := by
          by_cases hq_eq : i.val / 2 = s
          · have hmod1 : i.val % 2 = 1 := by omega
            simp only [θ, hmod1, one_ne_zero, ↓reduceIte, hq_eq, b]
            linarith
          · have hq_gt : s < i.val / 2 := by omega
            have hq_le : (s : ℝ) + 1 ≤ (↑(i.val / 2) : ℝ) := by exact_mod_cast hq_gt
            simp only [θ]; split_ifs
            · have := ha_lo (i.val / 2); linarith
            · simp only [b]; linarith
        split_ifs <;> simp [hθ_gt, hnot_below, hne_idx0]
  have hact_iff : active s ↔ G.Adj v w := by
    constructor
    · rintro ⟨u', v', hadj, hsum⟩
      have huv' : (u' : ℕ) ≠ (v' : ℕ) := Fin.val_ne_of_ne (G.ne_of_adj hadj)
      have hvw_val : (v : ℕ) ≠ (w : ℕ) := Fin.val_ne_of_ne hvw
      rcases pow_three_sym_inj huv' hvw_val hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (Fin.ext h1) ▸ (Fin.ext h2) ▸ hadj
      · exact (Fin.ext h2) ▸ (Fin.ext h1) ▸ hadj.symm
    · intro hadj
      exact ⟨v, w, hadj, rfl⟩
  rw [hfilter]
  by_cases hact : active s
  · have hnot_below : idx0 ∉ below := by simp [below, idx0]
    simp only [hact, ↓reduceIte, Finset.card_insert_of_notMem hnot_below, hbelow_card,
      hact_iff.mp hact, true_iff]
    exact ⟨s, by ring⟩
  · simp only [hact, ↓reduceIte, hbelow_card, hact_iff.not.mp hact, false_iff, Nat.not_odd_iff_even]
    exact ⟨s, by ring⟩

theorem thresholdNumber_spec {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsKThreshold G (thresholdNumber G) :=
  Nat.sInf_mem (s := {k | IsKThreshold G k}) (exists_isKThreshold G)

theorem thresholdNumber_le_iff {n : ℕ} (G : SimpleGraph (Fin n)) (B : ℕ) :
    thresholdNumber G ≤ B ↔ IsKThreshold G B :=
  ⟨fun h ↦ (thresholdNumber_spec G).mono h, fun h ↦ Nat.sInf_le h⟩

private lemma isThresholdGraph_singleEdge {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    IsThresholdGraph (SimpleGraph.fromEdgeSet {s(u, v)}) := by
  rw [isThresholdGraph_iff]
  refine ⟨2, fun x ↦ if x = u ∨ x = v then 1 else 0, fun x y hxy ↦ ?_⟩
  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
    Prod.mk.injEq, Prod.swap_prod_mk, ne_eq, hxy, not_false_eq_true, and_true]
  by_cases hx : x = u ∨ x = v <;> by_cases hy : y = u ∨ y = v
  · simp only [hx, hy, ↓reduceIte]
    norm_num
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hxy
  · simp only [hx, hy, ↓reduceIte]; norm_num; tauto
  · simp only [hx, hy, ↓reduceIte]; norm_num; tauto
  · simp only [hx, hy, ↓reduceIte]; norm_num; tauto

theorem exists_hasThresholdCover {n : ℕ} (H : SimpleGraph (Fin n)) :
    ∃ m : ℕ, HasThresholdCover H m := by
  classical
  let e := finProdFinEquiv (m := n) (n := n)
  let T : Fin (n * n) → SimpleGraph (Fin n) := fun i ↦
    let p := e.symm i
    if H.Adj p.1 p.2 then SimpleGraph.fromEdgeSet {s(p.1, p.2)} else ⊥
  refine ⟨n * n, T, fun i ↦ ?_, ?_⟩
  · dsimp only [T]
    split_ifs with h
    · exact isThresholdGraph_singleEdge (H.ne_of_adj h)
    · exact isThresholdGraph_bot
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro hxy
      refine ⟨e (x, y), ?_⟩
      simp [T, hxy, SimpleGraph.fromEdgeSet_adj, H.ne_of_adj hxy]
    · rintro ⟨i, hi⟩
      dsimp only [T] at hi
      split_ifs at hi with h
      · rw [SimpleGraph.fromEdgeSet_adj] at hi
        rcases hi with ⟨hmem, _⟩
        simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact h.symm
      · exact False.elim hi

theorem thresholdDim_spec {n : ℕ} (H : SimpleGraph (Fin n)) :
    HasThresholdCover H (thresholdDim H) :=
  Nat.sInf_mem (s := {m | HasThresholdCover H m}) (exists_hasThresholdCover H)

theorem thresholdDim_le_one_iff {n : ℕ} (H : SimpleGraph (Fin n)) :
    thresholdDim H ≤ 1 ↔ IsThresholdGraph H := by
  constructor
  · intro hle
    have hspec := thresholdDim_spec H
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · rw [h0] at hspec
      rcases hspec with ⟨T, _, rfl⟩
      convert isThresholdGraph_bot using 1
      ext x y; simp
    · rw [h1] at hspec
      rcases hspec with ⟨T, hT, rfl⟩
      convert hT 0 using 1
      ext x y; simp
  · intro hH
    have hcov : HasThresholdCover H 1 := by
      refine ⟨fun _ ↦ H, fun _ ↦ hH, ?_⟩
      ext x y; simp
    exact Nat.sInf_le hcov

theorem thresholdDim_le_two_iff {n : ℕ} (H : SimpleGraph (Fin n)) :
    thresholdDim H ≤ 2 ↔
      ∃ T₁ T₂ : SimpleGraph (Fin n), IsThresholdGraph T₁ ∧ IsThresholdGraph T₂ ∧ H = T₁ ⊔ T₂ := by
  constructor
  · intro hle
    have hspec := thresholdDim_spec H
    have hm : thresholdDim H = 0 ∨ thresholdDim H = 1 ∨ thresholdDim H = 2 := by omega
    rcases hm with h0 | h1 | h2
    · rw [h0] at hspec
      rcases hspec with ⟨T, _, rfl⟩
      refine ⟨⊥, ⊥, isThresholdGraph_bot, isThresholdGraph_bot, ?_⟩
      ext x y; simp
    · have hth : IsThresholdGraph H := (thresholdDim_le_one_iff H).mp (by omega)
      exact ⟨H, H, hth, hth, (sup_idem H).symm⟩
    · rw [h2] at hspec
      rcases hspec with ⟨T, hT, rfl⟩
      refine ⟨T 0, T 1, hT 0, hT 1, ?_⟩
      ext x y
      simp only [SimpleGraph.iSup_adj, SimpleGraph.sup_adj, Fin.exists_fin_two]
  · rintro ⟨T₁, T₂, hT₁, hT₂, rfl⟩
    have hcov : HasThresholdCover (T₁ ⊔ T₂) 2 := by
      refine ⟨![T₁, T₂], ?_, ?_⟩
      · intro i; fin_cases i <;> assumption
      · ext x y
        simp only [SimpleGraph.sup_adj, SimpleGraph.iSup_adj, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Nat.sInf_le hcov

theorem thresholdDim_compl_eq_two_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    thresholdDim Gᶜ = 2 ↔
      ¬ IsThresholdGraph G ∧
        ∃ T₁ T₂ : SimpleGraph (Fin n), IsThresholdGraph T₁ ∧ IsThresholdGraph T₂ ∧ G = T₁ ⊓ T₂ := by
  have h_eq : thresholdDim Gᶜ = 2 ↔ thresholdDim Gᶜ ≤ 2 ∧ ¬ thresholdDim Gᶜ ≤ 1 := by omega
  rw [h_eq, thresholdDim_le_two_iff, thresholdDim_le_one_iff, isThresholdGraph_compl_iff, and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨S₁, S₂, hS₁, hS₂, hGc⟩
    refine ⟨S₁ᶜ, S₂ᶜ, isThresholdGraph_compl hS₁, isThresholdGraph_compl hS₂, ?_⟩
    calc
      G = Gᶜᶜ := (compl_compl G).symm
      _ = (S₁ ⊔ S₂)ᶜ := by rw [hGc]
      _ = S₁ᶜ ⊓ S₂ᶜ := compl_sup
  · rintro ⟨T₁, T₂, hT₁, hT₂, rfl⟩
    refine ⟨T₁ᶜ, T₂ᶜ, isThresholdGraph_compl hT₁, isThresholdGraph_compl hT₂, ?_⟩
    exact compl_inf

theorem openQuestion4_iff_threshold_inter :
    OpenQuestion4 ↔
      ∃ B : ℕ, ∀ (n : ℕ) (T₁ T₂ : SimpleGraph (Fin n)),
        IsThresholdGraph T₁ → IsThresholdGraph T₂ → thresholdNumber (T₁ ⊓ T₂) ≤ B := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨max B 1, fun n T₁ T₂ hT₁ hT₂ ↦ ?_⟩
    by_cases hth : IsThresholdGraph (T₁ ⊓ T₂)
    · have h1 : thresholdNumber (T₁ ⊓ T₂) ≤ 1 := (thresholdNumber_le_iff (T₁ ⊓ T₂) 1).mpr hth
      omega
    · have ht2 : thresholdDim (T₁ ⊓ T₂)ᶜ = 2 :=
        (thresholdDim_compl_eq_two_iff (T₁ ⊓ T₂)).mpr ⟨hth, T₁, T₂, hT₁, hT₂, rfl⟩
      exact le_trans (hB n (T₁ ⊓ T₂) ht2) (le_max_left B 1)
  · rintro ⟨B, hB⟩
    refine ⟨B, fun n G hG ↦ ?_⟩
    rcases (thresholdDim_compl_eq_two_iff G).mp hG with ⟨_, T₁, T₂, hT₁, hT₂, rfl⟩
    exact hB n T₁ T₂ hT₁ hT₂

private def pullGraph {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) : SimpleGraph W where
  Adj x y := G.Adj (e x) (e y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x ↦ G.loopless.irrefl (e x)⟩

@[simp]
private lemma pullGraph_adj {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (x y : W) :
    (pullGraph e G).Adj x y ↔ G.Adj (e x) (e y) :=
  Iff.rfl

private lemma isThresholdGraph_pullGraph {V W : Type*} (e : W ≃ V) {G : SimpleGraph V}
    (hG : IsThresholdGraph G) : IsThresholdGraph (pullGraph e G) := by
  rw [isThresholdGraph_iff] at hG ⊢
  rcases hG with ⟨θ, r, hr⟩
  exact ⟨θ, fun x ↦ r (e x), fun x y hxy ↦ by simpa using hr (e x) (e y) (e.injective.ne hxy)⟩

private lemma isKThreshold_of_pullGraph {V W : Type*} (e : W ≃ V) {G : SimpleGraph V} {k : ℕ}
    (h : IsKThreshold (pullGraph e G) k) : IsKThreshold G k := by
  rcases h with ⟨θ, hmono, r, hr⟩
  refine ⟨θ, hmono, fun v ↦ r (e.symm v), fun v w hvw ↦ ?_⟩
  have hvw' : e.symm v ≠ e.symm w := e.symm.injective.ne hvw
  simpa using hr (e.symm v) (e.symm w) hvw'

private def thresholdOfWeight {V : Type*} (w : V → ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ 0 ≤ w u + w v
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by linarith⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
private lemma thresholdOfWeight_adj {V : Type*} (w : V → ℝ) (u v : V) :
    (thresholdOfWeight w).Adj u v ↔ u ≠ v ∧ 0 ≤ w u + w v :=
  Iff.rfl

private lemma isThresholdGraph_thresholdOfWeight {V : Type*} (w : V → ℝ) :
    IsThresholdGraph (thresholdOfWeight w) :=
  (isThresholdGraph_iff _).mpr ⟨0, w, fun _ _ hvw ↦ by simp [hvw]⟩

private def w₁ (m : ℕ) : (Fin m × Fin m) ⊕ (Fin m × Fin m) → ℝ
  | Sum.inl a => -((a.1.val : ℝ) + 1)
  | Sum.inr b => (b.1.val : ℝ) + 1

private def w₂ (m : ℕ) : (Fin m × Fin m) ⊕ (Fin m × Fin m) → ℝ
  | Sum.inl a => (m : ℝ) - (a.2.val : ℝ)
  | Sum.inr b => (b.2.val : ℝ) - (m : ℝ)

private def T₁Graph (m : ℕ) : SimpleGraph ((Fin m × Fin m) ⊕ (Fin m × Fin m)) :=
  thresholdOfWeight (w₁ m)

private def T₂Graph (m : ℕ) : SimpleGraph ((Fin m × Fin m) ⊕ (Fin m × Fin m)) :=
  thresholdOfWeight (w₂ m)

private def domBool {m : ℕ} (a u : Fin m × Fin m) : Bool :=
  decide (a.1 ≤ u.1 ∧ a.2 ≤ u.2)

private lemma inter_adj_inl_inr {m : ℕ} (a b : Fin m × Fin m) :
    (T₁Graph m ⊓ T₂Graph m).Adj (Sum.inl a) (Sum.inr b) ↔ domBool a b = true := by
  simp only [SimpleGraph.inf_adj, T₁Graph, T₂Graph, thresholdOfWeight_adj, w₁, w₂,
    ne_eq, reduceCtorEq, not_false_eq_true, true_and, domBool, decide_eq_true_eq, Fin.le_def]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (a.1.val : ℝ) ≤ (b.1.val : ℝ) := by linarith
    have h2' : (a.2.val : ℝ) ≤ (b.2.val : ℝ) := by linarith
    exact ⟨Nat.cast_le.mp h1', Nat.cast_le.mp h2'⟩
  · rintro ⟨h1, h2⟩
    have h1' : (a.1.val : ℝ) ≤ (b.1.val : ℝ) := Nat.cast_le.mpr h1
    have h2' : (a.2.val : ℝ) ≤ (b.2.val : ℝ) := Nat.cast_le.mpr h2
    exact ⟨by linarith, by linarith⟩

private lemma flip_telescope (P : ℕ → Bool) (c : ℕ → ℕ) :
    ∀ K : ℕ, (∀ s < K, c s ≤ c (s + 1)) →
      (∀ s < K, P s ≠ P (s + 1) → c s + 1 ≤ c (s + 1)) →
      (∑ s ∈ Finset.range K, if P s = P (s + 1) then 0 else 1) + c 0 ≤ c K := by
  intro K
  induction K with
  | zero =>
    intro _ _
    simp
  | succ K ih =>
    intro hmono hstep
    rw [Finset.sum_range_succ]
    have hprev := ih (fun s hs ↦ hmono s (by omega)) (fun s hs ↦ hstep s (by omega))
    by_cases heq : P K = P (K + 1)
    · have hm := hmono K (by omega)
      simp only [heq, ↓reduceIte]
      omega
    · have hs := hstep K (by omega) heq
      simp only [heq, ↓reduceIte]
      omega

private lemma path_charging (x : ℕ → ℕ) :
    ∀ (K p : ℕ), p ≤ K →
      ∑ t ∈ Finset.range (K + 1), x t ≤ x p + ∑ s ∈ Finset.range K, max (x s) (x (s + 1)) := by
  intro K
  induction K with
  | zero =>
    intro p hp
    have hp0 : p = 0 := by omega
    subst hp0
    simp
  | succ K ih =>
    intro p hp
    rw [Finset.sum_range_succ x (K + 1), Finset.sum_range_succ (fun s ↦ max (x s) (x (s + 1))) K]
    by_cases hle : p ≤ K
    · have h1 := ih p hle
      have h2 : x (K + 1) ≤ max (x K) (x (K + 1)) := le_max_right _ _
      omega
    · have hpK : p = K + 1 := by omega
      subst hpK
      have h1 := ih K (le_refl K)
      have h2 : x K ≤ max (x K) (x (K + 1)) := le_max_left _ _
      omega

private def gridMu {m : ℕ} (u : Fin m × Fin m) : ℕ :=
  min (u.1.val + 1) (u.2.val + 1)

private lemma grid_diff_ge_of_lt {m : ℕ} {u v : Fin m × Fin m}
    (h : u.1 < v.1 ∨ u.2 < v.2) :
    gridMu v ≤ ∑ a : Fin m × Fin m, if domBool a u = domBool a v then 0 else 1 := by
  rcases h with h1 | h2
  · let g : Fin (v.2.val + 1) → Fin m × Fin m := fun j ↦ (v.1, ⟨j.val, by omega⟩)
    have hg : Function.Injective g := fun j₁ j₂ heq ↦
      Fin.ext (congrArg (fun q ↦ q.2.val) heq)
    let S : Finset (Fin m × Fin m) := Finset.univ.image g
    have hsub : ∑ a ∈ S, (if domBool a u = domBool a v then 0 else 1) ≤
        ∑ a : Fin m × Fin m, (if domBool a u = domBool a v then 0 else 1) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hval : ∀ a ∈ S, (if domBool a u = domBool a v then 0 else 1) = 1 := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
      have hu : domBool (g j) u = false := by
        simp only [g, domBool, decide_eq_false_iff_not, not_and]
        intro hle _
        exact absurd hle (not_le_of_gt h1)
      have hv : domBool (g j) v = true := by
        simp only [g, domBool, decide_eq_true_eq, Fin.le_def]
        exact ⟨le_rfl, by omega⟩
      simp [hu, hv]
    have hsumS : ∑ a ∈ S, (if domBool a u = domBool a v then 0 else 1) = v.2.val + 1 := by
      rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_image_of_injective _ hg, Finset.card_fin]
    have hmu : gridMu v ≤ v.2.val + 1 := Nat.min_le_right _ _
    omega
  · let g : Fin (v.1.val + 1) → Fin m × Fin m := fun i ↦ (⟨i.val, by omega⟩, v.2)
    have hg : Function.Injective g := fun i₁ i₂ heq ↦
      Fin.ext (congrArg (fun q ↦ q.1.val) heq)
    let S : Finset (Fin m × Fin m) := Finset.univ.image g
    have hsub : ∑ a ∈ S, (if domBool a u = domBool a v then 0 else 1) ≤
        ∑ a : Fin m × Fin m, (if domBool a u = domBool a v then 0 else 1) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hval : ∀ a ∈ S, (if domBool a u = domBool a v then 0 else 1) = 1 := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      have hu : domBool (g i) u = false := by
        simp only [g, domBool, decide_eq_false_iff_not, not_and]
        intro _ hle
        exact absurd hle (not_le_of_gt h2)
      have hv : domBool (g i) v = true := by
        simp only [g, domBool, decide_eq_true_eq, Fin.le_def]
        exact ⟨by omega, le_rfl⟩
      simp [hu, hv]
    have hsumS : ∑ a ∈ S, (if domBool a u = domBool a v then 0 else 1) = v.1.val + 1 := by
      rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_image_of_injective _ hg, Finset.card_fin]
    have hmu : gridMu v ≤ v.1.val + 1 := Nat.min_le_left _ _
    omega

private lemma grid_diff_ge_max {m : ℕ} {u v : Fin m × Fin m} (huv : u ≠ v) :
    max (gridMu u) (gridMu v) ≤
      ∑ a : Fin m × Fin m, if domBool a u = domBool a v then 0 else 1 := by
  have hsymm : (∑ a : Fin m × Fin m, if domBool a v = domBool a u then 0 else 1) =
      ∑ a : Fin m × Fin m, if domBool a u = domBool a v then 0 else 1 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : domBool a u = domBool a v
    · simp [h]
    · simp [h, Ne.symm h]
  by_cases h1 : u.1 < v.1 ∨ u.2 < v.2
  · have hv : gridMu v ≤ ∑ a : Fin m × Fin m, if domBool a u = domBool a v then 0 else 1 :=
      grid_diff_ge_of_lt h1
    by_cases h2 : v.1 < u.1 ∨ v.2 < u.2
    · have hu : gridMu u ≤ ∑ a : Fin m × Fin m, if domBool a u = domBool a v then 0 else 1 := by
        rw [← hsymm]
        exact grid_diff_ge_of_lt h2
      exact max_le hu hv
    · have hle : gridMu u ≤ gridMu v := by
        simp only [not_or, not_lt, Fin.le_def] at h2
        simp only [gridMu]
        omega
      exact max_le (le_trans hle hv) hv
  · have h2 : v.1 < u.1 ∨ v.2 < u.2 := by
      simp only [not_or, not_lt] at h1
      by_contra hnot
      simp only [not_or, not_lt] at hnot
      exact huv (Prod.ext (le_antisymm hnot.1 h1.1) (le_antisymm hnot.2 h1.2))
    have hu : gridMu u ≤ ∑ a : Fin m × Fin m, if domBool a u = domBool a v then 0 else 1 := by
      rw [← hsymm]
      exact grid_diff_ge_of_lt h2
    have hle : gridMu v ≤ gridMu u := by
      simp only [not_or, not_lt, Fin.le_def] at h1
      simp only [gridMu]
      omega
    exact max_le hu (le_trans hle hu)

private lemma sum_gridMu_lower (h : ℕ) :
    h * h * (h + 1) ≤ ∑ u : Fin (2 * h) × Fin (2 * h), gridMu u := by
  let g : Fin h × Fin h → Fin (2 * h) × Fin (2 * h) :=
    fun p ↦ (⟨h + p.1.val, by omega⟩, ⟨h + p.2.val, by omega⟩)
  have hg : Function.Injective g := by
    intro p₁ p₂ heq
    have h1 : h + p₁.1.val = h + p₂.1.val := congrArg (fun q ↦ q.1.val) heq
    have h2 : h + p₁.2.val = h + p₂.2.val := congrArg (fun q ↦ q.2.val) heq
    ext <;> omega
  let Q : Finset (Fin (2 * h) × Fin (2 * h)) := Finset.univ.image g
  have hsub : ∑ u ∈ Q, gridMu u ≤ ∑ u : Fin (2 * h) × Fin (2 * h), gridMu u :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ Q)
  have hterm : ∀ u ∈ Q, h + 1 ≤ gridMu u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
    simp only [g, gridMu]
    omega
  have hconst : h * h * (h + 1) = ∑ _u ∈ Q, (h + 1) := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_image_of_injective _ hg,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  calc
    h * h * (h + 1) = ∑ _u ∈ Q, (h + 1) := hconst
    _ ≤ ∑ u ∈ Q, gridMu u := Finset.sum_le_sum hterm
    _ ≤ ∑ u : Fin (2 * h) × Fin (2 * h), gridMu u := hsub

private lemma not_isKThreshold_grid (B : ℕ) :
    ¬ IsKThreshold (T₁Graph (2 * (4 * (B + 1))) ⊓ T₂Graph (2 * (4 * (B + 1)))) B := by
  classical
  let h : ℕ := 4 * (B + 1)
  let m : ℕ := 2 * h
  have hm : 0 < m := by omega
  let N : ℕ := m * m
  have hN : 0 < N := Nat.mul_pos hm hm
  rintro ⟨θ, _, r, hr⟩
  let eGrid : Fin N ≃ Fin m × Fin m := finProdFinEquiv.symm
  let f : Fin N → ℝ := fun t ↦ r (Sum.inr (eGrid t))
  let τ : Fin N ≃ Fin m × Fin m := (Tuple.sort f).trans eGrid
  have hτ_mono : ∀ ⦃t₁ t₂ : Fin N⦄, t₁ ≤ t₂ → r (Sum.inr (τ t₁)) ≤ r (Sum.inr (τ t₂)) := by
    intro t₁ t₂ hle
    exact Tuple.monotone_sort f hle
  let idx : ℕ → Fin N := fun t ↦ ⟨min t (N - 1), by omega⟩
  let P : Fin m × Fin m → ℕ → Bool := fun a t ↦ domBool a (τ (idx t))
  let c : Fin m × Fin m → ℕ → ℕ := fun a t ↦
    (Finset.univ.filter fun i : Fin B ↦ θ i ≤ r (Sum.inl a) + r (Sum.inr (τ (idx t)))).card
  have hadj_iff : ∀ (a : Fin m × Fin m) (t : ℕ), P a t = true ↔ Odd (c a t) := by
    intro a t
    have h1 := inter_adj_inl_inr a (τ (idx t))
    have h2 := hr (Sum.inl a) (Sum.inr (τ (idx t))) (by simp)
    exact h1.symm.trans h2
  have hflip_bound : ∀ a : Fin m × Fin m,
      ∑ s ∈ Finset.range (N - 1), (if P a s = P a (s + 1) then 0 else 1) ≤ B := by
    intro a
    have hmono : ∀ s < N - 1, c a s ≤ c a (s + 1) := by
      intro s hs
      have hidx_le : idx s ≤ idx (s + 1) := by
        simp only [idx, Fin.le_def]
        omega
      have hr_le : r (Sum.inr (τ (idx s))) ≤ r (Sum.inr (τ (idx (s + 1)))) := hτ_mono hidx_le
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith
    have hstep : ∀ s < N - 1, P a s ≠ P a (s + 1) → c a s + 1 ≤ c a (s + 1) := by
      intro s hs hne
      have hm_le := hmono s hs
      have hc_ne : c a s ≠ c a (s + 1) := by
        intro hceq
        apply hne
        apply Bool.eq_iff_iff.mpr
        rw [hadj_iff, hadj_iff, hceq]
      omega
    have htel := flip_telescope (P a) (c a) (N - 1) hmono hstep
    have hc_top : c a (N - 1) ≤ B := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin B))
        (fun i : Fin B ↦ θ i ≤ r (Sum.inl a) + r (Sum.inr (τ (idx (N - 1)))))
    omega
  have hsum_upper :
      ∑ s ∈ Finset.range (N - 1), ∑ a : Fin m × Fin m, (if P a s = P a (s + 1) then 0 else 1) ≤
        N * B := by
    rw [Finset.sum_comm]
    calc
      ∑ a : Fin m × Fin m, ∑ s ∈ Finset.range (N - 1), (if P a s = P a (s + 1) then 0 else 1) ≤
          ∑ _a : Fin m × Fin m, B := Finset.sum_le_sum fun a _ ↦ hflip_bound a
      _ = N * B := by
        simp [N, Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
  let x : ℕ → ℕ := fun t ↦ gridMu (τ (idx t))
  have hstep_lower : ∀ s ∈ Finset.range (N - 1),
      max (x s) (x (s + 1)) ≤ ∑ a : Fin m × Fin m, (if P a s = P a (s + 1) then 0 else 1) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hidx_ne : idx s ≠ idx (s + 1) := by
      intro heq
      have hv : (idx s).val = (idx (s + 1)).val := congrArg Fin.val heq
      simp only [idx] at hv
      omega
    exact grid_diff_ge_max (τ.injective.ne hidx_ne)
  let u₀ : Fin m × Fin m := (⟨0, hm⟩, ⟨0, hm⟩)
  let p₀ : Fin N := τ.symm u₀
  have hp₀_le : p₀.val ≤ N - 1 := by omega
  have hxp₀ : x p₀.val = 1 := by
    have hidx_p₀ : idx p₀.val = p₀ := by
      ext
      simp only [idx]
      omega
    change gridMu (τ (idx p₀.val)) = 1
    rw [hidx_p₀]
    simp [p₀, u₀, gridMu]
  have hpath := path_charging x (N - 1) p₀.val hp₀_le
  have hN_eq : N - 1 + 1 = N := by omega
  rw [hN_eq, hxp₀] at hpath
  have hsum_x : ∑ t ∈ Finset.range N, x t = ∑ u : Fin m × Fin m, gridMu u := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hx_fin : ∀ i : Fin N, x i.val = gridMu (τ i) := by
      intro i
      have hi : idx i.val = i := by
        ext
        simp only [idx]
        omega
      change gridMu (τ (idx i.val)) = gridMu (τ i)
      rw [hi]
    simp_rw [hx_fin]
    exact Equiv.sum_comp τ gridMu
  have hmu_lower : h * h * (h + 1) ≤ ∑ t ∈ Finset.range N, x t := by
    rw [hsum_x]
    exact sum_gridMu_lower h
  have hpath2 : ∑ s ∈ Finset.range (N - 1), max (x s) (x (s + 1)) ≤ N * B :=
    le_trans (Finset.sum_le_sum hstep_lower) hsum_upper
  have hcomb : h * h * (h + 1) ≤ 1 + N * B := by omega
  have hstrict : 1 + N * B < h * h * (h + 1) := by
    dsimp only [N, m, h]
    nlinarith
  omega

/-- Negative resolution of Puleo (2020), Section 4, Open Question 4:
`Θ(G)` is NOT bounded on the class of graphs `G` with `t(Gᶜ) = 2`. -/
theorem puleo_open_question_4_false : ¬ OpenQuestion4 := by
  rw [openQuestion4_iff_threshold_inter]
  rintro ⟨B, hB⟩
  let m : ℕ := 2 * (4 * (B + 1))
  let V := (Fin m × Fin m) ⊕ (Fin m × Fin m)
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hT₁ : IsThresholdGraph (pullGraph e (T₁Graph m)) :=
    isThresholdGraph_pullGraph e (isThresholdGraph_thresholdOfWeight _)
  have hT₂ : IsThresholdGraph (pullGraph e (T₂Graph m)) :=
    isThresholdGraph_pullGraph e (isThresholdGraph_thresholdOfWeight _)
  have hle : thresholdNumber (pullGraph e (T₁Graph m) ⊓ pullGraph e (T₂Graph m)) ≤ B :=
    hB (Fintype.card V) _ _ hT₁ hT₂
  have hinter : pullGraph e (T₁Graph m) ⊓ pullGraph e (T₂Graph m) =
      pullGraph e (T₁Graph m ⊓ T₂Graph m) := by
    ext x y
    simp
  rw [hinter, thresholdNumber_le_iff] at hle
  exact not_isKThreshold_grid B (isKThreshold_of_pullGraph e hle)

end MultithresholdGraphs
