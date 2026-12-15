/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ThmB1

/-!
# Theorem B (b), upper bound: if the minimal polynomial is even then n(α) ≤ d/2 + 1.
-/

@[expose] public section

open Polynomial Module NumberField

namespace ExpAlpha

/-- sums of `(k+1)`-subsets of `a ::ₘ s` -/
theorem N_cons {G : Type*} [AddCommGroup G] (a : G) (s : Multiset G) (k : ℕ) :
    Multiset.map Multiset.sum (Multiset.powersetCard (k + 1) (a ::ₘ s))
      = Multiset.map Multiset.sum (Multiset.powersetCard (k + 1) s)
        + (Multiset.map Multiset.sum (Multiset.powersetCard k s)).map (fun x => a + x) := by
  classical
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro t _
  change (a ::ₘ t).sum = a + t.sum
  exact Multiset.sum_cons a t

/-- complement symmetry: sums of `j`-subsets are `s.sum -` sums of `k`-subsets when `j + k = |s|` -/
theorem N_compl {G : Type*} [AddCommGroup G] (s : Multiset G) :
    ∀ j k : ℕ, j + k = Multiset.card s →
      Multiset.map Multiset.sum (Multiset.powersetCard j s)
        = (Multiset.map Multiset.sum (Multiset.powersetCard k s)).map (fun x => s.sum - x) := by
  classical
  refine Multiset.induction_on s ?_ ?_
  · intro j k h
    rw [Multiset.card_zero] at h
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    subst hj
    subst hk
    simp [Multiset.powersetCard_zero_left]
  · intro a s ih j k h
    rw [Multiset.card_cons] at h
    have top : Multiset.map Multiset.sum (Multiset.powersetCard (Multiset.card s) s)
        = {s.sum} := by
      have h1 := ih (Multiset.card s) 0 (by omega)
      rw [h1, Multiset.powersetCard_zero_left]
      simp
    have topc : Multiset.map Multiset.sum
        (Multiset.powersetCard (Multiset.card s + 1) (a ::ₘ s)) = {a + s.sum} := by
      rw [N_cons, Multiset.powersetCard_card_add s Nat.zero_lt_one, top]
      simp
    have e1 : ∀ M : Multiset G, Multiset.map (fun x => a + x)
        (Multiset.map (fun x => s.sum - x) M) = Multiset.map (fun x => a + s.sum - x) M := by
      intro M
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro x _
      change a + (s.sum - x) = a + s.sum - x
      abel
    have e2 : ∀ M : Multiset G, Multiset.map (fun x => a + s.sum - x)
        (Multiset.map (fun x => a + x) M) = Multiset.map (fun x => s.sum - x) M := by
      intro M
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro x _
      change a + s.sum - (a + x) = s.sum - x
      abel
    rw [Multiset.sum_cons]
    rcases j with _ | j'
    · have hk : k = Multiset.card s + 1 := by omega
      subst hk
      rw [topc, Multiset.powersetCard_zero_left]
      simp
    · rcases k with _ | k'
      · have hj : j' = Multiset.card s := by omega
        subst hj
        rw [topc, Multiset.powersetCard_zero_left]
        simp
      · rw [N_cons a s j', N_cons a s k', ih (j' + 1) k' (by omega), ih j' (k' + 1) (by omega),
          Multiset.map_add, e1, e2]
        exact add_comm _ _

/-- negation symmetry of subset sums -/
theorem N_neg {G : Type*} [AddCommGroup G] (s : Multiset G) (k : ℕ) :
    Multiset.map Multiset.sum (Multiset.powersetCard k (s.map Neg.neg))
      = (Multiset.map Multiset.sum (Multiset.powersetCard k s)).map Neg.neg := by
  classical
  rw [Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro t _
  change (Multiset.map Neg.neg t).sum = -t.sum
  exact Multiset.sum_map_neg' t

theorem nodup_rootsK (p : ℚ[X]) (hp : Irreducible p) : (rootsK p).Nodup := by
  classical
  unfold rootsK
  rw [aroots_def]
  exact nodup_roots (hp.separable.map)

theorem neg_mem_rootsK (p : ℚ[X]) (he : p.comp (-X) = p) (r : p.SplittingField)
    (hr : r ∈ rootsK p) : -r ∈ rootsK p := by
  classical
  unfold rootsK at hr ⊢
  rw [mem_aroots] at hr ⊢
  refine ⟨hr.1, ?_⟩
  have h1 : aeval r (p.comp (-X)) = aeval (-r) p := by
    rw [aeval_comp]
    simp
  rw [← h1, he]
  exact hr.2

/-- even polynomial: the roots are stable under negation -/
theorem map_neg_rootsK (p : ℚ[X]) (hp : Irreducible p) (he : p.comp (-X) = p) :
    (rootsK p).map Neg.neg = rootsK p := by
  classical
  refine (Multiset.Nodup.ext ((nodup_rootsK p hp).map neg_injective) (nodup_rootsK p hp)).mpr ?_
  intro a
  constructor
  · intro ha
    obtain ⟨r, hr, e⟩ := Multiset.mem_map.mp ha
    rw [← e]
    exact neg_mem_rootsK p he r hr
  · intro ha
    exact Multiset.mem_map.mpr ⟨-a, neg_mem_rootsK p he a ha, neg_neg a⟩

theorem sum_rootsK_even (p : ℚ[X]) (hp : Irreducible p) (he : p.comp (-X) = p) :
    (rootsK p).sum = 0 := by
  classical
  have h : (rootsK p).sum = -(rootsK p).sum := by
    conv_lhs => rw [← map_neg_rootsK p hp he]
    exact Multiset.sum_map_neg' (rootsK p)
  linear_combination (1 / 2 : p.SplittingField) * h

theorem Mk_neg (p : ℚ[X]) (hp : Irreducible p) (he : p.comp (-X) = p) (k : ℕ) :
    Mk p k = (Mk p k).map Neg.neg := by
  classical
  have h : Mk p k
      = Multiset.map Multiset.sum (Multiset.powersetCard k ((rootsK p).map Neg.neg)) := by
    rw [map_neg_rootsK p hp he]
    rfl
  calc Mk p k
      = Multiset.map Multiset.sum (Multiset.powersetCard k ((rootsK p).map Neg.neg)) := h
    _ = (Mk p k).map Neg.neg := N_neg (rootsK p) k

/-- even polynomial: `E_{d-k} = E_k` on the level of subset sums -/
theorem Mk_symm (p : ℚ[X]) (hp : Irreducible p) (he : p.comp (-X) = p) (k : ℕ)
    (hk : k ≤ p.natDegree) : Mk p (p.natDegree - k) = Mk p k := by
  classical
  have h1 := N_compl (rootsK p) (p.natDegree - k) k (by rw [card_rootsK]; omega)
  rw [sum_rootsK_even p hp he] at h1
  have h2 : (Multiset.map Multiset.sum (Multiset.powersetCard k (rootsK p))).map
      (fun x => (0 : p.SplittingField) - x)
      = (Multiset.map Multiset.sum (Multiset.powersetCard k (rootsK p))).map Neg.neg :=
    Multiset.map_congr rfl (fun x _ => zero_sub x)
  rw [h2] at h1
  calc Mk p (p.natDegree - k)
      = (Mk p k).map Neg.neg := h1
    _ = Mk p k := (Mk_neg p hp he k).symm

theorem cvec_symm (p : ℚ[X]) (hp : Irreducible p) (he : p.comp (-X) = p) (k : ℕ)
    (hk : k ≤ p.natDegree) : cvec p (p.natDegree - k) = cvec p k := by
  classical
  unfold cvec
  rw [Mk_symm p hp he k hk]

theorem finrank_cvec_le_even (p : ℚ[X]) (hp : Irreducible p) (he : p.comp (-X) = p) :
    finrank ℚ (Submodule.span ℚ (Set.range (fun k : Fin (p.natDegree + 1) => cvec p k)))
      ≤ p.natDegree / 2 + 1 := by
  classical
  have hsub : Set.range (fun k : Fin (p.natDegree + 1) => cvec p k)
      ⊆ Set.range (fun k : Fin (p.natDegree / 2 + 1) => cvec p k) := by
    rintro _ ⟨k, rfl⟩
    have hkd : (k : ℕ) ≤ p.natDegree := Nat.lt_succ_iff.mp k.isLt
    by_cases hk : (k : ℕ) < p.natDegree / 2 + 1
    · exact ⟨⟨k, hk⟩, rfl⟩
    · refine ⟨⟨p.natDegree - (k : ℕ), by omega⟩, ?_⟩
      change cvec p (p.natDegree - (k : ℕ)) = cvec p (k : ℕ)
      exact cvec_symm p hp he (k : ℕ) hkd
  have h1 : finrank ℚ (Submodule.span ℚ (Set.range (fun k : Fin (p.natDegree + 1) => cvec p k)))
      ≤ finrank ℚ (Submodule.span ℚ
          (Set.range (fun k : Fin (p.natDegree / 2 + 1) => cvec p k))) :=
    Submodule.finrank_mono (Submodule.span_mono hsub)
  have h2 := finrank_range_le_card (R := ℚ) (fun k : Fin (p.natDegree / 2 + 1) => cvec p k)
  rw [Fintype.card_fin] at h2
  exact le_trans h1 h2

/-- **Theorem B (b), upper bound.**  If the minimal polynomial of `α` is even, `n(α) ≤ d/2 + 1`. -/
theorem nA_le_of_even (α : ℝ) (hα : IsIntegral ℚ α)
    (he : (minpoly ℚ α).comp (-X) = minpoly ℚ α) :
    nA α ≤ (minpoly ℚ α).natDegree / 2 + 1 :=
  finrank_cvec_le_even (minpoly ℚ α) (minpoly.irreducible hα) he

/-- **Corollary (even minimal polynomial).**  `μ(e^α) ≤ d (d/2 + 1)`. -/
theorem theoremA_even (α : ℝ) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (he : (minpoly ℚ α).comp (-X) = minpoly ℚ α) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ (((((minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree / 2 + 1) : ℕ)) : ℝ) + ε)
        ≤ |Real.exp α - (p : ℝ) / (q : ℝ)| :=
  theoremA_of_le α hα hα0 _ (nA_le_of_even α hα he) ε hε

end ExpAlpha
