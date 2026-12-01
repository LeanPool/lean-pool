/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import LeanPool.SteinEquidissection.FlowTheorem

/-!
# From balanced families of triangle sides to parity

Let `W (i, 0), W (i, 1), W (i, 2)` be the three side vectors of `n` triangles, with
`W (i, 0) + W (i, 1) + W (i, 2) = 0` and `ω(W (i, 0), W (i, 1)) = D ≠ 0` for every `i`, and
suppose that the sides are partitioned into classes of pairwise parallel vectors such that the
sides of every class sum to zero. Over a field with a discrete valuation of residue
characteristic `2` this forces `n` to be even (`even_of_balanced_sides`).

The proof applies the cancellation theorem to the following flow graph. Its vertices are the
`n` triangles and the classes; every side is an edge from its triangle to its class, labelled by
the side vector. The triangle vertices are trivalent with area `± D`, and all labels at a class
vertex are parallel, so the class vertices have infinite weight. (In the paper the sides are
instead subdivided into matching pieces, and degenerate triangles are added to obtain a trivalent
graph; the cancellation theorem for arbitrary degrees makes this unnecessary.)
-/

@[expose] public section

namespace SteinEquidissection

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {val : Valuation K Γ₀} {π : K}

theorem val_natCast_le_one (val : Valuation K Γ₀) (k : ℕ) : val (k : K) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (val.map_add _ _).trans (max_le ih (by simp))

section Graph

variable {n : ℕ} {C : Type*}

/-- The source of the edge of a side: its triangle. -/
def sideSrc (e : Fin n × Fin 3) : Fin n ⊕ C := Sum.inl e.1

/-- The target of the edge of a side: its class. -/
def sideDst (cls : Fin n × Fin 3 → C) (e : Fin n × Fin 3) : Fin n ⊕ C := Sum.inr (cls e)

/-- The flow of the side graph: the side vector along the edge, its negative backwards. -/
def sideFlow (W : Fin n × Fin 3 → K × K) (d : (Fin n × Fin 3) × Bool) : K × K :=
  if d.2 then -W d.1 else W d.1

variable [DecidableEq C]

theorem mem_dartsAt_inl (cls : Fin n × Fin 3 → C) (i : Fin n) (d : (Fin n × Fin 3) × Bool) :
    d ∈ dartsAt sideSrc (sideDst cls) (Sum.inl i) ↔ d.2 = false ∧ d.1.1 = i := by
  rw [mem_dartsAt]
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartSrc, sideSrc, sideDst]

theorem mem_dartsAt_inr (cls : Fin n × Fin 3 → C) (c : C) (d : (Fin n × Fin 3) × Bool) :
    d ∈ dartsAt sideSrc (sideDst cls) (Sum.inr c) ↔ d.2 = true ∧ cls d.1 = c := by
  rw [mem_dartsAt]
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartSrc, sideSrc, sideDst]

theorem dartsAt_inl_eq (cls : Fin n × Fin 3 → C) (i : Fin n) :
    dartsAt sideSrc (sideDst cls) (Sum.inl i) =
      (Finset.univ : Finset (Fin 3)).image fun k => ((i, k), false) := by
  ext ⟨⟨j, k⟩, b⟩
  rw [mem_dartsAt_inl]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨k, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨k', ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩

theorem card_dartsAt_inl (cls : Fin n × Fin 3 → C) (i : Fin n) :
    (dartsAt sideSrc (sideDst cls) (Sum.inl i)).card = 3 := by
  rw [dartsAt_inl_eq, Finset.card_image_of_injective]
  · simp
  · intro k k' hkk'
    simpa using hkk'

theorem isFlow_sideFlow (W : Fin n × Fin 3 → K × K) (cls : Fin n × Fin 3 → C)
    (hsum : ∀ i, W (i, 0) + W (i, 1) + W (i, 2) = 0)
    (hbal : ∀ c, ∑ e with cls e = c, W e = 0) :
    IsFlow sideSrc (sideDst cls) (sideFlow W) := by
  refine ⟨fun e b => ?_, fun v => ?_⟩
  · cases b <;> simp [sideFlow]
  · rw [sum_dartsAt]
    rcases v with i | c
    · have h1 : ∀ e : Fin n × Fin 3,
          ((if (sideSrc e : Fin n ⊕ C) = Sum.inl i then sideFlow W (e, false) else 0) +
            (if sideDst cls e = Sum.inl i then sideFlow W (e, true) else 0)) =
          if e.1 = i then W e else 0 := by
        intro e
        simp [sideSrc, sideDst, sideFlow]
      rw [Finset.sum_congr rfl fun e _ => h1 e, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [ite_true, Fin.sum_univ_three]
        exact hsum i
      · intro j _ hj
        simp [hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · have h1 : ∀ e : Fin n × Fin 3,
          ((if (sideSrc e : Fin n ⊕ C) = Sum.inr c then sideFlow W (e, false) else 0) +
            (if sideDst cls e = Sum.inr c then sideFlow W (e, true) else 0)) =
          if cls e = c then -W e else 0 := by
        intro e
        simp [sideSrc, sideDst, sideFlow]
      rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.sum_filter, Finset.sum_neg_distrib,
        hbal c, neg_zero]

end Graph

open scoped Classical in
/-- **Parity from balanced sides.** Let `val` be a discrete valuation on `K` with `val 2 < 1`.
Let `W (i, 0), W (i, 1), W (i, 2)` be the side vectors of `n` triangles in `K²`, all with
`ω(W (i, 0), W (i, 1)) = D ≠ 0`, and suppose the sides are divided into classes of pairwise
parallel vectors, each class having sum zero. Then `n` is even. -/
theorem even_of_balanced_sides (h : IsDiscreteAt val π) (h2 : val 2 < 1) {n : ℕ} {C : Type*}
    [Finite C] [DecidableEq C] (W : Fin n × Fin 3 → K × K) (cls : Fin n × Fin 3 → C) (D : K)
    (hD : D ≠ 0) (hsum : ∀ i, W (i, 0) + W (i, 1) + W (i, 2) = 0)
    (harea : ∀ i, areaForm (W (i, 0)) (W (i, 1)) = D)
    (hpar : ∀ e e', cls e = cls e' → areaForm (W e) (W e') = 0)
    (hbal : ∀ c, ∑ e with cls e = c, W e = 0) : Even n := by
  classical
  let := Fintype.ofFinite C
  obtain ⟨m, hm⟩ := h.discrete D hD
  have h2' : (2 : K) ∈ lvl val π 1 := h.mem_lvl_one_of_lt_one h2
  have hDm : D ∈ lvl val π m := hm.le
  have hDm' : D ∉ lvl val π (m + 1) := by
    rw [mem_lvl, hm, zpow_le_zpow_iff_right_of_lt_one₀ h.val_pos h.lt_one]
    omega
  have hflow := isFlow_sideFlow W cls hsum hbal
  let r : (Fin n × Fin 3) × Bool → ℕ := fun d => (Fintype.equivFin ((Fin n × Fin 3) × Bool) d : ℕ)
  have hr : Function.Injective r := fun d d' hdd' =>
    (Fintype.equivFin ((Fin n × Fin 3) × Bool)).injective (Fin.ext hdd')
  -- the two distinguished darts at a triangle vertex
  have hp : ∀ i : Fin n, (((i, 0), false) : (Fin n × Fin 3) × Bool) ∈
      dartsAt sideSrc (sideDst cls) (Sum.inl i) := fun i => (mem_dartsAt_inl cls i _).2 ⟨rfl, rfl⟩
  have hq : ∀ i : Fin n, (((i, 1), false) : (Fin n × Fin 3) × Bool) ∈
      dartsAt sideSrc (sideDst cls) (Sum.inl i) := fun i => (mem_dartsAt_inl cls i _).2 ⟨rfl, rfl⟩
  have hpq : ∀ i : Fin n, (((i, 0), false) : (Fin n × Fin 3) × Bool) ≠ ((i, 1), false) := by
    intro i hcon
    simp at hcon
  have hareaF : ∀ i : Fin n,
      areaForm (sideFlow W ((i, 0), false)) (sideFlow W ((i, 1), false)) = D := fun i => by
    simp only [sideFlow]
    exact harea i
  have hyp : ∀ v, ∀ d ∈ dartsAt sideSrc (sideDst cls) v, ∀ d' ∈ dartsAt sideSrc (sideDst cls) v,
      areaForm (sideFlow W d) (sideFlow W d') ∈ lvl val π m := by
    intro v d hd d' hd'
    rcases v with i | c
    · have := areaForm_of_card_three (card_dartsAt_inl cls i) (sideFlow W) (hflow.2 _) (hp i)
        (hq i) (hpq i) d hd d' hd'
      rw [hareaF i] at this
      rcases this with h0 | h1 | h1
      · rw [h0]; exact (lvl val π m).zero_mem
      · rw [h1]; exact hDm
      · rw [h1]; exact (lvl val π m).neg_mem hDm
    · obtain ⟨hb, hc⟩ := (mem_dartsAt_inr cls c d).1 hd
      obtain ⟨hb', hc'⟩ := (mem_dartsAt_inr cls c d').1 hd'
      have : areaForm (sideFlow W d) (sideFlow W d') = 0 := by
        simp only [sideFlow, hb, hb', ite_true, areaForm_neg_left, areaForm_neg_right, neg_neg]
        exact hpar _ _ (hc.trans hc'.symm)
      rw [this]
      exact (lvl val π m).zero_mem
  have key := sum_ordArea_mem_lvl h h2' r hr m (sideFlow W) hflow hyp
  have hinl : ∀ i : Fin n, AttainsLvl val π sideSrc (sideDst cls) (sideFlow W) m (Sum.inl i) :=
    fun i => ⟨_, hp i, _, hq i, by rw [hareaF i]; exact hDm'⟩
  have hinr : ∀ c : C, ¬ AttainsLvl val π sideSrc (sideDst cls) (sideFlow W) m (Sum.inr c) := by
    rintro c ⟨d, hd, d', hd', hdd'⟩
    obtain ⟨hb, hc⟩ := (mem_dartsAt_inr cls c d).1 hd
    obtain ⟨hb', hc'⟩ := (mem_dartsAt_inr cls c d').1 hd'
    apply hdd'
    have : areaForm (sideFlow W d) (sideFlow W d') = 0 := by
      simp only [sideFlow, hb, hb', ite_true, areaForm_neg_left, areaForm_neg_right, neg_neg]
      exact hpar _ _ (hc.trans hc'.symm)
    rw [this]
    exact (lvl val π (m + 1)).zero_mem
  have hsumV : ∑ v with AttainsLvl val π sideSrc (sideDst cls) (sideFlow W) m v,
      ordArea sideSrc (sideDst cls) r (sideFlow W) v =
      ∑ i : Fin n, ordArea sideSrc (sideDst cls) r (sideFlow W) (Sum.inl i) := by
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [hinl, hinr, ite_true, ite_false, Finset.sum_const_zero, add_zero]
  rw [hsumV] at key
  have hdiff : ∀ i : Fin n,
      ordArea sideSrc (sideDst cls) r (sideFlow W) (Sum.inl i) - D ∈ lvl val π (m + 1) := by
    intro i
    have := rankedSum_of_card_three (card_dartsAt_inl cls i) (sideFlow W) (hflow.2 _) r hr
      (hp i) (hq i) (hpq i)
    rw [hareaF i] at this
    rcases this with h1 | h1
    · change ordArea sideSrc (sideDst cls) r (sideFlow W) (Sum.inl i) = D at h1
      rw [h1, sub_self]; exact (lvl val π (m + 1)).zero_mem
    · change ordArea sideSrc (sideDst cls) r (sideFlow W) (Sum.inl i) = -D at h1
      rw [h1]
      have e : -D - D = 2 * (-D) := by ring
      rw [e]
      exact h.mul_mem_lvl' h2' ((lvl val π m).neg_mem hDm) (by omega)
  have hnD : (n : K) * D ∈ lvl val π (m + 1) := by
    have e : (n : K) * D = ∑ i : Fin n, ordArea sideSrc (sideDst cls) r (sideFlow W) (Sum.inl i) -
        ∑ i : Fin n, (ordArea sideSrc (sideDst cls) r (sideFlow W) (Sum.inl i) - D) := by
      rw [← Finset.sum_sub_distrib]
      simp
    rw [e]
    exact (lvl val π (m + 1)).sub_mem key ((lvl val π (m + 1)).sum_mem fun i _ => hdiff i)
  -- hence `val n < 1`, so `n` is even
  have hn : val (n : K) < 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    apply hDm'
    rw [mem_lvl] at hnD ⊢
    rw [map_mul] at hnD
    calc val D = 1 * val D := (one_mul _).symm
      _ ≤ val (n : K) * val D := mul_le_mul' hcon le_rfl
      _ ≤ _ := hnD
  rcases Nat.even_or_odd n with he | ⟨k, hk⟩
  · exact he
  · exfalso
    have h1 : (1 : K) = (n : K) - 2 * (k : K) := by
      rw [hk]; push_cast; ring
    have h3 : val (2 * (k : K)) < 1 := by
      rw [map_mul]
      calc val 2 * val (k : K) ≤ val 2 * 1 := mul_le_mul' le_rfl (val_natCast_le_one val k)
        _ = val 2 := mul_one _
        _ < 1 := h2
    have h4 : val (1 : K) < 1 := by
      rw [h1]
      exact lt_of_le_of_lt (val.map_sub _ _) (max_lt hn h3)
    rw [map_one] at h4
    exact lt_irrefl _ h4

end SteinEquidissection
