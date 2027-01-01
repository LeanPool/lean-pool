/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.KSets

/-! # Vertices on a level of a line arrangement -/

@[expose] public section

namespace Halving

open Finset Filter Topology

/-- The line value given by `a i * s + b i`. -/
def lineValue {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  a i * s + b i

open Classical in
/-- The filtered set `(univ.filter fun r => lineValue a b r p.1 < p.2).card` used by `Halving`. -/
noncomputable def levelBelow {n : ℕ} (a b : Fin n → ℝ) (p : ℝ × ℝ) : ℕ :=
  (univ.filter fun r => lineValue a b r p.1 < p.2).card

/-- The k level given by `closure {p | (∃ i, lineValue a b i p.1 = p.2) ∧ levelBelow a b p = k}`. -/
def kLevel {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  closure {p | (∃ i, lineValue a b i p.1 = p.2) ∧ levelBelow a b p = k}

/-- The line intersection given by `let s := (b i - b j) / (a j - a i) (s, lineValue a b i s)`. -/
noncomputable def lineIntersection {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) : ℝ × ℝ :=
  let s := (b i - b j) / (a j - a i)
  (s, lineValue a b i s)

open Classical in
/-- The k level vertices data in the halving construction. -/
noncomputable def kLevelVertices {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) : Finset (ℝ × ℝ) :=
  (((univ : Finset (Fin n × Fin n)).filter fun ij => ij.1 ≠ ij.2).image
    fun ij => lineIntersection a b ij.1 ij.2).filter fun p => p ∈ kLevel a b k

private theorem lineIntersection_incident {n : ℕ} {a b : Fin n → ℝ}
    (ha : Function.Injective a) {i j : Fin n} (hij : i ≠ j) :
    lineValue a b i (lineIntersection a b i j).1 = (lineIntersection a b i j).2 ∧
    lineValue a b j (lineIntersection a b i j).1 = (lineIntersection a b i j).2 := by
  refine ⟨rfl, ?_⟩
  have hne : a j - a i ≠ 0 := sub_ne_zero.mpr (ha.ne hij.symm)
  unfold lineIntersection lineValue
  dsimp
  field_simp
  ring

private theorem levelBelow_bounds {n : ℕ} {a b : Fin n → ℝ}
    (htr : ∀ s i j r, i ≠ j → i ≠ r → j ≠ r →
      lineValue a b i s = lineValue a b j s → lineValue a b i s ≠ lineValue a b r s)
    {p : ℝ × ℝ} {i j : Fin n} (hij : i ≠ j)
    (hi : lineValue a b i p.1 = p.2) (hj : lineValue a b j p.1 = p.2)
    {k : ℕ} (hp : p ∈ kLevel a b k) :
    levelBelow a b p ≤ k ∧ k ≤ levelBelow a b p + 1 := by
  classical
  have hkeep : ∀ᶠ q : ℝ × ℝ in 𝓝 p, ∀ r : Fin n,
      (lineValue a b r p.1 < p.2 → lineValue a b r q.1 < q.2) ∧
      (p.2 < lineValue a b r p.1 → q.2 < lineValue a b r q.1) := by
    apply Filter.eventually_all.mpr
    intro r
    have hc : Continuous (fun q : ℝ × ℝ => lineValue a b r q.1) := by
      unfold lineValue
      fun_prop
    have hl : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
        lineValue a b r p.1 < p.2 → lineValue a b r q.1 < q.2 := by
      by_cases h : lineValue a b r p.1 < p.2
      · filter_upwards [(isOpen_lt hc continuous_snd).mem_nhds h] with q hq
        exact fun _ => hq
      · exact Eventually.of_forall fun q h' => (h h').elim
    have hu : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
        p.2 < lineValue a b r p.1 → q.2 < lineValue a b r q.1 := by
      by_cases h : p.2 < lineValue a b r p.1
      · filter_upwards [(isOpen_lt continuous_snd hc).mem_nhds h] with q hq
        exact fun _ => hq
      · exact Eventually.of_forall fun q h' => (h h').elim
    exact hl.and hu
  obtain ⟨q, hqkeep, ⟨l, hl⟩, hqcount⟩ := mem_closure_iff_nhds.mp hp _ hkeep
  let B : Finset (Fin n) := univ.filter fun r => lineValue a b r p.1 < p.2
  let Q : Finset (Fin n) := univ.filter fun r => lineValue a b r q.1 < q.2
  have hB : B.card = levelBelow a b p := rfl
  have hQ : Q.card = k := hqcount
  have hsub : B ⊆ Q := by
    intro r hr
    simp only [B, Q, mem_filter, mem_univ, true_and] at hr ⊢
    exact (hqkeep r).1 hr
  have hlQ : l ∉ Q := by simp [Q, hl]
  have hup : insert l Q ⊆ insert i (insert j B) := by
    intro r hr
    by_contra hnot
    simp only [mem_insert, not_or] at hnot
    obtain ⟨hri, hrj, hrB⟩ := hnot
    have hrne : lineValue a b r p.1 ≠ p.2 := by
      have hn := htr p.1 i j r hij (Ne.symm hri) (Ne.symm hrj) (hi.trans hj.symm)
      exact fun h => hn (hi.trans h.symm)
    have hrge : p.2 ≤ lineValue a b r p.1 := by simpa [B] using hrB
    have hgt := (hqkeep r).2 (lt_of_le_of_ne hrge (Ne.symm hrne))
    rcases mem_insert.mp hr with rfl | hr
    · linarith
    · have hlt : lineValue a b r q.1 < q.2 := by simpa [Q] using hr
      linarith
  have h₁ := card_le_card hsub
  have h₂ := card_le_card hup
  have h₃ := card_insert_le i (insert j B)
  have h₄ := card_insert_le j B
  rw [card_insert_of_notMem hlQ] at h₂
  omega

private theorem levelBelow_lt_of_same_abscissa {n : ℕ} {a b : Fin n → ℝ}
    {p q : ℝ × ℝ} (hx : p.1 = q.1) (hy : p.2 < q.2)
    {i : Fin n} (hi : lineValue a b i p.1 = p.2) :
    levelBelow a b p < levelBelow a b q := by
  classical
  unfold levelBelow
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨i, ?_, ?_⟩
    · simp [← hx, hi, hy]
    · simp [hi]
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [← hx]
    exact lt_trans hr hy

private theorem kLevelVertex_incident {n : ℕ} {a b : Fin n → ℝ}
    (ha : Function.Injective a) {k : ℕ} {p : ℝ × ℝ} (hp : p ∈ kLevelVertices a b k) :
    ∃ i j, i ≠ j ∧ lineValue a b i p.1 = p.2 ∧ lineValue a b j p.1 = p.2 := by
  classical
  unfold kLevelVertices at hp
  obtain ⟨⟨i, j⟩, hmem, hpoint⟩ := mem_image.mp (mem_filter.mp hp).1
  have hij := (mem_filter.mp hmem).2
  subst p
  exact ⟨i, j, hij, lineIntersection_incident ha hij⟩

private theorem vertices_card_le_transpositionSlopes {n : ℕ} {a b : Fin n → ℝ}
    (ha : Function.Injective a)
    (htr : ∀ s i j r, i ≠ j → i ≠ r → j ≠ r →
      lineValue a b i s = lineValue a b j s → lineValue a b i s ≠ lineValue a b r s)
    (C : Sweep (Fin n)) (hv : ∀ i s, C.val i s = -lineValue a b i s) (k d : ℕ) :
    ((kLevelVertices a b k).filter fun p => levelBelow a b p = d).card ≤
      (KSets.transpositionSlopes C d).card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    have hmem := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨i, j, hij, hi, hj⟩ := kLevelVertex_incident ha hmem.1
    have hval : C.val i p.1 = C.val j p.1 := by rw [hv, hv, hi, hj]
    have hsl := KSets.sl_eq_of_val_eq C hij hval
    apply mem_coe.mpr
    refine KSets.mem_transpositionSlopes.mpr ⟨i, j, ⟨hij, ?_, ?_⟩, hsl⟩
    · intro r hri hrj
      rw [hsl]
      simp only [hv, hi]
      have hn := htr p.1 i j r hij hri.symm hrj.symm (hi.trans hj.symm)
      intro e
      apply hn
      linarith
    · rw [hsl, ← hmem.2]
      unfold levelBelow
      congr 1
      apply filter_congr
      intro r _
      simp only [hv, hi]
      constructor <;> intro h <;> linarith
  · intro p hp q hq hx
    have hp' := mem_filter.mp (mem_coe.mp hp)
    have hq' := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨i, j, hij, hi, hj⟩ := kLevelVertex_incident ha hp'.1
    obtain ⟨r, t, hrt, hr, ht⟩ := kLevelVertex_incident ha hq'.1
    apply Prod.ext hx
    rcases lt_trichotomy p.2 q.2 with h | h | h
    · have := levelBelow_lt_of_same_abscissa hx h hi
      omega
    · exact h
    · have := levelBelow_lt_of_same_abscissa hx.symm h hr
      omega

theorem kLevel_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ a b : Fin n → ℝ,
      Function.Injective a →
      (∀ s i j r, i ≠ j → i ≠ r → j ≠ r →
        lineValue a b i s = lineValue a b j s → lineValue a b i s ≠ lineValue a b r s) →
      ∀ k : ℕ, 2 * k + 1 ≤ n →
      ((kLevelVertices a b k).card : ℝ) ≤ C * n * ((k + 1 : ℕ) : ℝ) ^ ε := by
  classical
  obtain ⟨K, hK, hb⟩ := KSets.card_transpositionSlopes_le ε hε
  refine ⟨2 * K, by positivity, ?_⟩
  intro n a b ha htr k hk
  let C : Sweep (Fin n) := ⟨fun i => -a i, b, fun _ _ h => ha (neg_inj.mp h)⟩
  have hv : ∀ i s, C.val i s = -lineValue a b i s := by
    intro i s
    simp [C, Sweep.val, lineValue]
    ring
  let V := kLevelVertices a b k
  have hsub : V ⊆ (V.filter fun p => levelBelow a b p = k) ∪
      (V.filter fun p => levelBelow a b p = k - 1) := by
    intro p hp
    obtain ⟨i, j, hij, hi, hj⟩ := kLevelVertex_incident ha hp
    have hlev : p ∈ kLevel a b k := (mem_filter.mp hp).2
    have hbounds := levelBelow_bounds htr hij hi hj hlev
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : levelBelow a b p = k
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, by omega⟩
  have h₁ := vertices_card_le_transpositionSlopes ha htr C hv k k
  have h₂ := vertices_card_le_transpositionSlopes ha htr C hv k (k - 1)
  have hsum : V.card ≤ (KSets.transpositionSlopes C k).card +
      (KSets.transpositionSlopes C (k - 1)).card := by
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    exact hu.trans (Nat.add_le_add h₁ h₂)
  have h₃ := hb C (a := k) (r := k + 1) (by omega) (Or.inl le_rfl)
  have h₄ := hb C (a := k - 1) (r := k + 1) (by omega) (Or.inl (by omega))
  have hsum' : (V.card : ℝ) ≤ (KSets.transpositionSlopes C k).card +
      (KSets.transpositionSlopes C (k - 1)).card := by exact_mod_cast hsum
  change (V.card : ℝ) ≤ 2 * K * n * ((k + 1 : ℕ) : ℝ) ^ ε
  linarith

end Halving
