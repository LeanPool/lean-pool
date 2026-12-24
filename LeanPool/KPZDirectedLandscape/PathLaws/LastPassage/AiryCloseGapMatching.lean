/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Basic

/-! # Airy close gap matching -/

@[expose] public section

namespace PathLaws.DL

/-- The points with a distinct close neighbour, as in Dauvergne–Virág Lemma 5.5. -/
noncomputable def jammedPoints (points : Finset ℝ) (δ : ℝ) : Finset ℝ :=
  points.filter fun x => ∃ y ∈ points, y ≠ x ∧ |x - y| ≤ δ

/-- Every jammed point has a distinct close neighbour that is also jammed
(Dauvergne–Virág Lemma 5.5). -/
theorem jammedPoints_has_jammed_neighbour (points : Finset ℝ) (δ : ℝ)
    {x : ℝ} (hx : x ∈ jammedPoints points δ) :
    ∃ y ∈ jammedPoints points δ, y ≠ x ∧ |x - y| ≤ δ := by
  classical
  -- Reverse the witnessing close pair to show that its other endpoint is jammed.
  obtain ⟨hxpoints, y, hypoints, hyx, hclose⟩ := Finset.mem_filter.mp hx
  refine ⟨y, Finset.mem_filter.mpr ⟨hypoints, x, hxpoints, Ne.symm hyx, ?_⟩,
    hyx, hclose⟩
  simpa only [abs_sub_comm] using hclose

/-- The number of jammed points cannot be one (Dauvergne–Virág Lemma 5.5). -/
theorem jammedPoints_card_ne_one (points : Finset ℝ) (δ : ℝ) :
    (jammedPoints points δ).card ≠ 1 := by
  classical
  -- A singleton cannot contain the distinct jammed neighbour of its sole point.
  intro hcard
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hmem : x ∈ jammedPoints points δ := by rw [hx]; exact Finset.mem_singleton_self x
  obtain ⟨y, hy, hyx, _⟩ := jammedPoints_has_jammed_neighbour points δ hmem
  rw [hx, Finset.mem_singleton] at hy
  exact hyx hy

/-- A path without isolated vertices contains a matching of at least one edge
per three vertices (the greedy argument in Dauvergne–Virág Lemma 5.5). -/
theorem adjacent_matching (edge : ℕ → Prop) (a L : ℕ)
    (h : ∀ i, a ≤ i → i < a + L →
      (a < i ∧ edge (i - 1)) ∨ (i + 1 < a + L ∧ edge i)) :
    ∃ s : Finset ℕ, L / 3 ≤ s.card ∧
      (∀ i ∈ s, a ≤ i ∧ i + 1 < a + L ∧ edge i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → i + 2 ≤ j) := by
  classical
  induction L using Nat.strong_induction_on generalizing a with
  | ind L ih =>
    by_cases hz : L = 0
    · subst L
      exact ⟨∅, by simp, by simp, by simp⟩
    have hfirst := h a (by omega) (by omega)
    have hedge : edge a := by rcases hfirst with ⟨ha, _⟩ | ⟨_, he⟩ <;> omega
    have hlen : 2 ≤ L := by rcases hfirst with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
    -- Keep the suffix after the first pair unless its first vertex is isolated.
    let k := if L = 2 ∨ (3 < L ∧ edge (a + 2)) then 2 else 3
    have hk : k = 2 ∨ k = 3 := by dsimp [k]; split <;> simp_all
    have hkL : k ≤ L := by dsimp [k]; split <;> omega
    -- The first rank of a nonempty suffix has no predecessor in the suffix,
    -- so its close neighbour must be the next rank.
    have htail : ∀ i, a + k ≤ i → i < a + k + (L - k) →
        (a + k < i ∧ edge (i - 1)) ∨
          (i + 1 < a + k + (L - k) ∧ edge i) := by
      intro i hi hiL
      have horig := h i (by omega) (by omega)
      rcases horig with ⟨hil, heil⟩ | ⟨hir, heir⟩
      · by_cases heq : i = a + k
        · subst i
          rcases hk with hk2 | hk3
          · have ht : L = 2 ∨ (3 < L ∧ edge (a + 2)) := by
              by_contra hn
              simp [k, hn] at hk2
            have h3 : 3 < L := by rcases ht with ht | ht <;> omega
            have he : edge (a + 2) := by
              rcases ht with ht | ht
              · omega
              · exact ht.2
            right
            constructor
            · omega
            · simpa [hk2] using he
          · have hn : ¬ (3 < L ∧ edge (a + 2)) := by
              dsimp [k] at hk3
              split at hk3 <;> simp_all
            have he : edge (a + 2) := by convert heil using 1; omega
            exact (hn ⟨by omega, he⟩).elim
        · exact Or.inl ⟨by omega, heil⟩
      · exact Or.inr ⟨by omega, heir⟩
    -- Recurse after deleting the first pair and, if necessary, one isolated point.
    obtain ⟨s, hs, hsmem, hssep⟩ := ih (L - k) (by omega) (a + k) htail
    -- Add the first edge; the suffix starts at least two ranks later.
    refine ⟨insert a s, ?_, ?_, ?_⟩
    · have hnot : a ∉ s := by intro ha; have := hsmem a ha; omega
      rw [Finset.card_insert_of_notMem hnot]
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨le_rfl, by omega, hedge⟩
      · obtain ⟨hi1, hi2, hi3⟩ := hsmem i hi
        exact ⟨by omega, by omega, hi3⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · omega
        · have := hsmem j hj; omega
      · rcases Finset.mem_insert.mp hj with hj | hj
        · have := hsmem i hi; omega
        · exact hssep i hi j hj hij

/-- The sorted jammed points admit disjoint close adjacent pairs in the number
required by Dauvergne–Virág Lemma 5.5. -/
theorem jammedPoints_adjacent_matching (points : Finset ℝ) (δ : ℝ) :
    ∃ s : Finset ℕ, (jammedPoints points δ).card / 3 ≤ s.card ∧
      (∀ i ∈ s, ∃ hi : i + 1 < (jammedPoints points δ).card,
        |(jammedPoints points δ).orderEmbOfFin rfl ⟨i, by omega⟩ -
          (jammedPoints points δ).orderEmbOfFin rfl ⟨i + 1, hi⟩| ≤ δ) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → i + 2 ≤ j) := by
  classical
  let p := jammedPoints points δ
  let e := p.orderEmbOfFin rfl
  let edge : ℕ → Prop := fun i => ∃ hi : i + 1 < p.card,
    |e ⟨i, by omega⟩ - e ⟨i + 1, hi⟩| ≤ δ
  -- Each sorted point has a close neighbour; monotonicity makes an adjacent one close.
  have hno : ∀ i, 0 ≤ i → i < 0 + p.card →
      (0 < i ∧ edge (i - 1)) ∨ (i + 1 < 0 + p.card ∧ edge i) := by
    intro i _ hi
    have hi' : i < p.card := by omega
    obtain ⟨y, hy, hne, hc⟩ := jammedPoints_has_jammed_neighbour points δ
      (p.orderEmbOfFin_mem rfl ⟨i, hi'⟩)
    let j := (p.orderIsoOfFin rfl).symm ⟨y, hy⟩
    have hj : e j = y := by
      change ((p.orderIsoOfFin rfl) j : ℝ) = y
      simp [j]
    have hji : (j : ℕ) ≠ i := by
      intro heq
      apply hne
      rw [← hj]
      congr 1
      exact Fin.ext heq
    rcases lt_or_gt_of_ne hji with hjlt | hilt
    · left
      have hip : 0 < i := by omega
      have hip' : i - 1 + 1 < p.card := by omega
      have hle : e j ≤ e ⟨i - 1, by omega⟩ := e.monotone (by change (j : ℕ) ≤ i - 1; omega)
      have hlt : e ⟨i - 1, by omega⟩ < e ⟨i, hi'⟩ := e.strictMono (by change i - 1 < i; omega)
      refine ⟨hip, hip', ?_⟩
      have heq : (⟨i - 1 + 1, hip'⟩ : Fin p.card) = ⟨i, hi'⟩ := Fin.ext (by simp; omega)
      rw [heq]
      rw [abs_of_nonpos (sub_nonpos.mpr hlt.le)]
      have hc' := (abs_le.mp hc).2
      rw [← hj] at hc'
      linarith only [hle, hc']
    · right
      have hip : i + 1 < p.card := by omega
      have hle : e ⟨i + 1, hip⟩ ≤ e j := e.monotone (by change i + 1 ≤ (j : ℕ); omega)
      have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hip⟩ := e.strictMono (by change i < i + 1; omega)
      refine ⟨by omega, hip, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hlt.le)]
      have hc' := (abs_le.mp hc).1
      rw [← hj] at hc'
      linarith only [hle, hc']
  -- Apply the path certificate to the actual increasing enumeration.
  obtain ⟨s, hs, hm, hd⟩ := adjacent_matching edge 0 p.card hno
  refine ⟨s, hs, ?_, hd⟩
  intro i hi
  exact (hm i hi).2.2

/-- The ordered tuples of distinct points with close pairs satisfy the lower bound
in Dauvergne–Virág Lemma 5.5. -/
theorem closePairTuples_card_ge (points : Finset ℝ) (δ : ℝ) (n : ℕ) :
    ((jammedPoints points δ).card / 3).choose n * n.factorial * 2 ^ n ≤
      Fintype.card {e : (Fin 2 × Fin n) ↪ ↥points //
        ∀ j, |(e (0, j) : ℝ) - (e (1, j) : ℝ)| ≤ δ} := by
  classical
  obtain ⟨chosenPairs, hcard, hclose, hsep⟩ := jammedPoints_adjacent_matching points δ
  let p := jammedPoints points δ
  let sorted := p.orderEmbOfFin rfl
  -- A side and a chosen left rank determine one rank of the sorted jammed set.
  let rank (x : Fin 2 × ↥chosenPairs) : Fin p.card :=
    ⟨x.2.val + x.1.val, by
      obtain ⟨hnext, _⟩ := hclose x.2.val x.2.property
      have hside := x.1.isLt
      change x.2.val + x.1.val < (jammedPoints points δ).card
      omega⟩
  have rank_injective : Function.Injective rank := by
    intro x y hxy
    have heq := congrArg Fin.val hxy
    change x.2.val + x.1.val = y.2.val + y.1.val at heq
    have hx := x.1.isLt
    have hy := y.1.isLt
    -- Distinct chosen left ranks are at least two apart.
    have hpairs : x.2.val = y.2.val := by
      rcases lt_trichotomy x.2.val y.2.val with hlt | heq' | hgt
      · have := hsep _ x.2.property _ y.2.property hlt
        omega
      · exact heq'
      · have := hsep _ y.2.property _ x.2.property hgt
        omega
    exact Prod.ext (Fin.ext (by omega)) (Subtype.ext hpairs)
  -- The sorted embedding sends these ranks to distinct points of the original set.
  let matching : Fin 2 × ↥chosenPairs ↪ ↥points :=
    ⟨fun x => ⟨sorted (rank x),
      (Finset.mem_filter.mp (p.orderEmbOfFin_mem rfl (rank x))).1⟩,
      fun _ _ h => rank_injective (sorted.injective (congrArg (fun z : ↥points => z.val) h))⟩
  have matching_close (i : ↥chosenPairs) :
      |(matching (0, i) : ℝ) - (matching (1, i) : ℝ)| ≤ δ := by
    obtain ⟨_, hi⟩ := hclose i.val i.property
    exact hi
  -- Inject the labels into the matching and add the orientation bit to each side.
  let oriented (choice : (Fin n ↪ ↥chosenPairs) × (Fin n → Fin 2)) :
      Fin 2 × Fin n ↪ ↥points :=
    ⟨fun x => matching (x.1 + choice.2 x.2, choice.1 x.2), by
      intro x y h
      have hmatched := matching.injective h
      have hlabel : x.2 = y.2 := choice.1.injective (congrArg Prod.snd hmatched)
      have hside := congrArg Prod.fst hmatched
      change x.1 + choice.2 x.2 = y.1 + choice.2 y.2 at hside
      rw [hlabel] at hside
      exact Prod.ext (add_right_cancel hside) hlabel⟩
  let tuples (choice : (Fin n ↪ ↥chosenPairs) × (Fin n → Fin 2)) :
      {e : (Fin 2 × Fin n) ↪ ↥points //
        ∀ j, |(e (0, j) : ℝ) - (e (1, j) : ℝ)| ≤ δ} :=
    ⟨oriented choice, by
      intro j
      change |(matching (0 + choice.2 j, choice.1 j) : ℝ) -
        (matching (1 + choice.2 j, choice.1 j) : ℝ)| ≤ δ
      -- Reversing endpoints preserves the absolute gap.
      rcases (show choice.2 j = 0 ∨ choice.2 j = 1 by omega) with h | h
      · simpa only [h, add_zero] using matching_close (choice.1 j)
      · rw [h, zero_add, show (1 : Fin 2) + 1 = 0 from rfl, abs_sub_comm]
        exact matching_close (choice.1 j)⟩
  have tuples_injective : Function.Injective tuples := by
    intro x y h
    -- The image of side zero determines both its matching rank and its orientation.
    have hrecover (j : Fin n) : (x.2 j, x.1 j) = (y.2 j, y.1 j) := by
      have hj := congrArg (fun e => e.val (0, j)) h
      change matching (0 + x.2 j, x.1 j) = matching (0 + y.2 j, y.1 j) at hj
      simpa only [zero_add] using matching.injective hj
    exact Prod.ext (Function.Embedding.ext fun j => congrArg Prod.snd (hrecover j))
      (funext fun j => congrArg Prod.fst (hrecover j))
  -- Count label embeddings by the descending factorial and orientations by a power of two.
  have hcount := Fintype.card_le_of_injective tuples tuples_injective
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, mul_comm n.factorial] at hcount
  -- The floor bound on matching size gives the claimed binomial lower bound.
  exact (Nat.mul_le_mul_right (2 ^ n)
    (Nat.mul_le_mul_right n.factorial (Nat.choose_le_choose n hcard))).trans hcount

end PathLaws.DL
