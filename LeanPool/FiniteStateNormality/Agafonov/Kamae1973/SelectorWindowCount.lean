/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorCounting
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw

/-!
# Finite selector-window counts

The finite observable below reads a prescribed word from the first selected
positions of a bounded physical window. It is the truncation device in
Kamae (1973), Lemma 4.1, p. 141.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- Read the letters at positions whose selection indicator is true. -/
def selectedLetters {b : ℕ} (z : List (Fin b × Bool)) : List (Fin b) :=
  z.filterMap fun a => if a.2 then some a.1 else none

@[simp] private theorem selectedLetters_nil {b : ℕ} :
    selectedLetters ([] : List (Fin b × Bool)) = [] := by
  rfl

@[simp] private theorem selectedLetters_cons_false {b : ℕ}
    (a : Fin b) (z : List (Fin b × Bool)) :
    selectedLetters ((a, false) :: z) = selectedLetters z := by
  simp [selectedLetters]

@[simp] private theorem selectedLetters_cons_true {b : ℕ}
    (a : Fin b) (z : List (Fin b × Bool)) :
    selectedLetters ((a, true) :: z) = a :: selectedLetters z := by
  simp [selectedLetters]

/-- A selector word is eligible when its first symbol is true and it contains
at least `q` true symbols. This is the binary success event in the finite
truncation of Kamae (1973), Lemma 4.1, p. 141. -/
def windowSelectorEligible (q L : ℕ) (y : Fin L → Bool) : Bool :=
  decide ((List.ofFn y).head? = some true ∧ q ≤ (List.ofFn y).count true)

/-- A joint length-`L` word hits `w` when its first selector bit is true and
its first `|w|` letters at true selector positions are exactly `w`. This is
the bounded selector observable in Kamae (1973), Lemma 4.1, p. 141. -/
def windowPatternHit {b : ℕ} (w : List (Fin b)) (L : ℕ)
    (z : Fin L → Fin b × Bool) : Bool :=
  decide ((List.ofFn (fun k => (z k).2)).head? = some true ∧
    (selectedLetters (List.ofFn z)).take w.length = w)

/-- Number of physical starts below `N` whose length-`L` joint window hits
`w`. This is the finite truncated count in Kamae (1973), Lemma 4.1,
p. 141. -/
def windowCount {b : ℕ} (x : ℕ → Fin b) (t : ℕ → Bool)
    (w : List (Fin b)) (L N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i =>
    windowPatternHit w L (fun k => (x (i + k), t (i + k))) = true).card

private theorem card_filter_range_eq_countP (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert, List.range_succ, ih, hp]

private theorem wordCount_ofFn_eq_filter {C : Type*} [DecidableEq C]
    (s : ℕ → C) (L N : ℕ) (z : Fin L → C) :
    wordCount s (List.ofFn z) N =
      ((Finset.range N).filter fun i =>
        z = fun k : Fin L => s (i + k)).card := by
  classical
  unfold wordCount
  rw [← card_filter_range_eq_countP]
  apply congrArg Finset.card
  ext i
  simp [prefixList, eq_comm]

private theorem cast_wordCount_ofFn_eq_sum {C : Type*} [Finite C]
    [DecidableEq C] (s : ℕ → C) (L N : ℕ) (z : Fin L → C) :
    (wordCount s (List.ofFn z) N : ℝ) =
      ∑ i ∈ Finset.range N,
        if z = (fun k : Fin L => s (i + k)) then 1 else 0 := by
  classical
  let := Fintype.ofFinite C
  rw [wordCount_ofFn_eq_filter]
  calc
    ((((Finset.range N).filter fun i =>
        z = fun k : Fin L => s (i + k)).card : ℕ) : ℝ) =
        ∑ i ∈ ((Finset.range N).filter fun i =>
          z = fun k : Fin L => s (i + k)), (1 : ℝ) := by
      simp
    _ = ∑ i ∈ Finset.range N,
        if z = (fun k : Fin L => s (i + k)) then 1 else 0 := by
      rw [Finset.sum_filter]

/-- The truncated count is the finite empirical sum of its joint-block
indicator. This is the finite-block identity used in the proof of
Kamae (1973), Lemma 4.1, p. 141. -/
theorem windowCount_eq_sum {b : ℕ} (x : ℕ → Fin b) (t : ℕ → Bool)
    (w : List (Fin b)) (L N : ℕ) :
    (windowCount x t w L N : ℝ) =
      ∑ z : Fin L → Fin b × Bool,
        (if windowPatternHit w L z then 1 else 0) *
          (wordCount (fun i => (x i, t i)) (List.ofFn z) N : ℝ) := by
  classical
  let loc : ℕ → (Fin L → Fin b × Bool) := fun i k =>
    (x (i + k), t (i + k))
  calc
    (windowCount x t w L N : ℝ) =
        ∑ i ∈ Finset.range N,
          if windowPatternHit w L (loc i) then 1 else 0 := by
      unfold windowCount
      calc
        ((((Finset.range N).filter fun i =>
            windowPatternHit w L (loc i) = true).card : ℕ) : ℝ) =
            ∑ i ∈ ((Finset.range N).filter fun i =>
              windowPatternHit w L (loc i) = true), (1 : ℝ) := by
          simp
        _ = ∑ i ∈ Finset.range N,
            if windowPatternHit w L (loc i) then 1 else 0 := by
          rw [Finset.sum_filter]
    _ = ∑ i ∈ Finset.range N,
          ∑ z : Fin L → Fin b × Bool,
            (if windowPatternHit w L z then 1 else 0) *
              (if z = loc i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = ∑ z : Fin L → Fin b × Bool,
          (if windowPatternHit w L z then 1 else 0) *
            ∑ i ∈ Finset.range N, if z = loc i then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
    _ = ∑ z : Fin L → Fin b × Bool,
          (if windowPatternHit w L z then 1 else 0) *
            (wordCount (fun i => (x i, t i)) (List.ofFn z) N : ℝ) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [cast_wordCount_ofFn_eq_sum]

private theorem localJointWord_succ {b L : ℕ}
    (x : ℕ → Fin b) (t : ℕ → Bool) (i : ℕ) :
    List.ofFn (fun k : Fin (L + 1) => (x (i + k), t (i + k))) =
      (x i, t i) ::
        List.ofFn (fun k : Fin L => (x (i + 1 + k), t (i + 1 + k))) := by
  rw [List.ofFn_succ]
  apply List.cons_eq_cons.mpr
  constructor
  · simp
  · apply congrArg List.ofFn
    funext k
    apply Prod.ext <;>
      simp [Nat.add_comm, Nat.add_left_comm]

private theorem trueCountInWindow_succ (t : ℕ → Bool) (i L : ℕ) :
    trueCountInWindow t i (L + 1) =
      (if t i = true then 1 else 0) + trueCountInWindow t (i + 1) L := by
  classical
  have hset :
      Finset.Ico i (i + (L + 1)) =
        insert i (Finset.Ico (i + 1) (i + 1 + L)) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotmem :
      i ∉ (Finset.Ico (i + 1) (i + 1 + L)).filter
        (fun j => t j = true) := by
    simp
  unfold trueCountInWindow
  rw [hset, Finset.filter_insert]
  by_cases hi : t i = true
  · simp only [hi, ite_true]
    rw [Finset.card_insert_of_notMem hnotmem]
    omega
  · simp [hi]

private theorem selectedLetters_window_length {b : ℕ}
    (x : ℕ → Fin b) (t : ℕ → Bool) (i L : ℕ) :
    (selectedLetters
      (List.ofFn (fun k : Fin L => (x (i + k), t (i + k))))).length =
      trueCountInWindow t i L := by
  induction L generalizing i with
  | zero => simp [selectedLetters, trueCountInWindow]
  | succ L ih =>
      rw [localJointWord_succ, trueCountInWindow_succ]
      cases hi : t i with
      | false =>
          simpa only [selectedLetters_cons_false, hi, Bool.false_eq_true,
            ite_false, zero_add] using (ih (i := i + 1))
      | true =>
          have hs := congrArg Nat.succ (ih (i := i + 1))
          simpa only [selectedLetters_cons_true, List.length_cons, hi,
            ite_true, Nat.one_add] using hs

private theorem rangeOneCount_succ_eq (τ : ℕ → ℕ) (i : ℕ) :
    rangeOneCount τ (i + 1) = rangeOneCount τ i +
      (if rangeIndicator τ i = true then 1 else 0) := by
  classical
  unfold rangeOneCount
  rw [Finset.range_add_one]
  by_cases hi : rangeIndicator τ i = true <;>
    simp [hi, Finset.filter_insert]

private theorem tau_rangeOneCount_eq_of_hit (τ : ℕ → ℕ)
    (hτ : StrictMono τ) {i : ℕ} (hi : rangeIndicator τ i = true) :
    τ (rangeOneCount τ i) = i := by
  have hirange : i ∈ Set.range τ := by
    simpa [rangeIndicator] using hi
  rcases hirange with ⟨j, rfl⟩
  rw [rangeIndicator_count_below hτ j]

private theorem prefixList_succ_eq {α : Type*} (f : ℕ → α) (n : ℕ) :
    prefixList f (n + 1) = f 0 :: prefixList (fun r => f (r + 1)) n := by
  simp [prefixList, List.ofFn_succ]

private theorem prefixList_take {α : Type*} (f : ℕ → α)
    (q m : ℕ) (hqm : q ≤ m) :
    (prefixList f m).take q = prefixList f q := by
  induction q generalizing f m with
  | zero => simp
  | succ q ih =>
      cases m with
      | zero => omega
      | succ m =>
          rw [prefixList_succ_eq, prefixList_succ_eq]
          simp only [List.take_succ_cons, List.cons.injEq, true_and]
          exact ih (f := fun r => f (r + 1)) m (by omega)

private theorem selectedLetters_window_eq_prefix {b : ℕ}
    (x : ℕ → Fin b) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (i L : ℕ) :
    selectedLetters
        (List.ofFn (fun k : Fin L =>
          (x (i + k), rangeIndicator τ (i + k)))) =
      prefixList
        (fun r => x (τ (rangeOneCount τ i + r)))
        (selectedLetters
          (List.ofFn (fun k : Fin L =>
            (x (i + k), rangeIndicator τ (i + k))))).length := by
  induction L generalizing i with
  | zero => simp [selectedLetters, prefixList]
  | succ L ih =>
      simp only [localJointWord_succ]
      cases hi : rangeIndicator τ i with
      | false =>
          have hcount : rangeOneCount τ (i + 1) = rangeOneCount τ i := by
            simpa [hi] using rangeOneCount_succ_eq τ i
          simpa [hi, hcount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (ih (i := i + 1))
      | true =>
          have hcount : rangeOneCount τ (i + 1) = rangeOneCount τ i + 1 := by
            simpa [hi] using rangeOneCount_succ_eq τ i
          have hhead : τ (rangeOneCount τ i) = i :=
            tau_rangeOneCount_eq_of_hit τ hτ hi
          simp only [selectedLetters_cons_true, List.length_cons]
          rw [prefixList_succ_eq]
          apply List.cons_eq_cons.mpr
          constructor
          · simp [hhead]
          · simpa [hcount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              (ih (i := i + 1))

private theorem windowPatternHit_implies_selectedStartHit {b : ℕ}
    (x : ℕ → Fin b) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (w : List (Fin b)) (L i : ℕ)
    (hhit : windowPatternHit w L
      (fun k => (x (i + k), rangeIndicator τ (i + k))) = true) :
    selectedStartHit x τ w i = true := by
  have hdata :
      (List.ofFn (fun k : Fin L => rangeIndicator τ (i + k))).head? = some true ∧
      (selectedLetters
        (List.ofFn (fun k : Fin L =>
          (x (i + k), rangeIndicator τ (i + k))))).take w.length = w := by
    simpa [windowPatternHit] using hhit
  cases L with
  | zero => simp at hdata
  | succ L =>
      have hi : rangeIndicator τ i = true := by
        simpa [List.ofFn_succ] using hdata.1
      have hirange : i ∈ Set.range τ := by
        simpa [rangeIndicator] using hi
      rcases hirange with ⟨j, hj⟩
      have hcount : rangeOneCount τ i = j := by
        rw [← hj, rangeIndicator_count_below hτ j]
      let letters : List (Fin b) :=
        selectedLetters
          (List.ofFn (fun k : Fin (L + 1) =>
            (x (i + k), rangeIndicator τ (i + k))))
      have hword : letters.take w.length = w := by
        simpa [letters] using hdata.2
      have hqle : w.length ≤ letters.length := by
        have hlen := congrArg List.length hword
        simp only [List.length_take] at hlen
        omega
      have heq := selectedLetters_window_eq_prefix x τ hτ i (L + 1)
      have htake := congrArg (List.take w.length) heq
      rw [prefixList_take _ _ _ hqle] at htake
      have hout :
          prefixList (fun r => x (τ (j + r))) w.length = w := by
        rw [← hcount]
        exact htake.symm.trans hword
      have hex :
          ∃ k : ℕ, τ k = i ∧
            prefixList (fun r => x (τ (k + r))) w.length = w :=
        ⟨j, hj, hout⟩
      simpa [selectedStartHit] using hex

/-- Every bounded-window hit is a hit of the full selected block count. This
is the lower truncation comparison in Kamae (1973), Lemma 4.1, p. 141. -/
theorem windowCount_le_selectedBlockCount {b : ℕ}
    (x : ℕ → Fin b) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (w : List (Fin b)) (L N : ℕ) (_hq : 0 < w.length) :
    windowCount x (rangeIndicator τ) w L N ≤ selectedBlockCount x τ w N := by
  classical
  unfold windowCount selectedBlockCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1,
    windowPatternHit_implies_selectedStartHit x τ hτ w L i hi.2⟩

private theorem selectedStartHit_implies_windowPatternHit_of_not_bad {b : ℕ}
    (x : ℕ → Fin b) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (w : List (Fin b)) (L i : ℕ) (hq : 0 < w.length)
    (hselected : selectedStartHit x τ w i = true)
    (hnotbad : ¬ IsBadStart (rangeIndicator τ) w.length L i) :
    windowPatternHit w L
      (fun k => (x (i + k), rangeIndicator τ (i + k))) = true := by
  have hsel :
      ∃ j : ℕ, τ j = i ∧
        prefixList (fun r => x (τ (j + r))) w.length = w := by
    simpa [selectedStartHit] using hselected
  rcases hsel with ⟨j, hj, hword⟩
  have hi : rangeIndicator τ i = true := by
    have hirange : i ∈ Set.range τ := ⟨j, hj⟩
    simpa [rangeIndicator] using hirange
  have hqcount : w.length ≤ trueCountInWindow (rangeIndicator τ) i L := by
    by_contra h
    apply hnotbad
    exact ⟨hi, Nat.lt_of_not_ge h⟩
  cases L with
  | zero =>
      have hzero : trueCountInWindow (rangeIndicator τ) i 0 = 0 := by
        simp [trueCountInWindow]
      rw [hzero] at hqcount
      omega
  | succ L =>
      let letters : List (Fin b) :=
        selectedLetters
          (List.ofFn (fun k : Fin (L + 1) =>
            (x (i + k), rangeIndicator τ (i + k))))
      have hlen : letters.length =
          trueCountInWindow (rangeIndicator τ) i (L + 1) := by
        simpa [letters] using
          selectedLetters_window_length x (rangeIndicator τ) i (L + 1)
      have hqle : w.length ≤ letters.length := by
        omega
      have hcount : rangeOneCount τ i = j := by
        rw [← hj, rangeIndicator_count_below hτ j]
      have heq := selectedLetters_window_eq_prefix x τ hτ i (L + 1)
      have htake := congrArg (List.take w.length) heq
      rw [prefixList_take _ _ _ hqle] at htake
      have htakeLetters :
          letters.take w.length =
            prefixList
              (fun r => x (τ (rangeOneCount τ i + r))) w.length := by
        simpa [letters] using htake
      have hlocal : letters.take w.length = w := by
        calc
          letters.take w.length =
              prefixList
                (fun r => x (τ (rangeOneCount τ i + r))) w.length :=
            htakeLetters
          _ = prefixList (fun r => x (τ (j + r))) w.length := by
            rw [hcount]
          _ = w := hword
      simpa [windowPatternHit, List.ofFn_succ, hi, letters] using hlocal

/-- A full selected-block hit can fail the bounded-window test only at a bad
selected start. This is the upper truncation comparison in Kamae (1973),
Lemma 4.1, p. 141. -/
theorem selectedBlockCount_le_windowCount_add_bad {b : ℕ}
    (x : ℕ → Fin b) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (w : List (Fin b)) (L N : ℕ) (hq : 0 < w.length) :
    selectedBlockCount x τ w N ≤
      windowCount x (rangeIndicator τ) w L N +
        (badStartSet (rangeIndicator τ) w.length L N).card := by
  classical
  let selected : Finset ℕ :=
    (Finset.range N).filter fun i => selectedStartHit x τ w i = true
  let bounded : Finset ℕ :=
    (Finset.range N).filter fun i =>
      windowPatternHit w L
        (fun k => (x (i + k), rangeIndicator τ (i + k))) = true
  let bad : Finset ℕ := badStartSet (rangeIndicator τ) w.length L N
  have hsub : selected ⊆ bounded ∪ bad := by
    intro i hi
    have hiParts : i < N ∧ selectedStartHit x τ w i = true := by
      simpa [selected] using hi
    by_cases hbad : IsBadStart (rangeIndicator τ) w.length L i
    · apply Finset.mem_union_right
      simpa [bad, badStartSet] using And.intro hiParts.1 hbad
    · apply Finset.mem_union_left
      have hwindow :=
        selectedStartHit_implies_windowPatternHit_of_not_bad
          x τ hτ w L i hq hiParts.2 hbad
      simpa [bounded] using And.intro hiParts.1 hwindow
  calc
    selectedBlockCount x τ w N = selected.card := by
      rfl
    _ ≤ (bounded ∪ bad).card := Finset.card_le_card hsub
    _ ≤ bounded.card + bad.card := Finset.card_union_le _ _
    _ = windowCount x (rangeIndicator τ) w L N +
        (badStartSet (rangeIndicator τ) w.length L N).card := by
      rfl

private def finConsEquiv (α : Type*) (n : ℕ) :
    (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    rcases p with ⟨a, f⟩
    apply Prod.ext
    · simp
    · funext i
      simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem sum_over_finCons {α : Type*} [Fintype α]
    (n : ℕ) (F : (Fin (n + 1) → α) → ℝ) :
    (∑ f : Fin (n + 1) → α, F f) =
      ∑ a : α, ∑ x : Fin n → α, F (finConsEquiv α n (a, x)) := by
  calc
    (∑ f : Fin (n + 1) → α, F f) =
        ∑ p : α × (Fin n → α), F (finConsEquiv α n p) :=
      ((finConsEquiv α n).sum_comp F).symm
    _ = ∑ a : α, ∑ x : Fin n → α,
        F (finConsEquiv α n (a, x)) := by
      rw [Fintype.sum_prod_type]

private def jointWordEquiv (A B : Type*) (L : ℕ) :
    ((Fin L → A) × (Fin L → B)) ≃ (Fin L → A × B) where
  toFun p k := (p.1 k, p.2 k)
  invFun z := (fun k => (z k).1, fun k => (z k).2)
  left_inv p := by
    rcases p with ⟨x, y⟩
    rfl
  right_inv z := by
    funext k
    exact Prod.ext rfl rfl

private theorem pairWord_ofFn_cons {b n : ℕ}
    (a : Fin b) (x : Fin n → Fin b) (c : Bool) (y : Fin n → Bool) :
    List.ofFn (fun k : Fin (n + 1) =>
      (Fin.cons a x k, Fin.cons c y k)) =
      (a, c) :: List.ofFn (fun k : Fin n => (x k, y k)) := by
  rw [List.ofFn_succ]
  apply List.cons_eq_cons.mpr
  constructor
  · simp
  · apply congrArg List.ofFn
    funext k
    simp

private theorem ofFn_finConsEquiv {α : Type*} {n : ℕ}
    (a : α) (x : Fin n → α) :
    List.ofFn (finConsEquiv α n (a, x)) = a :: List.ofFn x := by
  change List.ofFn (Fin.cons a x) = a :: List.ofFn x
  simp [List.ofFn_succ]

private theorem selectedLetters_finCons_false {b n : ℕ}
    (a : Fin b) (x : Fin n → Fin b) (y : Fin n → Bool) :
    selectedLetters
        (List.ofFn (fun k : Fin (n + 1) =>
          (finConsEquiv (Fin b) n (a, x) k,
            finConsEquiv Bool n (false, y) k))) =
      selectedLetters (List.ofFn (fun k : Fin n => (x k, y k))) := by
  have hword :
      List.ofFn (fun k : Fin (n + 1) =>
        (finConsEquiv (Fin b) n (a, x) k,
          finConsEquiv Bool n (false, y) k)) =
        (a, false) :: List.ofFn (fun k : Fin n => (x k, y k)) := by
    exact pairWord_ofFn_cons a x false y
  rw [hword, selectedLetters_cons_false]

private theorem selectedLetters_finCons_true {b n : ℕ}
    (a : Fin b) (x : Fin n → Fin b) (y : Fin n → Bool) :
    selectedLetters
        (List.ofFn (fun k : Fin (n + 1) =>
          (finConsEquiv (Fin b) n (a, x) k,
            finConsEquiv Bool n (true, y) k))) =
      a :: selectedLetters (List.ofFn (fun k : Fin n => (x k, y k))) := by
  have hword :
      List.ofFn (fun k : Fin (n + 1) =>
        (finConsEquiv (Fin b) n (a, x) k,
          finConsEquiv Bool n (true, y) k)) =
        (a, true) :: List.ofFn (fun k : Fin n => (x k, y k)) := by
    exact pairWord_ofFn_cons a x true y
  rw [hword, selectedLetters_cons_true]

private theorem wordMass_finConsEquiv {b n : ℕ}
    (P : LetterDistribution b) (a : Fin b) (x : Fin n → Fin b) :
    P.wordMass (List.ofFn (finConsEquiv (Fin b) n (a, x))) =
      P.prob a * P.wordMass (List.ofFn x) := by
  rw [ofFn_finConsEquiv, P.wordMass_cons]

private theorem sum_prob_head_constraint {b : ℕ}
    (P : LetterDistribution b) (c : Fin b)
    (w s : List (Fin b)) (r : ℝ) :
    (∑ a : Fin b,
      (if (a :: s).take (c :: w).length = c :: w then 1 else 0) *
        (P.prob a * r)) =
      P.prob c * ((if s.take w.length = w then 1 else 0) * r) := by
  by_cases h : s.take w.length = w
  · simp [List.take_succ_cons, h]
  · simp [List.take_succ_cons, h]

private theorem selectedPrefix_wordMass_sum {b L : ℕ}
    (P : LetterDistribution b) (w : List (Fin b)) (y : Fin L → Bool) :
    (∑ x : Fin L → Fin b,
      (if (selectedLetters
        (List.ofFn (fun k => (x k, y k)))).take w.length = w
       then 1 else 0) * P.wordMass (List.ofFn x)) =
      if w.length ≤ (List.ofFn y).count true then P.wordMass w else 0 := by
  classical
  induction L generalizing w with
  | zero =>
      cases w <;> simp [selectedLetters, LetterDistribution.wordMass]
  | succ L ih =>
      let yHead : Bool := y 0
      let yTail : Fin L → Bool := fun k => y k.succ
      have hy : y = finConsEquiv Bool L (yHead, yTail) := by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k <;> rfl
      rw [hy]
      cases hhead : yHead with
      | false =>
          rw [sum_over_finCons]
          calc
            (∑ a : Fin b, ∑ x : Fin L → Fin b,
              (if (selectedLetters
                (List.ofFn (fun k =>
                  (finConsEquiv (Fin b) L (a, x) k,
                    finConsEquiv Bool L (false, yTail) k)))).take
                    w.length = w
               then 1 else 0) *
                P.wordMass (List.ofFn (finConsEquiv (Fin b) L (a, x)))) =
              ∑ a : Fin b, P.prob a *
                (∑ x : Fin L → Fin b,
                  (if (selectedLetters
                    (List.ofFn (fun k => (x k, yTail k)))).take
                      w.length = w
                   then 1 else 0) * P.wordMass (List.ofFn x)) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              rw [selectedLetters_finCons_false a x yTail,
                wordMass_finConsEquiv P a x]
              ac_rfl
            _ = (∑ a : Fin b, P.prob a) *
                (∑ x : Fin L → Fin b,
                  (if (selectedLetters
                    (List.ofFn (fun k => (x k, yTail k)))).take
                      w.length = w
                   then 1 else 0) * P.wordMass (List.ofFn x)) := by
              rw [Finset.sum_mul]
            _ = if w.length ≤ (List.ofFn yTail).count true
                then P.wordMass w else 0 := by
              rw [P.sum_eq_one, one_mul]
              exact ih (w := w) (y := yTail)
            _ = if w.length ≤
                  (List.ofFn (finConsEquiv Bool L (false, yTail))).count true
                then P.wordMass w else 0 := by
              rw [ofFn_finConsEquiv]
              simp
      | true =>
          cases w with
          | nil =>
              simpa using P.sum_wordMass (L + 1)
          | cons c w =>
              rw [sum_over_finCons]
              calc
                (∑ a : Fin b, ∑ x : Fin L → Fin b,
                  (if (selectedLetters
                    (List.ofFn (fun k =>
                      (finConsEquiv (Fin b) L (a, x) k,
                        finConsEquiv Bool L (true, yTail) k)))).take
                        (c :: w).length = c :: w
                   then 1 else 0) *
                    P.wordMass (List.ofFn
                      (finConsEquiv (Fin b) L (a, x)))) =
                  P.prob c *
                    (∑ x : Fin L → Fin b,
                      (if (selectedLetters
                        (List.ofFn (fun k => (x k, yTail k)))).take
                          w.length = w
                       then 1 else 0) * P.wordMass (List.ofFn x)) := by
                  rw [Finset.sum_comm, Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro x _
                  calc
                    (∑ a : Fin b,
                      (if (selectedLetters
                        (List.ofFn (fun k =>
                          (finConsEquiv (Fin b) L (a, x) k,
                            finConsEquiv Bool L (true, yTail) k)))).take
                            (c :: w).length = c :: w
                       then 1 else 0) *
                        P.wordMass (List.ofFn
                          (finConsEquiv (Fin b) L (a, x)))) =
                      ∑ a : Fin b,
                        (if (a :: selectedLetters
                          (List.ofFn (fun k => (x k, yTail k)))).take
                            (c :: w).length = c :: w
                         then 1 else 0) *
                          (P.prob a * P.wordMass (List.ofFn x)) := by
                        apply Finset.sum_congr rfl
                        intro a _
                        rw [selectedLetters_finCons_true a x yTail,
                          wordMass_finConsEquiv P a x]
                    _ = P.prob c *
                        ((if (selectedLetters
                          (List.ofFn (fun k => (x k, yTail k)))).take
                            w.length = w
                          then 1 else 0) * P.wordMass (List.ofFn x)) :=
                      sum_prob_head_constraint P c w
                        (selectedLetters
                          (List.ofFn (fun k => (x k, yTail k))))
                        (P.wordMass (List.ofFn x))
                _ = P.prob c *
                    (if w.length ≤ (List.ofFn yTail).count true
                     then P.wordMass w else 0) := by
                  exact congrArg (fun r : ℝ => P.prob c * r)
                    (ih (w := w) (y := yTail))
                _ = if (c :: w).length ≤
                      (List.ofFn
                        (finConsEquiv Bool L (true, yTail))).count true
                    then P.wordMass (c :: w) else 0 := by
                  rw [ofFn_finConsEquiv]
                  by_cases hle : w.length ≤ (List.ofFn yTail).count true
                  · simp [LetterDistribution.wordMass]
                  · simp

/-- Under a Bernoulli letter law, summing the bounded selector observable over
the letter coordinates gives the mass of `w` times the binary success event.
Here the binary event is `windowSelectorEligible`: the first bit is true and
the word has at least `|w|` true bits. This is the finite product evaluation
in Kamae (1973), Lemma 4.1, p. 141. -/
theorem windowPattern_product_sum {b : ℕ} (w : List (Fin b))
    (L : ℕ) (_hL : 0 < L) (ρ : (Fin L → Bool) → ℝ)
    (P : LetterDistribution b) :
    (∑ z : Fin L → Fin b × Bool,
      (if windowPatternHit w L z then 1 else 0) *
        ((∏ k, P.prob (z k).1) * ρ (fun k => (z k).2))) =
      P.wordMass w *
        ∑ y : Fin L → Bool,
          (if windowSelectorEligible w.length L y then 1 else 0) * ρ y := by
  classical
  calc
    (∑ z : Fin L → Fin b × Bool,
      (if windowPatternHit w L z then 1 else 0) *
        ((∏ k, P.prob (z k).1) * ρ (fun k => (z k).2))) =
      ∑ p : (Fin L → Fin b) × (Fin L → Bool),
        (if windowPatternHit w L (jointWordEquiv (Fin b) Bool L p) then 1 else 0) *
          ((∏ k, P.prob ((jointWordEquiv (Fin b) Bool L p) k).1) *
            ρ (fun k => ((jointWordEquiv (Fin b) Bool L p) k).2)) := by
      let F : (Fin L → Fin b × Bool) → ℝ := fun z =>
        (if windowPatternHit w L z then 1 else 0) *
          ((∏ k, P.prob (z k).1) * ρ (fun k => (z k).2))
      change (∑ z, F z) =
        ∑ p : (Fin L → Fin b) × (Fin L → Bool),
          F (jointWordEquiv (Fin b) Bool L p)
      exact ((jointWordEquiv (Fin b) Bool L).sum_comp F).symm
    _ = ∑ y : Fin L → Bool,
        (∑ x : Fin L → Fin b,
          (if windowPatternHit w L (fun k => (x k, y k)) then 1 else 0) *
            P.wordMass (List.ofFn x)) * ρ y := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      calc
        (∑ x : Fin L → Fin b,
          (if windowPatternHit w L (fun k => (x k, y k)) then 1 else 0) *
            ((∏ k, P.prob (x k)) * ρ y)) =
            ∑ x : Fin L → Fin b,
              ((if windowPatternHit w L (fun k => (x k, y k)) then 1 else 0) *
                ∏ k, P.prob (x k)) * ρ y := by
          apply Finset.sum_congr rfl
          intro x _
          ac_rfl
        _ = (∑ x : Fin L → Fin b,
              (if windowPatternHit w L (fun k => (x k, y k)) then 1 else 0) *
                ∏ k, P.prob (x k)) * ρ y := by
          rw [Finset.sum_mul]
        _ = (∑ x : Fin L → Fin b,
              (if windowPatternHit w L (fun k => (x k, y k)) then 1 else 0) *
                P.wordMass (List.ofFn x)) * ρ y := by
          apply congrArg (fun r : ℝ => r * ρ y)
          apply Finset.sum_congr rfl
          intro x _
          rw [P.wordMass_ofFn]
    _ = ∑ y : Fin L → Bool,
        (if windowSelectorEligible w.length L y then P.wordMass w else 0) *
          ρ y := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hhead : (List.ofFn y).head? = some true
      · have hprefix := selectedPrefix_wordMass_sum P w y
        have hmul := congrArg (fun r : ℝ => r * ρ y) hprefix
        simpa [windowPatternHit, windowSelectorEligible, hhead] using hmul
      · simp [windowPatternHit, windowSelectorEligible, hhead]
    _ = P.wordMass w *
        ∑ y : Fin L → Bool,
          (if windowSelectorEligible w.length L y then 1 else 0) * ρ y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : windowSelectorEligible w.length L y <;> simp [h]

end

end Agafonov.Kamae1973
