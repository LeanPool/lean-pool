/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremOne
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# State selection defects and transport of selections

Álvarez, Becher and Carton, Finite-state independence and normal
sequences, JCSS 103 (2019), Theorem 1 and Proposition 14.

The count of a letter on visits to a particular pre-read state is
exactly the singleton count on the selected output at the selection
rank. The discrepancy vanishes for a bounded rank, or for an
unbounded rank with normal output. Transport through a driver uses
a product controller and distinguishes physical and virtual time.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators

noncomputable section

private theorem singleton_count_succ {a : ℕ} (z : ℕ → Fin a)
    (v : Fin a) (n : ℕ) :
    blockCount z [v] (n + 1) =
      blockCount z [v] n + (if z n = v then 1 else 0) := by
  rw [blockCount_eq_sum, Finset.sum_range_succ, ← blockCount_eq_sum]
  have he : prefixList (fun j => z (n + j)) [v].length = [z n] := rfl
  unfold blockIndicator
  rw [he]
  by_cases h : z n = v <;> simp [h]

private theorem rank_mono (P : ℕ → Prop) :
    Monotone (Algthermo.retained P) := by
  classical
  apply monotone_nat_of_le_succ
  intro t
  rw [Algthermo.retained_succ]
  exact Nat.le_add_right _ _

private theorem rank_tendsto (P : ℕ → Prop)
    (h : ∀ N : ℕ, ∃ t, N ≤ Algthermo.retained P t) :
    Tendsto (Algthermo.retained P) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  obtain ⟨t, ht⟩ := h N
  exact ⟨t, fun s hs => ht.trans (rank_mono P hs)⟩

private theorem subrank_le (P Q : ℕ → Prop) (h : ∀ i, P i → Q i) (t : ℕ) :
    Algthermo.retained P t ≤ Algthermo.retained Q t := by
  classical
  unfold Algthermo.retained
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
    h i (Finset.mem_filter.mp hi).2⟩

/-- Exact letter counts at retained rank, including the case of a
finite selection. The rank enumeration is used only at retained positions. -/
private theorem rank_letter_count {a : ℕ} (w : ℕ → Fin a)
    (P : ℕ → Prop) (v : Fin a) (t : ℕ) :
    blockCount (Algthermo.output w P) [v] (Algthermo.retained P t) =
      Algthermo.retained (fun i => P i ∧ w i = v) t := by
  classical
  induction t with
  | zero => simp [blockCount, Algthermo.retained]
  | succ t ih =>
    rw [Algthermo.retained_succ P, Algthermo.retained_succ (fun i => P i ∧ w i = v)]
    by_cases hp : P t
    · rw [ite_eq_left hp, singleton_count_succ, ih, Algthermo.output_at_selected w P t hp]
      simp only [hp, true_and]
    · have hn : ¬ (P t ∧ w t = v) := fun h => hp h.1
      simp only [ite_eq_right hp, ite_eq_right hn, Nat.add_zero, ih]

private theorem bounded_rank_frequency (P : ℕ → Prop) (B : ℕ)
    (h : ∀ t, Algthermo.retained P t ≤ B) :
    Tendsto (fun t : ℕ => (Algthermo.retained P t : ℝ) / (t : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' (Eventually.of_forall fun t => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (B : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg t)
  exact_mod_cast h t

/-- A normal unbounded selection has vanishing physical discrepancy.
If the selection rank is bounded, both normalized counts vanish.
This does not require positive selection density. -/
theorem rank_balance {a : ℕ} (ha : 0 < a) (w : ℕ → Fin a)
    (P : ℕ → Prop) (v : Fin a)
    (hnormal : (∀ N : ℕ, ∃ t, N ≤ Algthermo.retained P t) →
      IsNormal (Algthermo.output w P)) :
    Tendsto (fun t : ℕ =>
      (Algthermo.retained (fun i => P i ∧ w i = v) t : ℝ) / (t : ℝ) -
        ((Algthermo.retained P t : ℝ) / (t : ℝ)) / (a : ℝ))
      atTop (𝓝 0) := by
  classical
  let R := Algthermo.retained P
  let E := Algthermo.retained (fun i => P i ∧ w i = v)
  have hER (t : ℕ) : E t ≤ R t :=
    subrank_le _ _ (fun _ h => h.1) t
  by_cases hu : ∀ N : ℕ, ∃ t, N ≤ R t
  · let z := Algthermo.output w P
    have hz : IsNormal z := hnormal hu
    have hfreq := (isNormal_iff_blockFrequency_tendsto ha (x := z)).mp hz [v]
    have hfreq' : Tendsto (fun n : ℕ => (blockCount z [v] n : ℝ) / (n : ℝ))
        atTop (𝓝 (1 / (a : ℝ))) := by
      simpa only [List.length_cons, List.length_nil, Nat.zero_add, pow_one, one_div] using hfreq
    have hdiff : Tendsto (fun t : ℕ => (E t : ℝ) / (R t : ℝ) - 1 / (a : ℝ))
        atTop (𝓝 0) := by
      have hh := (hfreq'.comp (rank_tendsto P hu)).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 / (a : ℝ)) atTop
          (𝓝 (1 / (a : ℝ))))
      rw [sub_self] at hh
      apply hh.congr
      intro t
      change (blockCount z [v] (R t) : ℝ) / (R t : ℝ) - 1 / (a : ℝ) =
        (E t : ℝ) / (R t : ℝ) - 1 / (a : ℝ)
      rw [rank_letter_count w P v t]
    have hnorm : Tendsto (fun t : ℕ => ‖(E t : ℝ) / (R t : ℝ) - 1 / (a : ℝ)‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero] using hdiff.norm
    change Tendsto (fun t : ℕ => (E t : ℝ) / (t : ℝ) -
      ((R t : ℝ) / (t : ℝ)) / (a : ℝ)) atTop (𝓝 0)
    apply squeeze_zero_norm' (Eventually.of_forall fun t => ?_) hnorm
    have he : (E t : ℝ) / (t : ℝ) - ((R t : ℝ) / (t : ℝ)) / (a : ℝ) =
        ((E t : ℝ) / (R t : ℝ) - 1 / (a : ℝ)) * ((R t : ℝ) / (t : ℝ)) := by
      by_cases hr : R t = 0
      · have hez : E t = 0 := by
          have hh := hER t
          rw [hr] at hh
          exact Nat.eq_zero_of_le_zero hh
        rw [hr, hez]
        simp
      · have ht : t ≠ 0 := by
          intro ht
          have hh : R t ≤ t := Algthermo.retained_le P t
          have hzero : R t ≤ 0 := hh.trans (le_of_eq ht)
          exact hr (Nat.eq_zero_of_le_zero hzero)
        have hrR : (R t : ℝ) ≠ 0 := by exact_mod_cast hr
        have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
        have haR : (a : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
        field_simp [hrR, htR, haR]
    rw [he, norm_mul]
    have hunit : 0 ≤ (R t : ℝ) / (t : ℝ) ∧ (R t : ℝ) / (t : ℝ) ≤ 1 :=
      Algthermo.frequency_mem_unitInterval P t
    rw [show ‖(R t : ℝ) / (t : ℝ)‖ = (R t : ℝ) / (t : ℝ) from
      (Real.norm_eq_abs _).trans (abs_of_nonneg hunit.1)]
    exact mul_le_of_le_one_right (norm_nonneg _) hunit.2
  · obtain ⟨B, hB⟩ := not_forall.mp hu
    have hR (t : ℕ) : R t ≤ B :=
      (lt_of_not_ge (fun h => hB ⟨t,h⟩)).le
    have hE (t : ℕ) : E t ≤ B := (hER t).trans (hR t)
    have h := (bounded_rank_frequency _ B hE).sub
      ((bounded_rank_frequency P B hR).div_const (a : ℝ))
    simpa only [zero_div, sub_zero] using h

private def visits {a b : ℕ} {Q : Type} (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (t : ℕ) : Prop :=
  (M.run x y t).state = p

private theorem state_degree {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (p : Q) : M.degree p = a := by
  cases ht : M.table p <;> simp [CompleteDriver.degree,ht]

private theorem edge_visit_letter {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (x y : ℕ → Fin a)
    (p : Q) (c : Fin a ⊕ Fin a) (hc : M.allowed p c) :
    (fun i => (M.run x y i).state = p ∧ M.readLabel x y (M.run x y i) = c) =
      (fun i => visits M x y p i ∧ M.emission x y i = Sum.elim id id c) := by
  funext i
  apply propext
  by_cases hs : (M.run x y i).state = p
  · cases ht : M.table p <;> cases c <;>
      simp_all [visits, CompleteDriver.allowed, CompleteDriver.emission, CompleteDriver.readLabel]
  · simp [visits,hs]

private theorem state_balance {a : ℕ} {Q : Type}
    (ha : 0 < a) (M : CompleteDriver a a Q) (x y : ℕ → Fin a)
    (p : Q) (c : Fin a ⊕ Fin a) (hc : M.allowed p c)
    (hn : (∀ N : ℕ, ∃ t, N ≤ Algthermo.retained (visits M x y p) t) →
      IsNormal (Algthermo.output (M.emission x y) (visits M x y p))) :
    Tendsto (fun t => M.edgeFrequency x y p c t -
      M.stateFrequency x y p t / (M.degree p : ℝ)) atTop (𝓝 0) := by
  have H := rank_balance ha (M.emission x y) (visits M x y p) (Sum.elim id id c) hn
  apply H.congr
  intro t
  rw [state_degree M p]
  unfold CompleteDriver.edgeFrequency CompleteDriver.stateFrequency
  classical
  have he :
      Algthermo.retained (fun i => visits M x y p i ∧
        M.emission x y i = Sum.elim id id c) t =
        ((Finset.range t).filter (fun i =>
          (M.run x y i).state = p ∧ M.readLabel x y (M.run x y i) = c)).card := by
    unfold Algthermo.retained
    apply congrArg Finset.card
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter]
    rw [congrFun (edge_visit_letter M x y p c hc) i]
  have hs : Algthermo.retained (visits M x y p) t =
      ((Finset.range t).filter (fun i => (M.run x y i).state = p)).card := by
    unfold Algthermo.retained
    apply congrArg Finset.card
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter, visits]
  rw [he, hs]

private theorem left_mono {a b : ℕ} {Q : Type} (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) : Monotone (fun t => (M.run x y t).left) := by
  apply monotone_nat_of_le_succ
  intro t
  change (M.run x y t).left ≤ (M.next x y (M.run x y t)).left
  cases ht : M.table (M.run x y t).state <;> simp [CompleteDriver.next,ht]

private theorem right_mono {a b : ℕ} {Q : Type} (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) : Monotone (fun t => (M.run x y t).right) := by
  apply monotone_nat_of_le_succ
  intro t
  change (M.run x y t).right ≤ (M.next x y (M.run x y t)).right
  cases ht : M.table (M.run x y t).state <;> simp [CompleteDriver.next,ht]

private def stateSelection {a b q : ℕ} (M : CompleteDriver a b (Fin q)) (p : Fin q) :
    SerialTransducer a b a (Fin q) where
  driver := M.toSerial
  emit s c := match c with
    | .inl v => if s = p then [v] else []
    | .inr _ => []

private theorem stateSelection_oblivious {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (hp : M.leftSide p) : (stateSelection M p).IsObliviousSelector := by
  refine ⟨fun s => decide (s = p), ?_, ?_⟩
  · intro s hs
    have he : s = p := of_decide_eq_true hs
    subst s
    cases ht : M.table p <;>
      simp_all [stateSelection, CompleteDriver.leftSide, CompleteDriver.toSerial,
        SerialDriver.leftSide]
  · intro s c _hc
    cases c <;> simp [stateSelection]

private theorem stateSelection_run_of_digit {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (hp : M.leftSide p) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (digit : ℕ → Fin a)
    (hd : ∀ t, (M.run x y t).state = p → digit t = x (M.run x y t).left) (t : ℕ) :
    (stateSelection M p).run x y t =
      some ⟨M.run x y t, Algthermo.selectedWord digit (visits M x y p) t⟩ := by
  classical
  induction t with
  | zero =>
    change some (⟨⟨M.start,0,0⟩,[]⟩ : WordConfig (Fin q) a) = _
    simp [CompleteDriver.run, Algthermo.selectedWord]
  | succ t ih =>
    change ((stateSelection M p).run x y t).bind ((stateSelection M p).next x y) = _
    rw [ih, Option.bind_some]
    have hnext : M.toSerial.next x y (M.run x y t) = some (M.run x y (t+1)) := by
      cases ht : M.table (M.run x y t).state <;>
        simp [CompleteDriver.toSerial, SerialDriver.next, CompleteDriver.run,
          CompleteDriver.next,ht]
    have hemit : (stateSelection M p).emit (M.run x y t).state
        (M.toSerial.readLabel x y (M.run x y t)) =
        (if visits M x y p t then [digit t] else []) := by
      by_cases hs : (M.run x y t).state = p
      · have he := hd t hs
        cases ht : M.table p <;>
          simp_all [visits, stateSelection, CompleteDriver.leftSide, CompleteDriver.toSerial,
            SerialDriver.readLabel]
      · cases ht : M.table (M.run x y t).state <;>
          simp [visits, stateSelection, CompleteDriver.toSerial, SerialDriver.readLabel,ht,hs]
    change (M.toSerial.next x y (M.run x y t)).map
      (fun v => (⟨v, Algthermo.selectedWord digit (visits M x y p) t ++
        (stateSelection M p).emit (M.run x y t).state
          (M.toSerial.readLabel x y (M.run x y t))⟩ : WordConfig (Fin q) a)) = _
    rw [hnext, Option.map_some, hemit, Algthermo.selectedWord_succ]

/-- A productive driver which visits a left-reading state infinitely often
can keep exactly those letters and compute their rank-enumerated stream. -/
private theorem stateSelection_computes_of_digit {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (hp : M.leftSide p) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (digit : ℕ → Fin a)
    (hd : ∀ t, (M.run x y t).state = p → digit t = x (M.run x y t).left)
    (hprod : M.toSerial.Productive x y)
    (hi : ∀ N : ℕ, ∃ t, N ≤ Algthermo.retained (visits M x y p) t) :
    (stateSelection M p).Computes x y
      (Algthermo.output digit (visits M x y p)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t
    rw [stateSelection_run_of_digit M p hp x y digit hd t]
    rfl
  · intro N
    obtain ⟨s,c,hc,hl,hr⟩ := hprod.2 N
    rw [CompleteDriver.toSerial_run] at hc
    have he := Option.some.inj hc
    obtain ⟨t,ht⟩ := hi N
    let T := max s t
    refine ⟨T,⟨M.run x y T, Algthermo.selectedWord digit (visits M x y p) T⟩,
      stateSelection_run_of_digit M p hp x y digit hd T, ?_, ?_, ?_⟩
    · change N ≤ (M.run x y T).left
      rw [← he] at hl
      exact hl.trans (left_mono M x y (le_max_left s t))
    · change N ≤ (M.run x y T).right
      rw [← he] at hr
      exact hr.trans (right_mono M x y (le_max_left s t))
    · change N ≤ (Algthermo.selectedWord digit (visits M x y p) T).length
      rw [Algthermo.selectedWord_length]
      exact ht.trans (rank_mono _ (le_max_right s t))
  · intro t c hc
    rw [stateSelection_run_of_digit M p hp x y digit hd t] at hc
    have he := Option.some.inj hc
    rw [← he]
    change Algthermo.selectedWord digit (visits M x y p) t =
      prefixList (Algthermo.output digit (visits M x y p))
        (Algthermo.selectedWord digit (visits M x y p) t).length
    rw [Algthermo.selectedWord_length, Algthermo.selectedWord_eq_output]

private theorem stateSelection_computes {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (p : Fin q) (hp : M.leftSide p) (x y : ℕ → Fin a)
    (hprod : M.toSerial.Productive x y)
    (hi : ∀ N : ℕ, ∃ t, N ≤ Algthermo.retained (visits M x y p) t) :
    (stateSelection M p).Computes x y
      (Algthermo.output (M.emission x y) (visits M x y p)) := by
  apply stateSelection_computes_of_digit M p hp x y (M.emission x y) _ hprod hi
  intro t ht
  cases h : M.table p <;>
    simp_all [CompleteDriver.leftSide, CompleteDriver.emission, CompleteDriver.readLabel]

/-- Normality of the primary state sample makes its tagged edge discrepancy
vanish. The normality premise is needed only for an infinite sample. -/
theorem primary_state_balance {a b : ℕ} {Q : Type} (ha : 0 < a)
    (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (p : Q) (c : Fin a) (hp : M.leftSide p)
    (hn : (∀ N : ℕ, ∃ t, N ≤ Algthermo.retained
        (fun t => (M.run x y t).state = p) t) →
      IsNormal (Algthermo.output (fun t => x (M.run x y t).left)
        (fun t => (M.run x y t).state = p))) :
    Tendsto (fun t => M.edgeFrequency x y p (.inl c) t -
      M.stateFrequency x y p t / (M.degree p : ℝ)) atTop (𝓝 0) := by
  classical
  cases h : M.table p with
  | inr f => simp [CompleteDriver.leftSide, h] at hp
  | inl f =>
    have H := rank_balance ha (fun t => x (M.run x y t).left) (visits M x y p) c hn
    apply H.congr
    intro t
    have he : (fun i => visits M x y p i ∧ x (M.run x y i).left = c) =
        (fun i => (M.run x y i).state = p ∧ M.readLabel x y (M.run x y i) = .inl c) := by
      funext i
      apply propext
      by_cases hs : (M.run x y i).state = p
      · simp [visits, hs, CompleteDriver.readLabel, h]
      · simp [visits, hs]
    rw [he]
    have hc :
        Algthermo.retained (fun i => (M.run x y i).state = p ∧
          M.readLabel x y (M.run x y i) = .inl c) t =
        ((Finset.range t).filter (fun i => (M.run x y i).state = p ∧
          M.readLabel x y (M.run x y i) = .inl c)).card := by
      unfold Algthermo.retained
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter]
    have hs : Algthermo.retained (visits M x y p) t =
        ((Finset.range t).filter (fun i => (M.run x y i).state = p)).card := by
      unfold Algthermo.retained
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, visits]
    rw [hc, hs]
    simp only [CompleteDriver.edgeFrequency, CompleteDriver.stateFrequency,
      CompleteDriver.degree, h]

/-- Keeping one primary-reading state gives an accepted oblivious selector
when the driver is productive and the state's sample is infinite. -/
theorem primary_state_selection {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (p : Fin q) (hp : M.leftSide p) (hprod : M.toSerial.Productive x y)
    (hi : ∀ N : ℕ, ∃ t, N ≤ Algthermo.retained (fun t => (M.run x y t).state = p) t) :
    ∃ S : SerialTransducer a b a (Fin q), S.IsObliviousSelector ∧
      S.Computes x y (Algthermo.output (fun t => x (M.run x y t).left)
        (fun t => (M.run x y t).state = p)) :=
  ⟨stateSelection M p, stateSelection_oblivious M p hp,
    stateSelection_computes_of_digit M p hp x y _ (fun _ _ => rfl) hprod hi⟩

private theorem exchange_visits {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (x y : ℕ → Fin a) (p : Q) :
    visits M.exchange y x p = visits M x y p := by
  funext t
  unfold visits
  rw [CompleteDriver.exchange_run]
  rfl

/-- Productivity is invariant under switching the two input tapes. -/
theorem exchange_productive {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (h : M.toSerial.Productive x y) : M.exchange.toSerial.Productive y x := by
  refine ⟨?_,?_⟩
  · intro t
    rw [CompleteDriver.toSerial_run]
    rfl
  · intro N
    obtain ⟨t,c,hc,hl,hr⟩ := h.2 N
    rw [CompleteDriver.toSerial_run] at hc
    have he := Option.some.inj hc
    refine ⟨t,M.exchange.run y x t,CompleteDriver.toSerial_run M.exchange y x t,?_,?_⟩
    · rw [CompleteDriver.exchange_run]
      change N ≤ (M.run x y t).right
      rw [he]
      exact hr
    · rw [CompleteDriver.exchange_run]
      change N ≤ (M.run x y t).left
      rw [he]
      exact hl

/-- Theorem 1: a productive schedule with a local imbalance has a
nonnormal output of a state-only selection in one of the two orientations. -/
theorem ProductiveSelectionDefectStatement_holds : ProductiveSelectionDefectStatement := by
  classical
  intro a ha x y q M hprod hbad
  by_contra hnone
  apply hbad
  intro p c hc
  apply state_balance (by omega : 0 < a) M x y p c hc
  intro hi
  by_contra hnorm
  apply hnone
  cases ht : M.table p with
  | inl f =>
    have hp : M.leftSide p := by simp [CompleteDriver.leftSide,ht]
    exact ⟨q,stateSelection M p,stateSelection_oblivious M p hp,_,
      hnorm,Or.inl (stateSelection_computes M p hp x y hprod hi)⟩
  | inr f =>
    have hp : M.exchange.leftSide p := by
      simp [CompleteDriver.leftSide,CompleteDriver.exchange,ht,Sum.swap]
    have hv := exchange_visits M x y p
    have hi' : ∀ N : ℕ, ∃ t, N ≤ Algthermo.retained (visits M.exchange y x p) t := by
      rw [hv]
      exact hi
    have H := stateSelection_computes M.exchange p hp y x
      (exchange_productive M x y hprod) hi'
    rw [CompleteDriver.exchange_emission,hv] at H
    exact ⟨q,stateSelection M.exchange p,stateSelection_oblivious M.exchange p hp,
      _,hnorm,Or.inr H⟩

/-- Theorem 1: normal total copying emissions imply local balance.
The ordinary selector replay is applied only when its output is infinite. -/
theorem EmissionBalanceStatement_holds : EmissionBalanceStatement := by
  classical
  intro a ha x y q M hn p c hc
  apply state_balance (by omega : 0 < a) M x y p c hc
  intro hi
  let S := M.emissionSelector (fun s => decide (s = p))
  let w := M.emission x y
  have hflag : Algthermo.selectorPhysicalFlag S w = visits M x y p := by
    funext t
    apply propext
    change decide ((M.emissionSelector (fun s => decide (s = p))).run M.start
      (prefixList (M.emission x y) t) = p) = true ↔ (M.run x y t).state = p
    rw [CompleteDriver.emissionSelector_run]
    simp
  have hI : S.InfiniteOutput w := by
    intro N
    obtain ⟨t,ht⟩ := hi N
    refine ⟨t,?_⟩
    rw [← Algthermo.selectorRetained_eq_length, hflag]
    exact ht
  have hP := Algthermo.selectorProduces_output S w
  rw [hflag] at hP
  exact Agafonov.agafonov a ha q S w
    (Algthermo.output w (visits M x y p)) hn hI hP

/-! ## Transport through a finite product controller -/

private theorem selector_run_succ {a : ℕ} {Q : Type}
    (S : Selector (Fin a) Q) (y : ℕ → Fin a) (m : ℕ) :
    S.run S.start (prefixList y (m+1)) =
      S.step (S.run S.start (prefixList y m)) (y m) := by
  rw [prefix_add, Selector.run_append]
  rfl

private theorem selector_select_succ {a : ℕ} {Q : Type}
    (S : Selector (Fin a) Q) (y : ℕ → Fin a) (m : ℕ) :
    S.select S.start (prefixList y (m+1)) =
      S.select S.start (prefixList y m) ++
      (if S.keep (S.run S.start (prefixList y m)) then [y m] else []) := by
  rw [prefix_add, Selector.select_append]
  rfl

private theorem selector_letter {a : ℕ} {Q : Type}
    (S : Selector (Fin a) Q) (y z : ℕ → Fin a) (hp : S.Produces y z)
    (m : ℕ) (hk : S.keep (S.run S.start (prefixList y m)) = true) :
    y m = z (S.select S.start (prefixList y m)).length := by
  let j := (S.select S.start (prefixList y m)).length
  have he := hp (m+1)
  have hs : S.select S.start (prefixList y (m+1)) =
      S.select S.start (prefixList y m) ++ [y m] := by
    rw [selector_select_succ, ite_eq_left hk]
  have hlen : (S.select S.start (prefixList y (m+1))).length = j+1 := by
    rw [hs,List.length_append]
    rfl
  rw [hlen,hs,hp m,prefix_add] at he
  change prefixList z j ++ [y m] = prefixList z j ++ [z j] at he
  exact (List.cons.inj ((List.append_right_inj (prefixList z j)).mp he)).1

/-- The product controller follows the virtual driver on left reads.
On right reads it advances the ordinary selector on the physical tape,
advancing the virtual controller only when a letter is retained. -/
private def transportDriver {a q r d : ℕ}
    (M : CompleteDriver a a (Fin r)) (S : Selector (Fin a) (Fin q))
    (e : (Fin r × Fin q) ≃ Fin d) : CompleteDriver a a (Fin d) where
  start := e (M.start,S.start)
  table p := match M.table (e.symm p).1 with
    | .inl f => .inl (fun c => e (f c,(e.symm p).2))
    | .inr f => .inr (fun c =>
        e ((if S.keep (e.symm p).2 then f c else (e.symm p).1),
          S.step (e.symm p).2 c))

private def transportKeep {a q r d : ℕ}
    (M : CompleteDriver a a (Fin r)) (S : Selector (Fin a) (Fin q))
    (e : (Fin r × Fin q) ≃ Fin d) (p : Fin d) : Bool :=
  match M.table (e.symm p).1 with
  | .inl _ => true
  | .inr _ => S.keep (e.symm p).2

/-- Exact physical/virtual clock invariant. The virtual right cursor is
the length of the ordinary selection of the physical right prefix. -/
private theorem transport_prefix {a q r d : ℕ}
    (M : CompleteDriver a a (Fin r)) (S : Selector (Fin a) (Fin q))
    (e : (Fin r × Fin q) ≃ Fin d) (x y z : ℕ → Fin a)
    (hp : S.Produces y z) (t : ℕ) :
    let D := transportDriver M S e
    let K := D.emissionSelector (transportKeep M S e)
    ∃ j m : ℕ,
      D.run x y t = ⟨e ((M.run x z j).state,S.run S.start (prefixList y m)),
        (M.run x z j).left,m⟩ ∧
      (M.run x z j).right = (S.select S.start (prefixList y m)).length ∧
      K.select K.start (prefixList (D.emission x y) t) =
        prefixList (M.emission x z) j := by
  classical
  let D := transportDriver M S e
  let keep := transportKeep M S e
  let K := D.emissionSelector keep
  change ∃ j m : ℕ,
    D.run x y t = ⟨e ((M.run x z j).state,S.run S.start (prefixList y m)),
      (M.run x z j).left,m⟩ ∧
    (M.run x z j).right = (S.select S.start (prefixList y m)).length ∧
    K.select K.start (prefixList (D.emission x y) t) =
      prefixList (M.emission x z) j
  induction t with
  | zero => exact ⟨0,0,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨j,m,hc,hr,hk⟩ := ih
    let v := M.run x z j
    let s := S.run S.start (prefixList y m)
    have hc' : D.run x y t = ⟨e (v.state,s),v.left,m⟩ := hc
    have hr' : v.right = (S.select S.start (prefixList y m)).length := hr
    have hs := D.emissionSelector_select_succ keep x y t
    change K.select K.start (prefixList (D.emission x y) (t+1)) =
      K.select K.start (prefixList (D.emission x y) t) ++
        (if keep (D.run x y t).state then [D.emission x y t] else []) at hs
    rw [hk,hc'] at hs
    change K.select K.start (prefixList (D.emission x y) (t+1)) =
      prefixList (M.emission x z) j ++
        (if keep (e (v.state,s)) then [D.emission x y t] else []) at hs
    cases ht : M.table v.state with
    | inl f =>
      have htable : D.table (e (v.state,s)) = Sum.inl (fun c => e (f c,s)) := by
        change (transportDriver M S e).table (e (v.state,s)) = _
        simp [transportDriver,ht]
      have hkeep : keep (e (v.state,s)) = true := by
        change transportKeep M S e (e (v.state,s)) = true
        simp [transportKeep,ht]
      have hD : D.run x y (t+1) = ⟨e (f (x v.left),s),v.left+1,m⟩ := by
        change D.next x y (D.run x y t) = _
        rw [hc', CompleteDriver.next, htable]
      have hV : M.run x z (j+1) = ⟨f (x v.left),v.left+1,v.right⟩ := by
        change M.next x z v = _
        rw [CompleteDriver.next,ht]
      have hletter : D.emission x y t = x v.left := by
        unfold CompleteDriver.emission
        rw [hc',CompleteDriver.readLabel,htable]; rfl
      have hvirt : M.emission x z j = x v.left := by
        change Sum.elim id id (M.readLabel x z v) = _
        rw [CompleteDriver.readLabel,ht]; rfl
      refine ⟨j+1,m,?_,?_,?_⟩
      · rw [hV]
        exact hD
      · rw [hV]
        exact hr'
      · rw [hs, ite_eq_left hkeep, hletter, prefix_add]
        change prefixList (M.emission x z) j ++ [x v.left] =
          prefixList (M.emission x z) j ++ [M.emission x z j]
        rw [hvirt]
    | inr f =>
      have htable : D.table (e (v.state,s)) = Sum.inr (fun c =>
          e ((if S.keep s then f c else v.state),S.step s c)) := by
        change (transportDriver M S e).table (e (v.state,s)) = _
        simp [transportDriver,ht]
      have hkeep : keep (e (v.state,s)) = S.keep s := by
        change transportKeep M S e (e (v.state,s)) = S.keep s
        simp [transportKeep,ht]
      have hD : D.run x y (t+1) =
          ⟨e ((if S.keep s then f (y m) else v.state),S.step s (y m)),v.left,m+1⟩ := by
        change D.next x y (D.run x y t) = _
        rw [hc', CompleteDriver.next, htable]
      have hletter : D.emission x y t = y m := by
        unfold CompleteDriver.emission
        rw [hc',CompleteDriver.readLabel,htable]; rfl
      have hSrun : S.run S.start (prefixList y (m+1)) = S.step s (y m) :=
        selector_run_succ S y m
      have hSsel : S.select S.start (prefixList y (m+1)) =
          S.select S.start (prefixList y m) ++ (if S.keep s then [y m] else []) :=
        selector_select_succ S y m
      by_cases hkS : S.keep s = true
      · have he : y m = z v.right := by
          rw [hr']
          exact selector_letter S y z hp m hkS
        have hV : M.run x z (j+1) = ⟨f (y m),v.left,v.right+1⟩ := by
          change M.next x z v = _
          rw [CompleteDriver.next,ht,← he]
        have hvirt : M.emission x z j = y m := by
          change Sum.elim id id (M.readLabel x z v) = _
          rw [CompleteDriver.readLabel,ht,← he]; rfl
        refine ⟨j+1,m+1,?_,?_,?_⟩
        · rw [hV,hSrun]
          rw [ite_eq_left hkS] at hD
          exact hD
        · rw [hV,hSsel,ite_eq_left hkS,List.length_append]
          change v.right+1 = (S.select S.start (prefixList y m)).length+1
          rw [hr']
        · rw [hs,hkeep,ite_eq_left hkS,hletter,prefix_add]
          change prefixList (M.emission x z) j ++ [y m] =
            prefixList (M.emission x z) j ++ [M.emission x z j]
          rw [hvirt]
      · refine ⟨j,m+1,?_,?_,?_⟩
        · rw [hSrun]
          rw [ite_eq_right hkS] at hD
          exact hD
        · rw [hSsel,ite_eq_right hkS,List.append_nil]
          exact hr'
        · rw [hs,hkeep,ite_eq_right hkS,List.append_nil]

/-- Proposition 14: any copying emission driven by the selected virtual
oracle is an infinite ordinary selection of a physical copying emission.
The clock invariant gives exact prefixes, and unboundedness follows from
the total physical consumption and the original selector's unboundedness. -/
theorem SelectionTransportStatement_holds : SelectionTransportStatement := by
  classical
  intro a _ha x y z q S hi hp r M
  let d := Fintype.card (Fin r × Fin q)
  let e : (Fin r × Fin q) ≃ Fin d := Fintype.equivFin _
  let D := transportDriver M S e
  let K := D.emissionSelector (transportKeep M S e)
  refine ⟨d,d,D,K,?_,?_⟩
  · intro N
    obtain ⟨m,hm⟩ := hi N
    let t := m+N
    obtain ⟨j,k,hc,hr,hk⟩ := transport_prefix M S e x y z hp t
    have hphys := D.run_consumption x y t
    change D.run x y t = ⟨e ((M.run x z j).state,S.run S.start (prefixList y k)),
      (M.run x z j).left,k⟩ at hc
    rw [hc] at hphys
    change (M.run x z j).left+k = m+N at hphys
    have hvirt := M.run_consumption x z j
    have hj : N ≤ j := by
      by_contra h
      have hmk : m ≤ k := by omega
      have hlen := S.select_prefix_length_mono S.start y hmk
      have hright : N ≤ (M.run x z j).right := hm.trans (hlen.trans hr.symm.le)
      omega
    refine ⟨t,?_⟩
    rw [show K.select K.start (prefixList (D.emission x y) t) =
      prefixList (M.emission x z) j from hk,prefix_length]
    exact hj
  · intro t
    obtain ⟨j,_,_,_,hk⟩ := transport_prefix M S e x y z hp t
    rw [show K.select K.start (prefixList (D.emission x y) t) =
      prefixList (M.emission x z) j from hk,prefix_length]

end
end Agafonov.Becher.A3
