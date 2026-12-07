/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3CodingDefect
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3CodingCount
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremOne
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3SerialRatio
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3LineFair
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A2PrefixCodes
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54AcceptedRecords
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Coding estimates for finite serial schedules

Álvarez, Becher and Carton, Finite-state independence and normal
sequences, JCSS 103 (2019), Theorem 1.

A complete copying schedule provides the finite edge alphabet for
both the primary-consumption score and the output-length score.
On an accepting run the completion never uses a replacement edge.
The local balance law gives an exact stationary ratio formula.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-- Control state and tagged input letter at the specified read. -/
def codingObservation {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) : Fin q × (Fin a ⊕ Fin b) :=
  ((M.run x y t).state, M.readLabel x y (M.run x y t))

private theorem coding_frequency_eq {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (p : Fin q) (c : Fin a ⊕ Fin b) (t : ℕ) :
    Algthermo.frequency (fun i => codingObservation M x y i = (p,c)) t =
      M.edgeFrequency x y p c t := by
  classical
  unfold Algthermo.frequency CompleteDriver.edgeFrequency
  apply congrArg (fun n : ℕ => (n : ℝ)/(t : ℝ))
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, codingObservation, Prod.mk.injEq]

private theorem coding_edge_unseen {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (p : Fin q) (c : Fin a ⊕ Fin b)
    (hn : ¬ ∃ t, codingObservation M x y t = (p,c)) (t : ℕ) :
    M.edgeFrequency x y p c t = 0 := by
  rw [← coding_frequency_eq]
  classical
  unfold Algthermo.frequency
  calc
    _ = ((0 : ℕ) : ℝ)/(t : ℝ) := by
      apply congrArg (fun n : ℕ => (n : ℝ)/(t : ℝ))
      apply Finset.card_eq_zero.mpr
      ext i
      have hi : codingObservation M x y i ≠ (p,c) := fun h => hn ⟨i,h⟩
      simp [hi]
    _ = _ := by simp

private theorem coding_observation_allowed {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    M.allowed (codingObservation M x y t).1 (codingObservation M x y t).2 := by
  change M.allowed (M.run x y t).state (M.readLabel x y (M.run x y t))
  cases h : M.table (M.run x y t).state <;>
    simp [CompleteDriver.allowed, CompleteDriver.readLabel, h]

/-- State mass divided uniformly among its legal outgoing letters. -/
def codingLaw {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (π : Fin q → ℝ) (e : Fin q × (Fin a ⊕ Fin b)) : ℝ := by
  classical
  exact if M.allowed e.1 e.2 then π e.1 / (M.degree e.1 : ℝ) else 0

private theorem coding_law_nonneg {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (π : Fin q → ℝ)
    (hπ : ∀ p, 0 ≤ π p) (e : Fin q × (Fin a ⊕ Fin b)) :
    0 ≤ codingLaw M π e := by
  classical
  unfold codingLaw
  split
  · exact div_nonneg (hπ e.1) (Nat.cast_nonneg _)
  · exact le_rfl

private theorem coding_law_pos {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (ha : 0 < a) (hb : 0 < b) (π : Fin q → ℝ)
    (p : Fin q) (c : Fin a ⊕ Fin b) (hp : 0 < π p)
    (hc : M.allowed p c) : 0 < codingLaw M π (p,c) := by
  classical
  unfold codingLaw
  rw [ite_eq_left hc]
  exact div_pos hp (Nat.cast_pos.mpr (M.degree_pos ha hb p))

private theorem coding_edge_limit {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hB : M.LocalBalanced x y) (π : Fin q → ℝ)
    (hπ : Tendsto (fun t p => M.stateFrequency x y p t) atTop (𝓝 π))
    (e : Fin q × (Fin a ⊕ Fin b)) :
    Tendsto (fun t => Algthermo.frequency
      (fun i => codingObservation M x y i = e) t)
      atTop (𝓝 (codingLaw M π e)) := by
  classical
  obtain ⟨p,c⟩ := e
  by_cases hc : M.allowed p c
  · have h := (hB p c hc).add ((hπ.apply_nhds p).div_const (M.degree p : ℝ))
    have hl : Tendsto (fun t => M.edgeFrequency x y p c t)
        atTop (𝓝 (π p / (M.degree p : ℝ))) := by
      simpa only [sub_add_cancel, zero_add] using h
    unfold codingLaw
    rw [ite_eq_left hc]
    exact hl.congr (fun t => (coding_frequency_eq M x y p c t).symm)
  · have hnone : ¬ ∃ t, codingObservation M x y t = (p,c) := by
      rintro ⟨t,ht⟩
      have h := coding_observation_allowed M x y t
      rw [ht] at h
      exact hc h
    unfold codingLaw
    rw [ite_eq_right hc]
    apply tendsto_const_nhds.congr
    intro t
    rw [coding_frequency_eq, coding_edge_unseen M x y p c hnone]

/-- Theorem 1: the mean of every finite edge score converges on a
locally balanced schedule to its scalar product with the class law. -/
theorem coding_score_limit {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hB : M.LocalBalanced x y) (π : Fin q → ℝ)
    (hπ : Tendsto (fun t p => M.stateFrequency x y p t) atTop (𝓝 π))
    (score : Fin q × (Fin a ⊕ Fin b) → ℝ) :
    Tendsto (fun t => (∑ i ∈ Finset.range t, score (codingObservation M x y i)) /
      (t : ℝ)) atTop (𝓝 (∑ e, codingLaw M π e * score e)) := by
  exact Algthermo.affineEmpiricalScore_tendsto (codingObservation M x y)
    score (codingLaw M π) id (fun e => coding_edge_limit M x y hB π hπ e)

/-- Theorem 1: the stationary edge law is supported on the reached
class. There is no assumption that the whole graph is irreducible. -/
theorem coding_class_limit {a b q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hB : M.LocalBalanced x y) :
    ∃ K : Set (Fin q), ∃ π : Fin q → ℝ, ∃ T : ℕ,
      M.ClosedClass K ∧ M.ComponentLaw K π ∧
      (∀ t ≥ T, (M.run x y t).state ∈ K) ∧
      Tendsto (fun t p => M.stateFrequency x y p t) atTop (𝓝 π) := by
  have hpa : 0 < a := by omega
  have hpb : 0 < b := by omega
  obtain ⟨K,hK,T,hT⟩ := M.localBalanced_enters_class hpa hpb x y hB
  obtain ⟨π,hπ⟩ := M.exists_componentLaw hpa hpb K hK
  exact ⟨K,π,T,hK,hπ,hT,M.localBalanced_class_tendsto hpa hpb x y hB K hK T hT π hπ⟩

/-- Indicator that a tagged letter was read from the primary tape. -/
def codingPrimary {a b : ℕ} (c : Fin a ⊕ Fin b) : ℕ :=
  match c with
  | .inl _ => 1
  | .inr _ => 0

/-- Real-valued score counting a primary-tape read. -/
def codingPrimaryScore {a b q : ℕ}
    (e : Fin q × (Fin a ⊕ Fin b)) : ℝ := codingPrimary e.2

/-- A left read consumes one primary letter. -/
@[simp] theorem codingPrimaryScore_inl {a b q : ℕ} (p : Fin q) (c : Fin a) :
    codingPrimaryScore (b := b) (p, .inl c) = 1 := by
  simp [codingPrimaryScore, codingPrimary]

/-- A right read consumes no primary letters. -/
@[simp] theorem codingPrimaryScore_inr {a b q : ℕ} (p : Fin q) (c : Fin b) :
    codingPrimaryScore (a := a) (p, .inr c) = 0 := by
  simp [codingPrimaryScore, codingPrimary]

/-- Length of the word emitted on a given state and tagged letter. -/
def codingOutputScore {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q))
    (e : Fin q × (Fin a ⊕ Fin b)) : ℝ := (C.emit e.1 e.2).length

/-- Accumulated output word after the given number of transducer reads. -/
def codingOutput {a b d q : ℕ} (C : SerialTransducer a b d (Fin q))
    (x : ℕ → Fin a) (y : ℕ → Fin b) : ℕ → List (Fin d)
  | 0 => []
  | t+1 =>
      let e := codingObservation C.driver.completeTable x y t
      codingOutput C x y t ++ C.emit e.1 e.2

/-- Theorem 1: completion of a partial driver preserves the exact
word-output record on every defined infinite serial run. -/
theorem coding_run_eq {a b d q : ℕ} (C : SerialTransducer a b d (Fin q))
    (x : ℕ → Fin a) (y : ℕ → Fin b) (h : ∀ t, (C.run x y t).isSome) (t : ℕ) :
    C.run x y t = some
      ⟨C.driver.completeTable.run x y t, codingOutput C x y t⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
      let M := C.driver.completeTable
      let c := M.run x y t
      let v := codingOutput C x y t
      have hdefined := h (t+1)
      rw [SerialTransducer.run,ih,Option.bind_some] at hdefined
      change (C.next x y ⟨c,v⟩).isSome at hdefined
      rw [SerialTransducer.run,ih,Option.bind_some]
      change C.next x y ⟨c,v⟩ =
        some ⟨M.next x y c,v ++ C.emit c.state (M.readLabel x y c)⟩
      cases he : C.driver.next x y c with
      | none =>
          change ((C.driver.next x y c).map
            (fun z => (⟨z,v ++ C.emit c.state (C.driver.readLabel x y c)⟩ :
              WordConfig (Fin q) d))).isSome at hdefined
          simp [he] at hdefined
      | some z =>
          have hm := C.driver.completeTable_next x y c z he
          have hl := C.driver.completeTable_label x y c
          change (C.driver.next x y c).map
            (fun r => (⟨r,v ++ C.emit c.state (C.driver.readLabel x y c)⟩ :
              WordConfig (Fin q) d)) =
            some ⟨C.driver.completeTable.next x y c,
              v ++ C.emit c.state (C.driver.completeTable.readLabel x y c)⟩
          rw [he,Option.map_some,hl,hm]

private theorem coding_primary_count {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    (M.run x y t).left =
      ∑ i ∈ Finset.range t, codingPrimary (codingObservation M x y i).2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Finset.sum_range_succ,← ih]
      change (M.next x y (M.run x y t)).left =
        (M.run x y t).left + codingPrimary (M.readLabel x y (M.run x y t))
      cases h : M.table (M.run x y t).state <;>
        simp only [CompleteDriver.next,CompleteDriver.readLabel,h,codingPrimary,Nat.add_zero]

private theorem coding_output_count {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    (codingOutput C x y t).length =
      ∑ i ∈ Finset.range t, (C.emit
        (codingObservation C.driver.completeTable x y i).1
        (codingObservation C.driver.completeTable x y i).2).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [codingOutput,List.length_append,Finset.sum_range_succ,ih]

/-- Expected number of primary reads per transition under the specified state law. -/
def codingReadMean {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (π : Fin q → ℝ) : ℝ :=
  ∑ e, codingLaw M π e * codingPrimaryScore e

/-- Expected output length per transition under the specified state law. -/
def codingWriteMean {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (π : Fin q → ℝ) : ℝ :=
  ∑ e, codingLaw C.driver.completeTable π e * codingOutputScore C e

private theorem coding_read_limit {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hB : M.LocalBalanced x y) (π : Fin q → ℝ)
    (hπ : Tendsto (fun t p => M.stateFrequency x y p t) atTop (𝓝 π)) :
    Tendsto (fun t => ((M.run x y t).left : ℝ)/(t : ℝ))
      atTop (𝓝 (codingReadMean M π)) := by
  apply (coding_score_limit M x y hB π hπ codingPrimaryScore).congr
  intro t
  simp only [codingPrimaryScore,coding_primary_count,Nat.cast_sum]

private theorem coding_write_limit {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hB : C.driver.completeTable.LocalBalanced x y) (π : Fin q → ℝ)
    (hπ : Tendsto (fun t p => C.driver.completeTable.stateFrequency x y p t)
      atTop (𝓝 π)) :
    Tendsto (fun t => ((codingOutput C x y t).length : ℝ)/(t : ℝ))
      atTop (𝓝 (codingWriteMean C π)) := by
  apply (coding_score_limit C.driver.completeTable x y hB π hπ
    (codingOutputScore C)).congr
  intro t
  simp only [codingOutputScore,coding_output_count,Nat.cast_sum]

private theorem coding_left_mono {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b) :
    Monotone (fun t => (M.run x y t).left) := by
  apply monotone_nat_of_le_succ
  intro t
  change (M.run x y t).left ≤ (M.next x y (M.run x y t)).left
  cases h : M.table (M.run x y t).state <;>
    simp [CompleteDriver.next,h]

private theorem coding_class_has_primary {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hacc : C.Accepts x y) (K : Set (Fin q)) (T : ℕ)
    (hT : ∀ t ≥ T, (C.driver.completeTable.run x y t).state ∈ K) :
    ∃ p ∈ K, C.driver.completeTable.leftSide p := by
  classical
  let M := C.driver.completeTable
  by_contra hnone
  have hs (t : ℕ) (ht : T ≤ t) : (M.run x y (t+1)).left = (M.run x y t).left := by
    change (M.next x y (M.run x y t)).left = (M.run x y t).left
    cases he : M.table (M.run x y t).state with
    | inl f =>
        have hleft : M.leftSide (M.run x y t).state := by
          simp [CompleteDriver.leftSide,he]
        exact (hnone ⟨_,hT t ht,hleft⟩).elim
    | inr f => simp only [CompleteDriver.next,he]
  have hconst (k : ℕ) : (M.run x y (T+k)).left = (M.run x y T).left := by
    induction k with
    | zero => rfl
    | succ k ih =>
        change (M.run x y (T+k+1)).left = _
        rw [hs (T+k) (Nat.le_add_right _ _),ih]
  obtain ⟨t,c,hc,hl,_,_⟩ := hacc.2 ((M.run x y T).left+1)
  have he := Option.some.inj ((coding_run_eq C x y hacc.1 t).symm.trans hc)
  have hlarge : (M.run x y T).left+1 ≤ (M.run x y t).left := by
    rw [← he] at hl
    exact hl
  by_cases ht : t ≤ T
  · have hle : (M.run x y t).left ≤ (M.run x y T).left :=
      coding_left_mono M x y ht
    omega
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge ht)
    rw [hk,hconst] at hlarge
    omega

private theorem coding_read_pos {a b q : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (M : CompleteDriver a b (Fin q))
    (K : Set (Fin q)) (π : Fin q → ℝ) (hπ : M.ComponentLaw K π)
    (hleft : ∃ p ∈ K, M.leftSide p) : 0 < codingReadMean M π := by
  classical
  obtain ⟨p,hp,hl⟩ := hleft
  let c : Fin a := ⟨0,by omega⟩
  have hc : M.allowed p (.inl c) := by
    cases he : M.table p with
    | inl f => simp [CompleteDriver.allowed,he]
    | inr f => simp [CompleteDriver.leftSide,he] at hl
  have hpos := coding_law_pos M (by omega : 0 < a) (by omega : 0 < b) π p (.inl c)
    (hπ.2.1 p hp) hc
  have hterm (e : Fin q × (Fin a ⊕ Fin b)) :
      0 ≤ codingLaw M π e * codingPrimaryScore e :=
    mul_nonneg (coding_law_nonneg M π hπ.1.1.1 e) (Nat.cast_nonneg _)
  have hsingle : codingLaw M π (p,.inl c) * codingPrimaryScore (p,.inl c) ≤
      codingReadMean M π :=
    Finset.single_le_sum (fun e _ => hterm e)
      (Finset.mem_univ (p,(Sum.inl c : Fin a ⊕ Fin b)))
  have he := codingPrimaryScore_inl (b := b) p c
  rw [he,mul_one] at hsingle
  exact hpos.trans_le hsingle

/-- Conversion from output symbols to units of primary-alphabet information. -/
def codingUnits (a d : ℕ) : ℝ :=
  Real.log (d : ℝ)/Real.log (a : ℝ)

private theorem coding_units_pos {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    0 < codingUnits a d := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact div_pos (Real.log_pos hd') (Real.log_pos ha')

/-- Theorem 1: the normalized rate on an accepting locally
balanced run is an ordinary limit of stationary means. In
particular the primary denominator is positive in the reached
class; no lower bound on oracle density is assumed. -/
theorem coding_stationary_ratio {a b d q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hacc : C.Accepts x y) (hB : C.driver.completeTable.LocalBalanced x y)
    (K : Set (Fin q)) (π : Fin q → ℝ) (T : ℕ)
    (hπ : C.driver.completeTable.ComponentLaw K π)
    (hT : ∀ t ≥ T, (C.driver.completeTable.run x y t).state ∈ K)
    (hlim : Tendsto (fun t p => C.driver.completeTable.stateFrequency x y p t)
      atTop (𝓝 π)) :
    0 < codingReadMean C.driver.completeTable π ∧
    C.normalizedRatio ha hd x y =
      ENNReal.ofReal (codingUnits a d *
        (codingWriteMean C π / codingReadMean C.driver.completeTable π)) := by
  classical
  let M := C.driver.completeTable
  let A := codingReadMean M π
  let B := codingWriteMean C π
  let u := codingUnits a d
  have hA : 0 < A := coding_read_pos ha hb M K π hπ
    (coding_class_has_primary C x y hacc K T hT)
  have hread : Tendsto (fun t => ((M.run x y t).left : ℝ)/(t : ℝ))
      atTop (𝓝 A) := coding_read_limit M x y hB π hlim
  have hwrite : Tendsto (fun t => ((codingOutput C x y t).length : ℝ)/(t : ℝ))
      atTop (𝓝 B) := coding_write_limit C x y hB π hlim
  have hu : 0 < u := coding_units_pos ha hd
  have hr := (hwrite.div hread hA.ne')
  have ht : Tendsto (fun t => ENNReal.ofReal (u *
      ((((codingOutput C x y t).length : ℝ)/(t : ℝ)) /
        (((M.run x y t).left : ℝ)/(t : ℝ)))))
      atTop (𝓝 (ENNReal.ofReal (u*(B/A)))) :=
    ENNReal.tendsto_ofReal (tendsto_const_nhds.mul hr)
  refine ⟨hA,?_⟩
  unfold SerialTransducer.normalizedRatio
  rw [ite_eq_left hacc]
  calc
    _ = liminf (fun t => ENNReal.ofReal (u *
        ((((codingOutput C x y t).length : ℝ)/(t : ℝ)) /
          (((M.run x y t).left : ℝ)/(t : ℝ))))) atTop := by
      apply Filter.liminf_congr
      filter_upwards [eventually_ge_atTop (1 : ℕ), hread.eventually (Ioi_mem_nhds hA)]
        with t htpos hleft
      have htR : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
      change 0 < ((M.run x y t).left : ℝ)/(t : ℝ) at hleft
      have hl : 0 < (M.run x y t).left := by
        by_contra hn
        have hz : (M.run x y t).left = 0 := by omega
        rw [hz,Nat.cast_zero,zero_div] at hleft
        exact (lt_irrefl _ hleft)
      have hlR : 0 < ((M.run x y t).left : ℝ) := Nat.cast_pos.mpr hl
      rw [coding_run_eq C x y hacc.1 t]
      change (if (M.run x y t).left = 0 then 0 else
          ENNReal.ofReal u *
            (((codingOutput C x y t).length : ℝ≥0∞) /
              ((M.run x y t).left : ℝ≥0∞))) = _
      rw [ite_eq_right hl.ne']
      have hquot :
          (((codingOutput C x y t).length : ℝ)/(t : ℝ)) /
            (((M.run x y t).left : ℝ)/(t : ℝ)) =
          ((codingOutput C x y t).length : ℝ)/((M.run x y t).left : ℝ) := by
        field_simp [htR.ne',hlR.ne']
      rw [hquot,ENNReal.ofReal_mul hu.le,ENNReal.ofReal_div_of_pos hlR,
        ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
    _ = _ := ht.liminf_eq

/-- A transition of the original partial table is defined at this
tagged letter. This is independent of the arbitrary completion. -/
def codingEnabled {a b q : ℕ} (S : SerialDriver a b (Fin q))
    (p : Fin q) (c : Fin a ⊕ Fin b) : Prop :=
  match S.table p,c with
  | .inl f,.inl z => (f z).isSome
  | .inr f,.inr z => (f z).isSome
  | _,_ => False

private theorem coding_actual_enabled {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hacc : C.Accepts x y) (t : ℕ) :
    codingEnabled C.driver (codingObservation C.driver.completeTable x y t).1
      (codingObservation C.driver.completeTable x y t).2 := by
  let c := C.driver.completeTable.run x y t
  have H := hacc.1 (t+1)
  rw [SerialTransducer.run,coding_run_eq C x y hacc.1 t,Option.bind_some] at H
  change ((C.driver.next x y c).map (fun r =>
      (⟨r,codingOutput C x y t ++ C.emit c.state (C.driver.readLabel x y c)⟩ :
        WordConfig (Fin q) d))).isSome at H
  change codingEnabled C.driver c.state (C.driver.completeTable.readLabel x y c)
  rw [C.driver.completeTable_label]
  cases ht : C.driver.table c.state with
  | inl f =>
      cases hf : f (x c.left) with
      | none =>
          simp [SerialDriver.next,ht,hf] at H
      | some p =>
          simp [codingEnabled,SerialDriver.readLabel,ht,hf]
  | inr f =>
      cases hf : f (y c.right) with
      | none =>
          simp [SerialDriver.next,ht,hf] at H
      | some p =>
          simp [codingEnabled,SerialDriver.readLabel,ht,hf]

/-- Every legal letter at every state of the reached class is an
original defined transition, not a replacement edge. Positivity
of the class edge law forces an actual occurrence on the
accepting run. This works for completion on the same state set. -/
theorem coding_class_enabled {a b d q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hacc : C.Accepts x y) (hB : C.driver.completeTable.LocalBalanced x y)
    (K : Set (Fin q)) (π : Fin q → ℝ)
    (hπ : C.driver.completeTable.ComponentLaw K π)
    (hlim : Tendsto (fun t p => C.driver.completeTable.stateFrequency x y p t)
      atTop (𝓝 π)) :
    ∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c → codingEnabled C.driver p c := by
  classical
  let M := C.driver.completeTable
  intro p hp c hc
  have hl := coding_edge_limit M x y hB π hlim (p,c)
  have hpos := coding_law_pos M (by omega : 0 < a) (by omega : 0 < b) π p c (hπ.2.1 p hp) hc
  have hex : ∃ t, codingObservation M x y t = (p,c) := by
    by_contra hn
    have hzero : Tendsto (fun t => Algthermo.frequency
        (fun i => codingObservation M x y i = (p,c)) t) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr
      intro t
      rw [coding_frequency_eq,coding_edge_unseen M x y p c hn]
    exact (ne_of_gt hpos) (tendsto_nhds_unique hl hzero)
  obtain ⟨t,ht⟩ := hex
  have h := coding_actual_enabled C x y hacc t
  change codingEnabled C.driver (codingObservation M x y t).1
    (codingObservation M x y t).2 at h
  rw [ht] at h
  exact h

/-- Finite stationary coding obligation for Theorem 1.
The run hypotheses are used only to supply finite access to
the class and an accepting suffix; no frequency hypothesis
appears in this contract. -/
def StationarySliceCostStatement : Prop :=
  ∀ (a d q : ℕ), 2 ≤ a → 2 ≤ d →
    ∀ C : SerialTransducer a a d (Fin q), C.SliceCompressor →
    ∀ x y : ℕ → Fin a, C.Accepts x y →
    ∀ (K : Set (Fin q)) (π : Fin q → ℝ),
      C.driver.completeTable.ClosedClass K →
      C.driver.completeTable.ComponentLaw K π →
      (∃ T, ∀ t ≥ T, (C.driver.completeTable.run x y t).state ∈ K) →
      (∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c → codingEnabled C.driver p c) →
      codingReadMean C.driver.completeTable π ≤ codingUnits a d * codingWriteMean C π

/-- Theorem 1, converse: a finite stationary slice-cost estimate
suffices for the exact frozen balanced coding statement. -/
theorem balancedCoding_of_stationary (hcost : StationarySliceCostStatement) :
    BalancedCodingStatement := by
  intro a ha x y hB d hd q C hC hacc
  let M := C.driver.completeTable
  have hb : M.LocalBalanced x y := hB q M
  obtain ⟨K,π,T,hK,hπ,hT,hlim⟩ := coding_class_limit ha ha M x y hb
  have henabled := coding_class_enabled ha ha C x y hacc hb K π hπ hlim
  have hle := hcost a d q ha hd C hC x y hacc K π hK hπ ⟨T,hT⟩ henabled
  obtain ⟨hpos,hr⟩ := coding_stationary_ratio ha ha hd C x y hacc hb K π T hπ hT hlim
  rw [hr]
  have hreal : (1 : ℝ) ≤ codingUnits a d *
      (codingWriteMean C π / codingReadMean C.driver.completeTable π) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    rw [one_mul]
    exact hle
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal


/-! ### Uniform finite paths and stationary expectations -/

/-- Next driver state when the given letter is read on its selected tape. -/
def codingNext {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (p : Fin q) (c : Fin a) : Fin q :=
  (M.table p).elim (fun f => f c) (fun f => f c)

/-- State and tagged letter for a read from the tape selected at that state. -/
def codingEdge {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (p : Fin q) (c : Fin a) : Fin q × (Fin a ⊕ Fin a) :=
  (p,(M.table p).elim (fun _ => .inl c) (fun _ => .inr c))

/-- A finite path is specified by the copying word, regardless of
which tape each letter comes from. Every transition has a score. -/
def codingFiniteScore {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (score : Fin q × (Fin a ⊕ Fin a) → ℝ) :
    Fin q → List (Fin a) → ℝ
  | _,[] => 0
  | p,c::w => score (codingEdge M p c) +
      codingFiniteScore M score (codingNext M p c) w

/-- Uniform average over all emitted words of exactly n letters,
with a prescribed start state. This is a finite auxiliary law,
not an assumption about the actual input streams. -/
def codingUniformMean {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (score : Fin q × (Fin a ⊕ Fin a) → ℝ) (p : Fin q) (n : ℕ) : ℝ :=
  (∑ w : Fin n → Fin a, codingFiniteScore M score p (List.ofFn w)) /
    (a : ℝ)^n

private def codingRowAverage {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (score : Fin q × (Fin a ⊕ Fin a) → ℝ) (p : Fin q) : ℝ :=
  (∑ c : Fin a, score (codingEdge M p c))/(a : ℝ)

private theorem coding_uniform_succ {a q : ℕ} (ha : 0 < a)
    (M : CompleteDriver a a (Fin q))
    (score : Fin q × (Fin a ⊕ Fin a) → ℝ) (p : Fin q) (n : ℕ) :
    codingUniformMean M score p (n+1) =
      codingRowAverage M score p +
        (∑ c : Fin a, codingUniformMean M score (codingNext M p c) n)/(a : ℝ) := by
  classical
  let H (c : Fin a) := ∑ w : Fin n → Fin a,
    codingFiniteScore M score (codingNext M p c) (List.ofFn w)
  let S := ∑ c : Fin a, score (codingEdge M p c)
  have hsplit :
      (∑ w : Fin (n+1) → Fin a, codingFiniteScore M score p (List.ofFn w)) =
        ∑ c : Fin a, ∑ w : Fin n → Fin a,
          (score (codingEdge M p c) +
            codingFiniteScore M score (codingNext M p c) (List.ofFn w)) := by
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin a)
    calc
      _ = ∑ v : (Fin a × (Fin n → Fin a)),
          codingFiniteScore M score p (List.ofFn (e v)) :=
        (e.sum_comp (fun w => codingFiniteScore M score p (List.ofFn w))).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro w _
        change codingFiniteScore M score p (List.ofFn (Fin.cons c w)) = _
        rw [List.ofFn_cons]; rfl
  have hrow (c : Fin a) :
      (∑ w : Fin n → Fin a, (score (codingEdge M p c) +
          codingFiniteScore M score (codingNext M p c) (List.ofFn w))) =
        (a : ℝ)^n * score (codingEdge M p c) + H c := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,H]
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hpow : (a : ℝ)^n ≠ 0 := pow_ne_zero _ haR
  calc
    _ = ((a : ℝ)^n*S + ∑ c, H c)/((a : ℝ)^n*(a : ℝ)) := by
      unfold codingUniformMean
      rw [hsplit,pow_succ]
      simp_rw [hrow]
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
    _ = S/(a : ℝ) + ((∑ c, H c)/(a : ℝ)^n)/(a : ℝ) := by
      field_simp [haR,hpow]
    _ = _ := by
      change S/(a : ℝ) + ((∑ c, H c)/(a : ℝ)^n)/(a : ℝ) =
        S/(a : ℝ) + (∑ c, H c/(a : ℝ)^n)/(a : ℝ)
      simp only [div_eq_mul_inv,Finset.sum_mul]

/-- Averaging a destination score groups letters by their destination. -/
theorem coding_fibre_average {a q : ℕ} (f : Fin a → Fin q)
    (v : Fin q → ℝ) :
    (∑ c, v (f c))/(a : ℝ) =
      ∑ p : Fin q, (((Finset.univ.filter (fun c => f c=p)).card : ℝ)/(a : ℝ))*v p := by
  classical
  rw [← Finset.sum_fiberwise' (Finset.univ : Finset (Fin a)) f v]
  simp only [Finset.sum_const,nsmul_eq_mul]
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem coding_kernel_average {a q : ℕ}
    (M : CompleteDriver a a (Fin q)) (p : Fin q) (v : Fin q → ℝ) :
    (∑ c : Fin a, v (codingNext M p c))/(a : ℝ) =
      ∑ r, M.kernel p r * v r := by
  classical
  cases h : M.table p with
  | inl f =>
      simp only [codingNext,h,Sum.elim_inl]
      refine (coding_fibre_average f v).trans ?_
      apply Finset.sum_congr rfl
      intro r _
      apply congrArg (fun b : ℝ => b * v r)
      simp only [CompleteDriver.kernel,h]
      apply congrArg (fun k : ℕ => (k : ℝ)/(a : ℝ))
      apply congrArg Finset.card
      ext c
      simp only [Finset.mem_filter]
  | inr f =>
      simp only [codingNext,h,Sum.elim_inr]
      refine (coding_fibre_average f v).trans ?_
      apply Finset.sum_congr rfl
      intro r _
      apply congrArg (fun b : ℝ => b * v r)
      simp only [CompleteDriver.kernel,h]
      apply congrArg (fun k : ℕ => (k : ℝ)/(a : ℝ))
      apply congrArg Finset.card
      ext c
      simp only [Finset.mem_filter]

private theorem coding_weighted_row {a q : ℕ}
    (M : CompleteDriver a a (Fin q)) (π : Fin q → ℝ)
    (score : Fin q × (Fin a ⊕ Fin a) → ℝ) :
    (∑ e, codingLaw M π e * score e) =
      ∑ p, π p * codingRowAverage M score p := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  have h : (∑ c : Fin a ⊕ Fin a, codingLaw M π (p,c) * score (p,c)) =
      ∑ c : Fin a, (π p/(a : ℝ))*score (codingEdge M p c) := by
    rw [Fintype.sum_sum_type]
    cases ht : M.table p <;>
      simp [codingLaw,CompleteDriver.allowed,CompleteDriver.degree,codingEdge,ht]
  rw [h,← Finset.mul_sum]
  unfold codingRowAverage
  ring

/-- Applying the stationary transition kernel preserves the state average. -/
theorem coding_stationary_average {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (π : Fin q → ℝ)
    (hπ : FiniteMarkov.IsStationary M.kernel π) (v : Fin q → ℝ) :
    (∑ p, π p*(∑ r, M.kernel p r*v r)) = ∑ r, π r*v r := by
  calc
    _ = ∑ p, ∑ r, ((π p*M.kernel p r)*v r) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ r, ∑ p, ((π p*M.kernel p r)*v r) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_mul]
      have h := congrFun hπ.2 r
      change (∑ p, π p*M.kernel p r) = π r at h
      rw [h]

/-- Theorem 1: a stationary initial law makes the expected score
of n uniform physical transitions equal to n times the stationary
one-transition score. No empirical aligned-block monitor is needed
for the converse coding bound. -/
theorem coding_uniform_stationary_mean {a q : ℕ} (ha : 0 < a)
    (M : CompleteDriver a a (Fin q)) (π : Fin q → ℝ)
    (hπ : FiniteMarkov.IsStationary M.kernel π)
    (score : Fin q × (Fin a ⊕ Fin a) → ℝ) (n : ℕ) :
    (∑ p, π p*codingUniformMean M score p n) =
      (n : ℝ)*(∑ e, codingLaw M π e*score e) := by
  induction n with
  | zero => simp [codingUniformMean,codingFiniteScore]
  | succ n ih =>
      calc
        _ = ∑ p, (π p*codingRowAverage M score p +
            π p*(∑ r, M.kernel p r*codingUniformMean M score r n)) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [coding_uniform_succ ha]
          have hrow := coding_kernel_average M p
            (fun r => codingUniformMean M score r n)
          exact (congrArg (fun b : ℝ => π p * (codingRowAverage M score p + b))
            hrow).trans (mul_add _ _ _)
        _ = (∑ p, π p*codingRowAverage M score p) +
            ∑ p, π p*(∑ r, M.kernel p r*codingUniformMean M score r n) := by
          rw [Finset.sum_add_distrib]
        _ = _ := by
          rw [← coding_weighted_row,coding_stationary_average M π hπ,ih,Nat.cast_succ]
          ring

/-- Remaining finite record inequality, in the precise form
needed for stationary averaging. For each accuracy there is a
positive physical block length that works for every class state.
This is implied by the uniform finite-record log charge with
only logarithmic length and state overhead. -/
def UniformSliceRecordBoundStatement : Prop :=
  ∀ (a d q : ℕ), 2 ≤ a → 2 ≤ d →
    ∀ C : SerialTransducer a a d (Fin q), C.SliceCompressor →
    ∀ x y : ℕ → Fin a, C.Accepts x y →
    ∀ K : Set (Fin q), C.driver.completeTable.ClosedClass K →
      (∃ T, ∀ t ≥ T, (C.driver.completeTable.run x y t).state ∈ K) →
      (∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c → codingEnabled C.driver p c) →
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∀ p ∈ K,
        codingUniformMean C.driver.completeTable codingPrimaryScore p n ≤
          codingUnits a d *
            codingUniformMean C.driver.completeTable (codingOutputScore C) p n + ε*(n : ℝ)

/-- The uniform finite record inequality implies the stationary
cost inequality, by averaging over the reached class and letting
the positive accuracy be arbitrarily small. -/
theorem stationaryCost_of_uniform_records (hrecord : UniformSliceRecordBoundStatement) :
    StationarySliceCostStatement := by
  classical
  intro a d q ha hd C hC x y hacc K π hK hπ hT henabled
  let M := C.driver.completeTable
  let A := codingReadMean M π
  let B := codingWriteMean C π
  let u := codingUnits a d
  change A ≤ u*B
  by_contra hn
  have hgap : 0 < A-u*B := sub_pos.mpr (lt_of_not_ge hn)
  let ε := (A-u*B)/2
  have hε : 0 < ε := div_pos hgap (by norm_num)
  obtain ⟨n,hnpos,hbound⟩ := hrecord a d q ha hd C hC x y hacc K hK hT henabled ε hε
  let P (p : Fin q) := codingUniformMean M codingPrimaryScore p n
  let W (p : Fin q) := codingUniformMean M (codingOutputScore C) p n
  have hpoint (p : Fin q) :
      π p*P p ≤ π p*(u*W p+ε*(n : ℝ)) := by
    by_cases hp : p ∈ K
    · exact mul_le_mul_of_nonneg_left (hbound p hp) (hπ.1.1.1 p)
    · rw [hπ.2.2 p hp,zero_mul,zero_mul]
  have hsum : (∑ p : Fin q, π p*P p) ≤
      ∑ p : Fin q, π p*(u*W p+ε*(n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hpoint p)
  have hP : (∑ p, π p*P p) = (n : ℝ)*A :=
    coding_uniform_stationary_mean (by omega) M π hπ.1 codingPrimaryScore n
  have hW : (∑ p, π p*W p) = (n : ℝ)*B :=
    coding_uniform_stationary_mean (by omega) M π hπ.1 (codingOutputScore C) n
  have hR : (∑ p, π p*(u*W p+ε*(n : ℝ))) =
      u*(∑ p, π p*W p)+ε*(n : ℝ) := by
    calc
      _ = ∑ p, (u*(π p*W p)+π p*(ε*(n : ℝ))) :=
        Finset.sum_congr rfl (fun p _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hπ.1.1.2,one_mul]
  rw [hP,hR,hW] at hsum
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hstrict : 0 < A-u*B-ε := by
    change 0 < A-u*B-(A-u*B)/2
    linarith
  have hmul := mul_pos hnR hstrict
  nlinarith only [hsum,hmul]

/-- Theorem 1: finite record injection with sublinear header cost
is sufficient for the frozen balanced coding statement. -/
theorem balancedCoding_of_uniform_records (hrecord : UniformSliceRecordBoundStatement) :
    BalancedCodingStatement :=
  balancedCoding_of_stationary (stationaryCost_of_uniform_records hrecord)

end
end Agafonov.Becher.A3
