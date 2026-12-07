/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Coding
public import LeanPool.FiniteStateNormality.Agafonov.GamblingConverse

/-!
# Normality of typed serial selections

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, Theorem 1. A finite monitor tracks a positive fair
gambler on the output. State-local uniformity bounds its mean log
gain, and the output clock has positive density on an accepted run.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators

noncomputable section

private def selectorMonitor {a b q : ℕ} {R : Type} [Fintype R]
    (S : SerialTransducer a b a (Fin q)) (G : PositiveGambler (Fin a) R) :
    CompleteDriver a b (Fin (Fintype.card (Fin q × R))) where
  start := Fintype.equivFin (Fin q × R) (S.driver.start, G.start)
  table s :=
    let e := Fintype.equivFin (Fin q × R)
    let (p,r) := e.symm s
    match S.driver.completeTable.table p with
    | .inl f => .inl (fun c => e (f c, G.run r (S.emit p (.inl c))))
    | .inr f => .inr (fun c => e (f c, G.run r (S.emit p (.inr c))))

private def gamblerCursor {q : ℕ} {R : Type} [Fintype R]
    (c : Cursors (Fin q)) (r : R) : Cursors (Fin (Fintype.card (Fin q × R))) :=
  ⟨Fintype.equivFin (Fin q × R) (c.state,r), c.left, c.right⟩

private theorem selectorMonitor_run {a b q : ℕ} {R : Type} [Fintype R]
    (S : SerialTransducer a b a (Fin q)) (G : PositiveGambler (Fin a) R)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    (selectorMonitor S G).run x y t =
      gamblerCursor (S.driver.completeTable.run x y t) (G.run G.start (codingOutput S x y t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let M := S.driver.completeTable
    let c := M.run x y t
    let w := codingOutput S x y t
    change (selectorMonitor S G).next x y ((selectorMonitor S G).run x y t) =
      gamblerCursor (M.next x y c)
        (G.run G.start (w ++ S.emit c.state (M.readLabel x y c)))
    rw [ih]
    change (selectorMonitor S G).next x y (gamblerCursor c (G.run G.start w)) =
      gamblerCursor (S.driver.completeTable.next x y c)
        (G.run G.start (w ++ S.emit c.state (S.driver.completeTable.readLabel x y c)))
    cases ht : S.driver.completeTable.table c.state <;>
      simp [CompleteDriver.next, selectorMonitor, gamblerCursor, CompleteDriver.readLabel,
        ht, PositiveGambler.run, List.foldl_append]

private theorem selectorMonitor_label {a b q : ℕ} {R : Type} [Fintype R]
    (S : SerialTransducer a b a (Fin q)) (G : PositiveGambler (Fin a) R)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (c : Cursors (Fin q)) (r : R) :
    (selectorMonitor S G).readLabel x y (gamblerCursor c r) =
      S.driver.completeTable.readLabel x y c := by
  cases ht : S.driver.completeTable.table c.state <;>
    simp [selectorMonitor, gamblerCursor, CompleteDriver.readLabel, ht]

private theorem selector_allowed {a b q : ℕ} (S : SerialTransducer a b a (Fin q))
    (p : Fin q) (c : Fin a ⊕ Fin b) :
    S.driver.completeTable.allowed p c ↔ S.driver.allowed p c := by
  cases h : S.driver.table p <;> cases c <;>
    simp [SerialDriver.allowed, CompleteDriver.allowed, SerialDriver.completeTable, h]

private theorem selector_word_length {a b q : ℕ} (S : SerialTransducer a b a (Fin q))
    (hS : S.IsObliviousSelector) (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    (codingOutput S x y (t+1)).length ≤ (codingOutput S x y t).length+1 := by
  obtain ⟨keep,_,hkeep⟩ := hS
  let c := S.driver.completeTable.run x y t
  let label := S.driver.completeTable.readLabel x y c
  have ha : S.driver.allowed c.state label := by
    apply (selector_allowed S _ _).mp
    cases h : S.driver.completeTable.table c.state <;>
      simp [label, CompleteDriver.allowed, CompleteDriver.readLabel, h]
  change (codingOutput S x y t ++ S.emit c.state label).length ≤ _
  rw [List.length_append, hkeep _ _ ha]
  cases label with
  | inl v => cases keep c.state <;> simp
  | inr v => simp

private theorem count_hits {f : ℕ → ℕ} (hzero : f 0 = 0)
    (hstep : ∀ t, f (t + 1) ≤ f t + 1)
    (hunbounded : ∀ n, ∃ t, n ≤ f t) (n : ℕ) :
    ∃ t, n ≤ t ∧ f t = n := by
  have hbound (t : ℕ) : f t ≤ t := by
    induction t with
    | zero => omega
    | succ t ih => exact (hstep t).trans (Nat.succ_le_succ ih)
  obtain ⟨t,ht⟩ := hunbounded n
  have hh (s : ℕ) : n ≤ f s → ∃ t, n ≤ t ∧ f t = n := by
    induction s with
    | zero =>
      intro hs
      exact ⟨0, by omega, by omega⟩
    | succ s ih =>
      intro hs
      by_cases h : n ≤ f s
      · exact ih h
      · have he : f (s+1) = n := by have h := hstep s; omega
        exact ⟨s+1, he ▸ hbound (s+1), he⟩
  exact hh t ht

private theorem finite_log_row {a : ℕ} {R : Type}
    (G : PositiveGambler (Fin a) R) (r : R) :
    (∑ c : Fin a, Real.log (G.factor r c)) ≤ 0 := by
  calc
    _ ≤ ∑ c : Fin a, (G.factor r c - 1) := Finset.sum_le_sum
      (fun c _ => Real.log_le_sub_one_of_pos (G.factor_pos r c))
    _ = 0 := by rw [Finset.sum_sub_distrib, G.fair]; simp

private theorem monitor_mean_nonpos {a b q : ℕ} {R : Type} [Fintype R]
    (S : SerialTransducer a b a (Fin q)) (hS : S.IsObliviousSelector)
    (G : PositiveGambler (Fin a) R)
    (π : Fin (Fintype.card (Fin q × R)) → ℝ) (hn : ∀ p, 0 ≤ π p) :
    let e := Fintype.equivFin (Fin q × R)
    (∑ j, codingLaw (selectorMonitor S G) π j *
      Real.log (G.capital (e.symm j.1).2 (S.emit (e.symm j.1).1 j.2))) ≤ 0 := by
  classical
  obtain ⟨keep,_, hkeep⟩ := hS
  let e := Fintype.equivFin (Fin q × R)
  dsimp only
  rw [Fintype.sum_prod_type]
  apply Finset.sum_nonpos
  intro s _
  let p := (e.symm s).1
  let r := (e.symm s).2
  have htable : (selectorMonitor S G).table s =
      match S.driver.completeTable.table p with
      | .inl f => .inl (fun c => e (f c, G.run r (S.emit p (.inl c))))
      | .inr f => .inr (fun c => e (f c, G.run r (S.emit p (.inr c)))) := by
    simp only [selectorMonitor, p, r, e]
  rw [Fintype.sum_sum_type]
  cases ht : S.driver.completeTable.table p with
  | inl f =>
    have hw (c : Fin a) : S.emit p (.inl c) = if keep p then [c] else [] := by
      apply hkeep p (.inl c)
      exact (selector_allowed S _ _).mp (by simp [CompleteDriver.allowed, ht])
    change (∑ c : Fin a, codingLaw (selectorMonitor S G) π (s,.inl c) *
      Real.log (G.capital r (S.emit p (.inl c)))) +
      (∑ c : Fin b, codingLaw (selectorMonitor S G) π (s,.inr c) *
      Real.log (G.capital r (S.emit p (.inr c)))) ≤ 0
    simp only [codingLaw, CompleteDriver.allowed, CompleteDriver.degree, htable, ht,
      ite_true, ite_false, zero_mul, Finset.sum_const_zero, add_zero, hw, ← Finset.mul_sum]
    cases keep p with
    | false => simp [PositiveGambler.capital]
    | true =>
      simp only [ite_true, PositiveGambler.capital, mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hn s) (Nat.cast_nonneg _))
        (finite_log_row G r)
  | inr f =>
    have hw (c : Fin b) : S.emit p (.inr c) = [] := by
      exact hkeep p (.inr c) ((selector_allowed S _ _).mp
        (by simp [CompleteDriver.allowed, ht]))
    change (∑ c : Fin a, codingLaw (selectorMonitor S G) π (s,.inl c) *
      Real.log (G.capital r (S.emit p (.inl c)))) +
      (∑ c : Fin b, codingLaw (selectorMonitor S G) π (s,.inr c) *
      Real.log (G.capital r (S.emit p (.inr c)))) ≤ 0
    simp [codingLaw, CompleteDriver.allowed, CompleteDriver.degree, htable, ht,
      hw, PositiveGambler.capital]

private theorem late_output {f : ℕ → ℕ} (hmono : Monotone f)
    (hu : ∀ n, ∃ t, n ≤ f t) (T : ℕ) :
    ∃ t ≥ T, f t < f (t+1) := by
  by_contra hn
  have hs (t : ℕ) (ht : T ≤ t) : f (t+1) = f t :=
    le_antisymm (le_of_not_gt fun hh => hn ⟨t,ht,hh⟩) (hmono (Nat.le_succ t))
  have hconst (n : ℕ) : f (T+n) = f T := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hs (T+n) (Nat.le_add_right _ _)).trans ih
  obtain ⟨t,ht⟩ := hu (f T+1)
  by_cases h : t ≤ T
  · have h' := hmono h
    omega
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
    rw [hconst] at ht
    omega

/-- Universal local balance preserves normality for accepted state-oblivious
selectors even when the oracle alphabet differs from the primary alphabet. -/
theorem mixed_selections_of_balance {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (hB : UniversalLocalBalance x y) :
    AllSelectionsNormal x y := by
  classical
  intro q S hS z hz
  apply isNormal_of_no_exponential_growth ha z
  intro R inst G ε hε
  let : Fintype R := inst
  let H := selectorMonitor S G
  let e := Fintype.equivFin (Fin q × R)
  let w := codingOutput S x y
  let L (j : Fin (Fintype.card (Fin q × R)) × (Fin a ⊕ Fin b)) :=
    Real.log (G.capital (e.symm j.1).2 (S.emit (e.symm j.1).1 j.2))
  let N (j : Fin (Fintype.card (Fin q × R)) × (Fin a ⊕ Fin b)) : ℝ :=
    (S.emit (e.symm j.1).1 j.2).length
  let Qlog (t : ℕ) := Real.log (G.capital G.start (w t))
  have hLB := hB _ H
  obtain ⟨K,π,T,_,hπ,hT,hlim⟩ := coding_class_limit ha hb H x y hLB
  let μ := ∑ j, codingLaw H π j * L j
  let κ := ∑ j, codingLaw H π j * N j
  have hμ : μ ≤ 0 := monitor_mean_nonpos S hS G π hπ.1.1.1
  have hupdate (t : ℕ) :
      w (t+1) = w t ++ S.emit
        (e.symm (codingObservation H x y t).1).1 (codingObservation H x y t).2 := by
    change w (t+1) = w t ++ S.emit (e.symm (H.run x y t).state).1
      (H.readLabel x y (H.run x y t))
    rw [selectorMonitor_run, selectorMonitor_label]
    simp only [gamblerCursor, e, Equiv.symm_apply_apply]
    rfl
  have hstate (t : ℕ) :
      (e.symm (codingObservation H x y t).1).2 = G.run G.start (w t) := by
    change (e.symm (H.run x y t).state).2 = _
    rw [selectorMonitor_run]
    simp [gamblerCursor, e, w]
  have hlogsum (t : ℕ) : Qlog t = ∑ i ∈ Finset.range t, L (codingObservation H x y i) := by
    induction t with
    | zero => simp [Qlog, w, codingOutput, PositiveGambler.capital]
    | succ t ih =>
      rw [Finset.sum_range_succ, ← ih]
      change Real.log (G.capital G.start (w (t+1))) = Qlog t + _
      rw [hupdate, G.capital_append, Real.log_mul (G.capital_pos _ _).ne'
        (G.capital_pos _ _).ne']
      simp only [Qlog, L, hstate]
  have hlen (t : ℕ) : ((w t).length : ℝ) =
      ∑ i ∈ Finset.range t, N (codingObservation H x y i) := by
    induction t with
    | zero => simp [w, codingOutput]
    | succ t ih =>
      rw [hupdate, List.length_append, Nat.cast_add, Finset.sum_range_succ, ← ih]
  have hmono : Monotone (fun t => (w t).length) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [hupdate, List.length_append]
    exact Nat.le_add_right _ _
  have hunbounded (n : ℕ) : ∃ t, n ≤ (w t).length := by
    obtain ⟨t,c,hc,_,_,ho⟩ := hz.1.2 n
    have Hc := Option.some.inj ((coding_run_eq S x y hz.1.1 t).symm.trans hc)
    have hO : w t = c.out := congrArg WordConfig.out Hc
    exact ⟨t, hO.symm ▸ ho⟩
  have hκ : 0 < κ := by
    obtain ⟨t,ht,ho⟩ := late_output hmono hunbounded T
    let j := codingObservation H x y t
    have hmem : j.1 ∈ K := hT t ht
    have hlegal : H.allowed j.1 j.2 := by
      change H.allowed (H.run x y t).state (H.readLabel x y (H.run x y t))
      cases hs : H.table (H.run x y t).state <;>
        simp [CompleteDriver.allowed, CompleteDriver.readLabel, hs]
    have hpos : 0 < codingLaw H π j := by
      unfold codingLaw
      rw [ite_eq_left hlegal]
      exact div_pos (hπ.2.1 j.1 hmem)
        (Nat.cast_pos.mpr (H.degree_pos (by omega) (by omega) j.1))
    have hN : 0 < N j := by
      rw [hupdate, List.length_append] at ho
      change (w t).length < (w t).length + (S.emit (e.symm j.1).1 j.2).length at ho
      exact Nat.cast_pos.mpr (by omega)
    apply (mul_pos hpos hN).trans_le
    change codingLaw H π j * N j ≤ ∑ i, codingLaw H π i * N i
    apply Finset.single_le_sum (f := fun i => codingLaw H π i * N i) _ (Finset.mem_univ j)
    intro i _
    apply mul_nonneg _ (Nat.cast_nonneg _)
    unfold codingLaw
    split
    · exact div_nonneg (hπ.1.1.1 _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hlog : Tendsto (fun t => Qlog t / (t : ℝ)) atTop (𝓝 μ) :=
    (coding_score_limit H x y hLB π hlim L).congr (fun t => by rw [hlogsum])
  have hout : Tendsto (fun t => ((w t).length : ℝ)/(t : ℝ)) atTop (𝓝 κ) :=
    (coding_score_limit H x y hLB π hlim N).congr (fun t => by rw [hlen])
  have hr := hlog.div hout hκ.ne'
  have hg : Tendsto (fun t => Qlog t / ((w t).length : ℝ)) atTop (𝓝 (μ/κ)) := by
    apply hr.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_div_div_cancel_right₀ ht' _ _
  have hlt : μ/κ < ε := (div_nonpos_of_nonpos_of_nonneg hμ hκ.le).trans_lt hε
  obtain ⟨D,hD⟩ := eventually_atTop.mp (hg.eventually_lt_const hlt)
  refine ⟨D, fun n hn => ?_⟩
  obtain ⟨t,ht,he⟩ := count_hits (f := fun t => (w t).length) rfl
    (selector_word_length S hS x y) hunbounded n
  have Hn := hD t (hn.trans ht)
  have hpref : w t = prefixList z (w t).length :=
    hz.2 t _ (coding_run_eq S x y hz.1.1 t)
  change Real.log (G.capital G.start (w t)) / ((w t).length : ℝ) < ε at Hn
  rw [hpref, he] at Hn
  simpa only [prefix_length] using Hn


end

end Agafonov.Becher.A3
