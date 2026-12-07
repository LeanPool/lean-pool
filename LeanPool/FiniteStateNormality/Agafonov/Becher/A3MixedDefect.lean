/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Defect

/-!
# Local defects and tape orientation

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, Theorem 1. Only the scheduled alphabet enters a state's
local discrepancy. A schedule that reads just one tape after a
finite prefix is balanced when that tape is normal.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators ENNReal

private theorem shift_frequency_error (P : ℕ → Prop) (T : ℕ) :
    Tendsto (fun n => Algthermo.frequency (fun i => P (T+i)) n -
      Algthermo.frequency P n) atTop (𝓝 0) := by
  classical
  let I : ℕ → ℝ := fun i => if P i then 1 else 0
  have h (n : ℕ) :
      (∑ i ∈ Finset.range n, I (T+i)) - (∑ i ∈ Finset.range n, I i) =
        (∑ i ∈ Finset.range T, I (n+i)) - (∑ i ∈ Finset.range T, I i) := by
    have h₁ := Finset.sum_range_add I T n
    have h₂ := Finset.sum_range_add I n T
    rw [Nat.add_comm T n] at h₁
    linarith
  have hbound (s : ℕ) :
      0 ≤ (∑ i ∈ Finset.range T, I (s+i)) ∧
        (∑ i ∈ Finset.range T, I (s+i)) ≤ (T : ℝ) := by
    constructor
    · apply Finset.sum_nonneg
      intro i _
      simp only [I]
      split <;> norm_num
    · calc
        _ ≤ ∑ _i ∈ Finset.range T, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          simp only [I]
          split <;> norm_num
        _ = _ := by simp
  apply squeeze_zero_norm' (Eventually.of_forall fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ))
  rw [Algthermo.event_frequency_eq_sum, Algthermo.event_frequency_eq_sum, ← sub_div]
  change ‖((∑ i ∈ Finset.range n, I (T+i)) - (∑ i ∈ Finset.range n, I i))/(n : ℝ)‖ ≤ _
  have hn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  rw [h, Real.norm_eq_abs, abs_div, hn]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have hzero := hbound 0
  simp only [Nat.zero_add] at hzero
  exact abs_le.mpr ⟨by linarith [(hbound n).1, hzero.2],
    by linarith [(hbound n).2, hzero.1]⟩

private theorem discrepancy_of_suffix (P E : ℕ → Prop) (T : ℕ) (d : ℝ)
    (h : Tendsto (fun n => Algthermo.frequency (fun i => E (T + i)) n -
      Algthermo.frequency (fun i => P (T + i)) n / d) atTop (𝓝 0)) :
    Tendsto (fun n => Algthermo.frequency E n - Algthermo.frequency P n / d)
      atTop (𝓝 0) := by
  have herror := (shift_frequency_error E T).sub ((shift_frequency_error P T).div_const d)
  have H := h.sub herror
  simp only [zero_div, sub_zero] at H
  apply H.congr
  intro n
  rw [sub_div]
  ring

private theorem right_stops_uses_left {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) (T : ℕ)
    (hT : ∀ t ≥ T, (M.run x y t).right = (M.run x y T).right) (n : ℕ) :
    M.leftSide (M.run x y (T+n)).state := by
  cases ht : M.table (M.run x y (T+n)).state with
  | inl f => simp [CompleteDriver.leftSide, ht]
  | inr f =>
    have h := hT (T+n+1) (by omega)
    change (M.next x y (M.run x y (T+n))).right = _ at h
    simp only [CompleteDriver.next, ht] at h
    have he := hT (T+n) (Nat.le_add_right _ _)
    omega

private def leftReplay {a b : ℕ} {Q : Type} (M : CompleteDriver a b Q) (p : Q) :
    CompleteDriver a a Q where
  start := p
  table s := .inl (match M.table s with
    | .inl f => f
    | .inr _ => fun _ => s)

private theorem leftReplay_cursor {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (p : Q) (z : ℕ → Fin a) (n : ℕ) :
    ((leftReplay M p).run z z n).left = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((leftReplay M p).next z z ((leftReplay M p).run z z n)).left = n+1
    change ((leftReplay M p).run z z n).left+1 = n+1
    rw [ih]

private theorem leftReplay_state {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) (T : ℕ)
    (hT : ∀ t ≥ T, (M.run x y t).right = (M.run x y T).right) (n : ℕ) :
    let N := leftReplay M (M.run x y T).state
    let z (i : ℕ) := x ((M.run x y T).left+i)
    (M.run x y (T+n)).state = (N.run z z n).state := by
  dsimp only
  let N := leftReplay M (M.run x y T).state
  let z (i : ℕ) := x ((M.run x y T).left+i)
  change (M.run x y (T+n)).state = (N.run z z n).state
  induction n with
  | zero => simp [N, leftReplay, CompleteDriver.run]
  | succ n ih =>
    have hleft : (M.run x y (T+n)).left = (M.run x y T).left+n := by
      have h := M.run_consumption x y (T+n)
      have h' := M.run_consumption x y T
      rw [hT (T+n) (Nat.le_add_right _ _)] at h
      omega
    have hL := right_stops_uses_left M x y T hT n
    change (M.next x y (M.run x y (T+n))).state = (N.next z z (N.run z z n)).state
    cases ht : M.table (M.run x y (T+n)).state with
    | inl f =>
      have hs : M.table (N.run z z n).state = .inl f := ih ▸ ht
      have hz := leftReplay_cursor M (M.run x y T).state z n
      change (N.run z z n).left = n at hz
      have he : N.table (N.run z z n).state = .inl f := by
        change Sum.inl (match M.table (N.run z z n).state with
          | .inl g => g
          | .inr _ => fun _ => (N.run z z n).state) = _
        rw [hs]
      simp only [CompleteDriver.next, ht, he, hleft, hz]
      rfl
    | inr f => simp [CompleteDriver.leftSide, ht] at hL

private theorem edge_frequency_event {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (p : Q) (c : Fin a ⊕ Fin b) (t : ℕ) :
    M.edgeFrequency x y p c t = Algthermo.frequency
      (fun i => (M.run x y i).state = p ∧ M.readLabel x y (M.run x y i) = c) t := by
  classical
  unfold CompleteDriver.edgeFrequency Algthermo.frequency
  apply congrArg (fun n : ℕ => (n : ℝ)/(t : ℝ))
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem state_frequency_event {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (t : ℕ) :
    M.stateFrequency x y p t = Algthermo.frequency (fun i => (M.run x y i).state = p) t := rfl

private theorem right_stops_balanced {a b q : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hx : IsNormal x) (T : ℕ)
    (hT : ∀ t ≥ T, (M.run x y t).right = (M.run x y T).right) :
    M.LocalBalanced x y := by
  classical
  let z (i : ℕ) := x ((M.run x y T).left + i)
  let N := leftReplay M (M.run x y T).state
  have hstate (i : ℕ) : (M.run x y (T+i)).state = (N.run z z i).state :=
    leftReplay_state M x y T hT i
  have hem : N.emission z z = z := by
    funext i
    have hi : (N.run z z i).left = i := leftReplay_cursor _ _ _ _
    change Sum.elim id id (.inl (z (N.run z z i).left) : Fin a ⊕ Fin a) = z i
    rw [hi]
    rfl
  have hz : IsNormal z :=
    (Algthermo.selectorNormal_shift_iff (by omega : 0 < a) x _).mpr hx
  have hN := EmissionBalanceStatement_holds a ha z z q N (hem.symm ▸ hz)
  intro p c hc
  simp_rw [edge_frequency_event, state_frequency_event]
  apply discrepancy_of_suffix _ _ T _
  cases ht : M.table p with
  | inl f =>
    cases c with
    | inr v => simp [CompleteDriver.allowed, ht] at hc
    | inl v =>
      have hallowed : N.allowed p (.inl v) := by simp [N, leftReplay, CompleteDriver.allowed]
      have he (i : ℕ) :
          ((M.run x y (T+i)).state = p ∧ M.readLabel x y (M.run x y (T+i)) = .inl v) =
            ((N.run z z i).state = p ∧ N.readLabel z z (N.run z z i) = .inl v) := by
        apply propext
        by_cases hs : (M.run x y (T+i)).state = p
        · have hs' : (N.run z z i).state = p := (hstate i).symm.trans hs
          have hl : (M.run x y (T+i)).left = (M.run x y T).left+i := by
            have h := M.run_consumption x y (T+i)
            have h' := M.run_consumption x y T
            rw [hT (T+i) (Nat.le_add_right _ _)] at h
            omega
          have hn : (N.run z z i).left = i := leftReplay_cursor _ _ _ _
          have hlabel : N.readLabel z z (N.run z z i) =
              .inl (z (N.run z z i).left) := rfl
          rw [hlabel]
          simp [CompleteDriver.readLabel, hs, hs', ht, hl, hn]
          rfl
        · have hs' : (N.run z z i).state ≠ p := fun hh => hs ((hstate i).trans hh)
          simp [hs, hs']
      have h := hN p (.inl v) hallowed
      simp_rw [edge_frequency_event, state_frequency_event] at h
      have hdegree : M.degree p = N.degree p := by
        simp [CompleteDriver.degree, ht, N, leftReplay]
      rw [hdegree]
      simp only [funext he, funext (fun i => congrArg (· = p) (hstate i))]
      exact h
  | inr f =>
    have hs (i : ℕ) : ¬ (M.run x y (T+i)).state = p := by
      intro H
      have hh := right_stops_uses_left M x y T hT i
      rw [H] at hh
      simp [CompleteDriver.leftSide, ht] at hh
    apply tendsto_const_nhds.congr
    intro n
    simp [Algthermo.frequency, hs]

/-- Local imbalance on normal marginals forces both cursors to be unbounded. -/
theorem mixed_defect_productive {a b q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hx : IsNormal x) (hy : IsNormal y) (hbad : ¬ M.LocalBalanced x y) :
    M.toSerial.Productive x y := by
  by_contra hn
  apply hbad
  rcases complete_starves M x y hn with ⟨T, hT⟩ | ⟨T, hT⟩
  · apply M.exchange_localBalance
    apply right_stops_balanced hb M.exchange y x hy T
    intro t ht
    rw [CompleteDriver.exchange_run, CompleteDriver.exchange_run]
    change (M.run x y t).left = (M.run x y T).left
    exact hT t ht
  · exact right_stops_balanced ha M x y hx T hT

/-- Tagged balance of primary rows in both orientations gives local balance. -/
theorem localBalance_of_primary_rows {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hL : ∀ p, M.leftSide p → ∀ c : Fin a, Tendsto (fun t =>
      M.edgeFrequency x y p (.inl c) t - M.stateFrequency x y p t / (M.degree p : ℝ)) atTop (𝓝 0))
    (hR : ∀ p, M.exchange.leftSide p → ∀ c : Fin b, Tendsto (fun t =>
      M.exchange.edgeFrequency y x p (.inl c) t -
        M.exchange.stateFrequency y x p t / (M.exchange.degree p : ℝ)) atTop (𝓝 0)) :
    M.LocalBalanced x y := by
  intro p c hc
  cases c with
  | inl c =>
    apply hL p _ c
    cases ht : M.table p <;> simp_all [CompleteDriver.allowed, CompleteDriver.leftSide]
  | inr c =>
    have hr : M.exchange.leftSide p := by
      cases ht : M.table p <;>
        simp_all [CompleteDriver.allowed, CompleteDriver.leftSide, CompleteDriver.exchange,
          Sum.swap]
    exact (hR p hr c).congr (fun t => M.exchange_discrepancy x y p (.inr c) t)

/-- On normal marginals, normality of accepted selectors in both orientations
forces fairness of every complete schedule. -/
theorem mixed_balance_of_selections {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (hx : IsNormal x) (hy : IsNormal y)
    (h : AllSelectionsNormal x y ∧ AllSelectionsNormal y x) :
    UniversalLocalBalance x y := by
  intro q M
  by_contra hn
  have hp := mixed_defect_productive ha hb M x y hx hy hn
  apply hn
  apply localBalance_of_primary_rows M x y
  · intro p hp' c
    apply primary_state_balance (by omega) M x y p c hp'
    intro hi
    obtain ⟨S, hs, hrun⟩ := primary_state_selection M x y p hp' hp hi
    exact h.1 q S hs _ hrun
  · intro p hp' c
    apply primary_state_balance (by omega) M.exchange y x p c hp'
    intro hi
    obtain ⟨S, hs, hrun⟩ := primary_state_selection M.exchange y x p hp'
      (exchange_productive M x y hp) hi
    exact h.2 q S hs _ hrun


end Agafonov.Becher.A3
