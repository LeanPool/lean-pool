/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AdaptiveRecurrence

/-! A finite leader word forces an unbounded trailer to advance.
Counting its occurrences on a normal tape gives a positive lower speed. -/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

private def trailerStep {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) : Fin q × (Fin 1 → Bool) :=
  G.step (G.betState x n) (fun i => x (G.position x n i)) (x n)

private def trailerAdvance {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) : Bool :=
  (trailerStep G x n).2 0

private theorem trailerBetState_succ {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    G.betState x (n + 1) = (trailerStep G x n).1 := rfl

private theorem trailerPosition_succ {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    G.position x (n + 1) 0 =
      G.position x n 0 + ((trailerStep G x n).2 0).toNat := rfl

private def frozenRun {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (a : Fin b) (s : Fin q) : List (Fin b) → Fin q × Bool
  | [] => (s, false)
  | c :: w =>
      let r := G.step s (fun _ => a) c
      if r.2 0 = true then (r.1, true) else frozenRun G a r.1 w

private def frozenDead {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (a : Fin b) (s : Fin q) : Prop :=
  ∀ w, (frozenRun G a s w).2 = false

private def frozenCovered {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (a : Fin b) (s : Fin q) (w : List (Fin b)) : Prop :=
  (frozenRun G a s w).2 = true ∨ frozenDead G a (frozenRun G a s w).1

private theorem frozenRun_append {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (a : Fin b) (s : Fin q) (u v : List (Fin b)) :
    frozenRun G a s (u ++ v) =
      if (frozenRun G a s u).2 = true then
        ((frozenRun G a s u).1, true)
      else frozenRun G a (frozenRun G a s u).1 v := by
  induction u generalizing s with
  | nil =>
      simp [frozenRun]
  | cons c u ih =>
      let r := G.step s (fun _ => a) c
      by_cases hm : r.2 0 = true
      · simp [frozenRun, r, hm]
      · simp [frozenRun, r, hm, ih]

private theorem frozenDead_step {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (a : Fin b) {s : Fin q} (hdead : frozenDead G a s) (c : Fin b) :
    (G.step s (fun _ => a) c).2 0 = false ∧
      frozenDead G a (G.step s (fun _ => a) c).1 := by
  let r := G.step s (fun _ => a) c
  have hsingle := hdead [c]
  have hm : r.2 0 = false := by
    cases hb : r.2 0 <;> simp [frozenRun, r, hb] at hsingle ⊢
  refine ⟨hm, ?_⟩
  intro w
  have hw := hdead (c :: w)
  simpa [frozenRun, r, hm] using hw

private theorem frozenDead_run {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (a : Fin b) {s : Fin q} (hdead : frozenDead G a s) (w : List (Fin b)) :
    (frozenRun G a s w).2 = false ∧
      frozenDead G a (frozenRun G a s w).1 := by
  induction w generalizing s with
  | nil =>
      exact ⟨rfl, hdead⟩
  | cons c w ih =>
      obtain ⟨hm, hd⟩ := frozenDead_step G a hdead c
      simpa [frozenRun, hm] using ih hd

private theorem frozenCovered_append {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (a : Fin b) (s : Fin q) (w v : List (Fin b))
    (hcov : frozenCovered G a s w) :
    frozenCovered G a s (w ++ v) := by
  change (frozenRun G a s w).2 = true ∨
    frozenDead G a (frozenRun G a s w).1 at hcov
  change (frozenRun G a s (w ++ v)).2 = true ∨
    frozenDead G a (frozenRun G a s (w ++ v)).1
  let r := frozenRun G a s w
  by_cases hflag : r.2 = true
  · left
    rw [frozenRun_append]
    simp [r, hflag]
  · rcases hcov with hyes | hdead
    · exact False.elim (hflag hyes)
    · obtain ⟨_, hdeadTail⟩ := frozenDead_run G a hdead v
      right
      rw [frozenRun_append, ite_eq_right hflag]
      exact hdeadTail

/-- One leader word covers every state and frozen trailer symbol: it forces
an advance or reaches a pair from which no future frozen advance is possible. -/
private theorem exists_common_leader_word {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) :
    ∃ w : List (Fin b), ∀ s a, frozenCovered G a s w := by
  classical
  have hbuild :
      ∀ t : Finset (Fin q × Fin b),
        ∃ w : List (Fin b), ∀ z ∈ t, frozenCovered G z.2 z.1 w := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨[], by simp⟩
    | @insert z t hz ih =>
        obtain ⟨w, hw⟩ := ih
        by_cases hc : frozenCovered G z.2 z.1 w
        · refine ⟨w, ?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hc
          · exact hw y hy
        · let r := frozenRun G z.2 z.1 w
          have hflag : r.2 = false := by
            by_cases hh : r.2 = true
            · exact False.elim (hc (Or.inl hh))
            · cases hb : r.2 <;> simp_all
          have hdead : ¬ frozenDead G z.2 r.1 := by
            intro hd
            exact hc (Or.inr hd)
          have hnall : ¬ ∀ u, (frozenRun G z.2 r.1 u).2 = false := by
            simpa [frozenDead] using hdead
          obtain ⟨u, hu⟩ := not_forall.mp hnall
          have hex : ∃ u, (frozenRun G z.2 r.1 u).2 = true := by
            cases hbit : (frozenRun G z.2 r.1 u).2 with
            | false => exact False.elim (hu hbit)
            | true => exact ⟨u, hbit⟩
          obtain ⟨u, hu⟩ := hex
          have hnew : frozenCovered G z.2 z.1 (w ++ u) := by
            change (frozenRun G z.2 z.1 (w ++ u)).2 = true ∨ _
            left
            rw [frozenRun_append]
            simp [r, hflag, hu]
          refine ⟨w ++ u, ?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hnew
          · exact frozenCovered_append G y.2 y.1 w u (hw y hy)
  obtain ⟨w, hw⟩ := hbuild Finset.univ
  refine ⟨w, ?_⟩
  intro s a
  exact hw (s, a) (Finset.mem_univ _)

private theorem prefixList_cons_decomp {α : Type*}
    (x : ℕ → α) (n : ℕ) (a : α) (w : List α)
    (h : prefixList (fun j => x (n + j)) (w.length + 1) = a :: w) :
    x n = a ∧ prefixList (fun j => x (n + 1 + j)) w.length = w := by
  have hsplit :
      prefixList (fun j => x (n + j)) (1 + w.length) =
        [x n] ++ prefixList (fun j => x (n + 1 + j)) w.length := by
    rw [prefix_add]
    simp [prefixList, Nat.add_assoc]
  have hlen : w.length + 1 = 1 + w.length := by omega
  have h' := h
  rw [hlen, hsplit] at h'
  exact List.cons.inj (by simpa using h')

private theorem frozenRun_actual_agreement {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (a : Fin b) (n : ℕ) (w : List (Fin b))
    (ha : x (G.position x n 0) = a)
    (hocc : prefixList (fun j => x (n + j)) w.length = w)
    (hno : ∀ j, j < w.length → trailerAdvance G x (n + j) = false) :
    (frozenRun G a (G.betState x n) w).2 = false ∧
      G.betState x (n + w.length) = (frozenRun G a (G.betState x n) w).1 ∧
      G.position x (n + w.length) 0 = G.position x n 0 := by
  induction w generalizing n with
  | nil =>
      simp [frozenRun]
  | cons c w ih =>
      have hocc' : prefixList (fun j => x (n + j)) (w.length + 1) = c :: w := by
        simpa using hocc
      obtain ⟨hhead, htail⟩ := prefixList_cons_decomp x n c w hocc'
      have hmove := hno 0 (by simp)
      have hobs : (fun i : Fin 1 => x (G.position x n i)) = fun _ => a := by
        funext i
        have hi : i = 0 := by
          apply Fin.ext
          omega
        subst i
        exact ha
      have hstep : trailerStep G x n =
          G.step (G.betState x n) (fun _ => a) c := by
        simp [trailerStep, hobs, hhead]
      have hm : (G.step (G.betState x n) (fun _ => a) c).2 0 = false := by
        simpa [trailerAdvance, hstep] using hmove
      have hposNext : G.position x (n + 1) 0 = G.position x n 0 := by
        rw [trailerPosition_succ, hstep]
        simp [hm]
      have haNext : x (G.position x (n + 1) 0) = a := by
        rw [hposNext]
        exact ha
      have hnoNext : ∀ j, j < w.length →
          trailerAdvance G x (n + 1 + j) = false := by
        intro j hj
        have hj' : j + 1 < (c :: w).length := by
          simp only [List.length_cons]
          omega
        have h := hno (j + 1) hj'
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
      obtain ⟨hflag, hstate, hpos⟩ := ih (n + 1) haNext htail hnoNext
      have hstateNext : G.betState x (n + 1) =
          (G.step (G.betState x n) (fun _ => a) c).1 := by
        rw [trailerBetState_succ, hstep]
      have hrun : frozenRun G a (G.betState x n) (c :: w) =
          frozenRun G a (G.betState x (n + 1)) w := by
        simp [frozenRun, hm, hstateNext]
      have htime : n + (w.length + 1) = (n + 1) + w.length := by omega
      refine ⟨?_, ?_, ?_⟩
      · simpa [hrun] using hflag
      · simpa [List.length_cons, htime, hrun] using hstate
      · simpa [List.length_cons, htime, hposNext] using hpos

private theorem frozenDead_actual_stays {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (a : Fin b) (n : ℕ)
    (hdead : frozenDead G a (G.betState x n))
    (ha : x (G.position x n 0) = a) :
    ∀ k, G.position x (n + k) 0 = G.position x n 0 := by
  have hmain : ∀ k,
      G.position x (n + k) 0 = G.position x n 0 ∧
        frozenDead G a (G.betState x (n + k)) := by
    intro k
    induction k with
    | zero =>
        exact ⟨rfl, hdead⟩
    | succ k ih =>
        obtain ⟨hpos, hdeadK⟩ := ih
        have hobs : (fun i : Fin 1 => x (G.position x (n + k) i)) = fun _ => a := by
          funext i
          have hi : i = 0 := by
            apply Fin.ext
            omega
          subst i
          rw [hpos]
          exact ha
        obtain ⟨hm, hd⟩ := frozenDead_step G a hdeadK (x (n + k))
        have hstep : trailerStep G x (n + k) =
            G.step (G.betState x (n + k)) (fun _ => a) (x (n + k)) := by
          simp [trailerStep, hobs]
        have hposNext : G.position x (n + k + 1) 0 = G.position x n 0 := by
          rw [trailerPosition_succ, hstep]
          simp [hm, hpos]
        have hstateNext : G.betState x (n + k + 1) =
            (G.step (G.betState x (n + k)) (fun _ => a) (x (n + k))).1 := by
          rw [trailerBetState_succ, hstep]
        exact ⟨hposNext, (congrArg (frozenDead G a) hstateNext).mpr hd⟩
  intro k
  exact (hmain k).1

private theorem actual_not_dead {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b)
    (hunbounded : ∀ K, ∃ n, K ≤ G.position x n 0) (n : ℕ) :
    ¬ frozenDead G (x (G.position x n 0)) (G.betState x n) := by
  intro hdead
  let a := x (G.position x n 0)
  have ha : x (G.position x n 0) = a := rfl
  have hstay := frozenDead_actual_stays G x a n hdead ha
  obtain ⟨m, hm⟩ := hunbounded (n + 1)
  by_cases hmn : m ≤ n
  · have hpos := G.position_le x m 0
    omega
  · have hnm : n ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge hmn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hpos := hstay k
    have hposBound := G.position_le x n 0
    omega

private theorem occurrence_forces_advance {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (w : List (Fin b))
    (hcommon : ∀ s a, frozenCovered G a s w)
    (hunbounded : ∀ K, ∃ n, K ≤ G.position x n 0)
    (n : ℕ)
    (hocc : prefixList (fun j => x (n + j)) w.length = w) :
    ∃ j, j < w.length ∧ trailerAdvance G x (n + j) = true := by
  classical
  by_cases hex : ∃ j, j < w.length ∧ trailerAdvance G x (n + j) = true
  · exact hex
  · have hno : ∀ j, j < w.length → trailerAdvance G x (n + j) = false := by
      intro j hj
      cases hbit : trailerAdvance G x (n + j) with
      | false => rfl
      | true => exact False.elim (hex ⟨j, hj, hbit⟩)
    let a := x (G.position x n 0)
    have ha : x (G.position x n 0) = a := rfl
    obtain ⟨hflag, hfinalState, hfinalPos⟩ :=
      frozenRun_actual_agreement G x a n w ha hocc hno
    have hcov := hcommon (G.betState x n) a
    rcases hcov with hyes | hdead
    · have hfalse : false = true := hflag.symm.trans hyes
      cases hfalse
    · have hsym : x (G.position x (n + w.length) 0) = a := by
        exact (congrArg x hfinalPos).trans ha
      have hdeadAfter :
          frozenDead G (x (G.position x (n + w.length) 0))
            (G.betState x (n + w.length)) := by
        rw [hsym, hfinalState]
        exact hdead
      exact False.elim
        ((actual_not_dead G x hunbounded (n + w.length)) hdeadAfter)

private def trailerBlockIndicator {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) (i : ℕ) : ℕ :=
  if prefixList (fun j => x (i + j)) w.length == w then 1 else 0

private theorem blockCount_eq_sum {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) :
    blockCount x w n = ∑ i ∈ Finset.range n, trailerBlockIndicator x w i := by
  induction n with
  | zero =>
      simp [blockCount, trailerBlockIndicator]
  | succ n ih =>
      simp only [blockCount, List.range_succ, List.countP_append, List.countP_singleton,
        Finset.sum_range_succ, trailerBlockIndicator] at *
      rw [ih]

private theorem sum_shift_le (F : ℕ → ℕ) (n L j : ℕ) (hj : j ≤ L) :
    (∑ i ∈ Finset.range n, F (i + j)) ≤ ∑ i ∈ Finset.range (n + L), F i := by
  have h₁ : (∑ i ∈ Finset.range n, F (j + i)) ≤
      ∑ i ∈ Finset.range (j + n), F i := by
    rw [Finset.sum_range_add]
    omega
  have h₂ : (∑ i ∈ Finset.range (j + n), F i) ≤
      ∑ i ∈ Finset.range (n + L), F i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  simpa only [Nat.add_comm] using le_trans h₁ h₂

private theorem sum_sliding_windows_le (F : ℕ → ℕ) (n L : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range L, F (i + j)) ≤
      L * ∑ i ∈ Finset.range (n + L), F i := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range (n + L), F i := by
      apply Finset.sum_le_sum
      intro j hj
      exact sum_shift_le F n L j (le_of_lt (Finset.mem_range.mp hj))
    _ = _ := by simp

private theorem position_eq_sum_advance {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    G.position x n 0 = ∑ i ∈ Finset.range n, (trailerAdvance G x i).toNat := by
  induction n with
  | zero =>
      simp [trailerAdvance, trailerStep, AdaptiveMultiheadGambler.position,
        AdaptiveMultiheadGambler.run]
  | succ n ih =>
      rw [trailerPosition_succ, ih]
      simp [trailerAdvance, Finset.sum_range_succ]

private theorem blockCount_le_trailer_position {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (w : List (Fin b)) (M N : ℕ)
    (hforce : ∀ i, prefixList (fun j => x (i + j)) w.length = w →
      ∃ j, j < w.length ∧ trailerAdvance G x (i + j) = true)
    (hMN : M + w.length ≤ N) :
    blockCount x w M ≤ w.length * G.position x N 0 := by
  rw [blockCount_eq_sum]
  calc
    (∑ i ∈ Finset.range M, trailerBlockIndicator x w i) ≤
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range w.length,
          (trailerAdvance G x (i + j)).toNat := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hhit : (prefixList (fun j => x (i + j)) w.length == w) = true
      · have heq : prefixList (fun j => x (i + j)) w.length = w :=
          beq_iff_eq.mp hhit
        obtain ⟨j, hj, hmove⟩ := hforce i heq
        simp only [trailerBlockIndicator, hhit]
        have hsingle :
            1 ≤ ∑ j' ∈ Finset.range w.length,
              (trailerAdvance G x (i + j')).toNat := by
          calc
            1 = (trailerAdvance G x (i + j)).toNat := by simp [hmove]
            _ ≤ ∑ j' ∈ Finset.range w.length,
                (trailerAdvance G x (i + j')).toNat :=
              Finset.single_le_sum (f := fun j' => (trailerAdvance G x (i + j')).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
        exact hsingle
      · simp [trailerBlockIndicator, hhit]
    _ ≤ w.length * ∑ t ∈ Finset.range (M + w.length),
          (trailerAdvance G x t).toNat :=
      sum_sliding_windows_le (fun t => (trailerAdvance G x t).toNat) M w.length
    _ ≤ w.length * ∑ t ∈ Finset.range N, (trailerAdvance G x t).toNat := by
      exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.range_mono hMN))
    _ = w.length * G.position x N 0 := by
      rw [position_eq_sum_advance]

/-- On a normal stream, unbounded movement of the single trailer has positive
lower speed. This is Lemma 5.1 of the adaptive two-head Schnorr–Stimm theorem. -/
theorem trailerSpeed : TrailerSpeedStatement := by
  intro b hb x hx q G hunbounded
  obtain ⟨w, hw⟩ := exists_common_leader_word G
  have hL : 0 < w.length := by
    by_cases hzero : w.length = 0
    · have hwNil : w = [] := List.length_eq_zero_iff.mp hzero
      subst w
      have hcov := hw G.start (x 0)
      have hdead : frozenDead G (x 0) G.start := by
        simpa [frozenCovered, frozenRun] using hcov
      have hnot := actual_not_dead G x hunbounded 0
      have hdead' :
          frozenDead G (x (G.position x 0 0)) (G.betState x 0) := by
        simpa [AdaptiveMultiheadGambler.betState, AdaptiveMultiheadGambler.position,
          AdaptiveMultiheadGambler.run] using hdead
      exact False.elim (hnot hdead')
    · exact Nat.pos_of_ne_zero hzero
  have hforce : ∀ i, prefixList (fun j => x (i + j)) w.length = w →
      ∃ j, j < w.length ∧ trailerAdvance G x (i + j) = true := by
    intro i hi
    exact occurrence_forces_advance G x w hw hunbounded i hi
  obtain ⟨N₀, hN₀⟩ := hx w 2 (by decide)
  let D : ℕ := 4 * b ^ w.length * w.length
  have hD : 0 < D := by
    dsimp [D]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by omega : 0 < b) _)) hL
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  let N : ℕ := max (N₀ + w.length) (2 * w.length)
  refine ⟨(D : ℝ)⁻¹, inv_pos.mpr hDreal, ?_⟩
  apply Filter.eventually_atTop.2
  refine ⟨N, ?_⟩
  intro n hn
  have hN₀L : N₀ + w.length ≤ n :=
    le_trans (le_max_left _ _) hn
  have h2L : 2 * w.length ≤ n :=
    le_trans (le_max_right _ _) hn
  have hM₀ : N₀ ≤ n - w.length := by omega
  have hMN : n - w.length + w.length ≤ n := by omega
  have hsmall : n ≤ 2 * (n - w.length) := by omega
  have hnormal := hN₀ (n - w.length) hM₀
  have hcountLower :
      n - w.length ≤ 2 * (b ^ w.length * blockCount x w (n - w.length)) := by
    omega
  have hcountUpper :=
    blockCount_le_trailer_position G x w (n - w.length) n hforce hMN
  have hcountMul :
      b ^ w.length * blockCount x w (n - w.length) ≤
        b ^ w.length * (w.length * G.position x n 0) :=
    Nat.mul_le_mul_left _ hcountUpper
  have hmiddle :
      n - w.length ≤ 2 * (b ^ w.length * (w.length * G.position x n 0)) :=
    le_trans hcountLower (Nat.mul_le_mul_left 2 hcountMul)
  have hnat : n ≤ D * G.position x n 0 := by
    calc
      n ≤ 2 * (n - w.length) := hsmall
      _ ≤ 2 * (2 * (b ^ w.length * (w.length * G.position x n 0))) :=
        Nat.mul_le_mul_left 2 hmiddle
      _ = D * G.position x n 0 := by
        dsimp [D]
        ring
  have hreal : (n : ℝ) ≤ (D : ℝ) * (G.position x n 0 : ℝ) := by
    exact_mod_cast hnat
  have hdiv : (n : ℝ) / (D : ℝ) ≤ (G.position x n 0 : ℝ) :=
    (div_le_iff₀ hDreal).2 (hreal.trans_eq (mul_comm _ _))
  calc
    (D : ℝ)⁻¹ * (n : ℝ) = (n : ℝ) / (D : ℝ) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ (G.position x n 0 : ℝ) := hdiv

end Agafonov.Algthermo
