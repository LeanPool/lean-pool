/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AdaptiveRecurrence
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AdaptiveTrailerSpeed
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.FiniteAutomatonRecurrence

/-!
# Structural recurrence lemmas for an adaptive two-head controller

The trailer position and the distance to the leader are monotone.
When the trailer never advances, the state evolution is a finite
letter automaton, and normality implies positive-density recurrence.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead

/-- Distance between the leader's read address and the trailer. -/
def trailerGap {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) : ℕ :=
  n - G.position x n 0

theorem trailerPosition_monotone {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) :
    Monotone (fun n => G.position x n 0) := by
  apply monotone_nat_of_le_succ
  intro n
  change (G.run x n).2 0 ≤ (G.run x n).2 0 +
    ((G.step (G.run x n).1 (fun i => x ((G.run x n).2 i)) (x n)).2 0).toNat
  exact Nat.le_add_right _ _

theorem trailerGap_monotone {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) :
    Monotone (trailerGap G x) := by
  apply monotone_nat_of_le_succ
  intro n
  have hpos : (G.run x n).2 0 ≤ n := G.position_le x n 0
  have hstep :
      ((G.step (G.run x n).1
        (fun i => x ((G.run x n).2 i)) (x n)).2 0).toNat ≤ 1 := by
    cases ((G.step (G.run x n).1
      (fun i => x ((G.run x n).2 i)) (x n)).2 0) <;> simp
  change n - (G.run x n).2 0 ≤
    n + 1 - ((G.run x n).2 0 +
      ((G.step (G.run x n).1
        (fun i => x ((G.run x n).2 i)) (x n)).2 0).toNat)
  omega

/-- Pointwise enlargement of a selection predicate preserves a
positive lower density of selected physical times. -/
theorem positiveDensity_mono {P R : ℕ → Prop}
    (h : PositiveDensity P) (hPR : ∀ n, P n → R n) :
    PositiveDensity R := by
  classical
  obtain ⟨δ, hδ, htail⟩ := h
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [htail] with n hn
  have hsubset :
      (Finset.range n).filter P ⊆ (Finset.range n).filter R := by
    intro t ht
    obtain ⟨hmem, hP⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hmem, hPR t hP⟩
  have hcard :
      ((Finset.range n).filter P).card ≤
        ((Finset.range n).filter R).card :=
    Finset.card_le_card hsubset
  have hreal :
      (((Finset.range n).filter P).card : ℝ) ≤
        (((Finset.range n).filter R).card : ℝ) := by
    exact_mod_cast hcard
  have hfrequency : frequency P n ≤ frequency R n := by
    dsimp [frequency]
    exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)
  exact le_trans hn hfrequency

/-- If the trailer never moves, the pre-read state is a finite
automaton on the leader letters. -/
theorem stationaryTrailerRecurrence {b q : ℕ}
    (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (s : Fin q)
    (hx : IsNormal x)
    (hstill : ∀ n, G.position x n 0 = 0)
    (hrecurrent : ∀ N, ∃ n ≥ N, G.betState x n = s) :
    PositiveDensity (fun n => G.betState x n = s) := by
  let next : Fin q → Fin b → Fin q :=
    fun t a => (G.step t (fun _ => x 0) a).1
  have hstate : ∀ n, G.betState x n = finiteLetterRun next G.start x n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have hobs :
            (fun i : Fin 1 => x (G.position x n i)) =
              (fun _ => x 0) := by
          funext i
          have hi : i = 0 := Subsingleton.elim i 0
          subst i
          rw [hstill]
        rw [finiteLetterRun_succ]
        change
          (G.step (G.betState x n)
            (fun i => x (G.position x n i)) (x n)).1 =
            next (finiteLetterRun next G.start x n) (x n)
        rw [hobs, ih]
  have hrecDFA : ∀ N, ∃ n ≥ N, finiteLetterRun next G.start x n = s := by
    intro N
    obtain ⟨n, hn, heq⟩ := hrecurrent N
    exact ⟨n, hn, (hstate n).symm.trans heq⟩
  have hsame :
      (fun n => G.betState x n = s) =
        (fun n => finiteLetterRun next G.start x n = s) := by
    funext n
    rw [hstate n]
  rw [hsame]
  exact finiteLetterRun_recurrence hb next G.start x s hx hrecDFA


/-!
## Finite-clock recurrence for bounded trailer motion

A monotone bounded trailer eventually remains at one fixed cell.
Its finite initial trajectory can be encoded in a clock, allowing the
normal-input finite-automaton recurrence lemma to apply directly.
-/

/-- Bounded nondecreasing natural-valued sequences eventually stabilize. -/
private theorem monotoneNat_eventually_constant
    (f : ℕ → ℕ) (hf : Monotone f)
    (B : ℕ) (hB : ∀ n, f n ≤ B) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  obtain ⟨v, N, hN⟩ := converges_of_monotone_of_bounded hf hB
  refine ⟨N, ?_⟩
  intro n hn
  exact (hN n hn).trans ((hN N le_rfl).symm)

/-- A bounded adaptive trailer eventually stays at one physical cell. -/
theorem boundedTrailer_eventually_constant {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b)
    (hbounded : ∃ B : ℕ, ∀ n, G.position x n 0 ≤ B) :
    ∃ N, ∀ n, N ≤ n →
      G.position x n 0 = G.position x N 0 := by
  obtain ⟨B, hB⟩ := hbounded
  exact monotoneNat_eventually_constant
    (fun n => G.position x n 0)
    (trailerPosition_monotone G x) B hB

/-- A finite-state clock stops at N. -/
private def frozenClock (N n : ℕ) : Fin (N + 1) :=
  ⟨min n N, by omega⟩

private theorem frozenClock_succ (N n : ℕ) :
    frozenClock N ((frozenClock N n).val + 1) =
      frozenClock N (n + 1) := by
  apply Fin.ext
  change min (min n N + 1) N = min (n + 1) N
  omega

private theorem frozenClock_stable (N n : ℕ) (hn : N ≤ n) :
    frozenClock N n = frozenClock N N := by
  apply Fin.ext
  change min n N = min N N
  omega

/-- Once the trailer is fixed, a clocked finite automaton reproduces
the pre-read betting state. The augmented recurrent state has positive
lower density, and its state projection preserves that density. -/
theorem eventuallyStationaryTrailerRecurrence {b q : ℕ}
    (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (s : Fin q)
    (hx : IsNormal x) (N : ℕ)
    (hstable : ∀ n, N ≤ n →
      G.position x n 0 = G.position x N 0)
    (hrecurrent : ∀ K, ∃ n ≥ K, G.betState x n = s) :
    PositiveDensity (fun n => G.betState x n = s) := by
  let next : (Fin q × Fin (N + 1)) → Fin b →
      (Fin q × Fin (N + 1)) :=
    fun st a =>
      ((G.step st.1
        (fun _ : Fin 1 => x (G.position x st.2.val 0)) a).1,
        frozenClock N (st.2.val + 1))
  let start : Fin q × Fin (N + 1) :=
    (G.start, frozenClock N 0)
  have hclockPos (n : ℕ) :
      G.position x (frozenClock N n).val 0 =
        G.position x n 0 := by
    by_cases hn : n ≤ N
    · have hval : (frozenClock N n).val = n :=
        Nat.min_eq_left hn
      rw [hval]
    · have hval : (frozenClock N n).val = N :=
        Nat.min_eq_right (by omega : N ≤ n)
      rw [hval]
      exact (hstable n (by omega)).symm
  have hobs (n : ℕ) :
      (fun _ : Fin 1 =>
        x (G.position x (frozenClock N n).val 0)) =
      (fun i : Fin 1 => x (G.position x n i)) := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    exact congrArg x (hclockPos n)
  have hstate (n : ℕ) :
      finiteLetterRun next start x n =
        (G.betState x n, frozenClock N n) := by
    induction n with
    | zero =>
        rfl
    | succ n ih =>
        rw [finiteLetterRun_succ, ih]
        change
          ((G.step (G.betState x n)
            (fun _ : Fin 1 =>
              x (G.position x (frozenClock N n).val 0)) (x n)).1,
            frozenClock N ((frozenClock N n).val + 1)) =
          (G.betState x (n + 1), frozenClock N (n + 1))
        apply Prod.ext
        · exact congrArg
            (fun obs : Fin 1 → Fin b =>
              (G.step (G.betState x n) obs (x n)).1)
            (hobs n)
        · exact frozenClock_succ N n
  have hrecDFA :
      ∀ K, ∃ n ≥ K,
        finiteLetterRun next start x n =
          (s, frozenClock N N) := by
    intro K
    obtain ⟨n, hn, hs⟩ := hrecurrent (max K N)
    have hK : K ≤ n := (le_max_left K N).trans hn
    have hN : N ≤ n := (le_max_right K N).trans hn
    refine ⟨n, hK, ?_⟩
    rw [hstate n, hs, frozenClock_stable N n hN]
  have hDFA :
      PositiveDensity
        (fun n =>
          finiteLetterRun next start x n =
            (s, frozenClock N N)) :=
    finiteLetterRun_recurrence hb next start x
      (s, frozenClock N N) hx hrecDFA
  apply positiveDensity_mono hDFA
  intro n hn
  have h := congrArg Prod.fst hn
  rw [hstate n] at h
  exact h

/-- Normal-input positive-density recurrence for every controller
whose trailer position is bounded, including finite initial motion. -/
theorem boundedTrailerRecurrence {b q : ℕ}
    (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (s : Fin q)
    (hx : IsNormal x)
    (hbounded : ∃ B : ℕ, ∀ n, G.position x n 0 ≤ B)
    (hrecurrent : ∀ K, ∃ n ≥ K, G.betState x n = s) :
    PositiveDensity (fun n => G.betState x n = s) := by
  obtain ⟨N, hstable⟩ :=
    boundedTrailer_eventually_constant G x hbounded
  exact eventuallyStationaryTrailerRecurrence hb G x s hx N
    hstable hrecurrent

/-- A bounded nondecreasing leader–trailer gap eventually has one
constant value, so the trailer address is n minus that lag. -/
theorem boundedTrailerGap_eventually_position {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b)
    (hbounded : ∃ B : ℕ, ∀ n, trailerGap G x n ≤ B) :
    ∃ N d : ℕ, ∀ n, N ≤ n →
      G.position x n 0 = n - d := by
  obtain ⟨B, hB⟩ := hbounded
  obtain ⟨N, hstable⟩ :=
    monotoneNat_eventually_constant
      (trailerGap G x) (trailerGap_monotone G x)
      B hB
  refine ⟨N, trailerGap G x N, ?_⟩
  intro n hn
  have hgap := hstable n hn
  have hpos := G.position_le x n 0
  unfold trailerGap at hgap ⊢
  omega

end Agafonov.Algthermo
