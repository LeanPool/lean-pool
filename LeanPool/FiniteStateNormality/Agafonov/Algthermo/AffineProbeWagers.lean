/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

-- Agafonov/Algthermo/AffineProbeWagers.lean
-- Agafonov/Algthermo/AffineProbeWagers.lean
module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineProbeClock
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffinePhaseExtraction
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.PhaseMass
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ResetCode

/-!
# Conditional wagers on affine probe cycles

Positive rational block laws are realized by one-letter cylinder
ratios. The slower observations are stored before the target interval,
and the target memory contains only letters already read. Capital at
successive cycle boundaries is therefore a product of conditional
block likelihood ratios.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

noncomputable section

/-- Rational mass of all completions of the recorded target word. -/
def affineConditionalMass {b d : ℕ} {C : Type*}
    (Q : C → (Fin d → Fin b) → ℚ) (c : C) (w : List (Fin b)) : ℚ := by
  classical
  exact ∑ v : Fin d → Fin b, if (List.ofFn v).take w.length = w then Q c v else 0

/-- The rational cylinder calculation agrees with the real completion mass. -/
theorem affineConditionalMass_cast {b d : ℕ} {C : Type*}
    (Q : C → (Fin d → Fin b) → ℚ) (c : C) (w : List (Fin b)) :
    (affineConditionalMass Q c w : ℝ) =
      completionMass (fun v => (Q c v : ℝ)) w := by
  classical
  unfold affineConditionalMass completionMass
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : (List.ofFn v).take w.length = w
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, Rat.cast_zero]

theorem affineConditionalMass_empty {b d : ℕ} {C : Type*}
    (Q : C → (Fin d → Fin b) → ℚ) (c : C) (hs : ∀ c, ∑ w, Q c w = 1) :
    affineConditionalMass Q c [] = 1 := by
  have hsum : (∑ w : Fin d → Fin b, (Q c w : ℝ)) = 1 := by
    exact_mod_cast hs c
  have h := completionMass_empty (fun w => (Q c w : ℝ)) hsum
  rw [← affineConditionalMass_cast Q c []] at h
  exact_mod_cast h

theorem affineConditionalMass_full {b d : ℕ} {C : Type*}
    (Q : C → (Fin d → Fin b) → ℚ) (c : C) (w : Fin d → Fin b) :
    affineConditionalMass Q c (List.ofFn w) = Q c w := by
  have h := completionMass_full (fun v => (Q c v : ℝ)) w
  rw [← affineConditionalMass_cast Q c (List.ofFn w)] at h
  exact_mod_cast h

/-- Positivity holds for every target history inside the horizon. -/
theorem affineConditionalMass_pos {b d : ℕ} {C : Type*}
    (hb : 2 ≤ b) (Q : C → (Fin d → Fin b) → ℚ)
    (hp : ∀ c w, 0 < Q c w) (c : C) (w : List (Fin b)) (hw : w.length ≤ d) :
    0 < affineConditionalMass Q c w := by
  have hpos (v : Fin d → Fin b) : (0 : ℝ) < Q c v := by
    exact_mod_cast hp c v
  have h := completionMass_pos (fun v => (Q c v : ℝ)) hpos
    (⟨0, by omega⟩ : Fin b) w hw
  rw [← affineConditionalMass_cast Q c w] at h
  exact_mod_cast h

theorem affineConditionalMass_children {b d : ℕ} {C : Type*}
    (Q : C → (Fin d → Fin b) → ℚ) (c : C) (w : List (Fin b))
    (hw : w.length < d) :
    (∑ a : Fin b, affineConditionalMass Q c (w ++ [a])) =
      affineConditionalMass Q c w := by
  have h := completionMass_consistent (fun v => (Q c v : ℝ)) w hw
  simp_rw [← affineConditionalMass_cast Q c] at h
  exact_mod_cast h

/-- A complete target history uses the uniform fallback; every shorter
history uses the exact ratio of two positive cylinder masses. -/
def affineConditionalWager {b d : ℕ} {C : Type*}
    (Q : C → (Fin d → Fin b) → ℚ) (c : C) (w : List (Fin b)) (a : Fin b) : ℚ :=
  if w.length < d then
    affineConditionalMass Q c (w ++ [a]) / affineConditionalMass Q c w
  else (b : ℚ)⁻¹

theorem affineConditionalWager_pos {b d : ℕ} {C : Type*}
    (hb : 2 ≤ b) (Q : C → (Fin d → Fin b) → ℚ) (hp : ∀ c w, 0 < Q c w)
    (c : C) (w : List (Fin b)) (a : Fin b) :
    0 < affineConditionalWager Q c w a := by
  unfold affineConditionalWager
  by_cases hw : w.length < d
  · rw [ite_eq_left hw]
    apply div_pos
    · apply affineConditionalMass_pos hb Q hp
      simp only [List.length_append, List.length_singleton]
      omega
    · exact affineConditionalMass_pos hb Q hp c w hw.le
  · rw [ite_eq_right hw]
    apply inv_pos.mpr
    exact_mod_cast (show 0 < b by omega)

theorem affineConditionalWager_sum {b d : ℕ} {C : Type*}
    (hb : 2 ≤ b) (Q : C → (Fin d → Fin b) → ℚ) (hp : ∀ c w, 0 < Q c w)
    (c : C) (w : List (Fin b)) :
    (∑ a : Fin b, affineConditionalWager Q c w a) = 1 := by
  unfold affineConditionalWager
  by_cases hw : w.length < d
  · simp only [ite_eq_left hw]
    rw [← Finset.sum_div, affineConditionalMass_children Q c w hw]
    exact div_self (affineConditionalMass_pos hb Q hp c w hw.le).ne'
  · simp only [ite_eq_right hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (show b ≠ 0 by omega))

namespace AffineProbeSchedule

variable {k b d : ℕ} (S : AffineProbeSchedule k)

/-- The first d phases collect observations; the next d phases bet
on consecutive target letters. No current probe observation is used
in a wager. -/
def probeWagerActive (d : ℕ) (s : S.Clock) : Prop :=
  S.warmup + d ≤ s.val ∧ s.val < S.warmup + d + d

/-- Saved observations together with the reset gambler's current block. -/
abbrev WagerMemory (b k d : ℕ) :=
  ProbeBuffer b k d × ResetMemory (Fin b) (d + 1)

/-- Empty reset memory and a probe buffer initialized to the blank letter. -/
def probeWagerInitial (blank : Fin b) : WagerMemory b k d :=
  (fun _ _ => blank, ⟨[], Nat.succ_pos d⟩)

/-- Update the reset block from the current clock and next leader letter. -/
def probeWagerAdvance (s : S.Clock) (m : WagerMemory b k d)
    (_obs : Fin k → Fin b) (a : Fin b) : ResetMemory (Fin b) (d + 1) := by
  classical
  exact if S.probeWagerActive d s then
    resetMemoryStep (Nat.succ_pos d) m.2 a
  else ⟨[], Nat.succ_pos d⟩

/-- Use the captured observations and current block to select a rational wager. -/
def probeWagerWeights
    (Q : ProbeBuffer b k d → (Fin d → Fin b) → ℚ)
    (s : S.Clock) (m : WagerMemory b k d) (a : Fin b) : ℚ := by
  classical
  exact if S.probeWagerActive d s then affineConditionalWager Q m.1 m.2.val a
    else (b : ℚ)⁻¹

theorem probeWagerWeights_pos (hb : 2 ≤ b)
    (Q : ProbeBuffer b k d → (Fin d → Fin b) → ℚ) (hp : ∀ c w, 0 < Q c w)
    (s : S.Clock) (m : WagerMemory b k d) (a : Fin b) :
    0 < S.probeWagerWeights Q s m a := by
  classical
  unfold probeWagerWeights
  split_ifs
  · exact affineConditionalWager_pos hb Q hp m.1 m.2.val a
  · apply inv_pos.mpr
    exact_mod_cast (show 0 < b by omega)

theorem probeWagerWeights_sum (hb : 2 ≤ b)
    (Q : ProbeBuffer b k d → (Fin d → Fin b) → ℚ) (hp : ∀ c w, 0 < Q c w)
    (s : S.Clock) (m : WagerMemory b k d) :
    (∑ a : Fin b, S.probeWagerWeights Q s m a) = 1 := by
  classical
  by_cases h : S.probeWagerActive d s
  · simp only [probeWagerWeights, ite_eq_left h]
    exact affineConditionalWager_sum hb Q hp m.1 m.2.val
  · simp only [probeWagerWeights, ite_eq_right h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (show b ≠ 0 by omega))

/-- An autonomous machine implementing the rational conditional law.
The clock, including movement, is independent of the tape. The table
is fair on every state, not only on reachable memories. -/
def probeWagerMachine (hb : 2 ≤ b) (blank : Fin b)
    (Q : ProbeBuffer b k d → (Fin d → Fin b) → ℚ)
    (hp : ∀ c w, 0 < Q c w) :
    MultiheadGambler (Fin b) S.Clock (S.Clock × WagerMemory b k d) k :=
  S.captureMachine hb (probeWagerInitial blank)
    S.probeWagerAdvance (S.probeWagerWeights Q)
    (fun s m a => (S.probeWagerWeights_pos hb Q hp s m a).le)
    (S.probeWagerWeights_sum hb Q hp)

section Capital

variable (hb : 2 ≤ b) (blank : Fin b)
variable (Q : ProbeBuffer b k d → (Fin d → Fin b) → ℚ)
variable (hp : ∀ c w, 0 < Q c w)

private theorem probeWager_clock_phase (x : ℕ → Fin b) (v u : ℕ)
    (hu : u < S.period) :
    ((S.probeWagerMachine hb blank Q hp).betState x
      (S.warmup + v * S.period + u)).1.val = S.warmup + u := by
  let G := S.probeWagerMachine hb blank Q hp
  have he : (G.betState x (S.warmup + v * S.period + u)).1 =
      G.positionState (S.warmup + v * S.period + u) :=
    S.betClock_eq hb (probeWagerInitial blank) (S.captureStep S.probeWagerAdvance)
      (S.probeWagerWeights Q)
      (fun s m a => (S.probeWagerWeights_pos hb Q hp s m a).le)
      (S.probeWagerWeights_sum hb Q hp) x _
  have hc : (G.positionState (S.warmup + v * S.period + u)).val =
      S.warmup + u :=
    (S.cycle_phase hb (probeWagerInitial blank) (S.captureStep S.probeWagerAdvance)
      (S.probeWagerWeights Q)
      (fun s m a => (S.probeWagerWeights_pos hb Q hp s m a).le)
      (S.probeWagerWeights_sum hb Q hp) v u hu).1
  exact (congrArg Fin.val he).trans hc

private theorem probeWager_clock_initial (x : ℕ → Fin b) (n : ℕ)
    (hn : n ≤ S.warmup) :
    ((S.probeWagerMachine hb blank Q hp).betState x n).1.val = n := by
  let G := S.probeWagerMachine hb blank Q hp
  have he : (G.betState x n).1 = G.positionState n :=
    S.betClock_eq hb (probeWagerInitial blank) (S.captureStep S.probeWagerAdvance)
      (S.probeWagerWeights Q)
      (fun s m a => (S.probeWagerWeights_pos hb Q hp s m a).le)
      (S.probeWagerWeights_sum hb Q hp) x n
  have hc : (G.positionState n).val = n :=
    (S.initial_clock_positions hb (probeWagerInitial blank)
      (S.captureStep S.probeWagerAdvance) (S.probeWagerWeights Q)
      (fun s m a => (S.probeWagerWeights_pos hb Q hp s m a).le)
      (S.probeWagerWeights_sum hb Q hp) n hn).1
  exact (congrArg Fin.val he).trans hc

/-- The earlier-track context at cycle v. -/
def probeWagerContext (x : ℕ → Fin b) (v : ℕ) : ProbeBuffer b k d :=
  fun i j => x (S.offset i + v * S.stride i + j.val)

/-- The target word starts after the d capture phases. -/
def probeWagerTarget (x : ℕ → Fin b) (v : ℕ) : Fin d → Fin b :=
  fun j => x (S.warmup + v * S.period + d + j.val)

/-- The entire slower context has been recorded at each target wager. -/
theorem probeWager_context (x : ℕ → Fin b) (v u : ℕ)
    (hstride : ∀ i, d ≤ S.stride i) (hdu : d ≤ u) (hu : u < S.period) :
    ((S.probeWagerMachine hb blank Q hp).betState x
      (S.warmup + v * S.period + u)).2.1 = S.probeWagerContext x v :=
  S.captured_window hb (probeWagerInitial blank) S.probeWagerAdvance
    (S.probeWagerWeights Q)
    (fun s m a => (S.probeWagerWeights_pos hb Q hp s m a).le)
    (S.probeWagerWeights_sum hb Q hp) hstride x v u hdu hu

/-- At the j-th target position, only the first j target letters are
in the target memory. The reset immediately before the target
interval removes dependence on the preceding cycle. -/
theorem probeWager_memory (hd : 0 < d) (hperiod : d + d ≤ S.period)
    (x : ℕ → Fin b) (v j : ℕ) (hj : j ≤ d) :
    ((S.probeWagerMachine hb blank Q hp).betState x
      (S.warmup + v * S.period + d + j)).2.2.val =
      prefixList (fun i => x (S.warmup + v * S.period + d + i)) j := by
  classical
  let G := S.probeWagerMachine hb blank Q hp
  let B := S.warmup + v * S.period
  let z := fun i : ℕ => x (B + d + i)
  change (G.betState x (B + d + j)).2.2.val = prefixList z j
  induction j with
  | zero =>
      change (G.betState x (B + d)).2.2.val = prefixList z 0
      have hu : d - 1 < S.period := by omega
      have hc : (G.betState x (B + (d - 1))).1.val = S.warmup + (d - 1) :=
        S.probeWager_clock_phase hb blank Q hp x v (d - 1) hu
      have hnot : ¬ S.probeWagerActive d (G.betState x (B + (d - 1))).1 := by
        unfold probeWagerActive
        rw [hc]
        omega
      have hn : B + d = (B + (d - 1)) + 1 := by omega
      calc
        (G.betState x (B + d)).2.2.val =
            (G.betState x ((B + (d - 1)) + 1)).2.2.val :=
          congrArg (fun n : ℕ => (G.betState x n).2.2.val) hn
        _ = [] := by
          change (S.probeWagerAdvance (G.betState x (B + (d - 1))).1
            (G.betState x (B + (d - 1))).2
            (fun i => x (G.position (B + (d - 1)) i)) (x (B + (d - 1)))).val = []
          unfold probeWagerAdvance
          exact congrArg (fun w : ResetMemory (Fin b) (d + 1) => w.val) (ite_eq_right hnot)
        _ = prefixList z 0 := (prefix_zero z).symm
  | succ j ih =>
      have hj' : j < d := by omega
      have hmem := ih hj'.le
      have hu : d + j < S.period := by omega
      have hc : (G.betState x (B + d + j)).1.val = S.warmup + (d + j) := by
        have h := S.probeWager_clock_phase hb blank Q hp x v (d + j) hu
        change (G.betState x (B + (d + j))).1.val = _ at h
        rw [← Nat.add_assoc] at h
        exact h
      have ha : S.probeWagerActive d (G.betState x (B + d + j)).1 := by
        unfold probeWagerActive
        rw [hc]
        omega
      have hs : ((G.betState x (B + d + j)).2.2.val ++ [x (B + d + j)]).length <
          d + 1 := by
        rw [hmem, List.length_append, List.length_singleton, prefix_length]
        omega
      rw [AdaptiveMultiheadGambler.prefixList_snoc' z j]
      change (S.probeWagerAdvance (G.betState x (B + d + j)).1
        (G.betState x (B + d + j)).2
        (fun i => x (G.position (B + d + j) i)) (x (B + d + j))).val =
          prefixList z j ++ [z j]
      unfold probeWagerAdvance
      calc
        _ = (resetMemoryStep (Nat.succ_pos d) (G.betState x (B + d + j)).2.2
            (x (B + d + j))).val :=
          congrArg (fun w : ResetMemory (Fin b) (d + 1) => w.val) (ite_eq_left ha)
        _ = (G.betState x (B + d + j)).2.2.val ++ [x (B + d + j)] := by
          unfold resetMemoryStep
          exact congrArg (fun w : ResetMemory (Fin b) (d + 1) => w.val)
            (dite_eq_left hs)
        _ = _ := congrArg (fun u : List (Fin b) => u ++ [z j]) hmem

private theorem probeWager_unit_of_inactive (x : ℕ → Fin b) (n : ℕ)
    (ha : ¬ S.probeWagerActive d
      ((S.probeWagerMachine hb blank Q hp).betState x n).1) :
    (S.probeWagerMachine hb blank Q hp).factor
      ((S.probeWagerMachine hb blank Q hp).betState x n) (x n) = 1 := by
  classical
  change (Fintype.card (Fin b) : ℝ) *
    (S.probeWagerWeights Q ((S.probeWagerMachine hb blank Q hp).betState x n).1
      ((S.probeWagerMachine hb blank Q hp).betState x n).2 (x n) : ℝ) = 1
  simp only [probeWagerWeights, ite_eq_right ha, Fintype.card_fin, Rat.cast_inv,
    Rat.cast_natCast]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (show b ≠ 0 by omega))

/-- Warmup wagers have multiplier one. -/
theorem probeWager_initial_factor (x : ℕ → Fin b) (n : ℕ) (hn : n < S.warmup) :
    (S.probeWagerMachine hb blank Q hp).factor
      ((S.probeWagerMachine hb blank Q hp).betState x n) (x n) = 1 := by
  apply S.probeWager_unit_of_inactive hb blank Q hp x n
  unfold probeWagerActive
  rw [S.probeWager_clock_initial hb blank Q hp x n hn.le]
  omega

/-- Non-target phases have multiplier one, including every capture step. -/
theorem probeWager_off_factor (x : ℕ → Fin b) (v u : ℕ)
    (hu : u < S.period) (hoff : u < d ∨ d + d ≤ u) :
    (S.probeWagerMachine hb blank Q hp).factor
      ((S.probeWagerMachine hb blank Q hp).betState x
        (S.warmup + v * S.period + u)) (x (S.warmup + v * S.period + u)) = 1 := by
  apply S.probeWager_unit_of_inactive hb blank Q hp
  unfold probeWagerActive
  rw [S.probeWager_clock_phase hb blank Q hp x v u hu]
  omega

/-- At every target step the actual multiplier is the conditional
cylinder ratio times the physical alphabet size. -/
theorem probeWager_target_factor (hd : 0 < d) (hperiod : d + d ≤ S.period)
    (hstride : ∀ i, d ≤ S.stride i) (x : ℕ → Fin b) (v j : ℕ) (hj : j < d) :
    let B := S.warmup + v * S.period
    let z := fun i : ℕ => x (B + d + i)
    let G := S.probeWagerMachine hb blank Q hp
    G.factor (G.betState x (B + d + j)) (z j) =
      (b : ℝ) * ((affineConditionalMass Q (S.probeWagerContext x v)
        (prefixList z (j + 1)) : ℝ) /
        (affineConditionalMass Q (S.probeWagerContext x v)
          (prefixList z j) : ℝ)) := by
  classical
  dsimp only
  let G := S.probeWagerMachine hb blank Q hp
  let B := S.warmup + v * S.period
  let z := fun i : ℕ => x (B + d + i)
  have hu : d + j < S.period := by omega
  have hc : (G.betState x (B + d + j)).1.val = S.warmup + (d + j) := by
    have h := S.probeWager_clock_phase hb blank Q hp x v (d + j) hu
    change (G.betState x (B + (d + j))).1.val = _ at h
    rw [← Nat.add_assoc] at h
    exact h
  have ha : S.probeWagerActive d (G.betState x (B + d + j)).1 := by
    unfold probeWagerActive
    rw [hc]
    omega
  have hm : (G.betState x (B + d + j)).2.2.val = prefixList z j :=
    S.probeWager_memory hb blank Q hp hd hperiod x v j hj.le
  have hctx : (G.betState x (B + d + j)).2.1 = S.probeWagerContext x v := by
    have h := S.probeWager_context hb blank Q hp x v (d + j) hstride
      (Nat.le_add_right _ _) hu
    change (G.betState x (B + (d + j))).2.1 = _ at h
    rw [← Nat.add_assoc] at h
    exact h
  change (Fintype.card (Fin b) : ℝ) *
    (S.probeWagerWeights Q (G.betState x (B + d + j)).1
      (G.betState x (B + d + j)).2 (z j) : ℝ) = _
  have hlt : (prefixList z j).length < d := by rw [prefix_length]; exact hj
  simp only [probeWagerWeights, ite_eq_left ha, hctx, hm, affineConditionalWager,
    ite_eq_left hlt, Fintype.card_fin, Rat.cast_div]
  rw [AdaptiveMultiheadGambler.prefixList_snoc' z j]

/-- Unit multipliers preserve capital over an entire finite interval. -/
private theorem probeCapital_unit_interval {T R : Type*} [Fintype T] [Fintype R]
    (G : MultiheadGambler (Fin b) T R k) (x : ℕ → Fin b) (a m : ℕ)
    (H : ∀ j < m, G.factor (G.betState x (a + j)) (x (a + j)) = 1) :
    G.normalizedCapital x (a + m) = G.normalizedCapital x a := by
  induction m with
  | zero => rw [Nat.add_zero]
  | succ m ih =>
      have h := ih (fun j hj => H j (by omega))
      change G.normalizedCapital x (a + m) *
        G.factor (G.betState x (a + m)) (x (a + m)) = _
      rw [h, H m (Nat.lt_succ_self m), mul_one]

/-- The product of the first j target multipliers telescopes to the
mass of the recorded word, times the uniform normalization. -/
theorem probeWager_partial_capital (hd : 0 < d) (hperiod : d + d ≤ S.period)
    (hstride : ∀ i, d ≤ S.stride i) (hs : ∀ c, ∑ w, Q c w = 1)
    (x : ℕ → Fin b) (v j : ℕ) (hj : j ≤ d) :
    let B := S.warmup + v * S.period
    let z := fun i : ℕ => x (B + d + i)
    let G := S.probeWagerMachine hb blank Q hp
    G.normalizedCapital x (B + d + j) =
      G.normalizedCapital x (B + d) * (b : ℝ) ^ j *
        (affineConditionalMass Q (S.probeWagerContext x v) (prefixList z j) : ℝ) := by
  dsimp only
  let G := S.probeWagerMachine hb blank Q hp
  let B := S.warmup + v * S.period
  let z := fun i : ℕ => x (B + d + i)
  let C : ProbeBuffer b k d := S.probeWagerContext x v
  let m := fun i : ℕ => (affineConditionalMass Q C (prefixList z i) : ℝ)
  change G.normalizedCapital x (B + d + j) =
    G.normalizedCapital x (B + d) * (b : ℝ) ^ j * m j
  induction j with
  | zero =>
      have hm : m 0 = 1 := by
        change (affineConditionalMass Q C (prefixList z 0) : ℝ) = 1
        rw [prefix_zero, affineConditionalMass_empty Q C hs, Rat.cast_one]
      change G.normalizedCapital x (B + d) =
        G.normalizedCapital x (B + d) * (b : ℝ) ^ (0 : ℕ) * m 0
      simp only [pow_zero, hm, mul_one]
  | succ j ih =>
      have hj' : j < d := by omega
      have hf : G.factor (G.betState x (B + d + j)) (z j) =
          (b : ℝ) * (m (j + 1) / m j) :=
        S.probeWager_target_factor hb blank Q hp hd hperiod hstride x v j hj'
      have hmpos : 0 < m j := by
        change (0 : ℝ) < (affineConditionalMass Q C (prefixList z j) : ℝ)
        exact_mod_cast affineConditionalMass_pos hb Q hp C (prefixList z j)
          (by rw [prefix_length]; exact hj'.le)
      change G.normalizedCapital x (B + d + j) *
        G.factor (G.betState x (B + d + j)) (z j) = _
      rw [ih hj'.le, hf]
      calc
        _ = (G.normalizedCapital x (B + d) * (b : ℝ) ^ j * (b : ℝ)) *
            ((m (j + 1) / m j) * m j) := by ring
        _ = _ := by
          rw [div_mul_cancel₀ _ hmpos.ne', pow_succ]
          exact congrArg (fun a : ℝ => a * m (j + 1))
            (mul_assoc (G.normalizedCapital x (B + d)) ((b : ℝ) ^ j) (b : ℝ))

/-- At the start of the first cycle the capital is exactly one. -/
theorem probeWager_warmup_capital (x : ℕ → Fin b) :
    (S.probeWagerMachine hb blank Q hp).normalizedCapital x S.warmup = 1 := by
  let G := S.probeWagerMachine hb blank Q hp
  have he := probeCapital_unit_interval G x 0 S.warmup (fun j hj => by
    simpa only [Nat.zero_add] using S.probeWager_initial_factor hb blank Q hp x j hj)
  rw [Nat.zero_add] at he
  exact he

/-- The cycle multiplier is precisely b^d times the rational probability
of the target block conditioned on the captured context. -/
theorem probeWager_cycle_capital (hd : 0 < d) (hperiod : d + d ≤ S.period)
    (hstride : ∀ i, d ≤ S.stride i) (hs : ∀ c, ∑ w, Q c w = 1)
    (x : ℕ → Fin b) (v : ℕ) :
    let G := S.probeWagerMachine hb blank Q hp
    G.normalizedCapital x (S.warmup + (v + 1) * S.period) =
      G.normalizedCapital x (S.warmup + v * S.period) *
        ((b : ℝ) ^ d * (Q (S.probeWagerContext x v) (S.probeWagerTarget x v) : ℝ)) := by
  dsimp only
  let G := S.probeWagerMachine hb blank Q hp
  let B := S.warmup + v * S.period
  have hpre : G.normalizedCapital x (B + d) = G.normalizedCapital x B :=
    probeCapital_unit_interval G x B d (fun j hj =>
      S.probeWager_off_factor hb blank Q hp x v j (by omega) (Or.inl hj))
  have hpost : G.normalizedCapital x ((B + d + d) + (S.period - (d + d))) =
      G.normalizedCapital x (B + d + d) := by
    apply probeCapital_unit_interval G x (B + d + d) (S.period - (d + d))
    intro j hj
    have H := S.probeWager_off_factor hb blank Q hp x v (d + d + j)
      (by omega) (Or.inr (Nat.le_add_right _ _))
    change G.factor (G.betState x (B + (d + d + j))) (x (B + (d + d + j))) = 1 at H
    simpa only [← Nat.add_assoc] using H
  have hlen : (B + d + d) + (S.period - (d + d)) =
      S.warmup + (v + 1) * S.period := by
    dsimp only [B]
    rw [Nat.succ_mul]
    omega
  have htarget := S.probeWager_partial_capital hb blank Q hp hd hperiod hstride hs x v d le_rfl
  change G.normalizedCapital x (B + d + d) =
    G.normalizedCapital x (B + d) * (b : ℝ) ^ d *
      (affineConditionalMass Q (S.probeWagerContext x v)
        (List.ofFn (S.probeWagerTarget x v)) : ℝ) at htarget
  rw [affineConditionalMass_full, hpre] at htarget
  change G.normalizedCapital x (S.warmup + (v + 1) * S.period) = _
  rw [← hlen, hpost, htarget, mul_assoc]

/-- The log capital at each boundary is the sum of the conditional
block scores on all completed cycles. Strict positivity of the
conditional law excludes any absorbing-zero issue. -/
theorem probeWager_log_capital (hd : 0 < d) (hperiod : d + d ≤ S.period)
    (hstride : ∀ i, d ≤ S.stride i) (hs : ∀ c, ∑ w, Q c w = 1)
    (x : ℕ → Fin b) (v : ℕ) :
    let G := S.probeWagerMachine hb blank Q hp
    0 < G.normalizedCapital x (S.warmup + v * S.period) ∧
      Real.log (G.normalizedCapital x (S.warmup + v * S.period)) =
        ∑ j ∈ Finset.range v,
          Real.log ((b : ℝ) ^ d *
            (Q (S.probeWagerContext x j) (S.probeWagerTarget x j) : ℝ)) := by
  dsimp only
  let G := S.probeWagerMachine hb blank Q hp
  let score := fun j : ℕ => (b : ℝ) ^ d *
    (Q (S.probeWagerContext x j) (S.probeWagerTarget x j) : ℝ)
  change 0 < G.normalizedCapital x (S.warmup + v * S.period) ∧
    Real.log (G.normalizedCapital x (S.warmup + v * S.period)) =
      ∑ j ∈ Finset.range v, Real.log (score j)
  induction v with
  | zero =>
      have htime : S.warmup + 0 * S.period = S.warmup := by simp
      have hcap : G.normalizedCapital x (S.warmup + 0 * S.period) = 1 :=
        (congrArg (G.normalizedCapital x) htime).trans
          (S.probeWager_warmup_capital hb blank Q hp x)
      refine ⟨?_, ?_⟩
      · rw [hcap]
        exact zero_lt_one
      · calc
          _ = Real.log 1 := congrArg Real.log hcap
          _ = _ := by simp
  | succ v ih =>
      have hq : (0 : ℝ) < Q (S.probeWagerContext x v) (S.probeWagerTarget x v) := by
        exact_mod_cast hp (S.probeWagerContext x v) (S.probeWagerTarget x v)
      have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      have hpos : 0 < score v := mul_pos (pow_pos hbpos _) hq
      have he : G.normalizedCapital x (S.warmup + (v + 1) * S.period) =
          G.normalizedCapital x (S.warmup + v * S.period) * score v :=
        S.probeWager_cycle_capital hb blank Q hp hd hperiod hstride hs x v
      rw [he]
      refine ⟨mul_pos ih.1 hpos, ?_⟩
      rw [Real.log_mul ih.1.ne' hpos.ne', ih.2, Finset.sum_range_succ]

/-- A positive cofinal average of the completed target scores yields
the exact exponential-gain predicate for the actual probe machine. -/
theorem probeWager_exponentialGain (hd : 0 < d) (hperiod : d + d ≤ S.period)
    (hstride : ∀ i, d ≤ S.stride i) (hs : ∀ c, ∑ w, Q c w = 1)
    (x : ℕ → Fin b) (g : ℝ) (hg : 0 < g)
    (H : ∀ M : ℕ, ∃ v ≥ M,
      g * (v : ℝ) ≤ ∑ j ∈ Finset.range v,
        Real.log ((b : ℝ) ^ d *
          (Q (S.probeWagerContext x j) (S.probeWagerTarget x j) : ℝ))) :
    ExponentialGain ((S.probeWagerMachine hb blank Q hp).normalizedCapital x) := by
  apply exponentialGain_of_affine_log_rate _ S.warmup S.period S.period_pos g hg
  intro M
  obtain ⟨v, hv, hscore⟩ := H M
  have he := S.probeWager_log_capital hb blank Q hp hd hperiod hstride hs x v
  exact ⟨v, hv, he.1, hscore.trans_eq he.2.symm⟩

end Capital
end AffineProbeSchedule

end
end Agafonov.Algthermo
