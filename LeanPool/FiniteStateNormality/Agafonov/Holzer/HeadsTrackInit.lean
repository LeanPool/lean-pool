/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsTrackPaths

/-!
# Heads to logspace: initialization of the numeric track machine

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  The length scan
with carry extension, the rewind and the position initialization reach the
ready checkpoint with the common width of the input.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

noncomputable section

variable {k q : ℕ}

/-- A positive-width representation of a partial input length. -/
def headsBits (j : ℕ) : ℕ := Nat.log 2 j + 1

theorem headsBits_fit (j : ℕ) : j < 2 ^ headsBits j :=
  Nat.lt_pow_succ_log_self (by decide) j

theorem headsBits_carry (j : ℕ) (h : j + 1 = 2 ^ headsBits j) :
    headsBits (j + 1) = headsBits j + 1 := by
  unfold headsBits
  rw [h, Nat.log_pow (by decide : 1 < (2 : ℕ))]
  rfl

theorem headsBits_nocarry (j : ℕ) (h : j + 1 < 2 ^ headsBits j) :
    headsBits (j + 1) = headsBits j := by
  have hlow : 2 ^ Nat.log 2 j ≤ j + 1 := Nat.pow_log_le_add_one 2 j
  have he := Nat.log_eq_of_pow_le_of_lt_pow hlow h
  unfold headsBits
  rw [he]

/-- Register contents during setup, including the scan counters. -/
def headsInitReg (j b : ℕ) : HeadsRegister k q → ℕ
  | .pos i => if i.val < j then 1 else 0
  | .count => b
  | _ => 0

theorem headsInitReg_count (j b u : ℕ) :
    Function.update (headsInitReg (k := k) (q := q) j b) .count u =
      headsInitReg j u := by
  funext t
  cases t <;> simp [headsInitReg, Function.update]

theorem headsInitReg_pos (i : Fin k) (b : ℕ) :
    Function.update (headsInitReg (k := k) (q := q) i.val b) (.pos i) 1 =
      headsInitReg (i.val + 1) b := by
  funext t
  cases t with
  | pos u =>
      by_cases he : u = i
      · subst u
        rw [Function.update_self]
        simp [headsInitReg]
      · have hn : u.val ≠ i.val := fun h => he (Fin.ext h)
        rw [Function.update_of_ne (by
          intro h
          exact he (HeadsRegister.pos.inj h))]
        change (if u.val < i.val then 1 else 0) =
          (if u.val < i.val + 1 then 1 else 0)
        split_ifs <;> omega
  | temp => simp [headsInitReg, Function.update]
  | count => simp [headsInitReg, Function.update]
  | clk u => simp [headsInitReg, Function.update]

/-- Configuration at a given point in the input-length scan. -/
def headsCountCfg (j : ℕ) : HeadsConfig k q :=
  headsAt .lengthScan (headsBits j) (headsInitReg 0 j) j

theorem headsCount_initial (M : HolzerMachine Bool k q) :
    (headsTrackMachine M).initial = headsCountCfg 0 := by
  have he : (headsInitReg (k := k) (q := q) 0 0) = fun _ => 0 := by
    funext t
    cases t <;> simp [headsInitReg]
  change headsAt .lengthScan 1 (fun _ => 0) 0 =
    headsAt .lengthScan (headsBits 0) (headsInitReg 0 0) 0
  rw [he]
  simp [headsBits]

private theorem heads_count_sense (M : HolzerMachine Bool k q)
    (w : List Bool) (j : ℕ) (hj : j < w.length + 1) :
    ∀ z, (headsTrackMachine M).Step w (headsCountCfg j) z ↔
      z = headsAt .countInc (headsBits j) (headsInitReg 0 j) (j + 1) := by
  intro z
  have hn : readInput w j ≠ .rightEnd := fun h =>
    (Nat.ne_of_lt hj) ((heads_read_right w j hj.le).mp h)
  have hop : (headsTrackMachine M).op (headsCountCfg j).label =
      .sense (fun | .rightEnd => (.stay, .rewind) | _ => (.right, .countInc)) :=
    rfl
  refine (heads_sense_step M w .lengthScan (headsBits j) j (headsInitReg 0 j)
    (fun | .rightEnd => (.stay, .rewind) | _ => (.right, .countInc)) rfl z).trans ?_
  cases he : readInput w j with
  | rightEnd => exact (hn he).elim
  | leftEnd =>
      simp only [Move.apply]
      rw [Nat.min_eq_left (by omega : j + 1 ≤ w.length + 1)]
  | bit b =>
      simp only [Move.apply]
      rw [Nat.min_eq_left (by omega : j + 1 ≤ w.length + 1)]

/-- One unit of the length scan, with the carry branch explicitly
performing the width extension on the zeroed count track. -/
theorem heads_count_tick (M : HolzerMachine Bool k q) (w : List Bool)
    (j : ℕ) (hj : j < w.length + 1) :
    ∃ t ≤ 3, HeadsChain M w t (headsCountCfg j) (headsCountCfg (j + 1)) := by
  have hfit := headsBits_fit j
  have hstep := heads_count_sense M w j hj
  let v := headsBits j
  let x : HeadsConfig k q := headsAt .countInc v (headsInitReg 0 j) (j + 1)
  have hx : ∀ z, (headsTrackMachine M).Step w (headsCountCfg j) z ↔ z = x := hstep
  by_cases hc : j + 1 = 2 ^ v
  · let y : HeadsConfig k q := headsAt .countGrow v (headsInitReg 0 0) (j + 1)
    have hy : ∀ z, (headsTrackMachine M).Step w x z ↔ z = y := by
      intro z
      have hop : (headsTrackMachine M).op x.label =
          .inc .count (fun b => if b then .countGrow else .lengthScan) := rfl
      rw [TrackMachine.Step, hop]
      change (z = headsAt (if decide (j + 1 = 2 ^ v) then .countGrow else .lengthScan)
        v (Function.update (headsInitReg 0 j) .count ((j + 1) % 2 ^ v))
        (j + 1)) ↔ z = y
      simp only [hc, decide_true, ite_true, Nat.mod_self, headsInitReg_count, y]
    have hz : ∀ z, (headsTrackMachine M).Step w y z ↔ z = headsCountCfg (j + 1) := by
      intro z
      have hop : (headsTrackMachine M).op y.label = .extend .count .lengthScan := rfl
      rw [TrackMachine.Step, hop]
      change (z = headsAt .lengthScan (v + 1)
        (Function.update (headsInitReg 0 0) .count (0 + 2 ^ v)) (j + 1)) ↔
          z = headsAt .lengthScan (headsBits (j + 1)) (headsInitReg 0 (j + 1)) (j + 1)
      rw [Nat.zero_add, headsInitReg_count, headsBits_carry j hc, ← hc]
    exact ⟨3, le_rfl, .more hx (.more hy (.more hz (.done _)))⟩
  · have hlt : j + 1 < 2 ^ v := by
      change j < 2 ^ v at hfit
      omega
    have hy : ∀ z, (headsTrackMachine M).Step w x z ↔ z = headsCountCfg (j + 1) := by
      intro z
      have hop : (headsTrackMachine M).op x.label =
          .inc .count (fun b => if b then .countGrow else .lengthScan) := rfl
      rw [TrackMachine.Step, hop]
      change (z = headsAt (if decide (j + 1 = 2 ^ v) then .countGrow else .lengthScan)
        v (Function.update (headsInitReg 0 j) .count ((j + 1) % 2 ^ v)) (j + 1)) ↔
          z = headsAt .lengthScan (headsBits (j + 1)) (headsInitReg 0 (j + 1)) (j + 1)
      simp only [hc, decide_false, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt hlt,
        headsInitReg_count, headsBits_nocarry j hlt, v]
    exact ⟨2, by decide, .more hx (.more hy (.done _))⟩

theorem heads_count_chain (M : HolzerMachine Bool k q) (w : List Bool)
    (j : ℕ) (hj : j ≤ w.length + 1) :
    ∃ t ≤ 3 * j, HeadsChain M w t (headsCountCfg 0) (headsCountCfg j) := by
  induction j with
  | zero => exact ⟨0, Nat.zero_le _, .done _⟩
  | succ j ih =>
      obtain ⟨u, hu, hpath⟩ := ih (by omega)
      obtain ⟨v, hv, hstep⟩ := heads_count_tick M w j (by omega)
      exact ⟨u + v, by omega, headsChain_append M w hpath hstep⟩

private theorem heads_count_stop (M : HolzerMachine Bool k q) (w : List Bool) :
    HeadsChain M w 1 (headsCountCfg (w.length + 1))
      (headsAt .rewind (headsWidth w.length) (headsInitReg 0 (w.length + 1))
        (w.length + 1)) := by
  apply headsChain_one
  intro z
  have hop : (headsTrackMachine M).op (headsCountCfg (w.length + 1)).label =
      .sense (fun | .rightEnd => (.stay, .rewind) | _ => (.right, .countInc)) := rfl
  rw [TrackMachine.Step, hop]
  have hright : readInput w (w.length + 1) = .rightEnd :=
    (heads_read_right w _ le_rfl).mpr rfl
  let f : InputSymbol → Move × HeadsLabel k q := fun
    | .rightEnd => (.stay, .rewind)
    | _ => (.right, .countInc)
  change (z = headsAt (f (readInput w (w.length + 1))).2
    (headsWidth w.length) (headsInitReg 0 (w.length + 1))
    (min ((f (readInput w (w.length + 1))).1.apply (w.length + 1))
      (w.length + 1))) ↔ _
  rw [hright]
  change z = headsAt .rewind (headsWidth w.length) (headsInitReg 0 (w.length + 1))
      (min (w.length + 1) (w.length + 1)) ↔ _
  rw [Nat.min_self]

/-- The position initialization visits each head index exactly once. -/
theorem heads_init_positions (M : HolzerMachine Bool k q) (w : List Bool)
    (j : Fin (k + 1)) :
    ∃ t ≤ k - j.val + 1,
      HeadsChain M w t
        (headsAt (.initPos j) (headsWidth w.length)
          (headsInitReg j.val (w.length + 1)) 0)
        (headsAt (.ready M.start) (headsWidth w.length)
          (headsInitReg k (w.length + 1)) 0) := by
  let C : Fin (k + 1) → HeadsConfig k q := fun j =>
    headsAt (.initPos j) (headsWidth w.length)
      (headsInitReg j.val (w.length + 1)) 0
  let D : HeadsConfig k q :=
    headsAt (.ready M.start) (headsWidth w.length) (headsInitReg k (w.length + 1)) 0
  change ∃ t ≤ k - j.val + 1, HeadsChain M w t (C j) D
  have hloop : ∀ m : ℕ, ∀ j : Fin (k + 1), k - j.val = m →
      ∃ t ≤ m + 1, HeadsChain M w t (C j) D := by
    intro m
    induction m with
    | zero =>
        intro j hj
        have hjk : j.val = k := by have h := j.isLt; omega
        have hn : ¬ j.val < k := by omega
        have hop : headsTrackOp M (.initPos j) = headsJump (.ready M.start) := by
          simp [headsTrackOp, hn]
        refine ⟨1, le_rfl, headsChain_one M w _ _ ?_⟩
        change ∀ z, (headsTrackMachine M).Step w
          (headsAt (.initPos j) (headsWidth w.length)
            (headsInitReg j.val (w.length + 1)) 0) z ↔ z = D
        have hreg : headsInitReg (k := k) (q := q) j.val (w.length + 1) =
            headsInitReg k (w.length + 1) := congrArg (fun n => headsInitReg n _) hjk
        rw [hreg]
        exact heads_jump_step M w _ _ _ _ _ (Nat.zero_le _) hop
    | succ m ih =>
        intro j hj
        have hjk : j.val < k := by omega
        let i : Fin k := ⟨j.val, hjk⟩
        let u := headsAdvance i
        have hu : k - u.val = m := by
          change k - (j.val + 1) = m
          omega
        obtain ⟨t, ht, hchain⟩ := ih u hu
        have hop : (headsTrackMachine M).op (C j).label =
            .inc (.pos i) (fun _ => .initPos u) := by
          change headsTrackOp M (.initPos j) = _
          simp only [headsTrackOp, dite_eq_left hjk]
          rfl
        have hs : ∀ z, (headsTrackMachine M).Step w (C j) z ↔ z = C u := by
          intro z
          rw [TrackMachine.Step, hop]
          have hzero : headsInitReg (k := k) (q := q) j.val (w.length + 1) (.pos i) = 0 := by
            change (if j.val < j.val then 1 else 0) = 0
            simp
          have hp : 1 < 2 ^ headsWidth w.length := by
            have h := headsRadix_bound w.length
            change w.length + 2 ≤ 2 ^ headsWidth w.length at h
            omega
          change (z = headsAt (.initPos u) (headsWidth w.length)
            (Function.update (headsInitReg (k := k) (q := q) j.val (w.length + 1)) (.pos i)
              ((headsInitReg (k := k) (q := q) j.val (w.length + 1) (.pos i) + 1) %
                2 ^ headsWidth w.length)) 0) ↔
              z = headsAt (.initPos u) (headsWidth w.length)
                (headsInitReg (j.val + 1) (w.length + 1)) 0
          rw [hzero, Nat.zero_add, Nat.mod_eq_of_lt hp]
          rw [show Function.update (headsInitReg (k := k) (q := q) j.val (w.length + 1))
              (.pos i) 1 = headsInitReg (j.val + 1) (w.length + 1) from
            headsInitReg_pos i _]
        exact ⟨t + 1, by omega, .more hs hchain⟩
  exact hloop _ j rfl

/-- A complete initialization chain. Width monotonicity bounds
every prefix by the width of its destination, including a pending carry. -/
theorem heads_initial_chain (M : HolzerMachine Bool k q) (w : List Bool) :
    ∃ t ≤ 4 * (w.length + 1) + k + 3,
      HeadsChain M w t (headsTrackMachine M).initial
        (headsAt (.ready M.start) (headsWidth w.length)
          (headsInitReg k (w.length + 1)) 0) := by
  obtain ⟨a, ha, hscan⟩ := heads_count_chain M w (w.length + 1) le_rfl
  have hstop := heads_count_stop M w
  have hrewind := heads_rewind_chain M w .rewind (.initPos (headsCursor k))
    (headsWidth w.length) (w.length + 1) (headsInitReg 0 (w.length + 1)) le_rfl rfl
  obtain ⟨b, hb, hpos⟩ := heads_init_positions M w (headsCursor k)
  have hb' : b ≤ k + 1 := by
    change b ≤ k - 0 + 1 at hb
    omega
  rw [headsCount_initial M]
  refine ⟨a + 1 + (w.length + 1 + 1) + b, by omega, ?_⟩
  exact headsChain_append M w
    (headsChain_append M w (headsChain_append M w hscan hstop) hrewind) hpos


end

end Agafonov.Holzer.Logspace
