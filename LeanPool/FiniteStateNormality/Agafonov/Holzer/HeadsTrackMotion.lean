/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsTrackClock

/-!
# Heads to logspace: head motion

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  Selection of an
enabled action and the register updates that move the simulated heads.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

noncomputable section

variable {k q : ℕ}

/-- Serialize a simultaneous motion by replacing only the already
processed head coordinates. The action remains in finite control. -/
def headsMotionReg {n : ℕ} (r : HeadsRegister k q → ℕ)
    (h : HolzerConfig k q n) (j : ℕ) : HeadsRegister k q → ℕ
  | .pos i => if i.val < j then (h.pos i).val else r (.pos i)
  | t => r t

theorem headsMotionReg_zero {n : ℕ} (r : HeadsRegister k q → ℕ)
    (h : HolzerConfig k q n) :
    headsMotionReg r h 0 = r := by
  funext t
  cases t <;> simp [headsMotionReg]

theorem headsMotionReg_value {n : ℕ} (r : HeadsRegister k q → ℕ)
    (h : HolzerConfig k q n) (i : Fin k) :
    headsMotionReg r h i.val (.pos i) = r (.pos i) := by
  simp [headsMotionReg]

theorem headsMotionReg_done {n : ℕ} (r : HeadsRegister k q → ℕ)
    (h : HolzerConfig k q n) (i : Fin k) :
    headsMotionReg r h k (.pos i) = (h.pos i).val := by
  simp [headsMotionReg, i.isLt]

theorem headsMotionReg_update {n : ℕ} (r : HeadsRegister k q → ℕ)
    (h : HolzerConfig k q n) (i : Fin k) :
    Function.update (headsMotionReg r h i.val) (.pos i) (h.pos i).val =
      headsMotionReg r h (i.val + 1) := by
  funext t
  cases t with
  | pos u =>
      by_cases he : u = i
      · subst u
        rw [Function.update_self]
        simp [headsMotionReg]
      · have hn : u.val ≠ i.val := fun h => he (Fin.ext h)
        rw [Function.update_of_ne (by
          intro hh
          exact he (HeadsRegister.pos.inj hh))]
        change (if u.val < i.val then (h.pos u).val else r (.pos u)) =
          (if u.val < i.val + 1 then (h.pos u).val else r (.pos u))
        split_ifs <;> omega
  | temp => simp [headsMotionReg, Function.update]
  | count => simp [headsMotionReg, Function.update]
  | clk u => simp [headsMotionReg, Function.update]

theorem headsMotionReg_clock {n : ℕ} (A : ℕ) (r : HeadsRegister k q → ℕ)
    (h : HolzerConfig k q n) (j : ℕ) :
    headsClockValue A (headsMotionReg r h j) = headsClockValue A r := by
  unfold headsClockValue
  have hprefix (m : ℕ) :
      headsClockPrefix A (headsMotionReg r h j) m = headsClockPrefix A r m := by
    induction m with
    | zero => rfl
    | succ m ih =>
        have hd : headsDigit (headsMotionReg r h j) m = headsDigit r m := by
          unfold headsDigit
          split <;> rfl
        change headsClockPrefix A (headsMotionReg r h j) m +
          A ^ m * headsDigit (headsMotionReg r h j) m =
            headsClockPrefix A r m + A ^ m * headsDigit r m
        rw [ih, hd]
  exact hprefix _

/-- At the selected cursor the next value is the source action's
signed bounded displacement. In particular no wraparound occurs. -/
theorem heads_motion_tick (M : HolzerMachine Bool k q) (w : List Bool)
    (h d : HolzerConfig k q w.length) (a : HolzerAction k q)
    (hs : HolzerLocalStep M.instruction w h a d)
    (W : ℕ) (hfit : w.length + 2 ≤ 2 ^ W)
    (r : HeadsRegister k q → ℕ) (hr : ∀ i, r (.pos i) = (h.pos i).val)
    (j : Fin (k + 1)) (hj : j.val < k) :
    ∀ z, (headsTrackMachine M).Step w
      (headsAt (.moveHead a j) W (headsMotionReg r d j.val) 0) z ↔
      z = headsAt (.moveHead a (headsAdvance ⟨j.val, hj⟩)) W
        (headsMotionReg r d (j.val + 1)) 0 := by
  let i : Fin k := ⟨j.val, hj⟩
  let u := headsAdvance i
  let v := headsMotionReg r d j.val
  let l : HeadsLabel k q := .moveHead a u
  have hv : v (.pos i) = (h.pos i).val :=
    (headsMotionReg_value r d i).trans (hr i)
  have hup : Function.update v (.pos i) (d.pos i).val =
      headsMotionReg r d (j.val + 1) := headsMotionReg_update r d i
  have hb := (h.pos i).isLt
  have hd := (d.pos i).isLt
  have hm := hs.2.2 i
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hm
  intro z
  have hop : (headsTrackMachine M).op (headsAt (.moveHead a j) W v 0).label =
      (match a.2 i with
        | .left => .dec (.pos i) (fun _ => l)
        | .right => .inc (.pos i) (fun _ => l)
        | .stay => headsJump l) := by
    change headsTrackOp M (.moveHead a j) = _
    simp only [headsTrackOp, dite_eq_left hj]
    rfl
  change (headsTrackMachine M).Step w (headsAt (.moveHead a j) W v 0) z ↔ _
  cases he : a.2 i with
  | left =>
      have hm' : ((d.pos i).val : ℤ) = ((h.pos i).val : ℤ) + -1 := by
        simpa only [he, HolzerOffset] using hm
      have hp : 0 < (h.pos i).val := by omega
      have hlt : (h.pos i).val < 2 ^ W := by omega
      have heq : (h.pos i).val - 1 = (d.pos i).val := by omega
      rw [he] at hop
      rw [TrackMachine.Step, hop]
      change (z = headsAt l W (Function.update v (.pos i)
        ((v (.pos i) + (2 ^ W - 1)) % 2 ^ W)) 0) ↔ _
      rw [hv, heads_dec_value _ _ hp hlt, heq, hup]
  | right =>
      have hm' : ((d.pos i).val : ℤ) = ((h.pos i).val : ℤ) + 1 := by
        simpa only [he, HolzerOffset] using hm
      have heq : (h.pos i).val + 1 = (d.pos i).val := by omega
      have hlt : (h.pos i).val + 1 < 2 ^ W := by omega
      rw [he] at hop
      rw [TrackMachine.Step, hop]
      change (z = headsAt l W (Function.update v (.pos i)
        ((v (.pos i) + 1) % 2 ^ W)) 0) ↔ _
      rw [hv, Nat.mod_eq_of_lt hlt, heq, hup]
  | stay =>
      have hm' : ((d.pos i).val : ℤ) = ((h.pos i).val : ℤ) + 0 := by
        simpa only [he, HolzerOffset] using hm
      have heq : (d.pos i).val = v (.pos i) := by omega
      have hreg : v = headsMotionReg r d (j.val + 1) := by
        rw [← hup, heq, Function.update_eq_self]
      rw [he] at hop
      rw [TrackMachine.Step, hop]
      change (z = headsAt l W v 0) ↔ _
      rw [hreg]

theorem heads_motion_chain (M : HolzerMachine Bool k q) (w : List Bool)
    (h d : HolzerConfig k q w.length) (a : HolzerAction k q)
    (hs : HolzerLocalStep M.instruction w h a d)
    (W : ℕ) (hfit : w.length + 2 ≤ 2 ^ W)
    (r : HeadsRegister k q → ℕ) (hr : ∀ i, r (.pos i) = (h.pos i).val)
    (j : Fin (k + 1)) :
    HeadsChain M w (k - j.val + 1)
      (headsAt (.moveHead a j) W (headsMotionReg r d j.val) 0)
      (headsAt (.ready d.state) W (headsMotionReg r d k) 0) := by
  have hloop : ∀ m : ℕ, ∀ j : Fin (k + 1), k - j.val = m →
      HeadsChain M w (m + 1)
        (headsAt (.moveHead a j) W (headsMotionReg r d j.val) 0)
        (headsAt (.ready d.state) W (headsMotionReg r d k) 0) := by
    intro m
    induction m with
    | zero =>
        intro j hj
        have hjk : j.val = k := by have hh := j.isLt; omega
        have hn : ¬ j.val < k := by omega
        have hop : headsTrackOp M (.moveHead a j) = headsJump (.ready d.state) := by
          simp only [headsTrackOp, dite_eq_right hn, hs.2.1]
        apply headsChain_one
        intro z
        have hreg : headsMotionReg r d j.val = headsMotionReg r d k :=
          congrArg (headsMotionReg r d) hjk
        rw [hreg]
        exact heads_jump_step M w _ _ _ _ _ (Nat.zero_le _) hop z
    | succ m ih =>
        intro j hj
        have hjk : j.val < k := by omega
        let i : Fin k := ⟨j.val, hjk⟩
        let u := headsAdvance i
        have hu : k - u.val = m := by
          change k - (j.val + 1) = m
          omega
        exact .more (heads_motion_tick M w h d a hs W hfit r hr j hjk)
          (ih u hu)
  exact hloop _ j rfl


end

end Agafonov.Holzer.Logspace
