/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsTrackInit

/-!
# Heads to logspace: reading the buffered view

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  The phase that
samples the input symbol under each simulated head into the control label.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

noncomputable section

variable {k q : ℕ}

/-- Modular decrement is ordinary predecessor on a positive digit. -/
theorem heads_dec_value (A x : ℕ) (hx : 0 < x) (hlt : x < A) :
    (x + (A - 1)) % A = x - 1 := by
  have he : x + (A - 1) = (x - 1) + A := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x - 1 < A)]

theorem heads_update_twice (r : HeadsRegister k q → ℕ)
    (t : HeadsRegister k q) (u v : ℕ) :
    Function.update (Function.update r t u) t v = Function.update r t v := by
  funext a
  by_cases he : a = t
  · subst a
    simp
  · simp [Function.update_of_ne he]

/-- Configuration during the scan to read the selected input head. -/
def headsReadCfg (s : Fin q) (i : Fin k) (v : HeadsView k)
    (W : ℕ) (r : HeadsRegister k q → ℕ) (p m : ℕ) : HeadsConfig k q :=
  headsAt (.readTest s i v) W (Function.update r .temp m) p

/-- A single nonzero countdown iteration consists of zero-test,
decrement, and right move. The address bound makes clipping inert. -/
theorem heads_read_tick (M : HolzerMachine Bool k q) (w : List Bool)
    (s : Fin q) (i : Fin k) (v : HeadsView k)
    (W : ℕ) (r : HeadsRegister k q → ℕ) (p m : ℕ)
    (hm : m + 1 < 2 ^ W) (hp : p + m + 1 ≤ w.length + 1) :
    HeadsChain M w 3 (headsReadCfg s i v W r p (m + 1))
      (headsReadCfg s i v W r (p + 1) m) := by
  let x : HeadsConfig k q :=
    headsAt (.readDec s i v) W (Function.update r .temp (m + 1)) p
  let y : HeadsConfig k q :=
    headsAt (.readMove s i v) W (Function.update r .temp m) p
  have hx : ∀ z, (headsTrackMachine M).Step w
      (headsReadCfg s i v W r p (m + 1)) z ↔ z = x := by
    intro z
    have hop : (headsTrackMachine M).op (headsReadCfg s i v W r p (m + 1)).label =
        .isZero .temp (fun b => if b then .readSample s i v else .readDec s i v) :=
      rfl
    rw [TrackMachine.Step, hop]
    change (z = headsAt
      (if decide (Function.update r .temp (m + 1) .temp = 0) then
        .readSample s i v else .readDec s i v)
      W (Function.update r .temp (m + 1)) p) ↔ z = x
    simp only [Function.update_self, Nat.succ_ne_zero, decide_false, Bool.false_eq_true,
      ite_false, x]
  have hy : ∀ z, (headsTrackMachine M).Step w x z ↔ z = y := by
    intro z
    have hop : (headsTrackMachine M).op x.label =
        .dec .temp (fun _ => .readMove s i v) := rfl
    rw [TrackMachine.Step, hop]
    change (z = headsAt (.readMove s i v) W
      (Function.update (Function.update r .temp (m + 1)) .temp
        ((Function.update r .temp (m + 1) .temp + (2 ^ W - 1)) % 2 ^ W)) p) ↔
          z = y
    rw [Function.update_self, heads_dec_value _ _ (Nat.succ_pos _) hm,
      Nat.succ_sub_one, heads_update_twice]
  have hz : ∀ z, (headsTrackMachine M).Step w y z ↔
      z = headsReadCfg s i v W r (p + 1) m := by
    intro z
    have hop : (headsTrackMachine M).op y.label =
        .sense (fun _ => (.right, .readTest s i v)) := rfl
    rw [TrackMachine.Step, hop]
    change (z = headsAt (.readTest s i v) W (Function.update r .temp m)
      (min (p + 1) (w.length + 1))) ↔ _
    rw [Nat.min_eq_left (by omega : p + 1 ≤ w.length + 1)]
    exact Iff.rfl
  exact .more hx (.more hy (.more hz (.done _)))

/-- When the countdown reaches zero the input head is exactly the
entry address plus the entry countdown. -/
theorem heads_read_countdown (M : HolzerMachine Bool k q) (w : List Bool)
    (s : Fin q) (i : Fin k) (v : HeadsView k)
    (W : ℕ) (r : HeadsRegister k q → ℕ) (m : ℕ) :
    ∀ p, m < 2 ^ W → p + m ≤ w.length + 1 →
      HeadsChain M w (3 * m + 1) (headsReadCfg s i v W r p m)
        (headsAt (.readSample s i v) W (Function.update r .temp 0) (p + m)) := by
  induction m with
  | zero =>
      intro p _hm _hp
      apply headsChain_one
      intro z
      have hop : (headsTrackMachine M).op (headsReadCfg s i v W r p 0).label =
          .isZero .temp (fun b => if b then .readSample s i v else .readDec s i v) :=
        rfl
      rw [TrackMachine.Step, hop]
      change (z = headsAt (if decide (Function.update r .temp 0 .temp = 0)
        then .readSample s i v else .readDec s i v) W
        (Function.update r .temp 0) p) ↔ _
      simp only [Function.update_self, decide_true, ite_true, Nat.add_zero]
  | succ m ih =>
      intro p hm hp
      have hstep := heads_read_tick M w s i v W r p m hm (by omega)
      have hrest := ih (p + 1) (by omega) (by omega)
      have h := headsChain_append M w hstep hrest
      have ht : 3 + (3 * m + 1) = 3 * (m + 1) + 1 := by omega
      have haddr : p + 1 + m = p + (m + 1) := by omega
      rw [ht, haddr] at h
      exact h

theorem heads_read_sample (M : HolzerMachine Bool k q) (w : List Bool)
    (s : Fin q) (i : Fin k) (v : HeadsView k)
    (W : ℕ) (r : HeadsRegister k q → ℕ) (p : ℕ)
    (hp : p ≤ w.length + 1) :
    HeadsChain M w 1 (headsAt (.readSample s i v) W r p)
      (headsAt (.readBack s i (Function.update v i (readInput w p))) W r p) := by
  apply headsChain_one
  intro z
  have hop : (headsTrackMachine M).op (headsAt (.readSample s i v) W r p).label =
      .sense (fun b => (.stay, .readBack s i (Function.update v i b))) := rfl
  rw [TrackMachine.Step, hop]
  change (z = headsAt (.readBack s i (Function.update v i (readInput w p)))
    W r (min p (w.length + 1))) ↔ _
  rw [Nat.min_eq_left hp]

/-- Reading one head takes at most four transitions per input
position, plus four entry/exit transitions. The position track is
not changed, and the temporary register is restored to zero. -/
theorem heads_read_one (M : HolzerMachine Bool k q) (w : List Bool)
    (s : Fin q) (j : Fin (k + 1)) (hj : j.val < k) (v : HeadsView k)
    (W : ℕ) (r : HeadsRegister k q → ℕ)
    (hr : r .temp = 0) (hfit : w.length + 2 ≤ 2 ^ W)
    (hpos : r (.pos ⟨j.val, hj⟩) ≤ w.length + 1) :
    ∃ t ≤ 4 * (w.length + 1) + 4,
      HeadsChain M w t (headsAt (.readPos s j v) W r 0)
        (headsAt (.readPos s (headsAdvance ⟨j.val, hj⟩)
          (Function.update v ⟨j.val, hj⟩ (readInput w (r (.pos ⟨j.val, hj⟩))))) W r 0) := by
  let i : Fin k := ⟨j.val, hj⟩
  let p := r (.pos i)
  let u := Function.update v i (readInput w p)
  have hcopy : HeadsChain M w 1 (headsAt (.readPos s j v) W r 0)
      (headsReadCfg s i v W r 0 p) := by
    apply headsChain_one
    intro z
    have hop : (headsTrackMachine M).op (headsAt (.readPos s j v) W r 0).label =
        .copy (.pos i) .temp (.readTest s i v) := by
      change headsTrackOp M (.readPos s j v) = _
      simp only [headsTrackOp, dite_eq_left hj]
      rfl
    rw [TrackMachine.Step, hop]
    rfl
  have htemp : Function.update r .temp 0 = r := by
    rw [← hr]
    exact Function.update_eq_self _ _
  have hpos' : p ≤ w.length + 1 := hpos
  have hcount := heads_read_countdown M w s i v W r p 0 (by omega) (by omega)
  rw [Nat.zero_add, htemp] at hcount
  have hs := heads_read_sample M w s i v W r p hpos
  have hb := heads_rewind_chain M w (.readBack s i u)
    (.readPos s (headsAdvance i) u) W p r hpos rfl
  refine ⟨1 + (3 * p + 1) + 1 + (p + 1), by omega, ?_⟩
  exact headsChain_append M w (headsChain_append M w
    (headsChain_append M w hcopy hcount) hs) hb

/-- All head observations are accumulated in a finite tuple.
Only the prefix already read is constrained at an internal cursor. -/
theorem heads_read_all (M : HolzerMachine Bool k q) (w : List Bool)
    (s : Fin q) (W : ℕ) (r : HeadsRegister k q → ℕ)
    (hr : r .temp = 0) (hfit : w.length + 2 ≤ 2 ^ W)
    (hpos : ∀ i, r (.pos i) ≤ w.length + 1)
    (j : Fin (k + 1)) (v : HeadsView k)
    (hv : ∀ i : Fin k, i.val < j.val → v i = readInput w (r (.pos i))) :
    ∃ t ≤ (k - j.val) * (4 * (w.length + 1) + 4) + 1,
      HeadsChain M w t (headsAt (.readPos s j v) W r 0)
        (headsAt (.dispatch s (fun i => readInput w (r (.pos i)))) W r 0) := by
  let B := 4 * (w.length + 1) + 4
  let D : HeadsConfig k q :=
    headsAt (.dispatch s (fun i => readInput w (r (.pos i)))) W r 0
  change ∃ t ≤ (k - j.val) * B + 1,
    HeadsChain M w t (headsAt (.readPos s j v) W r 0) D
  have hloop : ∀ m : ℕ, ∀ (j : Fin (k + 1)) (v : HeadsView k),
      k - j.val = m →
      (∀ i : Fin k, i.val < j.val → v i = readInput w (r (.pos i))) →
      ∃ t ≤ m * B + 1, HeadsChain M w t (headsAt (.readPos s j v) W r 0) D := by
    intro m
    induction m with
    | zero =>
        intro j v hj hv
        have hjk : j.val = k := by have hh := j.isLt; omega
        have he : v = fun i => readInput w (r (.pos i)) := by
          funext i
          exact hv i (by rw [hjk]; exact i.isLt)
        have hop : headsTrackOp M (.readPos s j v) = headsJump (.dispatch s v) := by
          simp [headsTrackOp, show ¬ j.val < k by omega]
        refine ⟨1, by simp, headsChain_one M w _ _ ?_⟩
        have hD : D = headsAt (.dispatch s v) W r 0 := by
          change headsAt (.dispatch s (fun i => readInput w (r (.pos i)))) W r 0 = _
          rw [he]
        rw [hD]
        exact heads_jump_step M w _ _ _ _ _ (Nat.zero_le _) hop
    | succ m ih =>
        intro j v hj hv
        have hjk : j.val < k := by omega
        let i : Fin k := ⟨j.val, hjk⟩
        let u := headsAdvance i
        let v' := Function.update v i (readInput w (r (.pos i)))
        have hu : k - u.val = m := by
          change k - (j.val + 1) = m
          omega
        have hv' : ∀ a : Fin k, a.val < u.val →
            v' a = readInput w (r (.pos a)) := by
          intro a ha
          by_cases he : a = i
          · subst a
            exact Function.update_self _ _ _
          · change Function.update v i (readInput w (r (.pos i))) a = _
            rw [Function.update_of_ne he]
            have hn : a.val ≠ i.val := fun h => he (Fin.ext h)
            change a.val < j.val + 1 at ha
            change a.val ≠ j.val at hn
            exact hv a (by omega)
        obtain ⟨a, ha, hp⟩ := heads_read_one M w s j hjk v W r hr hfit (hpos i)
        obtain ⟨b, hb, hq⟩ := ih u v' hu hv'
        refine ⟨a + b, ?_, headsChain_append M w hp hq⟩
        change a ≤ B at ha
        rw [Nat.succ_mul]
        omega
  exact hloop _ j v rfl hv


end

end Agafonov.Holzer.Logspace
