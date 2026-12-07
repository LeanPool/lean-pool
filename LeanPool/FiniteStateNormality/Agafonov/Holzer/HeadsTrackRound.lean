/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsTrackMotion

/-!
# Heads to logspace: one simulated round

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  A full round
from one ready checkpoint to the next realizes one step of the head machine.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

noncomputable section

variable {k q : ℕ}

/-- Symbols read by all simulated heads in the given logical configuration. -/
def headsObserved (w : List Bool) (h : HolzerConfig k q w.length) : HeadsView k :=
  fun i => readInput w (h.pos i).val

theorem headsObserved_mark (w : List Bool) (h : HolzerConfig k q w.length) :
    (fun i => headsMark (headsObserved w h i)) = HolzerObserve w h := by
  funext i
  exact heads_read_mark w (h.pos i)

theorem headsObserved_enabled (M : HolzerMachine Bool k q) (w : List Bool)
    (h : HolzerConfig k q w.length) (a : HolzerAction k q) :
    a ∈ headsEnabled M h.state (headsObserved w h) ↔
      HolzerEnabled M.instruction h.state (HolzerObserve w h) a := by
  rw [headsEnabled_mem, headsObserved_mark]

theorem headsObserved_blocked (M : HolzerMachine Bool k q) (w : List Bool)
    (h : HolzerConfig k q w.length) (t : ℕ) :
    (¬ (headsEnabled M h.state (headsObserved w h)).Nonempty) ↔
      HolzerBlocked (HolzerUniformExecution M) w t h := by
  rw [heads_uniform_blocked]
  constructor
  · intro hn ha
    obtain ⟨a, ha⟩ := ha
    exact hn ⟨a, (headsObserved_enabled M w h a).mpr ha⟩
  · intro hn ha
    obtain ⟨a, ha⟩ := ha
    exact hn ⟨a, (headsObserved_enabled M w h a).mp ha⟩

/-- The registers at a ready configuration encode the current source
configuration and the number of completed source edges. The same
predicate, with the next clock value, is used at a selection label. -/
def HeadsRep (w : List Bool) (h : HolzerConfig k q w.length) (t : ℕ)
    (r : HeadsRegister k q → ℕ) : Prop :=
  r .temp = 0 ∧ r .count = w.length + 1 ∧
    (∀ i, r (.pos i) = (h.pos i).val) ∧
    HeadsDigitsBound (headsRadix w.length) r ∧
    headsClockValue (headsRadix w.length) r = t

/-- Configuration at which the next simulated step begins. -/
def headsReady (w : List Bool) (h : HolzerConfig k q w.length)
    (r : HeadsRegister k q → ℕ) : HeadsConfig k q :=
  headsAt (.ready h.state) (headsWidth w.length) r 0

/-- Configuration at which the next enabled logical action is selected. -/
def headsSelect (w : List Bool) (h : HolzerConfig k q w.length)
    (r : HeadsRegister k q → ℕ) : HeadsConfig k q :=
  headsAt (.select h.state (headsObserved w h)) (headsWidth w.length) r 0

/-- Terminal simulation configuration recording the acceptance flag. -/
def headsStop (w : List Bool) (b : Bool)
    (r : HeadsRegister k q → ℕ) : HeadsConfig k q :=
  headsAt (.stop b) (headsWidth w.length) r 0

theorem headsRep_initial (M : HolzerMachine Bool k q) (w : List Bool) :
    HeadsRep w (HolzerInitial (k := k) M.start) 0 (headsInitReg k (w.length + 1)) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    simp [headsInitReg, i.isLt, HolzerInitial]
  · intro i
    change 0 < headsRadix w.length
    exact Nat.two_pow_pos _
  · exact headsClockPrefix_zero _ _ (fun _ => rfl) _

theorem headsRep_clock_bound (w : List Bool) (h : HolzerConfig k q w.length)
    (t : ℕ) (r : HeadsRegister k q → ℕ) (hr : HeadsRep w h t r) :
    t < headsCapacity k q w.length := by
  have hb := headsClockValue_bound (headsRadix w.length) r
    (Nat.two_pow_pos _) hr.2.2.2.1
  rw [hr.2.2.2.2] at hb
  exact hb

theorem headsRep_frame (w : List Bool) (h : HolzerConfig k q w.length)
    (t u : ℕ) (r r' : HeadsRegister k q → ℕ) (hr : HeadsRep w h t r)
    (hf : HeadsClockFrame r r') (hd : HeadsDigitsBound (headsRadix w.length) r')
    (hv : headsClockValue (headsRadix w.length) r' = u) :
    HeadsRep w h u r' :=
  ⟨hf.1.trans hr.1, hf.2.1.trans hr.2.1,
    fun i => (hf.2.2 i).trans (hr.2.2.1 i), hd, hv⟩

theorem headsRep_motion (w : List Bool) (h d : HolzerConfig k q w.length)
    (t : ℕ) (r : HeadsRegister k q → ℕ) (hr : HeadsRep w h t r) :
    HeadsRep w d t (headsMotionReg r d k) := by
  refine ⟨hr.1, hr.2.1, headsMotionReg_done r d, hr.2.2.2.1, ?_⟩
  rw [headsMotionReg_clock, hr.2.2.2.2]

/-- A bound used uniformly for the preparation and motion portions
of any round. Its precise constant is immaterial to the space bound. -/
def headsRoundBound (k q n : ℕ) : ℕ :=
  k * (4 * (n + 1) + 4) + (k + q) + k + 10

/-- Upper bound for the setup and initialization steps. -/
def headsInitBound (k n : ℕ) : ℕ :=
  4 * (n + 1) + k + 3

/-- Preparation of the complete marked view, from a ready label. -/
theorem heads_prepare (M : HolzerMachine Bool k q) (w : List Bool)
    (h : HolzerConfig k q w.length) (t : ℕ) (r : HeadsRegister k q → ℕ)
    (hr : HeadsRep w h t r) :
    ∃ u, 0 < u ∧ u ≤ k * (4 * (w.length + 1) + 4) + 2 ∧
      HeadsChain M w u (headsReady w h r)
        (headsAt (.dispatch h.state (headsObserved w h)) (headsWidth w.length) r 0) := by
  let v : HeadsView k := fun _ => .leftEnd
  have hjump : HeadsChain M w 1 (headsReady w h r)
      (headsAt (.readPos h.state (headsCursor k) v) (headsWidth w.length) r 0) :=
    headsChain_one M w _ _
      (heads_jump_step M w _ _ _ _ _ (Nat.zero_le _) rfl)
  have hpos (i : Fin k) : r (.pos i) ≤ w.length + 1 := by
    rw [hr.2.2.1 i]
    have hp := (h.pos i).isLt
    omega
  obtain ⟨u, hu, hc⟩ := heads_read_all M w h.state (headsWidth w.length) r
    hr.1 (headsRadix_bound w.length) hpos (headsCursor k) v
    (fun i hi => by change i.val < 0 at hi; omega)
  have he : (fun i => readInput w (r (.pos i))) = headsObserved w h := by
    funext i
    rw [hr.2.2.1 i]
    rfl
  rw [he] at hc
  change u ≤ (k - 0) * (4 * (w.length + 1) + 4) + 1 at hu
  rw [Nat.sub_zero] at hu
  exact ⟨1 + u, by omega, by omega, headsChain_append M w hjump hc⟩

/-- Blockedness is tested before the clock is advanced. This includes
a blocked accepting start and a blocked configuration at full clock. -/
theorem heads_round_blocked (M : HolzerMachine Bool k q) (w : List Bool)
    (h : HolzerConfig k q w.length) (t : ℕ) (r : HeadsRegister k q → ℕ)
    (hr : HeadsRep w h t r)
    (hb : HolzerBlocked (HolzerUniformExecution M) w t h) :
    ∃ u, 0 < u ∧ u ≤ headsRoundBound k q w.length ∧
      HeadsChain M w u (headsReady w h r)
        (headsStop w (decide (h.state ∈ M.final)) r) := by
  obtain ⟨u, hu, huB, hp⟩ := heads_prepare M w h t r hr
  have he := (headsObserved_blocked M w h t).mpr hb
  have hop : headsTrackOp M (.dispatch h.state (headsObserved w h)) =
      headsJump (.stop (decide (h.state ∈ M.final))) := by
    simp only [headsTrackOp, ite_eq_right he]
  have hs : HeadsChain M w 1
      (headsAt (.dispatch h.state (headsObserved w h)) (headsWidth w.length) r 0)
      (headsStop w (decide (h.state ∈ M.final)) r) :=
    headsChain_one M w _ _ (heads_jump_step M w _ _ _ _ _ (Nat.zero_le _) hop)
  refine ⟨u + 1, by omega, ?_, headsChain_append M w hp hs⟩
  unfold headsRoundBound
  omega

/-- For an active source configuration the ready prefix either
increments the clock and reaches the actual choice table, or
terminates rejecting on overflow. Both alternatives have forced,
bounded paths; the choice itself has not yet been taken. -/
theorem heads_round_active (M : HolzerMachine Bool k q) (w : List Bool)
    (h : HolzerConfig k q w.length) (t : ℕ) (r : HeadsRegister k q → ℕ)
    (hr : HeadsRep w h t r)
    (he : (headsEnabled M h.state (headsObserved w h)).Nonempty) :
    ∃ u, 0 < u ∧ u ≤ headsRoundBound k q w.length ∧
      ∃ r', (HeadsRep w h (t + 1) r' ∧
        HeadsChain M w u (headsReady w h r) (headsSelect w h r')) ∨
      (t + 1 = headsCapacity k q w.length ∧
        HeadsChain M w u (headsReady w h r) (headsStop w false r')) := by
  obtain ⟨a, ha, haB, hp⟩ := heads_prepare M w h t r hr
  have hop : headsTrackOp M (.dispatch h.state (headsObserved w h)) =
      headsJump (.clock h.state (headsObserved w h) (headsCursor (k + q))) := by
    simp only [headsTrackOp, ite_eq_left he]
  have hs : HeadsChain M w 1
      (headsAt (.dispatch h.state (headsObserved w h)) (headsWidth w.length) r 0)
      (headsAt (.clock h.state (headsObserved w h) (headsCursor (k + q)))
        (headsWidth w.length) r 0) :=
    headsChain_one M w _ _ (heads_jump_step M w _ _ _ _ _ (Nat.zero_le _) hop)
  have ht := headsRep_clock_bound w h t r hr
  have hN : t + 1 ≤ (2 ^ headsWidth w.length) ^ (k + q) := ht
  have hbal : headsClockValue (2 ^ headsWidth w.length) r +
      (2 ^ headsWidth w.length) ^ (headsCursor (k + q)).val = t + 1 := by
    change headsClockValue (headsRadix w.length) r + 1 = t + 1
    rw [hr.2.2.2.2]
  obtain ⟨b, hb, r', hf, hd, hc⟩ := heads_clock_chain M w h.state (headsObserved w h)
    (headsWidth w.length) (t + 1) hN (headsCursor (k + q)) r hr.2.2.2.1 hbal
  change b ≤ k + q - 0 + 1 at hb
  rw [Nat.sub_zero] at hb
  refine ⟨a + 1 + b, by omega, ?_, r', ?_⟩
  · unfold headsRoundBound
    omega
  · rcases hc with ⟨_, hv, hc⟩ | ⟨hv, _, hc⟩
    · exact Or.inl ⟨headsRep_frame w h t (t + 1) r r' hr hf hd hv,
        headsChain_append M w (headsChain_append M w hp hs) hc⟩
    · exact Or.inr ⟨hv, headsChain_append M w (headsChain_append M w hp hs) hc⟩

/-- The sole nondeterministic operation offers exactly the enabled
source actions. It writes no registers and does not move the input. -/
theorem heads_selection_step (M : HolzerMachine Bool k q) (w : List Bool)
    (h : HolzerConfig k q w.length) (r : HeadsRegister k q → ℕ)
    (z : HeadsConfig k q) :
    (headsTrackMachine M).Step w (headsSelect w h r) z ↔
      ∃ a, HolzerEnabled M.instruction h.state (HolzerObserve w h) a ∧
        z = headsAt (.moveHead a (headsCursor k)) (headsWidth w.length) r 0 := by
  classical
  have hop : (headsTrackMachine M).op (headsSelect w h r).label =
      .choose ((headsEnabled M h.state (headsObserved w h)).image
        (fun a => HeadsLabel.moveHead a (headsCursor k))) := rfl
  rw [TrackMachine.Step, hop]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨a, (headsObserved_enabled M w h a).mp ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, Finset.mem_image.mpr
      ⟨a, (headsObserved_enabled M w h a).mpr ha, rfl⟩, rfl⟩

/-- Once an action is selected, the complete motion is forced, and
the incremented clock is retained at the next ready configuration. -/
theorem heads_selection_motion (M : HolzerMachine Bool k q) (w : List Bool)
    (h d : HolzerConfig k q w.length) (t : ℕ) (r : HeadsRegister k q → ℕ)
    (hr : HeadsRep w h t r) (a : HolzerAction k q)
    (hs : HolzerLocalStep M.instruction w h a d) :
    ∃ r', HeadsRep w d t r' ∧
      HeadsChain M w (k + 1)
        (headsAt (.moveHead a (headsCursor k)) (headsWidth w.length) r 0)
        (headsReady w d r') := by
  let r' := headsMotionReg r d k
  have hc := heads_motion_chain M w h d a hs (headsWidth w.length)
    (headsRadix_bound w.length) r hr.2.2.1 (headsCursor k)
  change HeadsChain M w (k - 0 + 1)
    (headsAt (.moveHead a (headsCursor k)) (headsWidth w.length)
      (headsMotionReg r d 0) 0) (headsReady w d r') at hc
  rw [headsMotionReg_zero, Nat.sub_zero] at hc
  exact ⟨r', headsRep_motion w h d t r hr, hc⟩


end

end Agafonov.Holzer.Logspace
