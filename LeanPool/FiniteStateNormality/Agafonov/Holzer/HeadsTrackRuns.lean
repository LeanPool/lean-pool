/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsTrackRound

/-!
# Heads to logspace: runs of the numeric track machine

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  Determinism,
width bound, halting and acceptance of the numeric machine, via the
checkpoint invariant.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

noncomputable section

variable {k q : ℕ}

/-- A checkpoint is either a ready configuration, the selection
after a successful clock increment, or a terminal decision. The rank
counts these stages, not individual numeric transitions. -/
inductive HeadsCheckpoint (M : HolzerMachine Bool k q) (w : List Bool) :
    ℕ → HeadsConfig k q → Prop
  | ready {t : ℕ} {h : HolzerConfig k q w.length} {r : HeadsRegister k q → ℕ}
      (hs : HolzerRun (HolzerUniformExecution M) w t h)
      (hr : HeadsRep w h t r) :
      HeadsCheckpoint M w (2 * t) (headsReady w h r)
  | select {t : ℕ} {h : HolzerConfig k q w.length} {r : HeadsRegister k q → ℕ}
      (hs : HolzerRun (HolzerUniformExecution M) w t h)
      (hr : HeadsRep w h (t + 1) r) :
      HeadsCheckpoint M w (2 * t + 1) (headsSelect w h r)
  | stop {t : ℕ} {h : HolzerConfig k q w.length} {r : HeadsRegister k q → ℕ}
      {b : Bool}
      (hs : HolzerRun (HolzerUniformExecution M) w t h)
      (ht : t < headsCapacity k q w.length)
      (ha : b = true → HolzerBlocked (HolzerUniformExecution M) w t h ∧ h.state ∈ M.final) :
      HeadsCheckpoint M w (2 * t + 1) (headsStop w b r)

theorem headsCheckpoint_width (M : HolzerMachine Bool k q) (w : List Bool)
    {p : ℕ} {c : HeadsConfig k q} (hc : HeadsCheckpoint M w p c) :
    c.width = headsWidth w.length := by
  cases hc <;> rfl

theorem headsCheckpoint_rank (M : HolzerMachine Bool k q) (w : List Bool)
    {p : ℕ} {c : HeadsConfig k q} (hc : HeadsCheckpoint M w p c) :
    p ≤ 2 * headsCapacity k q w.length := by
  cases hc with
  | @ready t h r hs hr =>
      have ht := headsRep_clock_bound w h t r hr
      omega
  | @select t h r hs hr =>
      have ht := headsRep_clock_bound w h (t + 1) r hr
      omega
  | @stop t h r b hs ht ha => omega

theorem headsCheckpoint_accepts (M : HolzerMachine Bool k q) (w : List Bool)
    {p : ℕ} {c : HeadsConfig k q} (hc : HeadsCheckpoint M w p c)
    (ha : (headsTrackMachine M).op c.label = .halt true) :
    HolzerUniformAccepts M w := by
  cases hc with
  | @ready t h r hs hr =>
      change headsJump (.readPos h.state (headsCursor k) (fun _ => .leftEnd)) =
        TrackOp.halt true at ha
      cases ha
  | @select t h r hs hr =>
      change TrackOp.choose ((headsEnabled M h.state (headsObserved w h)).image
        (fun a => HeadsLabel.moveHead a (headsCursor k))) = TrackOp.halt true at ha
      cases ha
  | @stop t h r b hs ht hacc =>
      change TrackOp.halt b = TrackOp.halt true at ha
      obtain ⟨hb, hf⟩ := hacc (TrackOp.halt.inj ha)
      exact ⟨t, h, ⟨hs, hb⟩, hf⟩

/-- Every actual step out of a checkpoint has a bounded forced
suffix to the next checkpoint. A stopped checkpoint has no step.
The selection case consumes a genuine local Holzer action. -/
theorem headsCheckpoint_step (M : HolzerMachine Bool k q) (w : List Bool)
    {p : ℕ} {c z : HeadsConfig k q}
    (hc : HeadsCheckpoint M w p c)
    (hs : (headsTrackMachine M).Step w c z) :
    ∃ u d, u + 1 ≤ headsRoundBound k q w.length ∧
      HeadsCheckpoint M w (p + 1) d ∧ HeadsChain M w u z d := by
  cases hc with
  | @ready t h r hrun hr =>
      have ht := headsRep_clock_bound w h t r hr
      by_cases he : (headsEnabled M h.state (headsObserved w h)).Nonempty
      · obtain ⟨u, hu, hB, r', hout⟩ := heads_round_active M w h t r hr he
        rcases hout with ⟨hr', hchain⟩ | ⟨_, hchain⟩
        · rcases headsChain_consume M w hchain hs with ⟨hz, _⟩ | ⟨v, hv, hp⟩
          · omega
          · exact ⟨v, _, by omega, .select hrun hr', hp⟩
        · rcases headsChain_consume M w hchain hs with ⟨hz, _⟩ | ⟨v, hv, hp⟩
          · omega
          · refine ⟨v, _, by omega, .stop hrun ht ?_, hp⟩
            intro hf
            cases hf
      · have hb := (headsObserved_blocked M w h t).mp he
        obtain ⟨u, hu, hB, hchain⟩ := heads_round_blocked M w h t r hr hb
        rcases headsChain_consume M w hchain hs with ⟨hz, _⟩ | ⟨v, hv, hp⟩
        · omega
        · refine ⟨v, _, by omega, .stop hrun ht ?_, hp⟩
          intro hf
          exact ⟨hb, of_decide_eq_true hf⟩
  | @select t h r hrun hr =>
      obtain ⟨a, ha, hz⟩ := (heads_selection_step M w h r z).mp hs
      obtain ⟨d, hd⟩ := HolzerLocalStep_exists M.instruction w h a ha
      obtain ⟨r', hr', hchain⟩ := heads_selection_motion M w h d (t + 1) r hr a hd
      have hrun' : HolzerRun (HolzerUniformExecution M) w (t + 1) d :=
        ⟨h, hrun, (heads_uniform_step M w t h d).mpr ⟨a, hd⟩⟩
      have hp : HeadsCheckpoint M w (2 * (t + 1)) (headsReady w d r') :=
        .ready hrun' hr'
      have hRank : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
      rw [hRank] at hp
      refine ⟨k + 1, headsReady w d r', ?_, hp, ?_⟩
      · unfold headsRoundBound
        omega
      · rw [hz]
        exact hchain
  | @stop t h r b hrun ht ha =>
      have hop : (headsTrackMachine M).op (headsStop w b r).label = .halt b := rfl
      rw [TrackMachine.Step, hop] at hs
      exact hs.elim

/-- All arbitrary run prefixes are charged to a reachable checkpoint
and a forced suffix. The budget includes that suffix, so it does
not rely on the prefix already having finished its current round. -/
theorem headsTrack_run_repr (M : HolzerMachine Bool k q) (w : List Bool)
    {n : ℕ} {c : HeadsConfig k q} (h : (headsTrackMachine M).Run w n c) :
    ∃ p d u, HeadsCheckpoint M w p d ∧ HeadsChain M w u c d ∧
      n + u ≤ headsInitBound k w.length + p * headsRoundBound k q w.length := by
  induction h with
  | zero =>
      obtain ⟨u, hu, hc⟩ := heads_initial_chain M w
      have h0 : HolzerRun (HolzerUniformExecution M) w 0 (HolzerInitial M.start) := rfl
      have hr : HeadsCheckpoint M w (2 * 0)
          (headsReady w (HolzerInitial M.start) (headsInitReg k (w.length + 1))) :=
        .ready h0 (headsRep_initial M w)
      refine ⟨0, _, u, hr, hc, ?_⟩
      simpa only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, headsInitBound] using hu
  | @succ n x y hx hs ih =>
      obtain ⟨p, d, u, hc, ht, hB⟩ := ih
      rcases headsChain_consume M w ht hs with ⟨hu, he⟩ | ⟨v, hv, htail⟩
      · subst u
        rw [he] at hs
        obtain ⟨v, e, hlen, hp, hchain⟩ := headsCheckpoint_step M w hc hs
        refine ⟨p + 1, e, v, hp, hchain, ?_⟩
        rw [Nat.succ_mul]
        omega
      · exact ⟨p, d, v, hc, htail, by omega⟩

theorem headsTrack_width {k q : ℕ} (M : HolzerMachine Bool k q) (w : List Bool) :
    (headsTrackMachine M).WidthBound w (headsWidth w.length) := by
  intro n c hc
  obtain ⟨p, d, u, hp, hpath, _⟩ := headsTrack_run_repr M w hc
  have hw := headsChain_width M w hpath
  rw [headsCheckpoint_width M w hp] at hw
  exact hw

theorem headsTrack_halts {k q : ℕ} (M : HolzerMachine Bool k q) (w : List Bool) :
    (headsTrackMachine M).HaltsOn w := by
  refine ⟨headsInitBound k w.length +
    2 * headsCapacity k q w.length * headsRoundBound k q w.length, ?_⟩
  intro n c hc
  obtain ⟨p, d, u, hp, _, hB⟩ := headsTrack_run_repr M w hc
  have hRank := headsCheckpoint_rank M w hp
  have hmul := Nat.mul_le_mul_right (headsRoundBound k q w.length) hRank
  omega

theorem headsTrack_accept_sound (M : HolzerMachine Bool k q) (w : List Bool)
    (ha : (headsTrackMachine M).Accepts w) : HolzerUniformAccepts M w := by
  obtain ⟨n, c, hc, hf⟩ := ha
  obtain ⟨p, d, u, hp, hpath, _⟩ := headsTrack_run_repr M w hc
  have he := headsChain_halt M w hpath true hf
  rw [he] at hf
  exact headsCheckpoint_accepts M w hp hf

/-- Every source path strictly shorter than clock capacity has a
numeric run to its exact ready representation. -/
theorem headsTrack_run_lift (M : HolzerMachine Bool k q) (w : List Bool)
    (t : ℕ) (h : HolzerConfig k q w.length)
    (hs : HolzerRun (HolzerUniformExecution M) w t h)
    (ht : t < headsCapacity k q w.length) :
    ∃ n r, (headsTrackMachine M).Run w n (headsReady w h r) ∧ HeadsRep w h t r := by
  induction t generalizing h with
  | zero =>
      change h = HolzerInitial M.start at hs
      subst h
      obtain ⟨u, _, hc⟩ := heads_initial_chain M w
      have hrun : (headsTrackMachine M).Run w 0 (headsTrackMachine M).initial := .zero
      have hr := headsChain_run M w hc hrun
      refine ⟨0 + u, headsInitReg k (w.length + 1), hr, headsRep_initial M w⟩
  | succ t ih =>
      obtain ⟨c, hc, hs⟩ := hs
      obtain ⟨a, ha⟩ := (heads_uniform_step M w t c h).mp hs
      obtain ⟨n, r, hrun, hr⟩ := ih c hc (by omega)
      have he : (headsEnabled M c.state (headsObserved w c)).Nonempty :=
        ⟨a, (headsObserved_enabled M w c a).mpr ha.1⟩
      obtain ⟨u, _, _, r', hcase⟩ := heads_round_active M w c t r hr he
      rcases hcase with ⟨hr', hpath⟩ | ⟨hfull, _⟩
      · have hselect := headsChain_run M w hpath hrun
        have hstep : (headsTrackMachine M).Step w (headsSelect w c r')
            (headsAt (.moveHead a (headsCursor k)) (headsWidth w.length) r' 0) :=
          (heads_selection_step M w c r' _).mpr ⟨a, ha.1, rfl⟩
        have hmove := TrackMachine.Run.succ hselect hstep
        obtain ⟨r'', hr'', hmotion⟩ := heads_selection_motion M w c h (t + 1) r' hr' a ha
        exact ⟨n + u + 1 + (k + 1), r'', headsChain_run M w hmotion hmove, hr''⟩
      · omega

theorem headsTrack_accept_complete (M : HolzerMachine Bool k q) (w : List Bool)
    (ha : HolzerUniformAccepts M w) : (headsTrackMachine M).Accepts w := by
  obtain ⟨t, ht, c, hc, hb, hf⟩ := heads_accepts_short M w ha
  have hclock : t < headsCapacity k q w.length :=
    lt_of_lt_of_le ht (headsCapacity_bound k q w.length)
  obtain ⟨n, r, hrun, hr⟩ := headsTrack_run_lift M w t c hc hclock
  obtain ⟨u, _, _, hpath⟩ := heads_round_blocked M w c t r hr hb
  refine ⟨n + u, headsStop w (decide (c.state ∈ M.final)) r,
    headsChain_run M w hpath hrun, ?_⟩
  change TrackOp.halt (decide (c.state ∈ M.final)) =
    (TrackOp.halt true : TrackOp (HeadsRegister k q) (HeadsLabel k q))
  rw [decide_eq_true hf]

theorem headsTrack_accepts (M : HolzerMachine Bool k q) (w : List Bool) :
    (headsTrackMachine M).Accepts w ↔ HolzerUniformAccepts M w :=
  ⟨headsTrack_accept_sound M w, headsTrack_accept_complete M w⟩


end

end Agafonov.Holzer.Logspace
