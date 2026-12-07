/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.TrackCompileEffect

/-!
# Compiling numeric track machines: forced sweeps and boot

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  The compiled
machine has exactly one successor in every internal phase; this module
proves the one-step lemmas for a forward sweep, the end of a sweep, the
return sweep and the four boot steps, always with the work head bound.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

variable {F Λ : Type} [Fintype F] [DecidableEq F] [Fintype Λ]

/-- The forced step at a row changes just that row and moves to
the next cell. The processed and unprocessed lists describe the
physical sweep without any numerical address in the finite control. -/
theorem track_scan_row_step (P : TrackMachine F Λ) (w : List Bool)
    (l : Λ) (op : TrackOp F Λ) (hop : P.op l = op)
    (p : ℕ) (hp : p ≤ w.length + 1) (a : Bool)
    (bs cs : List (F → Bool)) (b : F → Bool) :
    ∀ z : TrackPhysical F Λ,
      (trackCompile P).Step w
        (trackAt (.scan l a) p (bs.length + 1) (trackTape (bs ++ b :: cs))) z ↔
      z = trackAt (.scan l (trackRowStep op a b).1) p
        ((bs ++ [(trackRowStep op a b).2]).length + 1)
        (trackTape ((bs ++ [(trackRowStep op a b).2]) ++ cs)) := by
  let r := trackRowStep op a b
  apply track_single_step P w _ _
    (trackStayAction (.scan l r.1) (.row r.2) .right)
  · change trackPhysicalTable P (.scan l a) (readInput w p)
      (trackTape (bs ++ b :: cs) (bs.length + 1)) =
        {trackStayAction (.scan l r.1) (.row r.2) .right}
    simp only [trackTape_row, trackPhysicalTable, hop, r]
  · rw [track_stay_execute P w _ _ _ _ _ _ _ hp, trackTape_replace]
    simp [Move.apply, List.append_assoc, r]
    rfl

omit [Fintype F] [Fintype Λ] in
private theorem track_end_ordinary (l : Λ) (op : TrackOp F Λ)
    (a : Bool) (bs : List (F → Bool))
    (h : ¬ ∃ t next, op = .extend t next) :
    trackExtra op = 0 ∧ trackAddTop op bs = bs ∧
      trackAtEnd l op a =
        trackStayAction (.returnTo (trackSweepTarget l op a)) .endMark .left := by
  cases op with
  | extend t next => exact (h ⟨t, next, rfl⟩).elim
  | _ => exact ⟨rfl, rfl, rfl⟩

/-- At the end of the forward sweep an ordinary operation turns left.
Extension overwrites the end tag, moves to the following blank cell,
writes the end tag there, and only then begins its return. -/
theorem track_scan_end_chain (P : TrackMachine F Λ) (w : List Bool)
    (l : Λ) (op : TrackOp F Λ) (hop : P.op l = op)
    (p W : ℕ) (hp : p ≤ w.length + 1) (a : Bool)
    (bs : List (F → Bool)) (hW : bs.length + trackExtra op ≤ W) :
    ∃ n ≤ bs.length + 4,
      TrackChain P w W n
        (trackAt (.scan l a) p (bs.length + 1) (trackTape bs))
        (trackAt (.ready (trackSweepTarget l op a)) p 0
          (trackTape (trackAddTop op bs))) := by
  by_cases he : ∃ t next, op = .extend t next
  · obtain ⟨t, next, rfl⟩ := he
    let b : F → Bool := fun u => decide (u = t)
    let cs := bs ++ [b]
    have hl : cs.length = bs.length + 1 := by simp [cs]
    have hW' : cs.length ≤ W := by
      change bs.length + 1 ≤ W at hW
      rw [hl]
      exact hW
    let x := trackAt (.growEnd next) p (cs.length + 1) (trackTapeWith .blank cs)
    let y := trackAt (.returnTo next) p cs.length (trackTape cs)
    have hscan : ∀ z : TrackPhysical F Λ, (trackCompile P).Step w
        (trackAt (.scan l a) p (bs.length + 1) (trackTape bs)) z ↔ z = x := by
      apply track_single_step P w _ _
        (trackStayAction (.growEnd next) (.row b) .right)
      · change trackPhysicalTable P (.scan l a) (readInput w p)
          (trackTape bs (bs.length + 1)) =
            {trackStayAction (.growEnd next) (.row b) .right}
        simp only [trackTape_end, trackPhysicalTable, hop, trackAtEnd, b]
      · rw [track_stay_execute P w _ _ _ _ _ _ _ hp]
        change trackAt (.growEnd next) p (bs.length + 1 + 1)
          (Function.update (trackTapeWith .endMark bs) (bs.length + 1) (.row b)) =
            trackAt (.growEnd next) p (cs.length + 1) (trackTapeWith .blank cs)
        rw [trackTape_extend, hl]
    have hgrow : ∀ z : TrackPhysical F Λ,
        (trackCompile P).Step w x z ↔ z = y := by
      apply track_single_step P w _ _
        (trackStayAction (.returnTo next) .endMark .left)
      · rfl
      · change (trackCompile P).execute w
          (trackAt (.growEnd next) p (cs.length + 1) (trackTapeWith .blank cs))
          (trackStayAction (.returnTo next) .endMark .left) =
            trackAt (.returnTo next) p cs.length (trackTape cs)
        rw [track_stay_execute P w _ _ _ _ _ _ _ hp, trackTape_close]; rfl
    have hr := track_return_chain P w next p W hp cs hW' cs.length le_rfl
    refine ⟨cs.length + 1 + 1 + 1, by omega, ?_⟩
    change TrackChain P w W (cs.length + 1 + 1 + 1)
      (trackAt (.scan l a) p (bs.length + 1) (trackTape bs))
      (trackAt (.ready next) p 0 (trackTape cs))
    refine .more (by change bs.length + 1 < W + 2; omega) trivial hscan ?_
    exact .more (by change cs.length + 1 < W + 2; omega) trivial hgrow hr
  · obtain ⟨hex, hrows, hend⟩ := track_end_ordinary l op a bs he
    have hlen : bs.length ≤ W := by omega
    rw [hrows]
    let next := trackSweepTarget l op a
    let y := trackAt (.returnTo next) p bs.length (trackTape bs)
    have hscan : ∀ z : TrackPhysical F Λ, (trackCompile P).Step w
        (trackAt (.scan l a) p (bs.length + 1) (trackTape bs)) z ↔ z = y := by
      apply track_single_step P w _ _
        (trackStayAction (.returnTo next) .endMark .left)
      · change trackPhysicalTable P (.scan l a) (readInput w p)
          (trackTape bs (bs.length + 1)) =
            {trackStayAction (.returnTo next) .endMark .left}
        simp only [trackTape_end, trackPhysicalTable, hop, hend, next]
      · have h := track_keep_execute P w (.scan l a) (.returnTo next) p
          (bs.length + 1) (trackTape bs) .left hp
        rw [trackTape_end] at h
        exact h
    have hr := track_return_chain P w next p W hp bs hlen bs.length le_rfl
    refine ⟨bs.length + 1 + 1, by omega, ?_⟩
    exact .more (by change bs.length + 1 < W + 2; omega) trivial hscan hr

/-- Physical configuration at the end of the sweep. -/
def trackSweepExit (l : Λ) (op : TrackOp F Λ) (p : ℕ)
    (bs cs : List (F → Bool)) (a : Bool) : TrackPhysical F Λ :=
  let z := trackScanRows op a cs
  trackAt (.ready (trackSweepTarget l op z.1)) p 0
    (trackTape (trackAddTop op (bs ++ z.2)))

/-- Holzer, Theorem 6: every suffix of the forward sweep, including
the optional extension and the entire return scan, is forced.
The bound uses the destination width, so the extension's newly
visited end cell is accounted for even before it is written. -/
theorem track_scan_chain (P : TrackMachine F Λ) (w : List Bool)
    (l : Λ) (op : TrackOp F Λ) (hop : P.op l = op)
    (p W : ℕ) (hp : p ≤ w.length + 1)
    (cs : List (F → Bool)) :
    ∀ (bs : List (F → Bool)) (a : Bool),
      bs.length + cs.length + trackExtra op ≤ W →
      ∃ n ≤ bs.length + 2 * cs.length + 4,
        TrackChain P w W n
          (trackAt (.scan l a) p (bs.length + 1) (trackTape (bs ++ cs)))
          (trackSweepExit l op p bs cs a) := by
  induction cs with
  | nil =>
      intro bs a hW
      have h : bs.length + trackExtra op ≤ W := by
        simpa only [List.length_nil, Nat.add_zero] using hW
      simpa only [trackSweepExit, trackScanRows, List.append_nil,
        List.length_nil, Nat.mul_zero, Nat.add_zero] using
          track_scan_end_chain P w l op hop p W hp a bs h
  | cons b cs ih =>
      intro bs a hW
      let r := trackRowStep op a b
      have hlen : (bs ++ [r.2]).length = bs.length + 1 := by simp
      have hW' : (bs ++ [r.2]).length + cs.length + trackExtra op ≤ W := by
        rw [hlen]
        simp only [List.length_cons] at hW
        omega
      obtain ⟨n, hn, hr⟩ := ih (bs ++ [r.2]) r.1 hW'
      have he : trackSweepExit l op p bs (b :: cs) a =
          trackSweepExit l op p (bs ++ [r.2]) cs r.1 := by
        simp [trackSweepExit, trackScanRows, r, List.append_assoc]
      rw [← he] at hr
      refine ⟨n + 1, ?_, ?_⟩
      · simp only [hlen, List.length_cons] at hn ⊢
        omega
      · refine .more (by
          change bs.length + 1 < W + 2
          omega) trivial ?_ hr
        exact track_scan_row_step P w l op hop p hp a bs cs b

theorem track_sweep_entry (P : TrackMachine F Λ) (w : List Bool)
    (c : TrackConfig F Λ) (op : TrackOp F Λ) (hop : P.op c.label = op)
    (hc : TrackValid w c) (hs : TrackSweeps op) :
    ∀ z : TrackPhysical F Λ,
      (trackCompile P).Step w (trackBoundary c) z ↔
        z = trackAt (.scan c.label true) c.input 1
          (trackTape (trackRows c.width c.reg)) := by
  apply track_single_step P w _ _
    (trackStayAction (.scan c.label true) .origin .right)
  · change trackBoundaryTable P c.label (readInput w c.input) .origin =
      {trackStayAction (.scan c.label true) .origin .right}
    cases op with
    | halt b => exact hs.elim
    | choose S => exact hs.elim
    | sense next => exact hs.elim
    | _ => simp only [trackBoundaryTable, hop]
  · exact track_keep_execute P w (.ready c.label) (.scan c.label true)
      c.input 0 (trackTape (trackRows c.width c.reg)) .right hc.2.1

/-- The initialized tape is produced in four steps. Every prefix
of boot stays within the initial width plus the two marker cells. -/
theorem track_boot_chain (P : TrackMachine F Λ) (w : List Bool) :
    TrackChain P w 1 4 (trackCompile P).initial (trackBoundary P.initial) := by
  let b : F → Bool := fun _ => false
  let bs := [b]
  let x := trackAt (.bootRow : TrackPhase Λ) 0 1
    (trackTapeWith (.blank : TrackTapeSymbol F) [])
  let y := trackAt (.bootEnd : TrackPhase Λ) 0 2 (trackTapeWith .blank bs)
  let z := trackAt (.bootBack : TrackPhase Λ) 0 1 (trackTape bs)
  have ha : ∀ u : TrackPhysical F Λ, (trackCompile P).Step w
      (trackCompile P).initial u ↔ u = x := by
    apply track_single_step P w _ _ (trackStayAction .bootRow .origin .right)
    · rfl
    · change (trackCompile P).execute w
        (trackAt .bootOrigin 0 0 (fun _ => .blank))
        (trackStayAction .bootRow .origin .right) = x
      rw [track_stay_execute P w _ _ _ _ _ _ _ (Nat.zero_le _), trackTape_boot]; rfl
  have hb : ∀ u : TrackPhysical F Λ, (trackCompile P).Step w x u ↔ u = y := by
    apply track_single_step P w _ _ (trackStayAction .bootEnd (.row b) .right)
    · rfl
    · change (trackCompile P).execute w
        (trackAt .bootRow 0 1 (trackTapeWith .blank []))
        (trackStayAction .bootEnd (.row b) .right) = y
      rw [track_stay_execute P w _ _ _ _ _ _ _ (Nat.zero_le _)]
      change trackAt .bootEnd 0 2
        (Function.update (trackTapeWith .blank []) (([] : List (F → Bool)).length + 1)
          (.row b)) = y
      rw [trackTape_extend]; rfl
  have hc : ∀ u : TrackPhysical F Λ, (trackCompile P).Step w y u ↔ u = z := by
    apply track_single_step P w _ _ (trackStayAction .bootBack .endMark .left)
    · rfl
    · change (trackCompile P).execute w
        (trackAt .bootEnd 0 (bs.length + 1) (trackTapeWith .blank bs))
        (trackStayAction .bootBack .endMark .left) = z
      rw [track_stay_execute P w _ _ _ _ _ _ _ (Nat.zero_le _), trackTape_close]; rfl
  have hd : ∀ u : TrackPhysical F Λ, (trackCompile P).Step w z u ↔
      u = trackBoundary P.initial := by
    apply track_single_step P w _ _ (trackStayAction (.ready P.start) (.row b) .left)
    · rfl
    · have h := track_keep_execute P w .bootBack (.ready P.start) 0 1
        (trackTape bs) .left (Nat.zero_le _)
      refine h.trans ?_
      simp [Move.apply, trackBoundary, TrackMachine.initial, bs, b, trackRows]
      rfl
  have h0 : (trackCompile P).initial.workHead < 1 + 2 := by
    simp [trackCompile, Machine.initial]
  have h1 : x.workHead < 1 + 2 := by simp [x, trackAt]
  have h2 : y.workHead < 1 + 2 := by simp [y, trackAt]
  have h3 : z.workHead < 1 + 2 := by simp [z, trackAt]
  have h4 : (trackBoundary P.initial).workHead < 1 + 2 := by
    simp [trackBoundary, trackAt]
  exact .more h0 trivial ha (.more h1 trivial hb (.more h2 trivial hc
    (.more h3 trivial hd (.done _ h4))))


end Agafonov.Holzer.Logspace
