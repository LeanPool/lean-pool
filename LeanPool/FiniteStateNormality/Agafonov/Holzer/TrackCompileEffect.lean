/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.TrackCompileTape

/-!
# Compiling numeric track machines: the effect of a sweep

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  A forward sweep of
the compiled machine over the bit rows computes exactly the numeric successor
configuration of an increment, decrement, zero test, copy or extension.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

variable {F Λ : Type} [DecidableEq F]

/-- Holzer, Theorem 6: extension adds a high row, all zero except
for the selected track. The other row operations keep their width. -/
def trackAddTop (op : TrackOp F Λ) (bs : List (F → Bool)) :
    List (F → Bool) :=
  match op with
  | .extend t _ => bs ++ [fun u => decide (u = t)]
  | _ => bs

/-- Number of extra cells needed by a register operation. -/
def trackExtra (op : TrackOp F Λ) : ℕ :=
  match op with
  | .extend _ _ => 1
  | _ => 0

theorem trackAddTop_length (op : TrackOp F Λ) (bs : List (F → Bool)) :
    (trackAddTop op bs).length = bs.length + trackExtra op := by
  cases op <;> simp [trackAddTop, trackExtra]

/-- Whether a track operation is implemented by a tape sweep. -/
def TrackSweeps : TrackOp F Λ → Prop
  | .inc _ _ => True
  | .dec _ _ => True
  | .isZero _ _ => True
  | .copy _ _ _ => True
  | .extend _ _ => True
  | _ => False

/-- Logical configuration after carrying out a sweep operation. -/
def trackSweepDest (c : TrackConfig F Λ) (op : TrackOp F Λ) :
    TrackConfig F Λ :=
  let r := trackScanRows op true (trackRows c.width c.reg)
  let bs := trackAddTop op r.2
  ⟨trackSweepTarget c.label op r.1, bs.length,
    fun t => trackRowValue t bs, c.input⟩

theorem trackSweepDest_width (c : TrackConfig F Λ) (op : TrackOp F Λ) :
    (trackSweepDest c op).width = c.width + trackExtra op := by
  change (trackAddTop op (trackScanRows op true (trackRows c.width c.reg)).2).length = _
  rw [trackAddTop_length, trackScanRows_length, trackRows_length]

theorem trackSweepDest_rows (c : TrackConfig F Λ) (op : TrackOp F Λ) :
    trackRows (trackSweepDest c op).width (trackSweepDest c op).reg =
      trackAddTop op (trackScanRows op true (trackRows c.width c.reg)).2 := by
  exact trackRows_roundtrip _

private theorem trackSweep_inc_eq (w : List Bool) (c : TrackConfig F Λ)
    (hc : TrackValid w c) (t : F) (next : Bool → Λ) :
    trackSweepDest c (.inc t next) =
      { c with
        label := next (decide (c.reg t + 1 = 2 ^ c.width))
        reg := Function.update c.reg t ((c.reg t + 1) % 2 ^ c.width) } := by
  let bs := trackRows c.width c.reg
  let z := trackScanRows (.inc t next) true bs
  have hl : bs.length = c.width := trackRows_length _ _
  have hv (u : F) : trackRowValue u bs = c.reg u :=
    trackRows_value _ _ hc.2.2 u
  have hz : z.2.length = c.width := (trackScanRows_length _ _ _).trans hl
  have h := trackScan_inc_result t next bs
  change z.1 = decide (trackRowValue t bs + 1 = 2 ^ bs.length) ∧
    trackRowValue t z.2 = (trackRowValue t bs + 1) % 2 ^ bs.length at h
  rw [hv, hl] at h
  have he : (fun u => trackRowValue u z.2) =
      Function.update c.reg t ((c.reg t + 1) % 2 ^ c.width) := by
    funext u
    by_cases hu : u = t
    · subst u
      rw [Function.update_self]
      exact h.2
    · rw [Function.update_of_ne hu]
      have hp := trackScanRows_preserve (.inc t next) u
        (fun a b => by
          change Function.update b t (b t ^^ a) u = b u
          rw [Function.update_of_ne hu]) true bs
      exact hp.trans (hv u)
  change TrackConfig.mk (next z.1) z.2.length
      (fun u => trackRowValue u z.2) c.input =
    TrackConfig.mk (next (decide (c.reg t + 1 = 2 ^ c.width))) c.width
      (Function.update c.reg t ((c.reg t + 1) % 2 ^ c.width)) c.input
  rw [h.1, hz, he]

private theorem trackSweep_dec_eq (w : List Bool) (c : TrackConfig F Λ)
    (hc : TrackValid w c) (t : F) (next : Bool → Λ) :
    trackSweepDest c (.dec t next) =
      { c with
        label := next (decide (c.reg t = 0))
        reg := Function.update c.reg t
          ((c.reg t + (2 ^ c.width - 1)) % 2 ^ c.width) } := by
  let bs := trackRows c.width c.reg
  let z := trackScanRows (.dec t next) true bs
  have hl : bs.length = c.width := trackRows_length _ _
  have hv (u : F) : trackRowValue u bs = c.reg u :=
    trackRows_value _ _ hc.2.2 u
  have hz : z.2.length = c.width := (trackScanRows_length _ _ _).trans hl
  have h := trackScan_dec_result t next bs
  change z.1 = decide (trackRowValue t bs = 0) ∧
    trackRowValue t z.2 =
      (trackRowValue t bs + (2 ^ bs.length - 1)) % 2 ^ bs.length at h
  rw [hv, hl] at h
  have he : (fun u => trackRowValue u z.2) = Function.update c.reg t
      ((c.reg t + (2 ^ c.width - 1)) % 2 ^ c.width) := by
    funext u
    by_cases hu : u = t
    · subst u
      rw [Function.update_self]
      exact h.2
    · rw [Function.update_of_ne hu]
      have hp := trackScanRows_preserve (.dec t next) u
        (fun a b => by
          change Function.update b t (b t ^^ a) u = b u
          rw [Function.update_of_ne hu]) true bs
      exact hp.trans (hv u)
  change TrackConfig.mk (next z.1) z.2.length
      (fun u => trackRowValue u z.2) c.input =
    TrackConfig.mk (next (decide (c.reg t = 0))) c.width
      (Function.update c.reg t
        ((c.reg t + (2 ^ c.width - 1)) % 2 ^ c.width)) c.input
  rw [h.1, hz, he]

private theorem trackSweep_zero_eq (w : List Bool) (c : TrackConfig F Λ)
    (hc : TrackValid w c) (t : F) (next : Bool → Λ) :
    trackSweepDest c (.isZero t next) =
      { c with label := next (decide (c.reg t = 0)) } := by
  let bs := trackRows c.width c.reg
  let z := trackScanRows (.isZero t next) true bs
  have hl : bs.length = c.width := trackRows_length _ _
  have hv (u : F) : trackRowValue u bs = c.reg u :=
    trackRows_value _ _ hc.2.2 u
  have hz : z.2 = bs :=
    trackScanRows_identity (.isZero t next) (fun _ _ => rfl) true bs
  have h := trackScan_zero_result t next true bs
  change z.1 = (true && decide (trackRowValue t bs = 0)) at h
  rw [hv, Bool.true_and] at h
  change TrackConfig.mk (next z.1) z.2.length
      (fun u => trackRowValue u z.2) c.input =
    TrackConfig.mk (next (decide (c.reg t = 0))) c.width c.reg c.input
  rw [h, hz, hl, funext hv]

private theorem trackSweep_copy_eq (w : List Bool) (c : TrackConfig F Λ)
    (hc : TrackValid w c) (s t : F) (next : Λ) :
    trackSweepDest c (.copy s t next) =
      { c with label := next, reg := Function.update c.reg t (c.reg s) } := by
  let bs := trackRows c.width c.reg
  let z := trackScanRows (.copy s t next) true bs
  have hl : bs.length = c.width := trackRows_length _ _
  have hv (u : F) : trackRowValue u bs = c.reg u :=
    trackRows_value _ _ hc.2.2 u
  have hz : z.2.length = c.width := (trackScanRows_length _ _ _).trans hl
  have he : (fun u => trackRowValue u z.2) =
      Function.update c.reg t (c.reg s) := by
    funext u
    by_cases hu : u = t
    · subst u
      rw [Function.update_self]
      exact (trackScan_copy_result s t next true bs).trans (hv s)
    · rw [Function.update_of_ne hu]
      have hp := trackScanRows_preserve (.copy s t next) u
        (fun _ b => by
          change Function.update b t (b s) u = b u
          rw [Function.update_of_ne hu]) true bs
      exact hp.trans (hv u)
  change TrackConfig.mk next z.2.length
      (fun u => trackRowValue u z.2) c.input =
    TrackConfig.mk next c.width (Function.update c.reg t (c.reg s)) c.input
  rw [hz, he]

private theorem trackSweep_extend_eq (w : List Bool) (c : TrackConfig F Λ)
    (hc : TrackValid w c) (t : F) (next : Λ) :
    trackSweepDest c (.extend t next) =
      { c with
        label := next
        width := c.width + 1
        reg := Function.update c.reg t (c.reg t + 2 ^ c.width) } := by
  let bs := trackRows c.width c.reg
  let z := trackScanRows (.extend t next) true bs
  let top : F → Bool := fun u => decide (u = t)
  have hl : bs.length = c.width := trackRows_length _ _
  have hv (u : F) : trackRowValue u bs = c.reg u :=
    trackRows_value _ _ hc.2.2 u
  have hz : z.2 = bs :=
    trackScanRows_identity (.extend t next) (fun _ _ => rfl) true bs
  have he : (fun u => trackRowValue u (bs ++ [top])) =
      Function.update c.reg t (c.reg t + 2 ^ c.width) := by
    funext u
    rw [trackRowValue_append, hl, hv]
    change c.reg u + 2 ^ c.width * (top u).toNat =
      Function.update c.reg t (c.reg t + 2 ^ c.width) u
    by_cases hu : u = t
    · subst u
      rw [Function.update_self]
      simp [top]
    · rw [Function.update_of_ne hu]
      simp [top, hu]
  change TrackConfig.mk next (z.2 ++ [top]).length
      (fun u => trackRowValue u (z.2 ++ [top])) c.input =
    TrackConfig.mk next (c.width + 1)
      (Function.update c.reg t (c.reg t + 2 ^ c.width)) c.input
  simp only [hz, he, List.length_append, List.length_cons, List.length_nil, hl]

/-- For each sweeping operation the row fold and high-row insertion
give exactly the unique numeric successor, including the flag. -/
theorem trackSweep_step_iff (P : TrackMachine F Λ) (w : List Bool)
    (c d : TrackConfig F Λ) (op : TrackOp F Λ)
    (hc : TrackValid w c) (hop : P.op c.label = op) (hs : TrackSweeps op) :
    P.Step w c d ↔ d = trackSweepDest c op := by
  cases op with
  | halt b => exact hs.elim
  | choose S => exact hs.elim
  | sense next => exact hs.elim
  | inc t next => rw [TrackMachine.Step, hop, trackSweep_inc_eq w c hc]
  | dec t next => rw [TrackMachine.Step, hop, trackSweep_dec_eq w c hc]
  | isZero t next => rw [TrackMachine.Step, hop, trackSweep_zero_eq w c hc]
  | copy s t next => rw [TrackMachine.Step, hop, trackSweep_copy_eq w c hc]
  | extend t next => rw [TrackMachine.Step, hop, trackSweep_extend_eq w c hc]


end Agafonov.Holzer.Logspace
