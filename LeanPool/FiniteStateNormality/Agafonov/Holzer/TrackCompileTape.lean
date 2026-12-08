/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.TrackCompileBits

/-!
# Compiling numeric track machines: the physical tape

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  The work tape of a
compiled machine is an origin cell, one row per bit and an end tag; this
module proves how single-cell updates change the list of rows.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

variable {F Λ : Type}

/-- Holzer, Theorem 6: a tape suffix with an explicit end tag.
Using a blank tag describes the transient tape during extension. -/
def trackTailTape (tag : TrackTapeSymbol F) :
    List (F → Bool) → ℕ → TrackTapeSymbol F
  | [], 0 => tag
  | [], _ + 1 => .blank
  | b :: _, 0 => .row b
  | _ :: bs, j + 1 => trackTailTape tag bs j

/-- Tape encoding with a specified boundary tag followed by register rows. -/
def trackTapeWith (tag : TrackTapeSymbol F) (bs : List (F → Bool)) :
    ℕ → TrackTapeSymbol F
  | 0 => .origin
  | j + 1 => trackTailTape tag bs j

/-- Canonical tape encoding of the given register rows. -/
def trackTape (bs : List (F → Bool)) : ℕ → TrackTapeSymbol F :=
  trackTapeWith .endMark bs

theorem trackTailTape_append (tag : TrackTapeSymbol F)
    (bs cs : List (F → Bool)) (j : ℕ) :
    trackTailTape tag (bs ++ cs) (bs.length + j) =
      trackTailTape tag cs j := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      change trackTailTape tag (b :: (bs ++ cs)) (bs.length + 1 + j) = _
      rw [show bs.length + 1 + j = (bs.length + j) + 1 by omega]
      exact ih

theorem trackTape_origin (bs : List (F → Bool)) :
    trackTape bs 0 = .origin := rfl

theorem trackTape_row (bs cs : List (F → Bool)) (b : F → Bool) :
    trackTape (bs ++ b :: cs) (bs.length + 1) = .row b := by
  change trackTailTape .endMark (bs ++ b :: cs) bs.length = .row b
  exact trackTailTape_append .endMark bs (b :: cs) 0

theorem trackTape_end (bs : List (F → Bool)) :
    trackTape bs (bs.length + 1) = .endMark := by
  change trackTailTape .endMark bs bs.length = .endMark
  have h := trackTailTape_append .endMark bs [] 0
  rw [List.append_nil, Nat.add_zero] at h
  exact h

theorem trackTailTape_row_exists (tag : TrackTapeSymbol F)
    (bs : List (F → Bool)) (j : ℕ) (hj : j < bs.length) :
    ∃ b, trackTailTape tag bs j = .row b := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
      cases j with
      | zero => exact ⟨b, rfl⟩
      | succ j =>
          exact ih j (by simp only [List.length_cons] at hj; omega)

theorem trackTape_row_exists (bs : List (F → Bool)) (j : ℕ)
    (hj : j < bs.length) :
    ∃ b, trackTape bs (j + 1) = .row b :=
  trackTailTape_row_exists .endMark bs j hj

theorem trackTape_past (bs : List (F → Bool)) (j : ℕ)
    (hj : bs.length + 1 < j) : trackTape bs j = .blank := by
  have he : j = (bs.length + (j - (bs.length + 1))) + 1 := by omega
  rw [he]
  change trackTailTape .endMark bs
    (bs.length + (j - (bs.length + 1))) = .blank
  have h := trackTailTape_append (.endMark : TrackTapeSymbol F) bs []
    (j - (bs.length + 1))
  rw [List.append_nil] at h
  rw [h]
  have hz : 0 < j - (bs.length + 1) := by omega
  generalize j - (bs.length + 1) = k at hz ⊢
  cases k with
  | zero => omega
  | succ k => rfl

theorem trackTailTape_blank_nil (n : ℕ) :
    trackTailTape (F := F) .blank [] n = .blank := by
  cases n <;> rfl

private theorem trackTailTape_replace (tag : TrackTapeSymbol F)
    (bs cs : List (F → Bool)) (b u : F → Bool) :
    Function.update (trackTailTape tag (bs ++ b :: cs)) bs.length (.row u) =
      trackTailTape tag (bs ++ u :: cs) := by
  induction bs with
  | nil =>
      funext j
      cases j <;> simp [trackTailTape, Function.update]
  | cons a bs ih =>
      funext j
      cases j with
      | zero => simp [trackTailTape, Function.update]
      | succ j =>
          simpa [trackTailTape, Function.update] using congrFun ih j

theorem trackTape_replace (bs cs : List (F → Bool)) (b u : F → Bool) :
    Function.update (trackTape (bs ++ b :: cs)) (bs.length + 1) (.row u) =
      trackTape (bs ++ u :: cs) := by
  funext j
  cases j with
  | zero => simp [trackTape, trackTapeWith, Function.update]
  | succ j =>
      simpa [trackTape, trackTapeWith, Function.update] using
        congrFun (trackTailTape_replace .endMark bs cs b u) j

private theorem trackTailTape_extend (tag : TrackTapeSymbol F)
    (bs : List (F → Bool)) (b : F → Bool) :
    Function.update (trackTailTape tag bs) bs.length (.row b) =
      trackTailTape .blank (bs ++ [b]) := by
  induction bs with
  | nil =>
      funext j
      cases j <;> simp [trackTailTape, Function.update, trackTailTape_blank_nil]
  | cons a bs ih =>
      funext j
      cases j with
      | zero => simp [trackTailTape, Function.update]
      | succ j =>
          simpa [trackTailTape, Function.update] using congrFun ih j

theorem trackTape_extend (tag : TrackTapeSymbol F)
    (bs : List (F → Bool)) (b : F → Bool) :
    Function.update (trackTapeWith tag bs) (bs.length + 1) (.row b) =
      trackTapeWith .blank (bs ++ [b]) := by
  funext j
  cases j with
  | zero => simp [trackTapeWith, Function.update]
  | succ j =>
      simpa [trackTapeWith, Function.update] using
        congrFun (trackTailTape_extend tag bs b) j

private theorem trackTailTape_close (bs : List (F → Bool)) :
    Function.update (trackTailTape .blank bs) bs.length .endMark =
      trackTailTape .endMark bs := by
  induction bs with
  | nil =>
      funext j
      cases j <;> simp [trackTailTape, Function.update]
  | cons a bs ih =>
      funext j
      cases j with
      | zero => simp [trackTailTape, Function.update]
      | succ j =>
          simpa [trackTailTape, Function.update] using congrFun ih j

theorem trackTape_close (bs : List (F → Bool)) :
    Function.update (trackTapeWith .blank bs) (bs.length + 1) .endMark =
      trackTape bs := by
  funext j
  cases j with
  | zero => simp [trackTape, trackTapeWith, Function.update]
  | succ j =>
      simpa [trackTape, trackTapeWith, Function.update] using
        congrFun (trackTailTape_close bs) j

theorem trackTape_boot :
    Function.update (fun _ : ℕ => (.blank : TrackTapeSymbol F)) 0 .origin =
      trackTapeWith .blank [] := by
  funext j
  cases j <;> simp [Function.update, trackTapeWith, trackTailTape_blank_nil]

variable [DecidableEq F]

/-- Assemble a physical configuration from a phase, head positions, and tape. -/
def trackAt (q : TrackPhase Λ) (p h : ℕ) (tape : ℕ → TrackTapeSymbol F) :
    TrackPhysical F Λ :=
  ⟨q, p, h, tape⟩

/-- Encode a logical configuration at a boundary between physical operations. -/
def trackBoundary (c : TrackConfig F Λ) : TrackPhysical F Λ :=
  trackAt (.ready c.label) c.input 0 (trackTape (trackRows c.width c.reg))

/-- Whether a phase lies inside a simulated operation. -/
def TrackInternal : TrackPhase Λ → Prop
  | .ready _ => False
  | _ => True

variable [Fintype F] [Fintype Λ]

/-- A singleton raw table gives precisely its prescribed successor;
no reachable-state determinism assumption is needed. -/
theorem track_single_step (P : TrackMachine F Λ) (w : List Bool)
    (x y : TrackPhysical F Λ) (a : TrackPhysicalAction F Λ)
    (ht : trackPhysicalTable P x.state (readInput w x.inputHead)
      (x.tape x.workHead) = {a})
    (he : (trackCompile P).execute w x a = y) :
    ∀ z : TrackPhysical F Λ, (trackCompile P).Step w x z ↔ z = y := by
  intro z
  change (∃ u ∈ trackPhysicalTable P x.state (readInput w x.inputHead)
    (x.tape x.workHead), z = (trackCompile P).execute w x u) ↔ z = y
  rw [ht]
  constructor
  · rintro ⟨u, hu, hz⟩
    have h := Finset.mem_singleton.mp hu
    subst u
    exact hz.trans he
  · intro hz
    exact ⟨a, Finset.mem_singleton_self _, hz.trans he.symm⟩

theorem track_stay_execute (P : TrackMachine F Λ) (w : List Bool)
    (q q' : TrackPhase Λ) (p h : ℕ) (tape : ℕ → TrackTapeSymbol F)
    (b : TrackTapeSymbol F) (m : Move) (hp : p ≤ w.length + 1) :
    (trackCompile P).execute w (trackAt q p h tape)
        (trackStayAction q' b m) =
      trackAt q' p (m.apply h) (Function.update tape h b) := by
  change trackAt q' (min p (w.length + 1)) (m.apply h)
      (Function.update tape h b) = _
  rw [Nat.min_eq_left hp]

theorem track_keep_execute (P : TrackMachine F Λ) (w : List Bool)
    (q q' : TrackPhase Λ) (p h : ℕ) (tape : ℕ → TrackTapeSymbol F)
    (m : Move) (hp : p ≤ w.length + 1) :
    (trackCompile P).execute w (trackAt q p h tape)
        (trackStayAction q' (tape h) m) =
      trackAt q' p (m.apply h) tape := by
  rw [track_stay_execute P w q q' p h tape (tape h) m hp, Function.update_eq_self]

/-- A finite forced continuation, excluding boundary states before
its endpoint. Every configuration, including the endpoint, satisfies
the physical work-space bound. A length-zero continuation is allowed
at a blocked boundary. -/
inductive TrackChain (P : TrackMachine F Λ) (w : List Bool) (W : ℕ) :
    ℕ → TrackPhysical F Λ → TrackPhysical F Λ → Prop
  | done (x : TrackPhysical F Λ) (hs : x.workHead < W + 2) :
      TrackChain P w W 0 x x
  | more {n : ℕ} {x y z : TrackPhysical F Λ}
      (hs : x.workHead < W + 2) (hi : TrackInternal x.state)
      (he : ∀ u : TrackPhysical F Λ, (trackCompile P).Step w x u ↔ u = y)
      (hr : TrackChain P w W n y z) :
      TrackChain P w W (n + 1) x z

theorem trackChain_space (P : TrackMachine F Λ) (w : List Bool) (W n : ℕ)
    (x y : TrackPhysical F Λ) (h : TrackChain P w W n x y) :
    x.workHead < W + 2 := by
  cases h with
  | done _ hs => exact hs
  | more hs _ _ _ => exact hs

theorem trackChain_run (P : TrackMachine F Λ) (w : List Bool)
    {W n : ℕ} {x y : TrackPhysical F Λ} (h : TrackChain P w W n x y)
    {t : ℕ} (ht : (trackCompile P).Run w t x) :
    (trackCompile P).Run w (t + n) y := by
  induction h generalizing t with
  | done x hs => exact ht
  | @more n x y z hs hi he hr ih =>
      have ht' := Machine.Run.succ ht ((he _).mpr rfl)
      have hrun := ih ht'
      have htEq : t + 1 + n = t + (n + 1) := by omega
      rw [htEq] at hrun
      exact hrun

/-- Every partial return scan has a unique bounded continuation.
The return direction only uses the row and origin tags. -/
theorem track_return_chain (P : TrackMachine F Λ) (w : List Bool)
    (l : Λ) (p W : ℕ) (hp : p ≤ w.length + 1)
    (bs : List (F → Bool)) (hW : bs.length ≤ W)
    (h : ℕ) (hh : h ≤ bs.length) :
    TrackChain P w W (h + 1)
      (trackAt (.returnTo l) p h (trackTape bs))
      (trackAt (.ready l) p 0 (trackTape bs)) := by
  induction h with
  | zero =>
      have he := track_keep_execute P w (.returnTo l) (.ready l) p 0
        (trackTape bs) .stay hp
      change (trackCompile P).execute w (trackAt (.returnTo l) p 0 (trackTape bs))
          (trackStayAction (.ready l) .origin .stay) =
        trackAt (.ready l) p 0 (trackTape bs) at he
      refine .more (by change 0 < W + 2; omega) trivial
        (track_single_step P w _ _ _ ?_ he) (.done _ (by change 0 < W + 2; omega))
      rfl
  | succ h ih =>
      obtain ⟨b, hb⟩ := trackTape_row_exists bs h (by omega)
      have he := track_keep_execute P w (.returnTo l) (.returnTo l) p (h + 1)
        (trackTape bs) .left hp
      rw [hb] at he
      have hm : Move.apply .left (h + 1) = h := by rfl
      rw [hm] at he
      refine .more (by change h + 1 < W + 2; omega) trivial
        (track_single_step P w _ _ _ ?_ he) (ih (by omega))
      change trackPhysicalTable P (.returnTo l) (readInput w p)
        (trackTape bs (h + 1)) =
          {trackStayAction (.returnTo l) (.row b) .left}
      simp only [hb, trackPhysicalTable]


end Agafonov.Holzer.Logspace
