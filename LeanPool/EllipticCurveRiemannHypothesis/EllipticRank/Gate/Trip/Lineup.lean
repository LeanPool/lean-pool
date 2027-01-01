/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Run
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Move.Machine
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Song.Band
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Expedition

/-! # Seats, fixed tables and duplex signals -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open Housing

open scoped Classical in
/-- Fixed microphone shared by gates. -/
abbrev horn (t : Script) (r : Shard) : t.Mic r := ⟨0⟩
open scoped Classical in
/-- The root of `horn t r`. -/
abbrev y (t : Script) (r : Shard) := (horn t r).root

open scoped Classical in
/-- The table `a` if it satisfies `Gate t.stock`, and `0` otherwise. -/
def fix (a : t.stock.Table) := if Gate t.stock a then a else 0

open scoped Classical in
lemma fixed (a : t.stock.Table) : Gate t.stock (fix a) := by
  unfold fix
  split
  · assumption
  · constructor <;> simp

open scoped Classical in
/-- The seat type of the source pile of `r`. -/
abbrev GateSeat (t : Script) (r : Shard) := (t.sourcePile r).Seat

open scoped Classical in
/-- The players of `r` for the packet at catalog slot `s`. -/
abbrev Seat (s : (t.cat r).Slot) := Player r (q.cast.packet s)

open scoped Classical in
/-- The pair of the note of seat `x` and its wave under the fixed table of `a`, row by row. -/
def duplex (a : t.stock.Table) (x : GateSeat t r) : t.Ω r → (t.Pair r).Label :=
  fun w i => (x.note w i,t.wave (horn t r) (fix a) x.note w i)

open scoped Classical in
/-- Primitive issue: plain signal, or (for gate) decorate the
register input with wave output. -/
def issue : (s : (t.cat r).Slot) → q.Seat s → t.Ω r → (t.cat r).Sym s
  | .key (.mark (.gate a)) => duplex a
  | _ => fun x => x.note

open scoped Classical in
lemma plain {s} (p : t.plain r s) (x : q.Seat s) : q.issue s x = x.note := by
  match s with
  | .key (.mark (.mask _)) => rfl
  | .key (.mark (.gate _)) => exact False.elim p
  | .key (.win _) => rfl
  | .key (.nil _) => rfl
  | .aux _ => rfl

open scoped Classical in
lemma loud {s} (p : ¬ t.plain r s) : ∃ a, s = .key (.mark (.gate a)) := by
  unfold Script.plain at p
  split at p
  · exact ⟨_,rfl⟩
  · exact (p trivial).elim

open scoped Classical in
lemma loud_key {k} (p : ¬ t.plain r (.key k)) : ∃ a, k = .mark (.gate a) :=
  (loud p).imp fun _ e => by injection e

open scoped Classical in
/-- The palette of the cast at the meeting `m`. -/
abbrev pal (m : q.cast.Meets) := q.cast.palette m

open scoped Classical in
/-- IPC expedition. -/
def trip (m) : Expedition (t.lab r) (q.pal m) where
  machine := t.machine r
  place := ⟨Subtype.val, Subtype.val_injective⟩
  ports_eq _ := rfl
  y := y t r
  leak := t.leak
  Base _ := _
  raw s := Kit.st (q.cast.packet s).desk.2
  issue := q.issue

open scoped Classical in
lemma issue_typed (k x) :
    t.Tune ((t.cat r).shape k) (q.issue (.key k) x) := by
  by_cases p : t.plain r (.key k)
  · rw [q.plain p]; exact x.tune (q.supplier k).tone
  obtain ⟨a,rfl⟩ := loud_key p
  change GateSeat t r at x
  exact x.tuned.prod (x.tuned.wave (a := fix a) (horn t r))

open scoped Classical in
lemma perm_note {A} {p : t.Packet A} (x : Player r p) (π : (t.lab r).Perm) :
    Player.note (p := p) (x.perm π) = x.note ∘ π.act :=
  congrArg (p.signal ∘ ·) (x.sym_perm π)

open scoped Classical in
lemma issue_perm (π : (t.lab r).Perm) (h : π.root (y t r) = y t r) (s) (x : q.Seat s) :
    q.issue s (x.perm π) = q.issue s x ∘ π.act := by
  by_cases p : t.plain r s
  · rw [q.plain p,q.plain p]
    exact perm_note x π
  obtain ⟨a,rfl⟩ := loud p
  change GateSeat t r at x
  change duplex a (x.perm π) = duplex a x ∘ _
  have e : (horn t r).perm π = horn t r := Env.Seat.root_injective h
  have l := wave_perm (horn t r) (a := fix a) (f := x.note) π
  rw [e] at l
  unfold duplex
  rw [perm_note x π,l]
  rfl

open scoped Classical in
lemma issue_raw (s) (x : q.Seat s) : ∃ r, x.sym = r ∘ q.issue s x := by
  by_cases p : t.plain r s
  · rw [q.plain p]
    have : Nonempty (t.P.flow.Sym (q.cast.packet s).desk) := ⟨x.sym (Classical.ofNonempty)⟩
    exact ⟨Function.invFun (q.cast.packet s).signal,funext fun _ =>
        (Function.leftInverse_invFun (q.cast.packet s).inj _).symm⟩
  obtain ⟨a,rfl⟩ := loud p
  exact ⟨fun z i => (z i).1,rfl⟩

open scoped Classical in
lemma leak_nn (t : Script) : 0 ≤ t.leak := by gpay both t unfold [Stage.leak]

open scoped Classical in
lemma issue_fee (s) (x : q.Seat s) (d e : ℝ) (τ : (t.lab r).Trace) :
    τ.May (tap (q.issue s x) d) (tap x.sym d + tap (y t r).sym e)
      (|d-e| * t.leak) := by
  by_cases p : t.plain r s
  · rw [q.plain p]
    exact (May.le ((x.from_sym d).trans Test.fst_le)).mono (mul_nonneg (abs_nonneg _) (leak_nn t))
  obtain ⟨a,rfl⟩ := loud p
  change GateSeat t r at x
  change τ.May (tap (duplex a x) d) (tap x.sym d + _) _
  have i := (May.le Test.fst_le).add (wave_fee (horn t r) x.tuned (fixed a) d e τ)
  rw [zero_add] at i
  refine (i.up (add_le_add (x.from_sym _) ((horn t r).from_root _))).down ?_
  simp only [tap,Test.exact_le]
  intro u v h
  exact funext fun _ => Prod.ext (congrFun (h.eq Test.fst_le) _) (congrFun (h.eq Test.snd_le) _)

open scoped Classical in
lemma issue_live (s) (x : q.Seat s) (τ : (t.lab r).Trace) :
    τ.Live (tap x.sym + tap (y t r).sym) (q.issue s x) := by
  by_cases p : t.plain r s
  · rw [q.plain p]
    exact .le ((x.from_sym _).trans Test.fst_le)
  obtain ⟨a,rfl⟩ := loud p
  change GateSeat t r at x
  have l : τ.Live (tap x.sym + tap (y t r).sym) x.note :=
    .le ((x.from_sym _).trans Test.fst_le)
  exact (l.pair (wave_live (a := fix a) (horn t r) x.tuned l
    (.le (((horn t r).from_root _).trans Test.snd_le)))).map
    (fun z i => (z.1 i,z.2 i))

end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
