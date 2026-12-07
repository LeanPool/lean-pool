/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsTrackCore

/-!
# Heads to logspace: chains of numeric steps

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  Numeric
configurations, deterministic step chains, and the input-observation lemmas
(markers, rewind) used by every phase of the simulation.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

noncomputable section

variable {k q : ℕ}

/-- A numeric configuration with the four fields explicit. -/
def headsAt (l : HeadsLabel k q) (v : ℕ)
    (r : HeadsRegister k q → ℕ) (p : ℕ) : HeadsConfig k q :=
  ⟨l, v, r, p⟩

/-- A chain includes a converse at each individual step, rather
than just the existence of a successful macro path. -/
inductive HeadsChain (M : HolzerMachine Bool k q) (w : List Bool) :
    ℕ → HeadsConfig k q → HeadsConfig k q → Prop
  | done (x) : HeadsChain M w 0 x x
  | more {n x y z}
      (hs : ∀ u, (headsTrackMachine M).Step w x u ↔ u = y)
      (hr : HeadsChain M w n y z) :
      HeadsChain M w (n + 1) x z

theorem headsChain_one (M : HolzerMachine Bool k q) (w : List Bool)
    (x y : HeadsConfig k q)
    (h : ∀ z, (headsTrackMachine M).Step w x z ↔ z = y) :
    HeadsChain M w 1 x y :=
  .more h (.done y)

theorem headsChain_append (M : HolzerMachine Bool k q) (w : List Bool)
    {n m : ℕ} {x y z : HeadsConfig k q}
    (h : HeadsChain M w n x y) (hh : HeadsChain M w m y z) :
    HeadsChain M w (n + m) x z := by
  revert hh
  induction h with
  | done x =>
      intro hh
      rw [Nat.zero_add]
      exact hh
  | @more n x u y hs hr ih =>
      intro hh
      have hsum : n + 1 + m = n + m + 1 := by omega
      rw [hsum]
      exact .more hs (ih hh)

theorem headsChain_run (M : HolzerMachine Bool k q) (w : List Bool)
    {n : ℕ} {x y : HeadsConfig k q}
    (h : HeadsChain M w n x y) {t : ℕ}
    (hr : (headsTrackMachine M).Run w t x) :
    (headsTrackMachine M).Run w (t + n) y := by
  induction h generalizing t with
  | done x => exact hr
  | @more n x u y hs htail ih =>
      have hrun := ih (TrackMachine.Run.succ hr ((hs u).mpr rfl))
      have he : t + 1 + n = t + (n + 1) := by omega
      rw [he] at hrun
      exact hrun

theorem headsChain_consume (M : HolzerMachine Bool k q) (w : List Bool)
    {n : ℕ} {x y u : HeadsConfig k q}
    (h : HeadsChain M w n x y) (hs : (headsTrackMachine M).Step w x u) :
    (n = 0 ∧ x = y) ∨ ∃ m, n = m + 1 ∧ HeadsChain M w m u y := by
  cases h with
  | done _ => exact Or.inl ⟨rfl, rfl⟩
  | @more m x z y he ht =>
      have hu := (he u).mp hs
      subst u
      exact Or.inr ⟨m, rfl, ht⟩

theorem headsChain_halt (M : HolzerMachine Bool k q) (w : List Bool)
    {n : ℕ} {x y : HeadsConfig k q}
    (h : HeadsChain M w n x y) (b : Bool)
    (hh : (headsTrackMachine M).op x.label = .halt b) : x = y := by
  cases h with
  | done _ => rfl
  | @more m x z y hs ht =>
      have hz := (hs z).mpr rfl
      rw [TrackMachine.Step, hh] at hz
      exact hz.elim

theorem heads_step_width {F Λ : Type} [DecidableEq F]
    (P : TrackMachine F Λ) (w : List Bool) {c d : TrackConfig F Λ}
    (h : P.Step w c d) : c.width ≤ d.width := by
  cases he : P.op c.label <;> rw [TrackMachine.Step, he] at h
  case halt b => exact h.elim
  case choose S =>
    obtain ⟨l, _, rfl⟩ := h
    exact le_rfl
  all_goals subst d
  all_goals first | exact le_rfl | exact Nat.le_succ _

theorem headsChain_width (M : HolzerMachine Bool k q) (w : List Bool)
    {n : ℕ} {x y : HeadsConfig k q}
    (h : HeadsChain M w n x y) : x.width ≤ y.width := by
  induction h with
  | done _ => exact le_rfl
  | @more n x z y hs ht ih =>
      exact (heads_step_width (headsTrackMachine M) w ((hs z).mpr rfl)).trans ih

/-- The input observation agrees with the source marked alphabet,
including both markers on epsilon. -/
theorem heads_read_mark (w : List Bool) (p : Fin (w.length + 2)) :
    headsMark (readInput w p.val) = HolzerRead w p := by
  obtain ⟨p, hp⟩ := p
  cases p with
  | zero => rfl
  | succ p =>
      by_cases he : p = w.length
      · subst p
        simp [readInput, HolzerRead, headsMark]
      · have hlt : p < w.length := by omega
        simp [readInput, List.getElem?_eq_getElem hlt, HolzerRead, he, headsMark]

theorem heads_read_left (w : List Bool) (p : ℕ) :
    readInput w p = .leftEnd ↔ p = 0 := by
  cases p with
  | zero => simp [readInput]
  | succ p =>
      cases he : w[p]? <;> simp [readInput, he]

theorem heads_read_right (w : List Bool) (p : ℕ) (hp : p ≤ w.length + 1) :
    readInput w p = .rightEnd ↔ p = w.length + 1 := by
  let i : Fin (w.length + 2) := ⟨p, by omega⟩
  have hm := heads_read_mark w i
  have he : headsMark (readInput w p) = HolzerRead w i := hm
  constructor
  · intro h
    rw [h] at he
    exact (bp_read_right w i).mp he.symm
  · intro h
    have hr := (bp_read_right w i).mpr h
    rw [hr] at he
    generalize readInput w p = z at he ⊢
    cases z <;> simp [headsMark] at he ⊢

theorem heads_jump_step (M : HolzerMachine Bool k q) (w : List Bool)
    (l l' : HeadsLabel k q) (v p : ℕ) (r : HeadsRegister k q → ℕ)
    (hp : p ≤ w.length + 1)
    (hop : headsTrackOp M l = headsJump l') :
    ∀ z, (headsTrackMachine M).Step w (headsAt l v r p) z ↔
      z = headsAt l' v r p := by
  intro z
  have he : (headsTrackMachine M).op (headsAt l v r p).label =
      headsJump l' := hop
  rw [TrackMachine.Step, he]
  change z = headsAt l' v r (min p (w.length + 1)) ↔ _
  rw [Nat.min_eq_left hp]

theorem heads_sense_step (M : HolzerMachine Bool k q) (w : List Bool)
    (l : HeadsLabel k q) (v p : ℕ) (r : HeadsRegister k q → ℕ)
    (next : InputSymbol → Move × HeadsLabel k q)
    (hop : headsTrackOp M l = .sense next) (z : HeadsConfig k q) :
    (headsTrackMachine M).Step w (headsAt l v r p) z ↔
      z = headsAt (next (readInput w p)).2 v r
        (min ((next (readInput w p)).1.apply p) (w.length + 1)) := by
  have he : (headsTrackMachine M).op (headsAt l v r p).label = .sense next := hop
  rw [TrackMachine.Step, he]
  exact Iff.rfl

/-- A generic rewind fragment has no numerical address in its control.
Its exact length is the distance to Left plus the exit step. -/
theorem heads_rewind_chain (M : HolzerMachine Bool k q) (w : List Bool)
    (l l' : HeadsLabel k q) (v p : ℕ) (r : HeadsRegister k q → ℕ)
    (hp : p ≤ w.length + 1)
    (hop : headsTrackOp M l = .sense (fun
      | .leftEnd => (.stay, l')
      | _ => (.left, l))) :
    HeadsChain M w (p + 1) (headsAt l v r p) (headsAt l' v r 0) := by
  induction p with
  | zero =>
      apply headsChain_one
      intro z
      have he : (headsTrackMachine M).op (headsAt l v r 0).label =
          .sense (fun | .leftEnd => (.stay, l') | _ => (.left, l)) := hop
      rw [TrackMachine.Step, he]
      rfl
  | succ p ih =>
      have hn : readInput w (p + 1) ≠ .leftEnd :=
        fun h => by have he := (heads_read_left w (p + 1)).mp h; omega
      refine .more ?_ (ih (by omega))
      intro z
      rw [heads_sense_step M w l v (p + 1) r
        (fun | .leftEnd => (.stay, l') | _ => (.left, l)) hop z]
      cases h : readInput w (p + 1) with
      | leftEnd => exact (hn h).elim
      | rightEnd =>
          simp only [Move.apply, Nat.add_sub_cancel]
          rw [Nat.min_eq_left (by omega : p ≤ w.length + 1)]
      | bit b =>
          simp only [Move.apply, Nat.add_sub_cancel]
          rw [Nat.min_eq_left (by omega : p ≤ w.length + 1)]


end

end Agafonov.Holzer.Logspace
