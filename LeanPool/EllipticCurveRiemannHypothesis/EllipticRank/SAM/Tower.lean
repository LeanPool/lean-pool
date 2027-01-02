/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Power
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.DAG

/-! # Windows and towers of nets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj

namespace Zig

namespace Std

/-- The iterated type with `Window U 0 = Unit` and `Window U (i+1) = U × Window U i × Window U i`.
-/
def Window (U : Type) : ℕ → Type
  | 0 => Unit
  | i+1 => U × Window U i × Window U i

variable {U J : Type} {k : ℕ}

instance [Nonempty U] (i : ℕ) : Nonempty (Window U i) := by
  induction i <;> rw [Window] <;> infer_instance

instance [Finite U] (i : ℕ) : Finite (Window U i) := by
  induction i <;> rw [Window] <;> infer_instance

theorem card (i : ℕ) : Nat.card (Window U i) = Nat.card U ^ (2^i-1) := by
  induction i with
  | zero => simp [Window]
  | succ i ih =>
    have : 0 < 2^i := by positivity
    rw [Window,Nat.card_prod,Nat.card_prod,ih,←pow_add,←pow_succ',pow_succ 2]
    congr 1; omega

/-- The type `J × Bool × Bool` of keys. -/
abbrev Key (J : Type) := J × Bool × Bool
/-- The type `Fin k × (Fin k → Key J × Bool)` of tickets. -/
abbrev Ticket (k : ℕ) (J : Type) := Fin k × (Fin k → Key J × Bool)

/-- The permutation of `Window U i` for `u : U`, defined recursively by following `stepK (move (net
c g i) c)` along the trail of `g u` for `(g u).1` steps. -/
def net (c : J → Equiv.Perm U) (g : U → Ticket k J) :
    (i : ℕ) → U → Equiv.Perm (Window U i)
  | 0, _ => .refl _
  | i+1, u => Path.follow (Path.stepK (move (net c g i) c)) (g u).2 (g u).1.val

/-- The type `Key J × (Fin k × U × Window U h)` of dice. -/
abbrev Dice (U J : Type) (k h : ℕ) := Key J × (Fin k × U × Window U h)
/-- The type `Σ i : ℕ, ℕ × Window U i` of states, a level together with a counter and a window of
that level. -/
abbrev State (U : Type) := Σ i : ℕ, ℕ × Window U i

variable {h : ℕ}

open OAI.NumberTheory.EllipticRank.SAM.Std

open scoped Classical in
/-- The map from dice to `Fin k × U × Window U i`, a chosen balanced map when one exists and a
fallback built from the die's components otherwise. -/
def select (i : ℕ) : Dice U J k h → Fin k × U × Window U i :=
  if g : ∃ f : Dice U J k h → Fin k × U × Window U i,
      OAI.NumberTheory.EllipticRank.SAM.Std.Balanced f then g.choose
  else fun d =>
    have : Nonempty U := ⟨d.2.2.1⟩
    (d.2.1,d.2.2.1,Classical.ofNonempty)

open scoped Classical in
theorem select_balanced [Finite U] {i : ℕ} (l : i ≤ h) :
    OAI.NumberTheory.EllipticRank.SAM.Std.Balanced (select (U:=U) (J:=J) (k:=k) (h:=h) i) := by
  have e : ∃ f : Dice U J k h → Fin k × U × Window U i,
      OAI.NumberTheory.EllipticRank.SAM.Std.Balanced f := by
    have d : Nat.card (Window U i) ∣ Nat.card (Window U h) := by
      rw [card,card]; apply pow_dvd_pow; gcongr
    obtain ⟨p,b⟩ := OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.of_dvd d
    exact ⟨_,(OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.id.prod
        (OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.id.prod b)).comp
            OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.snd⟩
  rw [select,dite_eq_left e]
  exact e.choose_spec

open scoped Classical in
/-- The state transition driven by the die `d` and the bit `b`, which either starts a new level from
`select i d` or counts down and optionally applies `move (net c g i) c`. -/
def link (c : J → Equiv.Perm U) (g : U → Ticket k J) (b : Bool)
    (s : State U) (d : Dice U J k h) : State U :=
  match s with
  | ⟨i,0,w⟩ =>
    let a := select i d
    ⟨i+1,a.1.val,a.2.1,a.2.2,w⟩
  | ⟨0,_,_⟩ => s
  | ⟨i+1,t+1,w⟩ =>
    ⟨i+1,t, if b then move (net c g i) c d.1 w else w⟩

open scoped Classical in
/-- The window of the state `s` when its level equals `h`, and the default window `w` otherwise. -/
def project (w : Window U h) (s : State U) : Window U h :=
  if p : s.1 = h then p ▸ s.2.2 else w

end Std

/-- The internal object transferring the standard window type `Std.Window U i`. -/
@[internal] def Window (U : NSA.Obj.{0}) (i : ℕˢ) : NSA.Obj.{0} := ★(Std.Window U i)
/-- The internal object transferring the standard state type `Std.State U`. -/
@[internal] def State (U : NSA.Obj.{0}) : NSA.Obj.{0} := ★(Std.State U)

/-- The type `TimeTrail k (Key J)` of tickets. -/
abbrev Ticket (k : ℕˢ) (J : NSA.Obj.{0}) := TimeTrail k (Key J)
/-- The type `Key J ×ᵢ Seat k U (Window U h)` of dice. -/
abbrev Dice (U J : NSA.Obj.{0}) (k h : ℕˢ) :=
  Key J ×ᵢ Seat k U (Window U h)

variable {U J : NSA.Obj.{0}} {k h : ℕˢ}

instance [f : HFinite U] (i : ℕˢ) : HFinite (Window U i) := by standardize with f; infer_instance
instance [e : Nonempty U] (i : ℕˢ) : Nonempty (Window U i) := by standardize with e; infer_instance

theorem card (i : ℕˢ) : hcard (Window U i) = hcard U ^ ((2:ℕˢ)^i - 1) := by
  standardize; exact Std.card _

/-- The state with level `i`, counter `t` and window `w`. -/
@[internal] def cell (i t : ℕˢ) (w : Window U i) : State U := ★(⟨i,t,w⟩)
/-- The internal priority `(h - s.1) * (k + 1) + s.2.1` of a state `s`. -/
@[internal] def priority (U : NSA.Obj.{0}) (k h : ℕˢ) : State U ⟶ᵢ fixed ℕ :=
  ★(fun s => (h-s.1)*(k+1)+s.2.1)

/-- The internal identification of `Tile U (Window U i)` with `Window U (i + 1)`, given by the
identity equivalence. -/
@[internal] def tile (U : NSA.Obj.{0}) (i : ℕˢ) :
    HEquiv (Tile U (Window U i)) (Window U (i+1)) := ★(Equiv.refl _)

/-- The internal map from states to windows transferring `Std.project w`. -/
@[internal] def project (w : Window U h) : State U ⟶ᵢ Window U h :=
  ★(Std.project w)

/-- The internal map from dice to `Seat k U (Window U i)` transferring `Std.select i`. -/
@[internal] def select (i : ℕˢ) : Dice U J k h ⟶ᵢ Seat k U (Window U i) :=
  ★(Std.select i)

/-- The internal projection of a die onto its key, the first component. -/
@[internal] def key : Dice U J k h ⟶ᵢ Key J := ★(Prod.fst)

variable (c : Net U J) (g : U ⟶ᵢ Ticket k J)

/-- The internal operation on states by dice transferring `Std.link c g b`. -/
@[internal] def link (h : ℕˢ) (b : Bit) : Op (State U) (Dice U J k h) :=
  ★(Std.link c g b)

/-- The internal net on `Window U i` indexed by `U` transferring `Std.net c g i`. -/
@[internal] def net (i : ℕˢ) : Net (Window U i) U := ★(Std.net c g i)

theorem net_step (i : ℕˢ) (w : Tile U (Window U i)) (u : U) :
    net c g (i+1) u (tile U i w) =
      tile U i (stroll k (move (net c g i) c) (g u) w) := by
  standardize
  rfl

@[simp] theorem project_cell (w : Window U h) t v :
    project w (cell h t v) = v := by standardize; simp [Std.project]

@[simp] theorem priority_cell (k h i t : ℕˢ) w :
    priority U k h (cell i t w) = (h-i)*(k+1)+t := by standardize; rfl

theorem select_balanced [f : HFinite U] {i : ℕˢ} (l : i ≤ h) :
    Balanced (select (U:=U) (J:=J) (k:=k) (h:=h) i) := by
  standardize with f l; exact Std.select_balanced l

theorem key_balanced : Balanced (key (U:=U) (J:=J) (k:=k) (h:=h)) := by
  standardize; exact OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.fst

/-- The state at level `i + 1` with counter `t` whose window is `w` viewed through `tile U i`. -/
abbrev slot (i t : ℕˢ) (w : Tile U (Window U i)) := cell (i+1) t (tile U i w)

theorem kick_left (i t : ℕˢ) (w : Tile U (Window U i)) (d : Dice U J k h) :
    link c g h (std false) (slot i (t+1) w) d = slot i t w := by
  standardize; rfl

theorem kick_right (i t : ℕˢ) (w : Tile U (Window U i)) (d : Dice U J k h) :
    link c g h (std true) (slot i (t+1) w) d = slot i t (move (net c g i) c (key d) w) := by
  standardize; rfl

theorem pick (i : ℕˢ) (w : Window U i) (d : Dice U J k h) (b : Bit) :
    link c g h b (cell i 0 w) d =
      let s := select i d
      slot i (hval (ifst s)) (point (ifst (isnd s)) (isnd (isnd s)) w) := by
  standardize; rfl

end Zig
end OAI.NumberTheory.EllipticRank.SAM
