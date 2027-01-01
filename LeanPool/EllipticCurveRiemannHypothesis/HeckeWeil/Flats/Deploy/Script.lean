/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.TaskSpec

/-! # Banks, scripts and programs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open Finset

namespace Scale

variable (c : Scale)

-- A worker acts on `bankCount` banks in parallel, each a flat shelf
-- of `bankLen` chunks plus a script (sparse list of jobs).
open scoped Classical in
/-- The bank length `2 * c.maxInputs`. -/
@[oom_hint] def bankLen := 2 * c.maxInputs
open scoped Classical in
/-- The number of banks `c.pageCount * c.T / c.maxInputs + 1`. -/
@[oom_hint] def bankCount := c.pageCount * c.T / c.maxInputs + 1
open scoped Classical in
/-- The type `Fin c.bankCount` of banks. -/
@[oom_inline] abbrev Bank := Fin c.bankCount
open scoped Classical in
/-- The type `Fin c.bankLen` of positions in a bank. -/
@[oom_inline] abbrev Position := Fin c.bankLen
open scoped Classical in
/-- The type `c.Position × Fin c.q` of read locations. -/
@[oom_inline] abbrev ReadAt := c.Position × Fin c.q
open scoped Classical in
/-- The type `c.ReadAt → Bool` of shelves. -/
@[oom_inline] abbrev Shelf := c.ReadAt → Bool
open scoped Classical in
/-- The type `c.TaskState × SignType` of saved states. -/
@[oom_inline] abbrev Saved := c.TaskState × SignType
open scoped Classical in
/-- The type `c.Position → Option (c.Size × c.TaskKey)` of scripts. -/
@[oom_inline] abbrev Script := c.Position → Option (c.Size × c.TaskKey)

variable {c}

namespace Script

-- Each job specifies chunk count via `Size`, starting at its position.
-- We give a semantics for *any* script, not requiring non-overlap etc.
open scoped Classical in
/-- The size `p.1.val + 1` of a script item, or `0` if it is absent. -/
def itemSize (i : Option (c.Size × c.TaskKey)) : ℕ :=
  i.elim 0 (fun p => p.1.val + 1)

open scoped Classical in
/-- The proposition that the total size of the items of the script `s` is at most `c.bankLen`. -/
def fits (s : c.Script) : Prop :=
  (∑ j, itemSize (s j)) ≤ c.bankLen

open scoped Classical in
/-- The position `j + i` if it lies within the bank, and `j` otherwise. -/
def move (j : c.Position) (i : c.Size) : c.Position :=
  if h : j.val + i.val < c.bankLen then ⟨_, h⟩ else j

open scoped Classical in
/-- The inputs of size up to `a` read from the shelf `x` starting at position `j`. -/
def input (j : c.Position) (a : c.Size) (x : c.Shelf) : c.Size → Bits c.q :=
  fun i k => if i ≤ a then x (move j i, k) else false

open scoped Classical in
/-- The sign of a script item: `1` if absent, and otherwise the evaluation of its dictionary entry
on the inputs read at `j`. -/
def itemSign (d : c.Dictionary) (x : c.Shelf) (j : c.Position)
    (i : Option (c.Size × c.TaskKey)) : SignType :=
  i.elim 1 (fun p => (d p.1 p.2).eval (p.1.val + 1) (input j p.1 x))

open scoped Classical in
/-- Result of executing the script. -/
def value (s : c.Script) (d : c.Dictionary) (x : c.Shelf) :=
  ∏ j, itemSign d x j (s j)

end Script

namespace Micro

open scoped Classical in
/-- The fixed read location `(0, 0)`. -/
def someRead : c.ReadAt := (⟨0, by oom⟩, ⟨0, by oom⟩)

open scoped Classical in
/-- Each step may inspect one input bit. -/
structure BitOp (c : Scale) where
  /-- The read address to be inspected, depending on the saved state. -/
  ask : c.Saved → c.ReadAt
  /-- The state update determined by the shelf, the bit read and the saved state. -/
  act : c.Shelf → c.Saved → c.Saved
  congr (x y u) : x (ask u) = y (ask u) → act x u = act y u

open scoped Classical in
/-- The bit operation applying `f` to the saved state while reading a fixed location. -/
def pureOp (f : c.Saved → c.Saved) : BitOp c :=
  ⟨fun _ => someRead, fun _ => f, by intros; rfl⟩

open scoped Classical in
/-- The type `ℕ → BitOp c` of programs, one bit operation per step. -/
abbrev Program (c : Scale) := ℕ → BitOp c

open scoped Classical in
/-- The saved state after `t` steps of the program `p` on the shelf `x` starting from `u`. -/
def state (p : Program c) (x : c.Shelf) (u : c.Saved) : ℕ → c.Saved
  | 0 => u
  | t + 1 => (p t).act x (state p x u t)

variable {m n : ℕ}

open scoped Classical in
/-- Execute a state update in exactly `n` steps; full non-uniformity in the steps. -/
def Can (n : ℕ) (f : c.Shelf → c.Saved → c.Saved) : Prop :=
  ∃ p : Program c, ∀ x u, state p x u n = f x u

open scoped Classical in
lemma Can.rep (n : ℕ) (f : BitOp c) : Can n (fun x => (f.act x)^[n]) := by
  refine ⟨fun _ => f, fun x u => ?_⟩
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [state, ih, Function.iterate_succ_apply']

open scoped Classical in
lemma Can.pure (f : c.Saved → c.Saved) : Can 1 (fun _ => f) :=
  rep 1 (pureOp f)

open scoped Classical in
lemma Can.idle (n : ℕ) : Can (c := c) n (fun _ => id) := by
  have h := rep n (pureOp (c := c) id)
  simpa [pureOp] using h

open scoped Classical in
lemma Can.chain {f g : c.Shelf → c.Saved → c.Saved}
    (hf : Can m f) (hg : Can n g) : Can (m + n) (fun x u => g x (f x u)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  let r := fun t => if t < m then p t else q (t - m)
  refine ⟨r, fun x u => ?_⟩
  dsimp only
  rw [← hq]
  suffices ∀ k, state r x u (m + k) = state q x (f x u) k from this _
  intro k; induction k with
  | zero =>
    rw [state, ← hp, Nat.add_zero]
    suffices ∀ k ≤ m, state r x u k = state p x u k from this _ le_rfl
    intro k; induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro h; rw [state, state, ih (by omega)]
      have : r k = p k := ite_eq_left h
      rw [this]
  | succ k ih =>
    rw [← Nat.add_assoc, state, state, ih]
    have : r (m + k) = q k := by simp [r]
    rw [this]

open scoped Classical in
/-- Can tally a sign, using the `TaskState` part as scratch. -/
def Earn (n : ℕ) (v : c.Shelf → SignType) : Prop :=
  ∃ f, Can n f ∧ ∀ x u, (f x u).2 = u.2 * v x

open scoped Classical in
lemma Earn.one (n : ℕ) : Earn (c := c) n (fun _ => 1) :=
  ⟨_, Can.idle n, by simp⟩

open scoped Classical in
lemma Earn.mul {v w : c.Shelf → SignType} (h : Earn m v) (j : Earn n w) :
    Earn (m + n) (fun x => v x * w x) := by
  obtain ⟨_, f, h⟩ := h; obtain ⟨_, g, j⟩ := j
  exact ⟨_, f.chain g, fun x u => by simp [j, h, mul_assoc]⟩

open scoped Classical in
lemma Earn.prod {ι : Type} (s : Finset ι) {v : ι → c.Shelf → SignType} {b : ι → ℕ}
    (h : ∀ i, Earn (b i) (v i)) :
    Earn (∑ i ∈ s, b i) (fun x => ∏ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Earn.one (c := c) 0
  | @insert i s hi ih => simpa [hi] using (h i).mul ih

open scoped Classical in
lemma Earn.weaken {v : c.Shelf → SignType} (h : Earn m v) (e : m ≤ n) : Earn n v := by
  simpa [Nat.add_sub_of_le e] using h.mul (Earn.one (n - m))

open Script

open scoped Classical in
/-- The bit operation running the processor `p` on the inputs read at position `j` for size `a`,
issuing its query at the shifted location. -/
def jobStep (p : c.Processor) (j : c.Position) (a : c.Size) : BitOp c where
  ask u := (p.query u.1).elim someRead (fun b => (move j b.1, b.2))
  act x u := (p.run (input j a x) u.1, u.2)
  congr x y u := by
    unfold Processor.run
    cases p.query u.1 <;> simp only [Option.elim_none, Option.elim_some, input]
    · intro; trivial
    · intro e; rw [e]

open scoped Classical in
lemma item (d : c.Dictionary) (j : c.Position) (i : Option (c.Size × c.TaskKey)) :
    Earn (10 * itemSize i * c.q) (fun x => itemSign d x j i) := by
  rcases i with _ | ⟨a, k⟩
  · exact Earn.one _
  let p := d a k
  let n := 8 * (a.val + 1) * c.q
  let op := jobStep p j a
  refine Earn.weaken ⟨_, ((Can.pure (fun u => (p.start, u.2))).chain (Can.rep n op)).chain
    (Can.pure (fun u => (u.1, u.2 * p.finish u.1))), fun x u => ?_⟩ ?_
  · dsimp only
    have h (m) : (op.act x)^[m] (p.start, u.2) =
        ((p.run (input j a x))^[m] p.start, u.2) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        rfl
    rw [h]
    rfl
  · change 1 + (8 * (a.val + 1) * c.q) + 1 ≤ 10 * (a.val + 1) * c.q
    have : 1 ≤ (a.val + 1) * c.q := by oom
    rw [mul_assoc, mul_assoc]
    omega

open scoped Classical in
lemma script {s : c.Script} (h : s.fits) (d : c.Dictionary) :
    Earn (10 * c.bankLen * c.q) (s.value d) :=
  Earn.weaken (Earn.prod univ (fun j => item d j (s j))) <| by
    rw [← sum_mul, ← mul_sum]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

open scoped Classical in
/-- The clean saved state with all bits false and sign `1`. -/
def clean : c.Saved := (fun _ => false, 1)

open scoped Classical in
/-- Every fitting script can be executed in the allotted time. -/
lemma findProgram (d : c.Dictionary) (hn : 10 * c.bankLen * c.q ≤ n) :
    ∃ b : c.Script → Program c, ∀ s, fits s → ∀ x, (state (b s) x clean n).2 = s.value d x := by
  suffices ∀ s : c.Script, ∃ p : Program c,
      fits s → ∀ x, (state p x clean n).2 = s.value d x from Classical.skolem.mp this
  intro s
  by_cases h : s.fits
  · obtain ⟨f, ⟨p, e⟩, h⟩ := (script h d).weaken hn
    refine ⟨p, fun _ x => ?_⟩
    rw [e, h]; exact one_mul _
  · exact ⟨fun _ => pureOp id, fun e => (h e).elim⟩

end OAI.NumberTheory.HeckeWeil.Flats.Scale.Micro
