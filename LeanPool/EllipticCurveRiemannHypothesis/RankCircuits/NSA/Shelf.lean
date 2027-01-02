/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Logic.Small.Basic

/-! # Stages, sample indices and the sampling ultrafilter -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel
open Filter

/-- The tower of types starting at `ℕ`, each next level being the type of sets of the previous one.
-/
def Alphabet : ℕ → Type
  | 0 => ℕ
  | n+1 => Set (Alphabet n)

/-- A large constant type (for practical use via encodings). -/
def Letter := Σ n, Alphabet n

/-- A finite word, namely a list of letters. -/
abbrev Scroll := List Letter

namespace Plane

/-- Sample index. Only functions of the truncated tape (and other fields)
used in the ultrapower. -/
structure Sample where
  /-- The natural number giving the outer component of the sample index. -/
  outer : ℕ
  /-- The natural number giving the budget component of the sample index. -/
  budget : ℕ
  /-- The natural number giving the index component of the sample. -/
  idx : ℕ
  /-- The tape of the sample, a list of lists of scrolls. -/
  tape : List (List Scroll)

/-- Stage (or horizon), for diagonalization over 'outer'. -/
def Stage := ℕ → ℕ

/-- The value of a stage `s` at a natural number. -/
def Stage.at (s : Stage) : ℕ → ℕ := s

/-- Truncates the tape of a sample to the length prescribed by the stage `s`. -/
def trim (s : Stage) (i : Sample) : Sample :=
  { i with tape := i.tape.take (s.at i.outer) }

theorem trim_trim {s t : Stage} {i : Sample} (h : s.at i.outer ≤ t.at i.outer) :
    trim s (trim t i) = trim s i := by
  simp only [trim, List.take_take, min_eq_left h]

theorem trim_prefix (s : Stage) (i : Sample) :
    (trim s i).tape.flatten <+: i.tape.flatten :=
  (List.take_prefix _ _).flatten

/-- Finitely many requests, each a function from history to scroll.
Build a tape of length the requested horizon. -/
def tapeAux (a b c : ℕ) (l : List (Sample → Scroll)) : ℕ → List (List Scroll)
  | 0 => []
  | n+1 =>
    let t := tapeAux a b c l n
    t ++ [l.map fun f => f ⟨a,b,c,t⟩]

private theorem tapeAux_length {a b c l} (n : ℕ) :
    (tapeAux a b c l n).length = n := by
  induction n <;> simp [tapeAux, *]

private theorem tapeAux_flat {a b c l} (n : ℕ) :
    (tapeAux a b c l n).flatten.length = n * l.length := by
  induction n with
  | zero => simp [tapeAux]
  | succ n ih =>
    simp only [tapeAux, List.flatten_append, List.length_append, ih]
    simp [Nat.succ_mul]

private theorem tapeAux_take {a b c l} {n m : ℕ} (h : m ≤ n) :
    (tapeAux a b c l n).take m = tapeAux a b c l m := by
  induction n, h using Nat.le_induction with
  | base => simp [List.take_of_length_le, tapeAux_length]
  | succ n h ih =>
    rw [tapeAux, List.take_append_of_le_length (by simpa [tapeAux_length]), ih]

/-- The data determining a sample: an index, a bounding function, a finite set of word-valued tests
and a budget function. -/
abbrev Input := ℕ × (ℕ → ℕ) × Finset (Sample → Scroll) × (ℕ → ℕ)

/-- The sample constructed from an input, choosing its index, bound, budget and tape from the input
data. -/
def sample (x : Input) : Sample :=
  let a := x.1
  let n := x.2.1 a
  let l := x.2.2.1.toList
  let b := max n (n * l.length)
  let c := x.2.2.2 b
  ⟨a,b,c,tapeAux a b c l n⟩

/-- The ultrafilter on samples obtained by pushing an ultrafilter refining `atTop` on inputs forward
along `sample`. -/
def uf : Ultrafilter Sample := by
  classical
  exact Ultrafilter.map sample (Ultrafilter.of atTop)

/-- The filter on samples underlying the ultrafilter `uf`. -/
abbrev full : Filter Sample := ↑uf

private theorem often {P : Sample → Prop} (y : Input)
    (h : ∀ x, y ≤ x → P (sample x)) : ∀ᶠ i in full, P i := by
  classical
  exact ((eventually_ge_atTop y).mono h).filter_mono (Ultrafilter.of_le _)

theorem outer_ge (n : ℕ) : ∀ᶠ i in full, n ≤ i.outer :=
  often (n,id,∅,id) fun _ h => h.1

theorem budget_ge (f : ℕ → ℕ) : ∀ᶠ i in full, f i.outer ≤ i.budget :=
  often (0,f,∅,id) fun _ h => le_trans (h.2.1 _) (le_max_left ..)

theorem idx_ge (f : ℕ → ℕ) : ∀ᶠ i in full, f i.budget ≤ i.idx :=
  often (0,id,∅,f) fun _ h => h.2.2.2 _

theorem short : ∀ᶠ i in full, i.tape.flatten.length ≤ i.budget :=
  often (0,id,∅,id) fun _ _ => by
    simp only [sample, tapeAux_flat]
    exact le_max_right ..

/-- The stage exceeding `s` by one at every argument. -/
def Stage.next (s : Stage) : Stage := fun n => s.at n + 1

theorem capture (s : Stage) (f : Sample → Scroll) :
    ∀ᶠ i in full, f (trim s i) ∈ (trim s.next i).tape.flatten := by
  refine often (0,s.next.at,{f},id) fun x h => ?_
  have hm : s.at x.1 + 1 ≤ x.2.1 x.1 := h.2.1 x.1
  have hf : f ∈ x.2.2.1.toList :=
    Finset.mem_toList.mpr (h.2.2.1 (Finset.mem_singleton_self _))
  have nx : s.next.at x.1 = s.at x.1 + 1 := rfl
  simp only [sample, trim, nx, tapeAux_take hm, tapeAux_take (Nat.le_of_succ_le hm)]
  rw [tapeAux, List.flatten_append, List.flatten_singleton]
  exact List.mem_append_right _ (List.mem_map_of_mem hf)

instance : Preorder Stage where
  le s t := ∀ᶠ i in full, s.at i.outer ≤ t.at i.outer
  le_refl _ := Filter.Eventually.of_forall fun _ => le_rfl
  le_trans := by
    intro s t u h g
    exact (h.and g).mono fun _ ⟨a,b⟩ => le_trans a b

namespace Stage

theorem le_iff {s t : Stage} :
    s ≤ t ↔ ∀ᶠ i in full, s.at i.outer ≤ t.at i.outer := Iff.rfl

theorem total (s t : Stage) : s ≤ t ∨ t ≤ s :=
  Ultrafilter.eventually_or.mp (Filter.Eventually.of_forall fun _ => le_total _ _)

theorem le_next (s : Stage) : s ≤ s.next :=
  Filter.Eventually.of_forall fun _ => Nat.le_succ _

/-- The constantly zero stage. -/
def first : Stage := fun _ => 0

theorem first_le (s : Stage) : first ≤ s :=
  Filter.Eventually.of_forall fun _ => Nat.zero_le _

/-- The pointwise maximum of two stages. -/
def joint (s t : Stage) : Stage := fun n => max (s.at n) (t.at n)

theorem le_joint_left (s t : Stage) : s ≤ s.joint t :=
  Filter.Eventually.of_forall fun _ => le_max_left ..

theorem le_joint_right (s t : Stage) : t ≤ s.joint t :=
  Filter.Eventually.of_forall fun _ => le_max_right ..

theorem sequence_bound (s : ℕ → Stage) : ∃ t, ∀ m, s m ≤ t := by
  refine ⟨fun n => (Finset.range (n+1)).sup fun m => (s m).at n, fun m => ?_⟩
  exact (outer_ge m).mono fun i h => Finset.le_sup (f := fun m => (s m).at i.outer)
     (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

end Stage
end Plane
end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
