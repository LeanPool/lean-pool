/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingWordAccounting
public import LeanPool.Hilbert16.Proof.PositiveWord.EvalAppend
public import LeanPool.Hilbert16.Proof.ChainVariation

/-!
# Evaluation of the explicit interleaved word constructors

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 330,
359 and 369–378. Node `C09_FoldingWordEvaluation`.
These identities concern the actual finite lists. They do not assert legality or
invertibility of a supplied transition. The final bridge uses precisely the
transition identities and domain conditions supplied by the path construction.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.FoldingWordAccounting

/-- Constant coefficient families evaluate to their original words (source §1.1). -/
theorem constant_word (W : PositiveWord) (u : ℝ) : (constantFamily W).word u = W := by
  simp [constantFamily, PositiveWordFamily.word, List.map_map, Function.comp_def]

/-- A family append preserves traversal order (source §1.1, lines 72–78). -/
theorem family_append_eval (A B : PositiveWordFamily) (u x : ℝ) :
    ((A ++ B).word u).eval x = (B.word u).eval ((A.word u).eval x) := by
  simp only [PositiveWordFamily.word, List.map_append, PositiveWord.eval_append]

/-- The two outer atoms give exactly the scalar flow in the chain-rule module.
Source §3.3, line 330. This formula is valid as an equality of total functions;
positive inputs and radicands are separate legality obligations. -/
theorem flow_eval (h : ℕ) (c u x : ℝ) :
    ((flow h c).word u).eval x = ChainVariation.powerFlow h c u x := by
  have hx : x ^ ((h : ℝ) + 1) = x ^ (h + 1) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast]
  simp [flow, PositiveWordFamily.word, PositiveWord.eval, PowerSegment.eval,
    ChainVariation.powerFlow, ChainVariation.radicand, hx, add_comm]

/-- A concatenated source path evaluates in the same order as its list fold.
Source §3.3, line 344. Proof: induction and evaluation of concatenation. -/
theorem flatMap_eval {α : Type*} (f : α → PositiveWord) (s : List α) (x : ℝ) :
    PositiveWord.eval (s.flatMap f) x = s.foldl (fun y a ↦ (f a).eval y) x := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih =>
    simp only [List.flatMap_cons, PositiveWord.eval_append, List.foldl_cons, ih]

/-- The inverse coordinate precedes the path, and the forward coordinate follows it.
Source §3.3, lines 369–371. No cancellation or inverse identity is assumed. -/
theorem transition_eval {α : Type*} (X Y : PositiveWord) (f : α → PositiveWord)
    (s : List α) (x : ℝ) :
    (transition X Y f s).eval x =
      X.eval (s.foldl (fun y a ↦ (f a).eval y) (Y.eval x)) := by
  simp only [transition, PositiveWord.eval_append, flatMap_eval]

/-- Adding a final transition inserts its flow after that transition.
Source §3.3, line 359. Proof: induction on the preceding transitions. -/
theorem forward_snoc (h : ℕ) (c : ℕ → ℝ) (Ts : List PositiveWord)
    (T : PositiveWord) (i : ℕ) :
    forward h c i (Ts ++ [T]) =
      forward h c i Ts ++ constantFamily T ++ flow h (c (i + Ts.length + 1)) := by
  induction Ts generalizing i with
  | nil => simp [forward]
  | cons S Ts ih =>
    simp [forward, ih, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Inverse traversal starts with the last negative flow and last inverse transition.
Source §3.3, line 378. Proof: the reverse recursion and list associativity. -/
theorem backward_snoc (h : ℕ) (c : ℕ → ℝ) (Ts : List PositiveWord)
    (T : PositiveWord) (i : ℕ) :
    backward h c i (Ts ++ [T]) =
      flow h (-c (i + Ts.length + 1)) ++ constantFamily T ++ backward h c i Ts := by
  induction Ts generalizing i with
  | nil => simp [backward]
  | cons S Ts ih =>
    simp [backward, ih, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Exact forward map of a word with one final transition (source §3.3, line 359). -/
theorem forward_snoc_eval (h : ℕ) (c : ℕ → ℝ) (Ts : List PositiveWord)
    (T : PositiveWord) (i : ℕ) (u x : ℝ) :
    ((forward h c i (Ts ++ [T])).word u).eval x =
      ChainVariation.powerFlow h (c (i + Ts.length + 1)) u
        (T.eval (((forward h c i Ts).word u).eval x)) := by
  rw [forward_snoc, family_append_eval, family_append_eval, constant_word, flow_eval]

/-- Exact inverse traversal formula, without assuming the transitions invert anything.
Source §3.3, line 378. -/
theorem backward_snoc_eval (h : ℕ) (c : ℕ → ℝ) (Ts : List PositiveWord)
    (T : PositiveWord) (i : ℕ) (u x : ℝ) :
    ((backward h c i (Ts ++ [T])).word u).eval x =
      ((backward h c i Ts).word u).eval
        (T.eval (ChainVariation.powerFlow h (-c (i + Ts.length + 1)) u x)) := by
  rw [backward_snoc, family_append_eval, family_append_eval, constant_word, flow_eval]

/-- The concrete forward word realizes the chain-rule interleaving on its legal domain.
Source §3.3, lines 359–369. Proof: append one transition at a time. The previous
prefix belongs to the current state's target by `LegalPrefix`, exactly where the
transition word is assumed to represent the change of state. Apply the next outer
flow and continue. No global equality of partial charts is needed. -/
theorem forward_eval_interleaved (h P : ℕ) (c : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ) (T : ℕ → PositiveWord)
    (hT : ∀ i < P, Set.EqOn (T i).eval
      (fun x ↦ F (i + 1) ((F i).symm x)) (F i).target)
    (u z : ℝ) (hlegal : ChainVariation.LegalPrefix h c F u z P) :
    ((forward h c 0 ((List.range P).map T)).word u).eval z =
      ChainVariation.interleavedPrefix h c F u z P := by
  induction P with
  | zero => simpa [forward, ChainVariation.interleavedPrefix] using flow_eval h (c 0) u z
  | succ P ih =>
    have hprev := ih (fun i hi ↦ hT i (by omega)) hlegal.1
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      forward_snoc_eval, List.length_map, List.length_range, Nat.zero_add, hprev,
      hT P (by omega) hlegal.2.1]
    rfl

/-- The same domain-sensitive bridge for an arbitrary finite transition list.
Source §3.3, lines 359–369. The default word is never read: every index in the
hypothesis and the enumerating range is strictly below the list length. -/
theorem forward_eval_interleaved_list (h : ℕ) (Ts : List PositiveWord) (c : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (hT : ∀ i < Ts.length, Set.EqOn (Ts[i]?.getD []).eval
      (fun x ↦ F (i + 1) ((F i).symm x)) (F i).target)
    (u z : ℝ) (hlegal : ChainVariation.LegalPrefix h c F u z Ts.length) :
    ((forward h c 0 Ts).word u).eval z =
      ChainVariation.interleavedPrefix h c F u z Ts.length := by
  have he : (List.range Ts.length).map (fun i ↦ Ts[i]?.getD []) = Ts := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem?_eq_getElem hj]
  simpa only [he] using
    forward_eval_interleaved h Ts.length c F (fun i ↦ Ts[i]?.getD []) hT u z hlegal

end Hilbert16.FoldingWordAccounting
